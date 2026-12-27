import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s35318 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3260709) (lf 936846584397053988) (lf 57349)) (node (lf 1335331) (lf 1008908582051905594) (lf 1335331) (lf 1335331)) (node (lf 99740291233317385788735498) (lf 7084333445201925619756) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 15638257833) (lf 1044928579018416170) (lf 15638257833) (lf 15638257833))) (node (node (lf 92368641532036) (lf 3293521) (lf 127554758180906) (lf 92368641532036)) (node (lf 102816082649227) (lf 9663873040) (lf 102816082649227) (lf 102816082649227)) (node (lf 102158438020455122562727954) (lf 8265096208204882935862) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 13577380161132188991568) (lf 1004417078730031164) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 10134659219) (lf 3539325) (lf 129755928952906) (lf 10134659219)) (node (lf 65424633258023) (lf 1135002771930857496) (lf 65424633258023) (lf 65424633258023)) (node (lf 135804116164759) (lf 8855401042256591503444) (lf 135804116164759) (lf 135804116164759)) (node (lf 17248985321) (lf 1044953867785855064) (lf 17248985321) (lf 17248985321))) (node (node (lf 12550627467) (lf 1080971123422527516) (lf 1062963868517236816) (lf 12550627467)) (node (lf 106115557073053) (lf 8043708243428550230044) (lf 106115557073053) (lf 106115557073053)) (node (lf 1013431976446263456) (lf 882786897200971796) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 2056415) (lf 9002956938666584981512) (lf 2056415) (lf 2056415)))) (node (node (node (lf 1597575) (lf 3506479) (lf 936857579513495588) (lf 1597575)) (node (lf 30239321546759) (lf 13826023502) (lf 30239321546759) (lf 30239321546759)) (node (lf 1712325) (lf 9297996777246626889772) (lf 1712325) (lf 1712325)) (node (lf 16846250155) (lf 13960208464) (lf 16846250155) (lf 16846250155))) (node (node (lf 1286283) (lf 3490139) (lf 103366038880306) (lf 1286283)) (node (lf 12684992683) (lf 8855220860888101011472) (lf 12684992683) (lf 12684992683)) (node (lf 48933972369477) (lf 8855419042361449857082) (lf 48933972369477) (lf 48933972369477)) (node (lf 8255332403) (lf 972885278027612228) (lf 8255332403) (lf 8255332403))) (node (node (lf 10182981046450943836164) (lf 878304191582781456) (lf 15570108508) (lf 10182981046450943836164)) (node (lf 35737953443865) (lf 16107044888) (lf 35737953443865) (lf 35737953443865)) (node (lf 15101272277) (lf 860268901815189512) (lf 15101272277) (lf 15101272277)) (node (lf 16980599019) (lf 8707529810309797806088) (lf 16980599019) (lf 16980599019))) (node (node (lf 10805813397) (lf 1080956277062393896) (lf 10805813397) (lf 10805813397)) (node (lf 1564847) (lf 8264916056523206393896) (lf 1564847) (lf 1564847)) (node (lf 1925351) (lf 516132) (lf 1925351) (lf 1925351)) (node (lf 17249050865) (lf 9932570644) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 13221568645) (lf 3375425) (lf 765703202292449318) (lf 13221568645)) (node (lf 31338833174565) (lf 954876383787122766) (lf 31338833174565) (lf 31338833174565)) (node (lf 8191291231262545068174) (lf 8265105209906579554348) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 15906726061) (lf 105015306289202) (lf 15906726061) (lf 15906726061))) (node (node (lf 5301739535) (lf 3228003) (lf 15838576696) (lf 5301739535)) (node (lf 131403384938639) (lf 9298140877041540218896) (lf 131403384938639) (lf 131403384938639)) (node (lf 51132995510293) (lf 8855446067257749012544) (lf 51132995510293) (lf 51132995510293)) (node (lf 13724936101522781798484) (lf 1044943972181205062) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 12282159239) (lf 89620666875928) (lf 1098986069003108408) (lf 12282159239)) (node (lf 138001394393243) (lf 7084306414808068325404) (lf 138001394393243) (lf 138001394393243)) (node (lf 9224371956382669815962) (lf 882780300131205128) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 114852675792889672658419772) (lf 7748398197666958622728) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1319063) (lf 878301994572759086) (lf 1319063) (lf 1319063)) (node (lf 1614019) (lf 7822257249148155150376) (lf 1614019) (lf 1614019)) (node (lf 7315693637) (lf 114355585286180) (lf 7315693637) (lf 7315693637)) (node (lf 3211529) (lf 1098959680723943444) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13355901063) (lf 3260743) (lf 1062940778772758566) (lf 13355901063)) (node (lf 15570641032) (lf 1008923977362178134) (lf 15570641032) (lf 15570641032)) (node (lf 132506252353743) (lf 8265096203806836424750) (lf 132506252353743) (lf 132506252353743)) (node (lf 16175194319) (lf 108858027065400) (lf 16175194319) (lf 16175194319))) (node (node (lf 10035389081661512728584) (lf 3482023) (lf 118760409858116) (lf 10035389081661512728584)) (node (lf 16308920467) (lf 963862685005709336) (lf 16308920467) (lf 16308920467)) (node (lf 9002984002601856041108) (lf 131955757547606) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 7986896983) (lf 972891875097378896) (lf 7986896983) (lf 7986896983))) (node (node (lf 84628054252200188107210772) (lf 837759151358033948) (lf 8707755023276515573828) (lf 84628054252200188107210772)) (node (lf 68723839311917) (lf 102265050841116) (lf 68723839311917) (lf 68723839311917)) (node (lf 778331) (lf 74773166784520) (lf 778331) (lf 778331)) (node (lf 1056891) (lf 882780298319167496) (lf 1056891) (lf 1056891))) (node (node (lf 2214830097) (lf 927848737836482614) (lf 2214830097) (lf 2214830097)) (node (lf 12027664488512300269574) (lf 138549740404776) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16040927463) (lf 909818390569893926) (lf 16040927463) (lf 16040927463)) (node (lf 3424537) (lf 11408850980) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 90119) (lf 3211559) (lf 115454224302116) (lf 90119)) (node (lf 417827) (lf 12885426211) (lf 417827) (lf 417827)) (node (lf 14698504331) (lf 8264925065921484406828) (lf 14698504331) (lf 14698504331)) (node (lf 1080992019110461608) (lf 1826872) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 1171595) (lf 3227987) (lf 801734198334734378) (lf 1171595)) (node (lf 8633913991695816810658) (lf 85771570872336) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 118211795902611) (lf 8855446061760190873654) (lf 118211795902611) (lf 118211795902611)) (node (lf 132507057856721) (lf 891820491177246788) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 12013723795) (lf 3539327) (lf 13959397456) (lf 12013723795)) (node (lf 93696104730989123407757334) (lf 1008906378532012056) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9076798002144061472918) (lf 9298140914424935563348) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1153056760913527000) (lf 127550328922204) (lf 1153056760913527000) (lf 1153056760913527000))) (node (node (lf 1286173) (lf 878297596123529256) (lf 9003074076237361938520) (lf 1286173)) (node (lf 16980091053) (lf 8855392004271011168284) (lf 16980091053) (lf 16980091053)) (node (lf 843877) (lf 1004413777510744084) (lf 843877) (lf 843877)) (node (lf 2023615) (lf 9932406804) (lf 2023615) (lf 2023615)))) (node (node (node (lf 1335443) (lf 3227955) (lf 972891874627551268) (lf 1335443)) (node (lf 100617059377319) (lf 14228676692) (lf 100617059377319) (lf 100617059377319)) (node (lf 1695823) (lf 9298023798844391161900) (lf 1695823) (lf 1695823)) (node (lf 68727060930667) (lf 14497079384) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 11611119761) (lf 3277149) (lf 115460666966066) (lf 11611119761)) (node (lf 129754989961386) (lf 7822284257551779889168) (lf 129754989961386) (lf 129754989961386)) (node (lf 64327672045651) (lf 119859653066816) (lf 64327672045651) (lf 64327672045651)) (node (lf 16443662547) (lf 1062957277017636932) (lf 16443662547) (lf 16443662547))) (node (node (lf 14295408787) (lf 927831143100301328) (lf 134155988795496) (lf 14295408787)) (node (lf 1531963) (lf 1080980466318344216) (lf 1531963) (lf 1531963)) (node (lf 67626206978123) (lf 74773166325768) (lf 67626206978123) (lf 67626206978123)) (node (lf 16846315707) (lf 882780298319003656) (lf 16846315707) (lf 16846315707))) (node (node (lf 846764701413228692) (lf 878301994438541356) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 96718788228421268288241696) (lf 8264925063722461151272) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1990891) (lf 105015306240036) (lf 1990891) (lf 1990891)) (node (lf 2105569) (lf 114359142055956) (lf 2105569) (lf 2105569)))) (node (node (node (lf 1105927) (lf 3506497) (lf 107763280150566) (lf 1105927)) (node (lf 57728185999399) (lf 1008919579315667022) (lf 57728185999399) (lf 57728185999399)) (node (lf 1712209) (lf 9298239971626505338924) (lf 1712209) (lf 1712209)) (node (lf 139104396091565) (lf 1004410480989077554) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 11745239183) (lf 3211625) (lf 111063291478076) (lf 11745239183)) (node (lf 1071961176664227982) (lf 10469212184) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 119311307530437) (lf 117661569302606) (lf 119311307530437) (lf 119311307530437)) (node (lf 2007283) (lf 936859779543466058) (lf 2007283) (lf 2007283))) (node (node (lf 13745439023113) (lf 105564055535640) (lf 115454895603768) (lf 13745439023113)) (node (lf 9224227824150620029098) (lf 9297915703657241051164) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 68725718605909) (lf 1004411577682149384) (lf 68725718605909) (lf 68725718605909)) (node (lf 114852675792886373586534460) (lf 9127264264) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 1269911) (lf 927848737299611694) (lf 1269911) (lf 1269911)) (node (lf 1613893) (lf 105564391079976) (lf 1613893) (lf 1613893)) (node (lf 6778560549) (lf 118753631862820) (lf 6778560549) (lf 6778560549)) (node (lf 3375377) (lf 8707745989688981749780) (lf 3375377) (lf 3375377)))) (node (node (node (lf 13745036271621) (lf 3195211) (lf 7748515307749944885286) (lf 13745036271621)) (node (lf 58827026571307) (lf 1080983768276009050) (lf 58827026571307) (lf 58827026571307)) (node (lf 15101206673) (lf 7822257256844736544822) (lf 15101206673) (lf 15101206673)) (node (lf 16040911055) (lf 115455096930360) (lf 16040911055) (lf 16040911055))) (node (node (lf 10805715081) (lf 3195253) (lf 134153572876356) (lf 10805715081)) (node (lf 16443220147) (lf 783720896249823256) (lf 16443220147) (lf 16443220147)) (node (lf 48934106587207) (lf 138553095848026) (lf 48934106587207) (lf 48934106587207)) (node (lf 2023667) (lf 1062963868517261392) (lf 2023667) (lf 2023667))) (node (node (lf 1269787) (lf 10469531676) (lf 8707809066472044118084) (lf 1269787)) (node (lf 106115557187757) (lf 7822284264148849655836) (lf 106115557187757) (lf 106115557187757)) (node (lf 1827035) (lf 1062972116733624328) (lf 1827035) (lf 1827035)) (node (lf 1007735) (lf 8707709954294892953608) (lf 1007735) (lf 1007735))) (node (node (lf 4362346521) (lf 1008913531129298998) (lf 4362346521) (lf 4362346521)) (node (lf 127008023109831) (lf 9298086847040151207976) (lf 127008023109831) (lf 127008023109831)) (node (lf 16040911047) (lf 1044926379995160614) (lf 16040911047) (lf 16040911047)) (node (lf 3391773) (lf 458788) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1106053) (lf 3244331) (lf 134148203675684) (lf 1106053)) (node (lf 55528357437477) (lf 927848738507571264) (lf 55528357437477) (lf 55528357437477)) (node (lf 8634058124478159274122) (lf 7822239236948668891180) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7181262891) (lf 13154115652) (lf 7181262891) (lf 7181262891))) (node (node (lf 11476787339) (lf 3424599) (lf 9002857878166480322602) (lf 11476787339)) (node (lf 1417261) (lf 92368640737296) (lf 1417261) (lf 1417261)) (node (lf 133605361377491) (lf 8265006138411358617658) (lf 133605361377491) (lf 133605361377491)) (node (lf 1153054011731804368) (lf 909834883244310596) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 14161436819) (lf 734172510832263184) (lf 118761349382226) (lf 14161436819)) (node (lf 855784546461073558) (lf 963875879145439256) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 48934106603545) (lf 9298140915524447191126) (lf 48934106603545) (lf 48934106603545)) (node (lf 140753999036632) (lf 666607514057605128) (lf 140753999036632) (lf 140753999036632))) (node (node (lf 10478164982626875818004) (lf 864783498371137576) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 1564735) (lf 9298140883638609985564) (lf 1564735) (lf 1564735)) (node (lf 942183) (lf 1004421474092253204) (lf 942183) (lf 942183)) (node (lf 2105473) (lf 945837291111481364) (lf 2105473) (lf 2105473)))) (node (node (node (lf 1409359877) (lf 3211577) (lf 115454895603748) (lf 1409359877)) (node (lf 127005875314855) (lf 15033720928) (lf 127005875314855) (lf 127005875314855)) (node (lf 100949364644900102929465358) (lf 123156845821996) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 110016824881924623630630956) (lf 1826908) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 1286277) (lf 3408225) (lf 13153894456) (lf 1286277)) (node (lf 11142112669538808283150) (lf 119856431841296) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 64327135158293) (lf 7896161332227578953792) (lf 64327135158293) (lf 64327135158293)) (node (lf 16846315731) (lf 1099000917779185732) (lf 16846315731) (lf 16846315731))) (node (node (lf 14295408773) (lf 981874338628845584) (lf 846774592655032370) (lf 14295408773)) (node (lf 67623924949035) (lf 1135024762163740696) (lf 67623924949035) (lf 67623924949035)) (node (lf 104576584825608357357895706) (lf 9127583752) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 9298289549712696230074) (lf 1062924286098178056) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 778273) (lf 13087637548) (lf 778273) (lf 778273)) (node (lf 140750441922748) (lf 7600878305864728363048) (lf 140750441922748) (lf 140750441922748)) (node (lf 1990819) (lf 107764957872164) (lf 1990819) (lf 1990819)) (node (lf 17248821441) (lf 127553281785876) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 4765048839) (lf 3195205) (lf 115459861659686) (lf 4765048839)) (node (lf 57727112224777) (lf 1135020368882270286) (lf 57727112224777) (lf 57727112224777)) (node (lf 62128917192721) (lf 7822257252446690033710) (lf 62128917192721) (lf 62128917192721)) (node (lf 16980484269) (lf 972882534818578482) (lf 16980484269) (lf 16980484269))) (node (node (lf 11745222791) (lf 3178861) (lf 12617220156) (lf 11745222791)) (node (lf 11289920815357227327522) (lf 1134992876326060056) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 117112149942421) (lf 138552290541646) (lf 117112149942421) (lf 117112149942421)) (node (lf 2072821) (lf 111057050501194) (lf 2072821) (lf 2072821))) (node (node (lf 31337759285257) (lf 117658683621400) (lf 129749620588600) (lf 31337759285257)) (node (lf 1548349) (lf 8264916049926136627228) (lf 1548349) (lf 1548349)) (node (lf 53332555767837) (lf 936853734980976648) (lf 53332555767837) (lf 53332555767837)) (node (lf 141304224653501) (lf 114358336749576) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 1237135) (lf 1008913530592428078) (lf 1237135) (lf 1237135)) (node (lf 11953940565910645915652) (lf 8855301938875533361192) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16443613413) (lf 129749620613156) (lf 16443613413) (lf 16443613413)) (node (lf 3522833) (lf 972858889547218964) (lf 3522833) (lf 3522833)))) (node (node (node (lf 9740061028098481635332) (lf 3342667) (lf 103365502009386) (lf 9740061028098481635332)) (node (lf 90068884478223274941366282) (lf 1080987066810892384) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1728595) (lf 9298023804341949300790) (lf 1728595) (lf 1728595)) (node (lf 1974385) (lf 129755190755384) (lf 1974385) (lf 1974385))) (node (node (lf 1204243) (lf 3342709) (lf 127556637229126) (lf 1204243)) (node (lf 16376103090) (lf 11543085080) (lf 16376103090) (lf 16376103090)) (node (lf 103366625961301253300994070) (lf 8043735292514105196622) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16577880279) (lf 1004421478253002834) (lf 16577880279) (lf 16577880279))) (node (node (lf 3959644171) (lf 954852741669879836) (lf 9003074068540780544074) (lf 3959644171)) (node (lf 12685107357) (lf 113260167282716) (lf 12685107357) (lf 12685107357)) (node (lf 53332555800657) (lf 81370236092436) (lf 53332555800657) (lf 53332555800657)) (node (lf 115457138689183988937637950) (lf 891787499184635912) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 6510092321) (lf 864793393975787578) (lf 6510092321) (lf 6510092321)) (node (lf 1035941177349128326) (lf 9298113868637915480104) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 15503777959) (lf 11409285162) (lf 15503777959) (lf 15503777959)) (node (lf 3359007) (lf 13556596772) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1597573) (lf 3359023) (lf 945863679390810148) (lf 1597573)) (node (lf 10773348921001831055364) (lf 1080969474624847936) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 15906463941) (lf 102266124582956) (lf 15906463941) (lf 15906463941)) (node (lf 15906726059) (lf 14966898758) (lf 15906726059) (lf 15906726059))) (node (node (lf 13624500363) (lf 3277145) (lf 7674755355251759988778) (lf 13624500363)) (node (lf 59927477723173) (lf 6420241635954756255760) (lf 59927477723173) (lf 59927477723173)) (node (lf 8929206032956583854226) (lf 131953878499386) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 8255348851) (lf 1004417079266902084) (lf 8255348851) (lf 8255348851))) (node (node (lf 15944596496389) (lf 878297594512916496) (lf 14496268376) (lf 15944596496389)) (node (lf 9076653868811560468630) (lf 14227767320) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12691792317210438565912) (lf 9298167939321234718810) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 8389615707) (lf 7453151213295266594824) (lf 8389615707) (lf 8389615707))) (node (node (lf 10478164998020239958036) (lf 13087604776) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 516143) (lf 6862963506918730334248) (lf 516143) (lf 516143)) (node (lf 1925349) (lf 1062930883168428052) (lf 1925349) (lf 1925349)) (node (lf 8657969249) (lf 7231871355800711905300) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 4630683653) (lf 3473723) (lf 134148203970596) (lf 4630683653)) (node (lf 8486285992611741450374) (lf 16912449571) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 131405532717255) (lf 7896161321232462676012) (lf 131405532717255) (lf 131405532717255)) (node (lf 13429788193594314358828) (lf 15839256684) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 1171471) (lf 3514795) (lf 14093533240) (lf 1171471)) (node (lf 91277957943849737030778894) (lf 8043735258429244735504) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 64327403610181) (lf 9298113881832055013440) (lf 64327403610181) (lf 64327403610181)) (node (lf 2007157) (lf 936857580520210502) (lf 2007157) (lf 2007157))) (node (node (lf 5838675991) (lf 1080953530431176720) (lf 945863679390810168) (lf 5838675991)) (node (lf 103916399648939) (lf 1135030259721961496) (lf 103916399648939) (lf 103916399648939)) (node (lf 1126021967331868874) (lf 1004400582565707784) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 68727329366109) (lf 8560036922513145774088) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 188431) (lf 1008900885470511148) (lf 188431) (lf 188431)) (node (lf 565315) (lf 8855256902879259574312) (lf 565315) (lf 565315)) (node (lf 7852597349) (lf 108858027065380) (lf 7852597349) (lf 7852597349)) (node (lf 3285391) (lf 945837291111645204) (lf 3285391) (lf 3285391)))) (node (node (node (lf 13355786375) (lf 3342661) (lf 129753513033766) (lf 13355786375)) (node (lf 15570641062) (lf 1008922877850550356) (lf 15570641062) (lf 15570641062)) (node (lf 1513271053890756624) (lf 119858445107246) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 7584210991) (lf 1099000916571226162) (lf 7584210991) (lf 7584210991))) (node (node (lf 1187857) (lf 3285391) (lf 108864805060676) (lf 1187857)) (node (lf 12282388627) (lf 864783491727163416) (lf 12282388627) (lf 12282388627)) (node (lf 134704738771093) (lf 131955623329876) (lf 134704738771093) (lf 134704738771093)) (node (lf 139104664461525) (lf 1099000918181838922) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 48930482233353) (lf 774708756574732316) (lf 9002920938456868274236) (lf 48930482233353)) (node (lf 33539064438813) (lf 8855220867485170778140) (lf 33539064438813) (lf 33539064438813)) (node (lf 12839492374438441861148) (lf 1004418174752014344) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 1153060609606975676) (lf 127552476479496) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 1826959) (lf 878304194132918326) (lf 1826959) (lf 1826959)) (node (lf 1026937276495052932) (lf 117659019165736) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1892455) (lf 14966636582) (lf 1892455) (lf 1892455)) (node (lf 3293461) (lf 846767993437601828) (lf 3293461) (lf 3293461)))) (node (node (node (lf 79174032212100) (lf 3178833) (lf 114360618450986) (lf 79174032212100)) (node (lf 96218878664843) (lf 1135039058432458864) (lf 96218878664843) (lf 96218878664843)) (node (lf 63227757748243) (lf 119858981978166) (lf 63227757748243) (lf 63227757748243)) (node (lf 13577380161132323242088) (lf 882810542942093372) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 5570207763) (lf 3219847) (lf 115462277578826) (lf 5570207763)) (node (lf 16376103060) (lf 1135001672419213336) (lf 16376103060) (lf 16376103060)) (node (lf 135804250415315) (lf 8265123242996786741326) (lf 135804250415315) (lf 135804250415315)) (node (lf 16577650871) (lf 1062972121699680338) (lf 16577650871) (lf 16577650871))) (node (node (lf 12550643867) (lf 981891931620196380) (lf 972891874896052304) (lf 12550643867)) (node (lf 139100906021021) (lf 123155772080156) (lf 139100906021021) (lf 139100906021021)) (node (lf 106390194929471084095471648) (lf 860285395295158292) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 2105567) (lf 936823495458422792) (lf 2105567) (lf 2105567))) (node (node (lf 12953329809) (lf 954865386523361338) (lf 12953329809) (lf 12953329809)) (node (lf 12175328519692063694914) (lf 8855446054063609479208) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 1621353597059760168) (lf 891817740988891178) (lf 1621353597059760168) (lf 1621353597059760168)) (node (lf 3522847) (lf 753700) (lf 3522847) (lf 3522847)))))) (node (node (node (node (node (lf 90117) (lf 3309861) (lf 108856349229092) (lf 90117)) (node (lf 303139) (lf 1008913531397734458) (lf 303139) (lf 303139)) (node (lf 14698537163) (lf 95669054717996) (lf 14698537163) (lf 14698537163)) (node (lf 16175145189) (lf 12819251250) (lf 16175145189) (lf 16175145189))) (node (node (lf 1138699) (lf 3342673) (lf 129753781469226) (lf 1138699)) (node (lf 129205167055019) (lf 954842291477086224) (lf 129205167055019) (lf 129205167055019)) (node (lf 102158438020456222074355730) (lf 8855392018564662329398) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 132507192107241) (lf 1004418178241675324) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10403094675) (lf 3359103) (lf 134153975529546) (lf 10403094675)) (node (lf 65424633258007) (lf 12214255640) (lf 65424633258007) (lf 65424633258007)) (node (lf 9076798002144061571270) (lf 9298122900026426048596) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 17248985305) (lf 1062968266563772504) (lf 17248985305) (lf 17248985305))) (node (node (lf 14698111115) (lf 1134996726765027356) (lf 1098992666073071696) (lf 14698111115)) (node (lf 139101174472877) (lf 8265069172313467502620) (lf 139101174472877) (lf 139101174472877)) (node (lf 1153045214564909216) (lf 1004410478975811604) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 2056383) (lf 8707836055084459556872) (lf 2056383) (lf 2056383)))) (node (node (node (lf 1204363) (lf 3522863) (lf 1098987168514752548) (lf 1204363)) (node (lf 56628540153895) (lf 14227767331) (lf 56628540153895) (lf 56628540153895)) (node (lf 1941713) (lf 105564659515436) (lf 1941713) (lf 1941713)) (node (lf 15772246187) (lf 13959422032) (lf 15772246187) (lf 15772246187))) (node (node (lf 1417355) (lf 3539291) (lf 107764085456946) (lf 1417355)) (node (lf 130304812884139) (lf 100065222246416) (lf 130304812884139) (lf 130304812884139)) (node (lf 64327403610195) (lf 113262583201856) (lf 64327403610195) (lf 64327403610195)) (node (lf 7718199347) (lf 107764958068804) (lf 7718199347) (lf 7718199347))) (node (node (lf 10182981046451145187332) (lf 864780748316999696) (lf 15838576732) (lf 10182981046451145187332)) (node (lf 1405158271937331240) (lf 16912449560) (lf 1405158271937331240) (lf 1405158271937331240)) (node (lf 123159866687700) (lf 666607518017028104) (lf 123159866687700) (lf 123159866687700)) (node (lf 16980599003) (lf 9002677715489687502856) (lf 16980599003) (lf 16980599003))) (node (node (lf 103914654638229) (lf 1134999476013858856) (lf 103914654638229) (lf 103914654638229)) (node (lf 1581121) (lf 9297933724652820332584) (lf 1581121) (lf 1581121)) (node (lf 1990887) (lf 1564708) (lf 1990887) (lf 1990887)) (node (lf 17249050849) (lf 107762072190996) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 1220741) (lf 3408193) (lf 97867675353126) (lf 1220741)) (node (lf 22542605918217) (lf 963883583041880142) (lf 22542605918217) (lf 22542605918217)) (node (lf 8781650092566125297806) (lf 8265123224305089069100) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16175177957) (lf 122607492333618) (lf 16175177957) (lf 16175177957))) (node (node (lf 5301985295) (lf 3260771) (lf 16375513144) (lf 5301985295)) (node (lf 855780147877691534) (lf 756690501989793816) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 64327672045589) (lf 9298167925027583557696) (lf 64327672045589) (lf 64327672045589)) (node (lf 1675407238955302996) (lf 1062958370959122502) (lf 1675407238955302996) (lf 1675407238955302996))) (node (node (lf 14429642887) (lf 94568939094040) (lf 114355383959608) (lf 14429642887)) (node (lf 102816351084699) (lf 92369446043676) (lf 102816351084699) (lf 102816351084699)) (node (lf 53332555817045) (lf 1004410478170505224) (lf 53332555817045) (lf 53332555817045)) (node (lf 114852675792889672658288700) (lf 765686709618032648) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1319055) (lf 878304193596047406) (lf 1319055) (lf 1319055)) (node (lf 1630403) (lf 8264979106917989695528) (lf 1630403) (lf 1630403)) (node (lf 7315693605) (lf 115461539381284) (lf 7315693605) (lf 7315693605)) (node (lf 3260681) (lf 7748515297854340235284) (lf 3260681) (lf 3260681)))) (node (node (node (lf 13356032135) (lf 3293511) (lf 7231970444888118886438) (lf 13356032135)) (node (lf 1400875) (lf 1080981569252753494) (lf 1400875) (lf 1400875)) (node (lf 123709085573265) (lf 8265123225404600696878) (lf 123709085573265) (lf 123709085573265)) (node (lf 16175194287) (lf 122608834625592) (lf 16175194287) (lf 16175194287))) (node (node (lf 1225023081257508872) (lf 3506545) (lf 13154091076) (lf 1225023081257508872)) (node (lf 102816619585683) (lf 1008898681950502936) (lf 102816619585683) (lf 102816619585683)) (node (lf 1098995421161226388) (lf 138552827412566) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 7986896951) (lf 114362027835472) (lf 7986896951) (lf 7986896951))) (node (node (lf 84628054252196339615170568) (lf 864780749122306076) (lf 936856480807256132) (lf 84628054252196339615170568)) (node (lf 68723839311901) (lf 7822257242551085383708) (lf 68723839311901) (lf 68723839311901)) (node (lf 778327) (lf 1044909887320743944) (lf 778327) (lf 778327)) (node (lf 1056887) (lf 74772965163016) (lf 1056887) (lf 1056887))) (node (node (lf 4362346525) (lf 954870335600754742) (lf 4362346525) (lf 4362346525)) (node (lf 12027736546106338197510) (lf 7822347321140702724136) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16577798375) (lf 936839988334166054) (lf 16577798375) (lf 16577798375)) (node (lf 3490073) (lf 909820588183601188) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 155655) (lf 3260711) (lf 118753161838628) (lf 155655)) (node (lf 1368227) (lf 12886237248) (lf 1368227) (lf 1368227)) (node (lf 15772246155) (lf 9297942734051098345516) (lf 15772246155) (lf 15772246155)) (node (lf 1925227) (lf 12819333180) (lf 1925227) (lf 1925227))) (node (node (lf 1269899) (lf 3277139) (lf 1098971775351849002) (lf 1269899)) (node (lf 8633859947400709554314) (lf 7822122127965194256400) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 133605361361107) (lf 9298167919530025418806) (lf 133605361361107) (lf 133605361361107)) (node (lf 1153054011731837160) (lf 891820484734795844) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 14161207443) (lf 1597475) (lf 127557308317776) (lf 14161207443)) (node (lf 93696104730988573316399126) (lf 1135007169977434136) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 9076798001593970114710) (lf 8855446078252865290324) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 140753999134952) (lf 129749620613212) (lf 140753999134952) (lf 140753999134952))) (node (node (lf 51129237069845) (lf 819747502097350696) (lf 51129237069845) (lf 51129237069845)) (node (lf 16980091037) (lf 9298113862040845713436) (lf 16980091037) (lf 16980091037)) (node (lf 876645) (lf 936830092729516052) (lf 876645) (lf 876645)) (node (lf 1958111) (lf 81367618846740) (lf 1958111) (lf 1958111)))) (node (node (node (lf 1597587) (lf 3277107) (lf 114355383959588) (lf 1597587)) (node (lf 96218610196615) (lf 14362894422) (lf 96218610196615) (lf 96218610196615)) (node (lf 44535523139655) (lf 113261241024556) (lf 44535523139655) (lf 44535523139655)) (node (lf 68727060930661) (lf 14496292952) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 1286289) (lf 3293533) (lf 118759201898546) (lf 1286289)) (node (lf 1433647) (lf 8265006115321614434320) (lf 1433647) (lf 1433647)) (node (lf 51132995624981) (lf 123158187999296) (lf 51132995624981) (lf 51132995624981)) (node (lf 16443662515) (lf 1062957271447494724) (lf 16443662515) (lf 16443662515))) (node (node (lf 10537312389) (lf 927848735286345744) (lf 134156257230956) (lf 10537312389)) (node (lf 33539064487979) (lf 1135023662652096536) (lf 33539064487979) (lf 33539064487979)) (node (lf 51133398212635) (lf 860280996443275272) (lf 51133398212635) (lf 51133398212635)) (node (lf 16846250203) (lf 936823494652755976) (lf 16846250203) (lf 16846250203))) (node (node (lf 270363) (lf 837764099630121004) (lf 270363) (lf 270363)) (node (lf 11806492703664705601568) (lf 8855220874082240544808) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1925315) (lf 122607492284452) (lf 1925315) (lf 1925315)) (node (lf 2105537) (lf 115458653700116) (lf 2105537) (lf 2105537)))) (node (node (node (lf 1543577607) (lf 3522881) (lf 108862791794726) (lf 1543577607)) (node (lf 57727112241161) (lf 1080977171206242382) (lf 57727112241161) (lf 57727112241161)) (node (lf 62128917192783) (lf 100067235512366) (lf 62128917192783) (lf 62128917192783)) (node (lf 16175177901) (lf 891810589130145842) (lf 16175177901) (lf 16175177901))) (node (node (lf 13892722831) (lf 3228009) (lf 114361826410556) (lf 13892722831)) (node (lf 8781505959233624260750) (lf 954848888546885656) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 134704738771155) (lf 119860592590926) (lf 134704738771155) (lf 134704738771155)) (node (lf 16980549875) (lf 1004417079669555274) (lf 16980549875) (lf 16980549875))) (node (node (lf 31337759301653) (lf 107215269134360) (lf 1098993765584617528) (lf 31337759301653)) (node (lf 9224227824150620029082) (lf 94568469331996) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 51133398294557) (lf 909832137216704520) (lf 51133398294557) (lf 51133398294557)) (node (lf 139105067245805) (lf 103363220307976) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 1269903) (lf 954870335063883822) (lf 1269903) (lf 1269903)) (node (lf 1459221260487139394) (lf 7600923341861002149928) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 15906709733) (lf 12818546724) (lf 15906709733) (lf 15906709733)) (node (lf 3408145) (lf 8707800032884510294036) (lf 3408145) (lf 3408145)))) (node (node (node (lf 22541666164741) (lf 3244363) (lf 9002893904764476096550) (lf 22541666164741)) (node (lf 32438613270539) (lf 1080983770423492698) (lf 32438613270539) (lf 32438613270539)) (node (lf 16174948497) (lf 105565330604086) (lf 16174948497) (lf 16174948497)) (node (lf 16040911023) (lf 122609640030264) (lf 16040911023) (lf 16040911023))) (node (node (lf 14026940553) (lf 3228021) (lf 114362497499206) (lf 14026940553)) (node (lf 16443138197) (lf 819749693805658136) (lf 16443138197) (lf 16443138197)) (node (lf 65426915254343) (lf 131956428636256) (lf 65426915254343) (lf 65426915254343)) (node (lf 2023655) (lf 1062972121565462608) (lf 2023655) (lf 2023655))) (node (node (lf 3959660571) (lf 13087506460) (lf 1062957271447470148) (lf 3959660571)) (node (lf 106115557187741) (lf 8043645193033766928412) (lf 106115557187741) (lf 106115557187741)) (node (lf 1827031) (lf 1098983321566609416) (lf 1827031) (lf 1827031)) (node (lf 1007727) (lf 7748515291257270468616) (lf 1007727) (lf 1007727))) (node (node (lf 6509830169) (lf 1080963977066709046) (lf 6509830169) (lf 6509830169)) (node (lf 118211393151111) (lf 7896161319033439420456) (lf 118211393151111) (lf 118211393151111)) (node (lf 16040911015) (lf 1062940778773078054) (lf 16040911015) (lf 16040911015)) (node (lf 3473693) (lf 12616957988) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 1138821) (lf 3309867) (lf 972880879511109668) (lf 1138821)) (node (lf 10773096719422698307588) (lf 981890282822516800) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 14027415749) (lf 8264961094718503436332) (lf 14027415749) (lf 14027415749)) (node (lf 16040960235) (lf 14966882372) (lf 16040960235) (lf 16040960235))) (node (node (lf 13624270987) (lf 3539287) (lf 7305793452179133595690) (lf 13624270987)) (node (lf 33538124898341) (lf 7822176171160722800656) (lf 33538124898341) (lf 33538124898341)) (node (lf 8929206034056162730178) (lf 9298023806540972556346) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 1153054011597586640) (lf 1004413780731969604) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 7748434236364146507923) (lf 878287698908119056) (lf 14093615186) (lf 7748434236364146507923)) (node (lf 1107989974220161190) (lf 1008911876090232856) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 53332287348761) (lf 8855446079352376918102) (lf 53332287348761) (lf 53332287348761)) (node (lf 140753864818904) (lf 81372987424776) (lf 140753864818904) (lf 140753864818904))) (node (node (lf 85837127663781805736280084) (lf 11274616867) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 532543) (lf 8855446047466539712540) (lf 532543) (lf 532543)) (node (lf 942187) (lf 81370236551188) (lf 942187) (lf 942187)) (node (lf 8658067569) (lf 972858889278357524) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 2483101701) (lf 3277113) (lf 1098993765584617508) (lf 2483101701)) (node (lf 100617059360903) (lf 15033983072) (lf 100617059360903) (lf 100617059360903)) (node (lf 100949364644900102929432590) (lf 131952938975276) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 13429734148749317144620) (lf 15570821224) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 1417349) (lf 3440993) (lf 13288128568) (lf 1417349)) (node (lf 11142328850567594852390) (lf 123154966773776) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 51133264076869) (lf 8043735284817523802176) (lf 51133264076869) (lf 51133264076869)) (node (lf 16846315699) (lf 909835989198389318) (lf 16846315699) (lf 16846315699))) (node (node (lf 954848892909928580) (lf 981891930814890000) (lf 103360267518008) (lf 954848892909928580)) (node (lf 94902964506261946789871642) (lf 1008926169741606936) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 104576584825607806998102042) (lf 14966390792) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 2072701) (lf 6272640657369000624136) (lf 2072701) (lf 2072701))) (node (node (lf 221207) (lf 927836092177694764) (lf 221207) (lf 221207)) (node (lf 1153027620231151776) (lf 7822239234749645635624) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 8929278100447367282850) (lf 107758515421220) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3162371) (lf 129752305074196) (lf 3162371) (lf 3162371)))) (node (node (node (lf 9597689991) (lf 3227973) (lf 118758396592166) (lf 9597689991)) (node (lf 57728185999369) (lf 963886881576763476) (lf 57728185999369) (lf 57728185999369)) (node (lf 1513271053890756686) (lf 105564793733166) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 9298240007368016167084) (lf 97862910967858) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 13892706439) (lf 3244397) (lf 127555966140476) (lf 13892706439)) (node (lf 11289920813158002606098) (lf 774711497837576216) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 134704470319253) (lf 117661971955796) (lf 134704470319253) (lf 134704470319253)) (node (lf 16443547861) (lf 1044946171204460618) (lf 16443547861) (lf 16443547861))) (node (node (lf 48929945329673) (lf 117660831105048) (lf 134148203970616) (lf 48929945329673)) (node (lf 35738222026797) (lf 9297933718055750565916) (lf 35738222026797) (lf 35738222026797)) (node (lf 68725987057693) (lf 936823495659749384) (lf 68725987057693) (lf 68725987057693)) (node (lf 139104664527037) (lf 115457848393736) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 1564823) (lf 1080971124630487086) (lf 1564823) (lf 1564823)) (node (lf 11953940565910645915652) (lf 9298023796645367906344) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15906676933) (lf 129757338239012) (lf 15906676933) (lf 15906676933)) (node (lf 3391763) (lf 8707836061681529323540) (lf 3391763) (lf 3391763)))) (node (node (node (lf 92918464454791) (lf 3359055) (lf 107763548586026) (lf 92918464454791)) (node (lf 90068884532266470469812234) (lf 1080987068958376032) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 50033618231379) (lf 113261912113206) (lf 50033618231379) (lf 50033618231379)) (node (lf 62129722695761) (lf 129749620613176) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1543675923) (lf 3252619) (lf 129755660517446) (lf 1543675923)) (node (lf 134153036513428) (lf 954857684640038936) (lf 134153036513428) (lf 134153036513428)) (node (lf 103367511432038939215151126) (lf 8265096221399022469198) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16577880247) (lf 115455097012306) (lf 16577880247) (lf 16577880247))) (node (node (lf 6107389979) (lf 963859940924637212) (lf 7969939310119389642832) (lf 6107389979)) (node (lf 16980091067) (lf 116558702215196) (lf 16980091067) (lf 16980091067)) (node (lf 106390194929471084095537232) (lf 122605478903828) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 2105595) (lf 7748542312855034740744) (lf 2105595) (lf 2105595))) (node (node (lf 10805813393) (lf 12483584058) (lf 10805813393) (lf 10805813393)) (node (lf 1035945575395639430) (lf 8265105207707556298792) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 9076870068535266164902) (lf 860290894329774122) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3408159) (lf 13959299108) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1138823) (lf 3408175) (lf 107758314094628) (lf 1138823)) (node (lf 10773348923200854310916) (lf 1080971125838446656) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1663173) (lf 7822257251347178405932) (lf 1663173) (lf 1663173)) (node (lf 16040943819) (lf 13557555274) (lf 16040943819) (lf 16040943819))) (node (node (lf 10537279627) (lf 3359067) (lf 936842187156095018) (lf 10537279627)) (node (lf 1351112876580225060) (lf 7084324422609508073488) (lf 1351112876580225060) (lf 1351112876580225060)) (node (lf 8929206034056095482002) (lf 138550948364346) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 7852679251) (lf 945863686705791044) (lf 7852679251) (lf 7852679251))) (node (node (lf 46731190542357) (lf 819744752043212816) (lf 127557845188696) (lf 46731190542357)) (node (lf 35737953558569) (lf 14362001432) (lf 35737953558569) (lf 35737953558569)) (node (lf 123709622509781) (lf 107764958093380) (lf 123709622509781) (lf 123709622509781)) (node (lf 8389615675) (lf 7674512142180183867400) (lf 8389615675) (lf 8389615675))) (node (node (lf 10537361557) (lf 927848736896958504) (lf 10537361557) (lf 10537361557)) (node (lf 1581247) (lf 7084324435803647606824) (lf 1581247) (lf 1581247)) (node (lf 1990885) (lf 1062972117538930708) (lf 1990885) (lf 1990885)) (node (lf 8657969217) (lf 7748380189865518874644) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 4630814725) (lf 3506491) (lf 1099008059235991588) (lf 4630814725)) (node (lf 8486322021408760414342) (lf 16912769148) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 113813078204559) (lf 8043735273822407524396) (lf 113813078204559) (lf 113813078204559)) (node (lf 16175177963) (lf 15838576735) (lf 16175177963) (lf 16175177963))) (node (node (lf 1140973579) (lf 3539297) (lf 14496235576) (lf 1140973579)) (node (lf 96218744414351) (lf 8265096187314162008080) (lf 96218744414351) (lf 96218744414351)) (node (lf 48933972254741) (lf 8265105220901695832128) (lf 48933972254741) (lf 48933972254741)) (node (lf 1675407238955417700) (lf 945864779774967878) (lf 1675407238955417700) (lf 1675407238955417700))) (node (node (lf 5838921751) (lf 1080971122617221136) (lf 972885277557686328) (lf 5838921751)) (node (lf 103916399648923) (lf 6346436651858344083484) (lf 103916399648923) (lf 103916399648923)) (node (lf 999919527894007962) (lf 105012487716872) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 68727329366077) (lf 8707610875103090622472) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 778255) (lf 1008913530458210348) (lf 778255) (lf 778255)) (node (lf 581699) (lf 9297978760649094119464) (lf 581699) (lf 581699)) (node (lf 7047258181) (lf 122608834625572) (lf 7047258181) (lf 7047258181)) (node (lf 3293443) (lf 972858889278521364) (lf 3293443) (lf 3293443)))) (node (node (node (lf 11208351879) (lf 3162439) (lf 134151559610406) (lf 11208351879)) (node (lf 127554691580040) (lf 1135023667417153620) (lf 127554691580040) (lf 127554691580040)) (node (lf 15101206735) (lf 123156980039726) (lf 15101206735) (lf 15101206735)) (node (lf 7449731119) (lf 107764957872184) (lf 7449731119) (lf 7449731119))) (node (node (lf 1224996691971784712) (lf 3375473) (lf 111063828348996) (lf 1224996691971784712)) (node (lf 16308953267) (lf 11274616856) (lf 16308953267) (lf 16308953267)) (node (lf 134704470204565) (lf 138552693194836) (lf 134704470204565) (lf 134704470204565)) (node (lf 16980549861) (lf 945870283775557712) (lf 16980549861) (lf 16980549861))) (node (node (lf 48932092846089) (lf 878297595318222876) (lf 9002956967253887303740) (lf 48932092846089)) (node (lf 68723570860077) (lf 100066027552796) (lf 68723570860077) (lf 68723570860077)) (node (lf 12839492372788973043740) (lf 972882532000006152) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 1153060609606910140) (lf 129751499767816) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 8191210140627507527822) (lf 864791194952532022) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1630279) (lf 119858042454056) (lf 1630279) (lf 1630279)) (node (lf 7047274567) (lf 882796792805621798) (lf 7047274567) (lf 7047274567)) (node (lf 3326229) (lf 936839987327189028) (lf 3326229) (lf 3326229)))) (node (node (node (lf 756683911430455428) (lf 3211601) (lf 115460130095146) (lf 756683911430455428)) (node (lf 129204361732267) (lf 702640708586242064) (lf 129204361732267) (lf 129204361732267)) (node (lf 102158438020456222141603906) (lf 123157516910646) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 13577312605488510992464) (lf 1004410481660166204) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 3422740499) (lf 3375485) (lf 118760812511306) (lf 3422740499)) (node (lf 1499191) (lf 11677319192) (lf 1499191) (lf 1499191)) (node (lf 119311441748119) (lf 9298140911126400680014) (lf 119311441748119) (lf 119311441748119)) (node (lf 16577896681) (lf 1098993770618060882) (lf 16577896681) (lf 16577896681))) (node (node (lf 14698127515) (lf 1008895937198424092) (lf 8707836094666878156880) (lf 14698127515)) (node (lf 12953559213) (lf 131951865233436) (lf 12953559213) (lf 12953559213)) (node (lf 106390194929471083827036192) (lf 1004400583371014164) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 2105535) (lf 8707800026287440527368) (lf 2105535) (lf 2105535))) (node (node (lf 15100813457) (lf 963872585778118714) (lf 15100813457) (lf 15100813457)) (node (lf 12175256455500754599946) (lf 9298167911833444024360) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1621357445551800360) (lf 891806191083634730) (lf 1621357445551800360) (lf 1621357445551800360)) (node (lf 3178789) (lf 15570108452) (lf 3178789) (lf 3178789)))))) (node (node (node (node (node (lf 155653) (lf 3326245) (lf 111055640920100) (lf 155653)) (node (lf 319523) (lf 1080966176089964602) (lf 319523) (lf 319523)) (node (lf 15772278987) (lf 7895990184446622285868) (lf 15772278987) (lf 15772278987)) (node (lf 15638241449) (lf 516152) (lf 15638241449) (lf 15638241449))) (node (node (lf 5033385995) (lf 3162451) (lf 134151828045866) (lf 5033385995)) (node (lf 129205167022219) (lf 1008885487810838544) (lf 129205167022219) (lf 129205167022219)) (node (lf 120410953392339) (lf 9298113876334496874550) (lf 120410953392339) (lf 120410953392339)) (node (lf 132507192074449) (lf 1062972120223285308) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 12013707411) (lf 3383707) (lf 115462680232016) (lf 12013707411)) (node (lf 65424633159703) (lf 954863182198259736) (lf 65424633159703) (lf 65424633159703)) (node (lf 8191327264458147414166) (lf 8265123246295321624660) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16443580633) (lf 1062972122102333528) (lf 16443580633) (lf 16443580633))) (node (node (lf 14698373275) (lf 1135014318951071772) (lf 1062964968028864594) (lf 14698373275)) (node (lf 139101174472861) (lf 8043735265026314502172) (lf 139101174472861) (lf 139101174472861)) (node (lf 1153045214564843680) (lf 891794096455729172) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 2023663) (lf 1062924286098636808) (lf 2023663) (lf 2023663)))) (node (node (node (lf 1335435) (lf 3162419) (lf 936859778536783908) (lf 1335435)) (node (lf 88859811084653856798556166) (lf 14228414548) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1941701) (lf 7822284272944942678060) (lf 1941701) (lf 1941701)) (node (lf 9224444023324234301610) (lf 14094426194) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 10537279621) (lf 3178845) (lf 108863597101106) (lf 10537279621)) (node (lf 15906218155) (lf 7822239221555506102288) (lf 15906218155) (lf 15906218155)) (node (lf 48933972369429) (lf 116561118134336) (lf 48933972369429) (lf 48933972369429)) (node (lf 16577896691) (lf 107758515617860) (lf 16577896691) (lf 16577896691))) (node (node (lf 10537312403) (lf 10939924496) (lf 16375513180) (lf 10537312403)) (node (lf 1405154423445192728) (lf 981901273039798296) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 1794139) (lf 1004384089891045384) (lf 1794139) (lf 1794139)) (node (lf 16980598971) (lf 9127100424) (lf 16980598971) (lf 16980598971))) (node (node (lf 12684894365) (lf 878297596391964716) (lf 12684894365) (lf 12684894365)) (node (lf 11806208975238779568160) (lf 95668786282536) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1892547) (lf 778276) (lf 1892547) (lf 1892547)) (node (lf 17249050817) (lf 108861583835156) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 1613957) (lf 3440961) (lf 11140530214) (lf 1613957)) (node (lf 57727112241189) (lf 981897981551394894) (lf 57727112241189) (lf 57727112241189)) (node (lf 8781650092566125265038) (lf 9298140892434703007788) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 132507057823917) (lf 1004406082942500914) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 9731956875) (lf 3309923) (lf 107764756545596) (lf 9731956875)) (node (lf 1071961176664260774) (lf 783712100156669976) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 64327135043605) (lf 9298239982621621616704) (lf 64327135043605) (lf 64327135043605)) (node (lf 16980549875) (lf 1099000917913403462) (lf 16980549875) (lf 16980549875))) (node (node (lf 14429905047) (lf 107213926793240) (lf 1062963868517138488) (lf 14429905047)) (node (lf 138001260109995) (lf 7822176177757792567324) (lf 138001260109995) (lf 138001260109995)) (node (lf 68725987057755) (lf 891817738707189768) (lf 68725987057755) (lf 68725987057755)) (node (lf 114852675792889672121417788) (lf 8707628889501600137224) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1564833) (lf 11678277678) (lf 1564833) (lf 1564833)) (node (lf 1663171) (lf 8855274917277769089064) (lf 1663171) (lf 1663171)) (node (lf 7852564549) (lf 115455096930340) (lf 7852564549) (lf 7852564549)) (node (lf 3293449) (lf 7969876226739257507860) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1122313) (lf 3342663) (lf 846767995585265702) (lf 1122313)) (node (lf 32438747504683) (lf 1008926174237950042) (lf 32438747504683) (lf 32438747504683)) (node (lf 132505178595473) (lf 8855446057362144362542) (lf 132505178595473) (lf 132505178595473)) (node (lf 16040943823) (lf 122609103093816) (lf 16040943823) (lf 16040943823))) (node (node (lf 9731956873) (lf 3539313) (lf 127556503011396) (lf 9731956873)) (node (lf 8929061901273685835922) (lf 1080956277062172696) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1098997070629994644) (lf 123159932829786) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 7986798679) (lf 114355585384528) (lf 7986798679) (lf 7986798679))) (node (node (lf 84628054252200188107210760) (lf 10469269532) (lf 7969939303522319876164) (lf 84628054252200188107210760)) (node (lf 68723570745373) (lf 9297996768450533867548) (lf 68723570745373) (lf 68723570745373)) (node (lf 778319) (lf 1062954524547579912) (lf 778319) (lf 778319)) (node (lf 1056879) (lf 1044909887320424456) (lf 1056879) (lf 1056879))) (node (node (lf 6509830173) (lf 981884785264377910) (lf 6509830173) (lf 6509830173)) (node (lf 12027736550504384708614) (lf 8265069178910537269288) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15638257863) (lf 1004418176765280294) (lf 15638257863) (lf 15638257863)) (node (lf 3522841) (lf 936842186350477348) (lf 3522841) (lf 3522841))))) (node (node (node (node (lf 155659) (lf 3309863) (lf 6174474276) (lf 155659)) (node (lf 1400995) (lf 13087801408) (lf 1400995) (lf 1400995)) (node (lf 129207314800843) (lf 7084369473998944649260) (lf 129207314800843) (lf 129207314800843)) (node (lf 7315742795) (lf 12617244732) (lf 7315742795) (lf 7315742795))) (node (node (lf 1400971) (lf 3342675) (lf 846770194608521258) (lf 1400971)) (node (lf 8633913990596238000266) (lf 8264843985735028801552) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 120410819158163) (lf 105565599039546) (lf 120410819158163) (lf 120410819158163)) (node (lf 1085498367919587536) (lf 1004411581708681284) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 12013756563) (lf 1335363) (lf 129756331606096) (lf 12013756563)) (node (lf 100617327796375) (lf 12482723864) (lf 100617327796375) (lf 100617327796375)) (node (lf 1777753) (lf 9298167936022699835476) (lf 1777753) (lf 1777753)) (node (lf 140753999134936) (lf 1062977062656868447) (lf 140753999134936) (lf 140753999134936))) (node (node (lf 51131384569877) (lf 837761900606865448) (lf 51131384569877) (lf 51131384569877)) (node (lf 139100905906333) (lf 8265105201110486532124) (lf 139100905906333) (lf 139100905906333)) (node (lf 942181) (lf 1004417076045676564) (lf 942181) (lf 942181)) (node (lf 1958079) (lf 882786895388770324) (lf 1958079) (lf 1958079)))) (node (node (node (lf 7158066364012550996100) (lf 3359031) (lf 1062963868517138468) (lf 7158066364012550996100)) (node (lf 127005338443943) (lf 14631067738) (lf 127005338443943) (lf 127005338443943)) (node (lf 61028331806795) (lf 116559775957036) (lf 61028331806795) (lf 61028331806795)) (node (lf 68727060930605) (lf 1564764) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 1417361) (lf 3318163) (lf 134152364916786) (lf 1417361)) (node (lf 25841409253391) (lf 113259361976336) (lf 25841409253391) (lf 25841409253391)) (node (lf 64327135158341) (lf 131954281152576) (lf 64327135158341) (lf 64327135158341)) (node (lf 16577880275) (lf 1062972120760156228) (lf 16577880275) (lf 16577880275))) (node (node (lf 117108525670533) (lf 954852740864573456) (lf 882803388063350834) (lf 117108525670533)) (node (lf 33539064422427) (lf 1008923970718318616) (lf 33539064422427) (lf 33539064422427)) (node (lf 104575551798932480008470554) (lf 9127321608) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 16846250171) (lf 972852292208590856) (lf 16846250171) (lf 16846250171))) (node (node (lf 270359) (lf 864785697394393132) (lf 270359) (lf 270359)) (node (lf 11806492703664705568800) (lf 9297942731852075089960) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1925283) (lf 12818251812) (lf 1925283) (lf 1925283)) (node (lf 17248952545) (lf 118757188632596) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 2617319431) (lf 3547567) (lf 111061815083046) (lf 2617319431)) (node (lf 31338833158153) (lf 1080977173353726030) (lf 31338833158153) (lf 31338833158153)) (node (lf 53331750412305) (lf 7822239238048180518958) (lf 53331750412305) (lf 53331750412305)) (node (lf 16980484325) (lf 936846585403932722) (lf 16980484325) (lf 16980484325))) (node (node (lf 11745222795) (lf 3309929) (lf 115461338054716) (lf 11745222795)) (node (lf 1466419) (lf 981870486713761816) (lf 1466419) (lf 1466419)) (node (lf 119311307530389) (lf 123159127523406) (lf 119311307530389) (lf 119311307530389)) (node (lf 16980549861) (lf 972888576562495562) (lf 16980549861) (lf 16980549861))) (node (node (lf 31337759301641) (lf 1335320) (lf 1062968266563715128) (lf 31337759301641)) (node (lf 9224227824150619963546) (lf 7822194192156302082076) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 68725718605853) (lf 909801897895477256) (lf 68725718605853) (lf 68725718605853)) (node (lf 139105067180221) (lf 107761266884616) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 1564827) (lf 963877534318641198) (lf 1564827) (lf 1564827)) (node (lf 1459212463387459588) (lf 7822284270745919422504) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 16443580645) (lf 6376095780) (lf 16443580645) (lf 16443580645)) (node (lf 3457297) (lf 7969939277134040809492) (lf 3457297) (lf 3457297)))) (node (node (node (lf 22541666230281) (lf 3260747) (lf 9002956955159259398182) (lf 22541666230281)) (node (lf 58827831877675) (lf 1135026963804553306) (lf 58827831877675) (lf 58827831877675)) (node (lf 132506252353681) (lf 7822284278442500816950) (lf 132506252353681) (lf 132506252353681)) (node (lf 16040714415) (lf 6376095800) (lf 16040714415) (lf 16040714415))) (node (node (lf 14027071633) (lf 3277173) (lf 115462009143366) (lf 14027071633)) (node (lf 16443220117) (lf 837764092583575576) (lf 16443220117) (lf 16443220117)) (node (lf 48934106488855) (lf 138553498501216) (lf 48934106488855) (lf 48934106488855)) (node (lf 2023639) (lf 1098992671106433104) (lf 2023639) (lf 2023639))) (node (node (lf 6107144219) (lf 927831143905607708) (lf 8707908145663846449220) (lf 6107144219)) (node (lf 139101174472891) (lf 8265006121918684200988) (lf 139101174472891) (lf 139101174472891)) (node (lf 1827023) (lf 1099000913752653832) (lf 1827023) (lf 1827023)) (node (lf 1007711) (lf 882780299929878536) (lf 1007711) (lf 1007711))) (node (node (lf 4362346513) (lf 1135007172595253302) (lf 4362346513) (lf 4362346513)) (node (lf 1035945575865442498) (lf 8265096200508301541416) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16577781959) (lf 1099000915765919782) (lf 16577781959) (lf 16577781959)) (node (lf 3490077) (lf 13153894436) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1204357) (lf 3375405) (lf 103360267517988) (lf 1204357)) (node (lf 10773348923201055662114) (lf 1008911880586788928) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 15906513099) (lf 9297978762848117375020) (lf 15906513099) (lf 15906513099)) (node (lf 16846266603) (lf 13289119814) (lf 16846266603) (lf 16846266603))) (node (node (lf 11476885643) (lf 3178841) (lf 7748524317148222898218) (lf 11476885643)) (node (lf 59926403964965) (lf 8264898028930557345808) (lf 59926403964965) (lf 59926403964965)) (node (lf 8043744303020015894674) (lf 116560715481146) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1990771) (lf 936856487451033668) (lf 1990771) (lf 1990771))) (node (node (lf 1220629) (lf 756694357259911184) (lf 129756465823826) (lf 1220629)) (node (lf 1107989974220161174) (lf 1135012667535654936) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 53332287332377) (lf 9298167937122211463254) (lf 53332287332377) (lf 53332287332377)) (node (lf 2056315) (lf 6936642379230459625480) (lf 2056315) (lf 2056315))) (node (node (lf 10478164998020239958042) (lf 11275624488) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 516155) (lf 9298167905236374257692) (lf 516155) (lf 516155)) (node (lf 106994141370981130044981282) (lf 1044916484390510612) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 8658067553) (lf 81370034765844) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 4630585349) (lf 3359035) (lf 1098997064119549988) (lf 4630585349)) (node (lf 6715398561535624495238) (lf 16107462768) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 114912858300615) (lf 138550008840236) (lf 114912858300615) (lf 114912858300615)) (node (lf 13429788193594314407980) (lf 15570108511) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 1417373) (lf 3473761) (lf 13556596792) (lf 1417373)) (node (lf 11142328850567594852366) (lf 131951059927056) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 64327672078421) (lf 8265096213702441074752) (lf 64327672078421) (lf 64327672078421)) (node (lf 16309182643) (lf 909835982755938374) (lf 16309182643) (lf 16309182643))) (node (node (lf 1237015) (lf 1008895936393117712) (lf 1062952873400696888) (lf 1237015)) (node (lf 94905178124558541550665754) (lf 1135026961187029016) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 120410684874907) (lf 860285394489851912) (lf 120410684874907) (lf 120410684874907)) (node (lf 68727732019293) (lf 91268592222216) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 221199) (lf 963864889196724268) (lf 221199) (lf 221199)) (node (lf 140750441922720) (lf 7896026211044618059816) (lf 140750441922720) (lf 140750441922720)) (node (lf 1876069) (lf 122608700391460) (lf 1876069) (lf 1876069)) (node (lf 3187075) (lf 134150351650836) (lf 3187075) (lf 3187075)))) (node (node (node (lf 10134560903) (lf 3260741) (lf 11140825126) (lf 10134560903)) (node (lf 128104447402121) (lf 981901277938794580) (lf 128104447402121) (lf 128104447402121)) (node (lf 1513262256791076880) (lf 113261375242286) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 1957999) (lf 1044932977064927282) (lf 1957999) (lf 1957999))) (node (node (lf 13892968591) (lf 3260781) (lf 129754989428796) (lf 13892968591)) (node (lf 11289920815357025861650) (lf 819747494782369816) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 134704738771141) (lf 119860995244116) (lf 134704738771141) (lf 134704738771141)) (node (lf 2007269) (lf 1062960569982378058) (lf 2007269) (lf 2007269))) (node (node (lf 48932092846101) (lf 131952334995480) (lf 1099008059235991608) (lf 48932092846101)) (node (lf 35738222026781) (lf 7084333436405832597532) (lf 35738222026781) (lf 35738222026781)) (node (lf 68725718556701) (lf 945860934235734024) (lf 68725718556701) (lf 68725718556701)) (node (lf 1153060609606975724) (lf 118756383326216) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 1826967) (lf 1135014320159031342) (lf 1826967) (lf 1826967)) (node (lf 15369674949) (lf 113260972589096) (lf 15369674949) (lf 15369674949)) (node (lf 16443547845) (lf 134155384815652) (lf 16443547845) (lf 16443547845)) (node (lf 3178773) (lf 1062930883168403476) (lf 3178773) (lf 3178773)))) (node (node (node (lf 92918464454789) (lf 3490127) (lf 108863060230186) (lf 92918464454789)) (node (lf 90068884532267569981440010) (lf 1135030262339436640) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 63227757764691) (lf 116560447045686) (lf 63227757764691) (lf 63227757764691)) (node (lf 70926084153425) (lf 129757338239032) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 1812111379) (lf 3449251) (lf 134153707094086) (lf 1812111379)) (node (lf 16376021140) (lf 963864884028997656) (lf 16376021140) (lf 16376021140)) (node (lf 103367511432038939215052822) (lf 9298113889528636407886) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16577781975) (lf 1044950569250971730) (lf 16577781975) (lf 16577781975))) (node (node (lf 10537361555) (lf 963877533110681628) (lf 945870277131780176) (lf 10537361555)) (node (lf 103916399599773) (lf 117658213859356) (lf 103916399599773) (lf 103916399599773)) (node (lf 106389051217826615441096736) (lf 12819005460) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 2105591) (lf 8707773004689676255240) (lf 2105591) (lf 2105591))) (node (node (lf 12953329821) (lf 13087752250) (lf 12953329821) (lf 12953329821)) (node (lf 8486466157489704943750) (lf 8855401018067335692328) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1908841) (lf 882810541734133802) (lf 1908841) (lf 1908841)) (node (lf 3473695) (lf 14093533220) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 1204359) (lf 3440943) (lf 1062957271447273508) (lf 1204359)) (node (lf 1368103) (lf 1135012670153392192) (lf 1368103) (lf 1368103)) (node (lf 1941707) (lf 8264979109117012951084) (lf 1941707) (lf 1941707)) (node (lf 16040943787) (lf 13556768842) (lf 16040943787) (lf 16040943787))) (node (node (lf 1187979) (lf 3391835) (lf 945849386410852394) (lf 1187979)) (node (lf 1351139265865949226) (lf 94567664025616) (lf 1351139265865949226) (lf 1351139265865949226)) (node (lf 1744981) (lf 8265096210403906191418) (lf 1744981) (lf 1744981)) (node (lf 7852679219) (lf 945863680263340100) (lf 7852679219) (lf 7852679219))) (node (node (lf 10182981046451145187346) (lf 878301992559493136) (lf 129756868477016) (lf 10182981046451145187346)) (node (lf 35737953558553) (lf 14630469656) (lf 35737953558553) (lf 35737953558553)) (node (lf 14564384981) (lf 122609103093823) (lf 14564384981) (lf 14564384981)) (node (lf 8255135803) (lf 7748299118475156291592) (lf 8255135803) (lf 8255135803))) (node (node (lf 103914386186389) (lf 981877088682983464) (lf 103914386186389) (lf 103914386186389)) (node (lf 1564859) (lf 94569274638376) (lf 1564859) (lf 1564859)) (node (lf 1876163) (lf 1099000914557960212) (lf 1876163) (lf 1876163)) (node (lf 8657838145) (lf 9002758786880050085908) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 1122437) (lf 3522875) (lf 93469628776486) (lf 1122437)) (node (lf 8486322024707295297670) (lf 16912449603) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 131405532684431) (lf 8265096202707324796972) (lf 131405532684431) (lf 131405532684431)) (node (lf 132507057873069) (lf 16376127604) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 1140973575) (lf 3162467) (lf 753720) (lf 1140973575)) (node (lf 131403384971431) (lf 9298113855443775946768) (lf 131403384971431) (lf 131403384971431)) (node (lf 64327403610133) (lf 8265123235300205346880) (lf 64327403610133) (lf 64327403610133)) (node (lf 1675407238955417684) (lf 1004418178912763974) (lf 1675407238955417684) (lf 1675407238955417684))) (node (node (lf 12282159251) (lf 1134996725959720976) (lf 107758314094648) (lf 12282159251)) (node (lf 103916399583387) (lf 6420223628153316507676) (lf 103916399583387) (lf 103916399583387)) (node (lf 1126021967331868826) (lf 74773166489608) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 68727329235005) (lf 93467615510536) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 86441664369572614215221262) (lf 1080958479508570156) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 614467) (lf 7084387486198430908456) (lf 614467) (lf 614467)) (node (lf 7047258149) (lf 111057050353700) (lf 7047258149) (lf 7047258149)) (node (lf 3318163) (lf 81370034929684) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13355835527) (lf 3211591) (lf 945847186716295206) (lf 13355835527)) (node (lf 127554691580040) (lf 981902379597906006) (lf 127554691580040) (lf 127554691580040)) (node (lf 16174948559) (lf 131953073193006) (lf 16174948559) (lf 16174948559)) (node (lf 16175194347) (lf 107758515421240) (lf 16175194347) (lf 16175194347))) (node (node (lf 1225023080250851336) (lf 3408241) (lf 114362363281476) (lf 1225023080250851336)) (node (lf 12550824083) (lf 927833887449874456) (lf 12550824083) (lf 12550824083)) (node (lf 1098997070630109380) (lf 119861129461846) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 16980549845) (lf 945870277333106768) (lf 16980549845) (lf 16980549845))) (node (node (lf 84626873552489231146975240) (lf 819744752848519196) (lf 9002983988851651575868) (lf 84626873552489231146975240)) (node (lf 68723570860061) (lf 7822239228152575868956) (lf 68723570860061) (lf 68723570860061)) (node (lf 1826911) (lf 972852292678778888) (lf 1826911) (lf 1826911)) (node (lf 1139548161054703804) (lf 134149546344456) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 1318945) (lf 12215148598) (lf 1318945) (lf 1318945)) (node (lf 56630687948871) (lf 123156577386536) (lf 56630687948871) (lf 56630687948871)) (node (lf 7047274535) (lf 1004410480183771174) (lf 7047274535) (lf 7047274535)) (node (lf 3375385) (lf 91265639432228) (lf 3375385) (lf 3375385)))) (node (node (node (lf 92368171745412) (lf 3244369) (lf 118758665027626) (lf 92368171745412)) (node (lf 129205167038635) (lf 756683904919994384) (lf 129205167038635) (lf 129205167038635)) (node (lf 102157552558725185994768402) (lf 131953610063926) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 13577380161132323242064) (lf 891816086688284732) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 5570453523) (lf 3391869) (lf 13556744266) (lf 5570453523)) (node (lf 31339772796967) (lf 1008901980485435416) (lf 31339772796967) (lf 31339772796967)) (node (lf 119311441649815) (lf 8043744303011894837332) (lf 119311441649815) (lf 119311441649815)) (node (lf 16577896665) (lf 1099000918718709842) (lf 16577896665) (lf 16577896665))) (node (node (lf 12550627475) (lf 1008913529384468508) (lf 9002983999846767853648) (lf 12550627475)) (node (lf 12953559197) (lf 138548935098396) (lf 12953559197) (lf 12953559197)) (node (lf 123709622460577) (lf 105013293023252) (lf 123709622460577) (lf 123709622460577)) (node (lf 2056439) (lf 945830694713180168) (lf 2056439) (lf 2056439))) (node (node (lf 15101075617) (lf 963877535123947578) (lf 15101075617) (lf 15101075617)) (node (lf 12175328513094792527882) (lf 9298239969427482083368) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1621357445551783976) (lf 105014769713194) (lf 1621357445551783976) (lf 1621357445551783976)) (node (lf 3195173) (lf 15838576676) (lf 3195173) (lf 3195173)))))) (node (node (node (node (node (lf 548869) (lf 3162407) (lf 114354578456612) (lf 548869)) (node (lf 352291) (lf 1135009371618508858) (lf 352291) (lf 352291)) (node (lf 15772377291) (lf 8043564137036567134252) (lf 15772377291) (lf 15772377291)) (node (lf 16175145129) (lf 1564728) (lf 16175145129) (lf 16175145129))) (node (node (lf 5033517067) (lf 3195219) (lf 7674647268860702900266) (lf 5033517067)) (node (lf 6862972516324592599178) (lf 7084252365015470014480) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 133605092925651) (lf 8265105215404137693238) (lf 133605092925651) (lf 133605092925651)) (node (lf 141303419347177) (lf 1099000917242314812) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 14161191059) (lf 3506559) (lf 118761215164496) (lf 14161191059)) (node (lf 93694038668630720082395158) (lf 963870381587218456) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 9076798002144061571222) (lf 8855419056655101018196) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 17248887001) (lf 1099000919121363032) (lf 17248887001) (lf 17248887001))) (node (node (lf 8043618171440365453450) (lf 774711505823563816) (lf 9003074072938827055186) (lf 8043618171440365453450)) (node (lf 12684992669) (lf 8265096193911231774748) (lf 12684992669) (lf 12684992669)) (node (lf 9445746397715736690848) (lf 1004411578487455764) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 2023647) (lf 1098953083654471688) (lf 2023647) (lf 2023647)))) (node (node (node (lf 1597579) (lf 3195187) (lf 945870276460675108) (lf 1597579)) (node (lf 88859811120682653817520134) (lf 14227767363) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 129756332376260) (lf 8265006130714777223212) (lf 129756332376260) (lf 129756332376260)) (node (lf 1941613) (lf 14093639762) (lf 1941613) (lf 1941613))) (node (node (lf 1187973) (lf 3244381) (lf 114361155321906) (lf 1187973)) (node (lf 15906349229) (lf 105562780467216) (lf 15906349229) (lf 15906349229)) (node (lf 51132995625029) (lf 117660629778496) (lf 51132995625029) (lf 51132995625029)) (node (lf 16846332147) (lf 1044942872669577284) (lf 16846332147) (lf 16846332147))) (node (node (lf 117108525670547) (lf 13087408144) (lf 129757942218856) (lf 117108525670547)) (node (lf 1405158271937216536) (lf 1008922871206674456) (lf 1405158271937216536) (lf 1405158271937216536)) (node (lf 51133398278219) (lf 105012487553032) (lf 51133398278219) (lf 51133398278219)) (node (lf 16846315739) (lf 74770549080072) (lf 16846315739) (lf 16846315739))) (node (node (lf 12684861589) (lf 819749701120606252) (lf 12684861589) (lf 12684861589)) (node (lf 11806492703664705601592) (lf 7822203205952626606120) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1892515) (lf 1826852) (lf 1892515) (lf 1892515)) (node (lf 2105585) (lf 111060607123476) (lf 2105585) (lf 2105585)))) (node (node (node (lf 13221666949) (lf 3473729) (lf 103365233573926) (lf 13221666949)) (node (lf 31338833174537) (lf 1008919577168183374) (lf 31338833174537) (lf 31338833174537)) (node (lf 8781650092016033906830) (lf 9298167914032467279916) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16980517101) (lf 882803389875388466) (lf 16980517101) (lf 16980517101))) (node (node (lf 9731956871) (lf 3178857) (lf 108864268189756) (lf 9731956871)) (node (lf 1071961176664260750) (lf 864776894657298456) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 102762974726248130400632852) (lf 116562057658446) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16443662549) (lf 936859785985917002) (lf 16443662549) (lf 16443662549))) (node (node (lf 963870385950048390) (lf 102265520603160) (lf 972892974139195448) (lf 963870385950048390)) (node (lf 7010609527555859234970) (lf 8264898035527627112476) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 53332555816989) (lf 891787499385962504) (lf 53332555816989) (lf 53332555816989)) (node (lf 114852565098911132447113276) (lf 97865662087176) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1826977) (lf 13087653934) (lf 1826977) (lf 1826977)) (node (lf 1728707) (lf 9297996775047603634216) (lf 1728707) (lf 1728707)) (node (lf 7852564517) (lf 122609640030244) (lf 7852564517) (lf 7852564517)) (node (lf 3326217) (lf 882786896999645204) (lf 3326217) (lf 3326217)))) (node (node (node (lf 13745036271623) (lf 3162443) (lf 8707709970787567370278) (lf 13745036271623)) (node (lf 25841543503883) (lf 1008926176385433690) (lf 25841543503883) (lf 25841543503883)) (node (lf 16175079633) (lf 102266795671606) (lf 16175079633) (lf 16175079633)) (node (lf 16040943791) (lf 114355585286200) (lf 16040943791) (lf 16040943791))) (node (node (lf 14026940559) (lf 3178869) (lf 129755526299716) (lf 14026940559)) (node (lf 12685041813) (lf 1134999473395925016) (lf 12685041813) (lf 12685041813)) (node (lf 1761367) (lf 131956025983066) (lf 1761367) (lf 1761367)) (node (lf 7986667575) (lf 1044949469739343952) (lf 7986667575) (lf 7986667575))) (node (node (lf 84628054252200188107194376) (lf 10940022812) (lf 945863680062013508) (lf 84628054252200188107194376)) (node (lf 12953559227) (lf 105563585773596) (lf 12953559227) (lf 12953559227)) (node (lf 1843423) (lf 1062924286098661384) (lf 1843423) (lf 1843423)) (node (lf 1056863) (lf 1062924286098341896) (lf 1056863) (lf 1056863))) (node (node (lf 2214797329) (lf 981891933365026870) (lf 2214797329) (lf 2214797329)) (node (lf 98531217821735768159698950) (lf 8855364989270316662824) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15638257831) (lf 972868785353195558) (lf 15638257831) (lf 15638257831)) (node (lf 3375389) (lf 11945787428) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162411) (lf 129749620293668) (lf 77978150488493595035746308)) (node (lf 1466531) (lf 927847087293972544) (lf 1466531) (lf 1466531)) (node (lf 129206509461643) (lf 100067101294636) (lf 129206509461643) (lf 129206509461643)) (node (lf 7315742763) (lf 13154902084) (lf 7315742763) (lf 7315742763))) (node (node (lf 1663115) (lf 3424597) (lf 8707709972986590625834) (lf 1663115)) (node (lf 8633913991695749628042) (lf 6346436645261274316816) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 133604958691475) (lf 7822284280641524072506) (lf 133604958691475) (lf 133604958691475)) (node (lf 1153054011731837136) (lf 909834889686761540) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 14161240211) (lf 89619861536784) (lf 134154378182736) (lf 14161240211)) (node (lf 135801968418983) (lf 12885426200) (lf 135801968418983) (lf 135801968418983)) (node (lf 53332287348821) (lf 8265123247394833252438) (lf 53332287348821) (lf 53332287348821)) (node (lf 135256306680024) (lf 1099008066416705644) (lf 135256306680024) (lf 135256306680024))) (node (node (lf 10478020867438799962132) (lf 878304193193394216) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 9298023808194401632412) (lf 8265123215508996046876) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 876647) (lf 1004418175557320724) (lf 876647) (lf 876647)) (node (lf 9445859000902036996286) (lf 936830091722522644) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 1089541) (lf 3424567) (lf 1098992666072973348) (lf 1089541)) (node (lf 100616656707719) (lf 14631329882) (lf 100616656707719) (lf 100616656707719)) (node (lf 44535523106831) (lf 117659287601196) (lf 44535523106831) (lf 44535523106831)) (node (lf 13429788193594314408036) (lf 778332) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 11611119749) (lf 3375457) (lf 12616958008) (lf 11611119749)) (node (lf 61026049810471) (lf 116557896908816) (lf 61026049810471) (lf 61026049810471)) (node (lf 46734814781461) (lf 138551351017536) (lf 46734814781461) (lf 46734814781461)) (node (lf 16577880243) (lf 1098986074036666436) (lf 16577880243) (lf 16577880243))) (node (node (lf 14295474325) (lf 963859940119330832) (lf 1062947375842525234) (lf 14295474325)) (node (lf 32439015923739) (lf 1080981565829988376) (lf 32439015923739) (lf 32439015923739)) (node (lf 104576584825608357357961242) (lf 12818907144) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16846119099) (lf 74772964999176) (lf 16846119099) (lf 16846119099))) (node (node (lf 270351) (lf 11544059948) (lf 270351) (lf 270351)) (node (lf 106115624304800) (lf 100066832859176) (lf 106115624304800) (lf 106115624304800)) (node (lf 1990851) (lf 6375800868) (lf 1990851) (lf 1990851)) (node (lf 17248952513) (lf 9932865556) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 4764803079) (lf 3178821) (lf 114360350015526) (lf 4764803079)) (node (lf 57728185999397) (lf 1135020366734786638) (lf 57728185999397) (lf 57728185999397)) (node (lf 62127843434513) (lf 102266258800686) (lf 62127843434513) (lf 62127843434513)) (node (lf 15906676909) (lf 945860937054306354) (lf 15906676909) (lf 15906676909))) (node (node (lf 13892706443) (lf 3342697) (lf 118759872987196) (lf 13892706443)) (node (lf 11289668611578869858322) (lf 1008892084880637976) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 134704470319301) (lf 131955220676686) (lf 134704470319301) (lf 134704470319301)) (node (lf 16980549845) (lf 1004421477716131914) (lf 16980549845) (lf 16980549845))) (node (node (lf 31338296188949) (lf 1597464) (lf 127550328897592) (lf 31338296188949)) (node (lf 9224227823600260169882) (lf 8043555121041219354652) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 68725987057749) (lf 1004413776705437704) (lf 68725987057749) (lf 68725987057749)) (node (lf 141304224719085) (lf 111059801817096) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1826971) (lf 981891932828155950) (lf 1826971) (lf 1826971)) (node (lf 1459221259480481796) (lf 8265006128515753967656) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 15638241477) (lf 127550328922148) (lf 15638241477) (lf 15638241477)) (node (lf 3490065) (lf 945837291782946836) (lf 3490065) (lf 3490065)))) (node (node (node (lf 9740061023700435124228) (lf 3293515) (lf 11408965674) (lf 9740061023700435124228)) (node (lf 32438747488267) (lf 1135026965952036954) (lf 32438747488267) (lf 32438747488267)) (node (lf 1080987069898670224) (lf 8265006136212335362102) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 8855513644349823500462) (lf 127550328922168) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 936836693155233928) (lf 3309941) (lf 118760544075846) (lf 936836693155233928)) (node (lf 12617924756) (lf 864785690750451736) (lf 12617924756) (lf 12617924756)) (node (lf 65426781003847) (lf 138554572243056) (lf 65426781003847) (lf 65426781003847)) (node (lf 2023607) (lf 1099000918584492112) (lf 2023607) (lf 2023607))) (node (node (lf 3959644179) (lf 927848736091652124) (lf 9003074065242245660740) (lf 3959644179)) (node (lf 12685107373) (lf 9298023790048298139676) (lf 12685107373) (lf 12685107373)) (node (lf 1843297) (lf 105013292859412) (lf 1843297) (lf 1843297)) (node (lf 909407) (lf 9002893888271801679880) (lf 909407) (lf 909407))) (node (node (lf 6509830161) (lf 1135014320695902262) (lf 6509830161) (lf 6509830161)) (node (lf 963883583311200390) (lf 8855392010868080934952) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16577781927) (lf 12819185706) (lf 16577781927) (lf 16577781927)) (node (lf 3522845) (lf 13288128548) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1335429) (lf 3391789) (lf 891820483057057828) (lf 1335429)) (node (lf 88255274378863047984037892) (lf 1008913531800387648) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1712331) (lf 7084387488397454164012) (lf 1712331) (lf 1712331)) (node (lf 15906726091) (lf 13288333382) (lf 15906726091) (lf 15906726091))) (node (node (lf 13624369291) (lf 3211609) (lf 9002902914162754109482) (lf 13624369291)) (node (lf 59927477723179) (lf 9297915697060171284496) (lf 59927477723179) (lf 59927477723179)) (node (lf 8929188018558074372242) (lf 123157785346106) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 7986913395) (lf 936856481008582724) (lf 7986913395) (lf 7986913395))) (node (node (lf 15944596496403) (lf 774708755769425936) (lf 134154512400466) (lf 15944596496403)) (node (lf 1107989974220062870) (lf 13825064984) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1549291054346977364) (lf 8855446081551400173658) (lf 1549291054346977364) (lf 1549291054346977364)) (node (lf 8389615731) (lf 7231790284410349322248) (lf 8389615731) (lf 8389615731))) (node (node (lf 10478164998020038606868) (lf 11274838056) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 516151) (lf 6715389554328785485864) (lf 516151) (lf 516151)) (node (lf 1892581) (lf 1062954525352886292) (lf 1892581) (lf 1892581)) (node (lf 8658067521) (lf 91269397528596) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 2483200005) (lf 3391803) (lf 129749620588580) (lf 2483200005)) (node (lf 8486322024707362447522) (lf 16107724912) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 131405666967751) (lf 8265069181109560524844) (lf 131405666967751) (lf 131405666967751)) (node (lf 13429788191944845590572) (lf 15571083368) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 774704907479498884) (lf 3490145) (lf 13959299128) (lf 774704907479498884)) (node (lf 11142328850567594819598) (lf 138548129792016) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 51133264076821) (lf 8855392024062220468288) (lf 51133264076821) (lf 51133264076821)) (node (lf 9224480056519836713138) (lf 936857586962661446) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 3691192343) (lf 1008913528579162128) (lf 891820483057057848) (lf 3691192343)) (node (lf 94905178124558541550600218) (lf 1080987063388209176) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 138003407855771) (lf 801715506838388744) (lf 138003407855771) (lf 138003407855771)) (node (lf 70926889558109) (lf 747672308692598792) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 778267) (lf 981879287706239020) (lf 778267) (lf 778267)) (node (lf 1597507) (lf 8264961092519480180776) (lf 1597507) (lf 1597507)) (node (lf 7315726437) (lf 108864469516324) (lf 7315726437) (lf 7315726437)) (node (lf 3219847) (lf 882786895388934164) (lf 3219847) (lf 3219847)))) (node (node (node (lf 11208302727) (lf 3293509) (lf 127554489745446) (lf 11208302727)) (node (lf 11342758024) (lf 1008922875703066708) (lf 11342758024) (lf 11342758024)) (node (lf 1513271052884099088) (lf 116559910174766) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 7584211023) (lf 1062954527366152242) (lf 7584211023) (lf 7584211023))) (node (node (lf 7600842263877932630150) (lf 3342701) (lf 134153036005436) (lf 7600842263877932630150)) (node (lf 12550856883) (lf 837761893560287256) (lf 12550856883) (lf 12550856883)) (node (lf 119311307415701) (lf 123159530176596) (lf 119311307415701) (lf 119311307415701)) (node (lf 2007253) (lf 1062972121162809418) (lf 2007253) (lf 2007253))) (node (node (lf 31338296188937) (lf 756694358065217564) (lf 882808887232200764) (lf 31338296188937)) (node (lf 68723839311931) (lf 95667980976156) (lf 68723839311931) (lf 68723839311931)) (node (lf 12839492374438441861204) (lf 945830694914506760) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 9445872513900345131196) (lf 9127559176) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1564815) (lf 837769597188259894) (lf 1564815) (lf 1564815)) (node (lf 14295801989) (lf 116559507521576) (lf 14295801989) (lf 14295801989)) (node (lf 1099008067021611204) (lf 12819152934) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 3277077) (lf 11140382756) (lf 3277077) (lf 3277077)))) (node (node (node (lf 756683911430455428) (lf 3539279) (lf 111062083518506) (lf 756683911430455428)) (node (lf 102816082665643) (lf 1135030264486920288) (lf 102816082665643) (lf 102816082665643)) (node (lf 47834460741651) (lf 117659958689846) (lf 47834460741651) (lf 47834460741651)) (node (lf 111225898279995991999184976) (lf 134155384815672) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 3422724115) (lf 3187075) (lf 114362765934666) (lf 3422724115)) (node (lf 134153036513428) (lf 1008900880973791256) (lf 134153036513428) (lf 134153036513428)) (node (lf 119311441748167) (lf 8265105228598277226574) (lf 119311441748167) (lf 119311441748167)) (node (lf 16577781943) (lf 1062964968028889170) (lf 16577781943) (lf 16577781943))) (node (node (lf 10537361547) (lf 981874339434151964) (lf 8707809073069113884752) (lf 10537361547)) (node (lf 139100906021037) (lf 119857237147676) (lf 139100906021037) (lf 139100906021037)) (node (lf 106390194929471084095537184) (lf 9932890132) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 2105583) (lf 7969930263337716285448) (lf 2105583) (lf 2105583))) (node (node (lf 15100813469) (lf 927843788759089210) (lf 15100813469) (lf 15100813469)) (node (lf 1663051) (lf 8855419032465845207080) (lf 1663051) (lf 1663051)) (node (lf 13282160193960349040680) (lf 1004410480452206634) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3490079) (lf 14496235556) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1335431) (lf 3457327) (lf 1098986069003108388) (lf 1335431)) (node (lf 30239724216359) (lf 13825761358) (lf 30239724216359) (lf 30239724216359)) (node (lf 15906513093) (lf 8855274919476792344620) (lf 15906513093) (lf 15906513093)) (node (lf 16846250187) (lf 13959299135) (lf 16846250187) (lf 16846250187))) (node (node (lf 11611119755) (lf 3473755) (lf 11945836594) (lf 11611119755)) (node (lf 1351139265865949220) (lf 95667175669776) (lf 1351139265865949220) (lf 1351139265865949220)) (node (lf 51133264076883) (lf 8265105217603160948794) (lf 51133264076883) (lf 51133264076883)) (node (lf 7986896947) (lf 1004418178778546244) (lf 7986896947) (lf 7986896947))) (node (node (lf 10182981044251920580612) (lf 837759150552727568) (lf 134154915053656) (lf 10182981044251920580612)) (node (lf 31339772715033) (lf 15033171992) (lf 31339772715033) (lf 31339772715033)) (node (lf 15101272279) (lf 127556167467103) (lf 15101272279) (lf 15101272279)) (node (lf 16980599027) (lf 666607517815701512) (lf 16980599027) (lf 16980599027))) (node (node (lf 12684861595) (lf 1080956280485314600) (lf 12684861595) (lf 12684861595)) (node (lf 1564855) (lf 7600833269868454576168) (lf 1564855) (lf 1564855)) (node (lf 1876131) (lf 91265840758820) (lf 1876131) (lf 1876131)) (node (lf 2105597) (lf 93468420816916) (lf 2105597) (lf 2105597)))) (node (node (node (lf 10000343173) (lf 3350935) (lf 6936741474914936373286) (lf 10000343173)) (node (lf 1384489) (lf 16913031292) (lf 1384489) (lf 1384489)) (node (lf 8781650092566125297862) (lf 9298113870836938735660) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16980484331) (lf 16375513183) (lf 16980484331) (lf 16980484331))) (node (node (lf 3154255887) (lf 3195235) (lf 15570108472) (lf 3154255887)) (node (lf 131403384971407) (lf 9298122862643030704144) (lf 131403384971407) (lf 131403384971407)) (node (lf 64327672045637) (lf 9298140903429819285568) (lf 64327672045637) (lf 64327672045637)) (node (lf 1675403390463279188) (lf 108858027245638) (lf 1675403390463279188) (lf 1675403390463279188))) (node (node (lf 14429642899) (lf 1135014318145765392) (lf 1062957271447273528) (lf 14429642899)) (node (lf 138001394393259) (lf 6862945485923151052828) (lf 138001394393259) (lf 138001394393259)) (node (lf 1126021967331803290) (lf 882810539452432392) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 68726792364093) (lf 7453250292487068925960) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1319067) (lf 1135001675037114412) (lf 1319067) (lf 1319067)) (node (lf 680003) (lf 102265856147496) (lf 680003) (lf 680003)) (node (lf 7852630117) (lf 122609103093796) (lf 7852630117) (lf 7852630117)) (node (lf 3178761) (lf 1062930883168108564) (lf 3178761) (lf 3178761)))) (node (node (node (lf 11208417415) (lf 3227975) (lf 91265639579686) (lf 11208417415)) (node (lf 127554691580040) (lf 1008923975214694486) (lf 127554691580040) (lf 127554691580040)) (node (lf 14027448465) (lf 138550143057966) (lf 14027448465) (lf 14027448465)) (node (lf 16175194343) (lf 122608700391480) (lf 16175194343) (lf 16175194343))) (node (node (lf 1225023081257508878) (lf 3457393) (lf 115461874925636) (lf 1225023081257508878)) (node (lf 16308986035) (lf 954855485616750616) (lf 16308986035) (lf 16308986035)) (node (lf 1098997070630109332) (lf 123159664394326) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 2023543) (lf 1004418179583852624) (lf 2023543) (lf 2023543))) (node (node (lf 84628054144109948558278664) (lf 878301993364799516) (lf 9003074060844199149628) (lf 84628054144109948558278664)) (node (lf 35738221912093) (lf 7084387479601361141788) (lf 35738221912093) (lf 35738221912093)) (node (lf 794719) (lf 105012488011784) (lf 794719) (lf 794719)) (node (lf 1153060609204256956) (lf 846751500763332616) (lf 1153060609204256956) (lf 1153060609204256956))) (node (node (lf 2214830105) (lf 13087719478) (lf 2214830105) (lf 2214830105)) (node (lf 12027736550504854511682) (lf 131952670539816) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 6912794663) (lf 1004411579695415334) (lf 6912794663) (lf 6912794663)) (node (lf 3408153) (lf 1062940778772611108) (lf 3408153) (lf 3408153)))) (node (node (node (lf 92368641532038) (lf 3260753) (lf 11409260586) (lf 92368641532038)) (node (lf 129204227498123) (lf 864770297587499024) (lf 129204227498123) (lf 129204227498123)) (node (lf 102158438002440724053245970) (lf 138550679928886) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 13577380161132323209296) (lf 1004413780195098684) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 82814444134824463330082835) (lf 3416479) (lf 127556905664586) (lf 82814444134824463330082835)) (node (lf 30239992635415) (lf 1080959575597105176) (lf 30239992635415) (lf 30239992635415)) (node (lf 118211661586583) (lf 8265105231896812109908) (lf 118211661586583) (lf 118211661586583)) (node (lf 16577798361) (lf 118753631895640) (lf 16577798361) (lf 16577798361))) (node (node (lf 14698111123) (lf 1080953531236483100) (lf 1044949469739319376) (lf 14698111123)) (node (lf 16980123837) (lf 7822347314543632957468) (lf 16980123837) (lf 16980123837)) (node (lf 1153045214564909264) (lf 882810540257738772) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 2056431) (lf 8707809033486695284744) (lf 2056431) (lf 2056431))) (node (node (lf 1008911880453062800) (lf 981886984287633466) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 12175328519691862294538) (lf 6862972516317008347180) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16175145191) (lf 93464864456746) (lf 16175145191) (lf 16175145191)) (node (lf 3227941) (lf 16375513124) (lf 3227941) (lf 3227941)))))))
set_option maxRecDepth 524288 in
private def p35318 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x15ac28145058ad614121d8c39b07610ebe1cd83aea33719848cd45418ad2150229ec5690a7914ee2b4853a8a7f15a429f45818ace16022bfc5670afd16162b38584a5430f0c950527f878e49fa934c20d24d147462b591d0a3bb0e7c8ee52bf8cc61a4295ec0ef00b608e295dc161257322cc3f0c8f50fc14ade1328fe0a56b3ffc959c7391ff11fce3f981bca56300e41e852af82423e1e7c383d0905f23d441752ad8cc61a2a955c06d1e914aa635f83d11f3b215c4774f999f323e72953c1f507654a963ec88eea54717bc2f3870aa543018c2f883f4a53f083c392871f05c94a6e06880cd00594a5e914928c87a30ee41e852778b4a008411c51658abe1e742bb4fc58f3a14542a8811b251a48a494b44a39f8a128c25e84b91f853f361aa929a9f8b3f3425884ad1f893f367e684c522c93e6e7cd927715b60c745d75277864249da834c7230eb13e6e5878c6b063e2f2224bc3c7092d3e667cc8f9b098a41a27ccc4b1095a3e6294ec35f253715449445299874203248e0529783c60d5494ac16b03251fbe42687eea51307c4944529382e61c74239852ea5231c941a44f919f2240647c684ab203515ee2af857a87b301041ec528f8cbe19742d9528d8abe07942a88576a0db1dd43be8754892f1ad424b506b8f4219243ab4f9d9f3a41b4257906aa51743a47da84af222d125e0888496a513157c3ce8577242a4662943c3c50c4616ca1a5c39d06954a160838498a50700640108076a503015c11d527f8ad215ac249527d8bde17ac3c742d384120b4a93dc3c7020e125a7cac72506953e4693d8f91094e3e5293dc4c1095e40c2904c7a1241149e61e38496a4ef2c0c18d8b0ea4eb176c02785f900e249ce46687c5915a1f12938c03f00f949be1e185e507e149b610585e7046d49ae05f82b6869b0e741a652698c46026414642c987420b22933c39b03ea0eba932c5bb0bf1498e16292618cd6199c2d943cd87720f321dac7b10769497e2dd83d0a4bb3e847a481532175496e3be87730e2149663c98742a4af0e7435386ab069d46c61de86112362081c043827287a717041e94857915a215a92ad1cb023d1f6645687d8a4a7171c44288f711ce1afa7c3c8590fb720fc3ed4f6d9efa3e1c2568f6ca4a3494426184ab1f0149467be84b11f0d1cc62d085a30e6146762f8919ca49f172c2f39226a49b11440f7924b817e492645a87cd91c21f3406f52478f6207f41d952458cb20e6405f82b491bb23f447f88dca4871e941d943ab8f2a0e4c0f883610755490632c862d0cf948fe3cb83a8a47b157c3cc84510af148ee0fc83b2a4730ee42e083ce8e2716fc0198712a46f20943ea5235a44e1e7c3c7523383f6488a8b7c08704e1209647b8824a03b40742e385c322dd407680e85bf203d48c6088849a8f831f04428521187264842917c035079d421e1038209210d48b62878513165548ae4208819920a20620c8c55f0af20644914c8b10fd323fc3f452278e421c7c2d9522583f2488e06480eea4433fcc82782431ea108e61058238a33b082c8ce521f87361eac1da521d87360ed290dc1b501bd486632c867e888715b406a8442a42f157c0f892110af2485642488b7917222da909c397063648460f883aca41f010c081802ca41b1c740b98334a4170e7439692098cba1e3a2c1c5670b05481e2b4839d0e5e1e3a902c6cf0eb1480e0fe83b4a3d316548f48636a403131407b8120a3ff16f410c51fd8bbe01441f251fb80de47e63fe87c191f21f028fbc0eb00f547d6331868e8e27080c14c821a8e1f1c4c3ba870ea3e71e843aa51f191a61ffa8f7c62f0b261b028f6c251042d47ae3da884ea3d3234447b88bca3cf080c149821aa3cb02dc0cd81a103b50cf602a80530022477c19e81daa3c70f3c31b91e190a6234e47988d2a3bf069407480b68f731ee447686c0a3bb1be40a2831490cf219c47b884ea3b7006c00991d981d601e28ebc5c5007213141e951d5896203e409051d38b8e086a8e8c6f9028a141a8e7c1e5037a15dc3f88905115d473609091cb90021f5e46c87d6a3931bec380878ea38f11748e2c6610d1d470e0e181c105921e1418b51c18cc60b22349c7230a79020604680b680ff0204008807e8b0f159c2c346398dfe1c1c3c746358c72162c31a468d8d1a1ddc34951bf8c1a18da8dbc72d0691163e2c785f68207040c08081da888719b422142c787420b1a3afc56d0cda111a3aec75d0ee61d7a003c007000646da8dec56d0885218e456886290b723dc43347b58f6a216a816c425084240b27f1c60f0c1a3f8a407c8f7101d46ee42e8868a367183c8d9488b8f72222a8dcc0070002176c1f148c98bf21ede3db88c890571ee4415485d8f6e21728dbc60d07f946d643588f3111146ce4688636a3630ff4409c7bd102546be43388f711a121be3c9867e901323e440442c387420b0a3dec7bd10dd46b626b8828900f23dc403482987820f62408c82911e620428d5c0e3235322d48d3c8e10f99469609f81430059468e0a0813d00590ece1cd83b2a34302fc070519f8d1e172c348519d80c608ea8cdc56908ba100c221519987260eaa8cbc07300ea00b28cac20b05760a1a10bc203042d464e3bd877302f20d2a8c8d0d50ce6434a8c7c05b00be076a7e7c4a109663f3a8c6c3b909760f3214bc29705323f828c5c1f10751) (ReplayFast.packedGroup 6 0x12340164681817206d434053678e464d960bd9314a5cf4b9c33e53358f364cd29b1c7a325d54d8616182c90cce0a329afc5c926bb00ec9adc3cb26b308649abc80510b14d568d4857aa6a702fc13280df248a4d4640c87c8a69f1f8c0b2534da3460c5a9a5c0c308654d262a987cca5fb1cbc2a047cd83ca114491e92fd116a06d43e646458c8a16ca9a3c16b0aa6079497d534588a24bd29a1c7ad25d54bc632b92f0a68302fc99fd199267b4c0c06f533b818e03ba99cc65926694cde13b82c6a66b4c1c999c8e50cf94cc60c2853ea65f1fbc480532d82e61c7419b532b80ae08e27c2c2951f094ca6201853aa64f0a2c1a75325852a40f2963d2c70af1486e90d8194a647179c11c5321a606466298fc13902c94c760fb8584a63705ec29f5319890a14e298bc16d0a9a14c638c8530a62b100c29f5313a3e218da97ec1e525f94c462018442a5c71c6c8e1865904ca236c40c883525c60ad2987c8e30cfd4c36201930b830a1cbc29f53098236064a3f2c15f0fca228a340c33704c60b1a33dc6810eca19ea983c1e3260b1e6c8cc53038f9e2122980c0c9058d4bfe3ce91988db3193436c8754a5fb48f497dd22903294be60b68194a5ef032496a52f58f3a4664979d2150af14bc60608430a5df236433f4f9d9f3a0f2a976cf9d0d85239642588e4a5d707ec23485848fbf1fa43ef52e9a17612e485852e7a5b215ea3f1c7e310914b9639c8f5aa5c706d419b52e1a49e01ea96fc71925bb11cc29752db8af24b6645b88e2a5af21cc3e452d58cc60b1a969c66d058d4b4632d82b68947128c94552cf9eaa3d3425c8f5ca59b485c33f52cb91162152964c7190a5d237646e8744a58f1d14962c8c511614b0e91e9293a3520382935c24b1ff50ed61cd83b4a4c704e40b0525f83ea4872927c05300aa076a920c00f0fe946ae22891ab247948fe0de88c0a45f037c33e92178fa22392909c661088948262e292a8a40b030407052039fda17147ff52018f2a154c2bb51ff895a3e8a8fbc663058920f641e88baa3cf20d419a51e59eb617047a651e3808647928e7c55f239d0cf600d833ca3bf0ee48f151d38742498a0c8c1e50321470e3c99240a3630e4c90b51a18ac24a4a8c6c03524bd462e3909208a2df021c8d84909873249aa483c20b249d24161c9923e87a70ee41e94903877248ba47fc61122dd23f60e291c291f31eb490148f7806e474a47ac5c723cd23ce10191fe91db1e7490948e1807a477a46fc039240122e601e91f6859f1e7c902420984120b3a109c20304250eb61c983ac856b0e6415a4273840e09ca13ac20704e909c6103827088030ef420048ad83da46822bcc55f0af10f7e1dd83de87cb0eec1f24309872e0c22113c205044d08961028224856f0e6415b42b187320ac21fec3bd07f90c2e1cb830a860f0e5c18342b987320ae2159c399056508661018218842b080c10a421b8406086a16ac20905a90b4610482d091430e4c8c543a987260ea21d3c393074d0e961c983a4879f0ee41e7484d807246321e5c3b9079511fe1df847e87c30eec1f043e387760f8a1f3c3bb07cd11ee1df847a89070efc241447d877e11f2296c5610a5914c62b085308863159421847d3909a1f4a425c84d109520f6426883c9047213441147e5909a1f923e8c84d0fa106f645c81bc8fdb22e43f64875917221d241fc8b911411f3e45c87ce8fc722e43f14805907e20123e3c83f0f8d003e456800e915722b44554881915a220246cc8e111bd207e470881e911f23d4447489191ea224207fc8ff01fd231647f88fc913b23fc44e483791fe20da40bc8ff102d22fe48288be8f7724143dd489b920a226a439c90510e520d64828834905b241441648c391b223b2454c8d91151226646c88989067236441948a791e6229a43ec8f310f921ae479886a912f23e444b487b91f221ea418c8f910611fde47b87f68f6723dc3d9488591ee22123b8c9090ee123064838770917f240c3b845959186165245ec8c10b291fe645f85948fef22f42ca47f5918a16520dec7f703791fc63fa81bc8fa71fe40de47bb8fe206f207fc7d301fd003e3dd800e8f671ecc0074333872a0cca19ac39506690cde1ca83368a671584299452f8ac214ba279c56309e513c62b184f089eb158c27a44338aca10ca1fdc3bd07f50ffe1de83fe87f30ef41fc4481877e12022bbc55f0aed15ce2af85728aeb157c2ba4fcf89763f3a8b2c1f122c94a461ce929087b30f041ec46938ad21a4a1dac1fd07694a061059280a50f08349434f95873a3e52942c3c7250948f60f7923ca4231e7490852318d6a48c28ebc3b923ad4b060fb8582a41b0e5490651fd877647f28e0c3a1238146b62e791aca36f0e748db42c587420b12165c3a10595111e2b68446850f0834143428b841a0a2a144c20d051114e62b4853888230f1420844418ada110221fc56d087d11162b6844486270e7c1894317873e0c5a18cc39f0631124e1e38492869f0e741a74349873a0d221a3c39d068d08ee105823a846f082c11b423d841608f2146c20d05194656048919489370f1c24d4495878e125211ac20b04690fce1e183f28a1715ac28545098ad61422283c56b0a0d0c461cf8310862b0e7c18a42e5841e0b92147c20d051d0fd61e183f487e30f0c1f843ed87860fb21f7c3c307dd12661e384988a07)) (q (ReplayFast.packedGroup 6 0x1f14a7954fd873a0e7ca7dc10505c953e60759406a9ef215434e94f591861afaa76c03b29da0862a79c04f00e153c601b8151049a51caa77c6a9020e134c93c54ed8ffa1edca5254e1a9c20862a75c04f02a201c2a74c08d051d539ea67839f074217642ed823d00ae3512a72c783073a1e341cf83a10522538c2d08625047a006c14354e3873a0e841488295051237baa70c80310ae240aa6fc859100a23caa6ec39d0742188c04c828e9ca300cc4794e4f8d3a1a6c72884c91c9d1fe63fc85f8a72b16f41279394a9b718441fe54d9806600c46b754d78b7a4e569ca88f2a9ab47e403854d3a3f2085aa68c565018606f2a67c39f074253362f880630479532e2d0801b047953262e1821b23e246faa5ec5c9007652f2a63d3ab043553162ed83dea98713dca60c05907e552fe043861107fd476602c91d8a97b086ca5dc80310ae0f3a35dc80111861aeaa5cc39d073e52de08886b505c9204602391ac8c63234c31842d580060014139881105a952d61ce83a1295952ce1ce83a126f152c608f92a50d7d526e023949aa95f173c41454ad811a0a1aa55c5db2953013c1f254a7806e047c8e58218a94b176c93254a389ee49eaa50c4f7293f17941f9549d8baa13541ec549b8baa4ee2a4cc21b292f1afca4ac8c31001524e0238828a92317541ec548f8d3a1afaa46c5cf07b1522e3549284a9130e7c1d080570469521e32c867ca42711949095485872a1c6c45f482d905a2102a41c79b267f07b499f4aada9062ab4666844f15652ab6228844b1559520e55a8ccf089a33aaa40c03b07964d5c10b547f841a082c16246af8d661aba089c2e102261aa417a53d9805a4a6c9ec547d806e084aa3dc2c7059209ec11685b2a8f307ec23687ad0b0d4e76061939ca8ef1dd43c2868aa8eb00cc12685c728e701c4a38d1f9043151be0c2872f0a7951b63cf86cf0e194b163ca92c4a8d71ea43865469818a031c01654678f524b02a32c7a30b094c0e98183aca8c705ac38d8334a7bf07f49ef54618f4619441bb875aa8bf1ea42c1545d87020ecaa2dc1ef089a4eb2a2cc6e702760c229bec36504ca4df2a2bc553032951560fc83aea8a711a46765451849a3feaa25d44b2891513e2e483d0a89b4304a25cffd049e449aa24cf49217e09447f45447a34600b416c8314a41f0234106920e9f7f3d9c0a98fbea88b15342a58d0ca887112c5bd52fb83ca05b42a392fb0aed2d4e0fc921e969f2d3c622854716a52d3e2a28553169d51063168748a87f05142854ad18a8a2b42a1ec37d24cd50ee087810b03b550e6020807ca86f1214281543583f24872650c71b0e323282a19c1f90f5e4872a18c37f248550be1ce817903b513c60bc834c8877072c1ed843b09e211c429d542d8f3218b438c85450e8950ae11482caa7770a2c33293baa85319b406a8444a84f0d4c996c2652659509619b942123314bfe13283530e3a05cc97f9423866e508641b8842a83f0234a0e53c9a7920f3aa0ec6190515506e91582b4a83307c497f53e18e3a4f8290dc1e10f9e1fb490d5417818207842269415a4924e0a9d4c79903de4ea2a09c0d104660b223f8c7f101bd504601e80b6a81f1214283540d809a089a9fac66d27e9502e310828ca8131c643a253e3a7c6064aa03c03f00f1501609e8310a80704e40de53ff8a9e07ac9ff5401828a14229ffc515258b15dc9628742a7fb126c27153fb84564d82963c795258d4fe694d82c8a7e34fc4242877d0a794fde1e383c50a754fd606a82c8a7c3099492293e1066d4fce0bc81a8a7e3121429d8507081246929f7c44324d24b4a9f6c409030614fa9f5c40327d51f7e3ef818ea45f1e4c0f0862d245d4b5e96b80e0a7d71dcc3bb93e98a7e4f9e0e591bca7cb4cbc0ca53e38fda20ea9f0c83710354f7e3d88584a7bb4cbc3a153db808602da9ecc279058d4f5e0b6852ea7ab072c29f47f98f6e1fe23dec229058a0b0c3c293d4886310cc21885db0f7a0ffa9eac1d1062d4f4e24291d0a7a317c403183f2a79f12141f9533786d24cda9e6c27725a7035496953cb8ed61d129e4c5f9278f1edc42853c58a2a45929a7d34f07594e6e1ce939aa78700fc927802ca783072c07753bf86be4ec29dec7e1108a0eb29ddc62323794c563919314a773136c41452f583e24bd2998c28b050e188c99853b78a2604e42bd84f1276b224445953b380da03829d8d199032a4ebe3f68848a75b030406f53aba6ae0f429d4c657274f03049175381a21a0a647f9537b8f464c7299bd33704ee0ecc0df81c3270148ee3d7923a82ef05ac9bd417582ea05dc01653a582fa076a9bdc35d26f54e8e09b8164a48707e492147f1a34e1fc243bc0bf0fa321dc3e880dea7431e5c1ab933ea73f1bc43c7539d8cb610c29cdc72906961abe357878ea73307d43d783b2a72f196c15a53958bf24e4e3db87fc8feb212445b857a8f7b1ef43fa539180b201e29c7c621051d4e36396834ca71702fc32c922ea7130d8c3cb9198a70f07849c1934786ba4d1a9c2c0bf01bd4e0e2a987950af14cde13b87730eee0d340e59336a43322d446c91a7115e206405f86592432242412580e0a7034cdc9bfc77f06994df60b5937b8e360cda9bcc61905114dde2ea8828a6eb1eb498e53738f2e4dc68cc936f8e8a4db64628842a6d7099419b5369a336100c06980cf0a76) (q (ReplayFast.packedGroup 6 0x183c31b4df5918623526f9c58d07a1375e01e91d898430d8c6104dcb8c4e0aa26d4c38f03124aba6cbc82505a535fe29384809acb07b49d04d5f8bca530a69ac15115a90f262c882d2810b368ca5c8007079217242e385c31d363abc75482e905d6021472d8e791afe37d412080371a6a0a4ca3e88030fb2357c2558ea29abf04840c68ea29aa3183c31948f58076086447a80069a7f013412194729a7701e412b43c9879235d47038e0f297234ec2578e249a77001c01d83fc9a6b03c46e54d2b89ea0f6c22243c99c1e001c01d83c911e2201410c88f58482381a1e4c2e729fa16a434a82eb29720f246958e3d0d8223d46f9873d1bf923d6705803b275623d2695c39d074253a21fec24126b50f2671e84ad1c490e460038241048634ea0e9c05929f102161ce83a10c3253a2003cda303a616f46a8800700660214a8788f2810b35442108084800f35440428da31bae0e7c1d08391079200ec1fe94fd0b4608f402b8007083e34fa1fecda3006e00ec6a88085084235fa1e4cd51010a10846a883fc87230e447014085810a368c1e4803b1a690f2669583c907fb368c0e985bd07fa23ca695cd2b1b46074c2de8dd7042a1ff43db94cf1d6e356e2ed85f89a57368c0e985bd1abe34ac01982170ff6200c3fe87b50f8a1edc4674d2b810a368c0e985bd1a5600dc6ad8da91a9621926adc3911bae0e7c1d08e571aca365c02b94fd0b4608f2695c1d3010a368c2de82171006215c1e78d34919f176c02785f700de113c1f140859b46074c2de8dd7299e0e7c1d08d511ab653740428057047a1684a718e211a56183c6fc8e15119e352e40282149a57074c3398da30b7a36b2042cd511ab6189c00394dd1b46074c2de841b010a0a5470794e11a55021631380071b46074c2de82171a96021469f4d5b9b46074c2de8dd7299e356c75b8eb30ce618346d68291052a532c6fc4dad842a35be8f886329ab7368c0e985bd1c4238544678805042a189c6d194e51bad34860278d6e8723368c0e985bd0406356c1c88dad008a108420d8d5f0776176c6a882170ff61ffc3fe88d30f6e348470a8ec71dc618348df87f70e721a8c7768edb0baa133c4144d219a420e426a8c1d31b46375c11f82511aa138562ed8db78ce617da6d6c3c90721351603792730bed346e2ed804f08561ed41f143c9879236b46d143fd9006215c1e78e0e87230ff4707408583a6375ca678e890bb6346c6d185bd0722094402782170ff6200c3fe87b510b61f143db83e507c653cc03785f7089e079c09c80c11d2a108c20b8ea91d1e3a8c3f8860d0a5602141ff43fd87fa356c6a24d51a91234ba6a5cda303a616f4a5d4d459b46074c2de94bb1b46074c2de821a87fb356c6eb8e0f07fa522411f8da303a616f4a6f83ce87fb356c7078dd70522532c6d181d30b7a533c1e7884f10b636dc6a28d2b052a359420e84231a963544043861108560ff26dbc859100a356c6d181d31b6309444794d5b9b4600ec6ad8e0f1b4600ec6d6cdd7084a106ca728d349ab7368c019803b03a616f46eb8d5b1b5221944028215047e52242128d3e9b53375c0e98da30066539c01d8001299e1094744841d08463a3c6b78e949ab7375c0e98da30066539c01d85bd000e522411f82150ffa1edc6ad8d34800f368c019803b03a6375ca678d3f1a8a3594210841b1aa2001c6a54d6f88560f8a6b5c155023d001e2158007237646e26afcdd7299e38526adc5b70bf135562ed85f69a4f015ca0347c3a3760ff20e9ce331bae0e7c1d0926d0bce095411f823d002201248d681d31a4e36b46b794d902a236a403887c30fae047c6aa8db71b61355624e94ae83a7074c2e485c31a6b383c690c4251c71074e1cf8dd7074249b412a91ad1a4208fc0e982189a4300dca6c8d2083a7357c8d68dd7073e0e842f3823d003a00449368255299e074c3c488030fb2215c7278d3b1a4235ac01b83cf1a7e34d46e185091ab6055408f849d094a35549dcc6a924f1370e2e684d5105134d607b80f91b8634d2727cdd7235a381c1cf83a10bce08f402494f11ae9357e8d6839f1bae0e84936823f1abe536410c8d5f1006215c4818e071002230c7278d5f235a375c1cf83a10bce08f402494f11afd393e6eb839f0742179c11e80110b9e20a424e85cf0d720e7c6eb83a1235a179c11e80111c9e0bd4a5c84df1051393e2e7839f1bae0e842f3823d003a00441ce850d10521afc34a82e51c9d357e8d68dd7073e0e842f3823d002249b411f82551a4200dc10c87fb1006200444287d910ae230c8eb8d3f0b9e5434414849d099235546af869b01f24754360854d090146b61cf8dd7074249b411f82552772368c2e391ad2a2234fca849358aa23368c01991ad2772171c6eb839f074249b411f82192a1f200c42b89031c1d46b69dc8dd7073e0e842f3823d002246b4a86c77b0f121ae4386550b8e7253229dcc39f1bae0e842f3823d0022542c2e793b91c79542e7078da30b920e7c6eb83a124da0954a84823f26b34d641e75509807600d46934efb8b520a3a6e5c0f91b870e741cf94b905ca1aac77d4db7873e0e849368255047e533c6db8d271ade00d40a894f30f861f5c6d4811f0982372a6d4c0f701f236a4a5c8dc2aa0f1f041e855058d361afaa81d4bb042d540642887b724c9532e1ce839f07420a24a658286a9ff) (ReplayFast.packedGroup 6 0x567634e9208ab3701641f8559997fa0d845e84ea39d460f3a2fbc5dd0bed565e07b9542aa4f025414542d58efe1ddc16a53c98b764f226d6c5c31b593a56a938e94ab2b1484a2f53d9a8fe4f62a3dd26128f50cf6150833ca3bf17048ef55938b721afaac8c5bb26b936de2db8db6a9031724a4054ed8b7653b2a20c79328814ea622793a8a8af0794a2b53ff8f2a4ffa99cc79b26714b8e1ad92e2a68307b49a0558f89725602ab9c5e12ae549260f79248aa8f151caa353ab806e08626bfc4ab1afd4ac62dd92b09a234eac688558d8b8246faa68c39929a151162a39444a6930d949a4534583de4d12ab6c1412ad9562e1af9306a3db00cc8f64eaf8baa3abaa31c35d28c5562626694a2a8c31c94a30538983c64e229c1c1e5270546361dc918c91ff081c47f48f9873623e247bc20311ed22863ce88a0aabb116caae541f854a507aa45c4d32915561e2909466a427032c9095585ab0a561c50383551305561e1ab836312c156164f88a1d06ba258aac1c5bb12052ce62588b38ab0317141e8557fa6c20a1a9e2c5432789500637c9400a8bb17842f1878e83eb07d4a2e437586ea09dc771557d811a0224163557b99ca2ac42268ccaaaf307dc2c0557780c20fbaabac61b082155ce30985cb0b6555c62f483f0aadf01740ed556d845e0c5aa28c25328a155ae676956999b6145459155678ada032c0ed495383d205824a8c95112a616caab2c1e303da07a453d5563914e2222ab0c5150aa23f42aafc6650b655576201955ba7d616140df81c30a7e55663bf91bca49302fc228924924794efe0f2879d277d46c63ce91b0aaaf18b43c9867caaab030422786570865554e0fe87b10b055546046828caa9f1ddc3bf8754aa9b1e7c384554b8dae1c3aaa3c16d2a8d55260f28192aa8f07940ca55459176212c9084b39806e2ce2aa1c69d05a555062b3856919ca2ddc2a98ce89aff03e46bf553f910a11faa9ec51119bd54ee0d3808d05424f6aa9cc05700f154de669851319ad473601b91cd04313bb67768b86aa6b10ac2938ccaaa6700041e8553190c6200aa97c4b709563bc2a75c03129d54a860a98b189c3315ac2b68e1925423762a93c4cb2481472e8e59526aa5b069c9ed4d6b81f212946b5552b89621afaa94d4950431549e01b811ea55300ec9545525aa4a1e1c2fa87790e2154963bc87870bea1c2c2b3856b2a471b5c2914e5184a23942a90c08d0515547e678854f19f54d6601d9358a35707bc8d5551d9dae149c77c47ef8fde1dc2a86c42b2a1947b62de91ecaa3718641464ddd85fa3772a8cc1f10f3a0eb490a9164a9eb53d442a44958ad615a42648494aa2f00544145355889a03040f7935501c1545630c8652aa27093c47955118a4e396aa87ccdf08963382a86c0510bbe0f8a59cc69b16724752a84c5690ada10ac2938b80a9fb1a7436054e790ce0f4aa72c60d1112222c435885507fe000c1e954e38b820f2a93fc60d0a4e0fe224ac49524fe00542cd8828a9c3175426a9492a8e351c4a7947b98f722152a6ec44b1a0d53662689230a99f13241ec54c78b52126aa5dc5670ad22e2c68485471a1952262b4856d28e702643118410a89f1f5c42a83cc905700e441591d6a887006c05b543f8ace15ac29152a58ad615a48dc4b39a54a1b0259ac315062e0b6c599c2310b652b365668b391666154c59a4b398a8e153459c541b909a20ae4158858a72f030c9cb53c7a372138a2bcd3130af14ec6323868aa75715ac2b485450a9e33f2688c56b0ad2340c2a18d10a74f14649d0c89710a14e4e061865b28354dc63cd865703da113c9add2ef07594c4e96c867ea5df4bbc42348cf90b21f1c46752af80ae01f2467c8cf29e548c62b5856924614906354927ea463041c24a51b9878e48c2467c8510f6e21643e3884f0f6a176c4678d79009e17dc037865703ce4e9a8d6c05907dd3bb65c58b858a8a2e12771c72f030a0d3276dc7970e324dc2763c46726e93ade10582589d670dcc7ca4ad1a8862dc2566cacd15a22b3a757c4cf07b13aa63d387109d474f1c2fb4e9b849217e274ad43b099649e2744c7a925d539c602882249c831dfc29c4e158e4614e26fec28b0b4208e26d4d393042d35f637685229af3176c02783e29a43176c690482b8fb6047a16ac6db0ead0b4637c943e84130b442c682150ff6203c412820885a30b4416a882b1002084a139d2cb07a1082616882090b26003413948f58076513a110ce0f0442368c2e4803b093a4eac2e488f4844308847074c698b8e1a7410c82d3104a1fea110ce151b4602141104c51a71231363dd884087fb4c4c10c4221844235d42608e2c84db078c9d842218442088c6f7426b8b9200ec6fe4223854252d2110ce031aea08841fe8e3c844303dc2e4803b0772001c102839d07421a749d588f704320a4462682210446087c628826b04da49021fec3fd1af2172401d8dfd000e313417e8d7c87fb172401d8007073a0e6c74483fd01ee390462682fd1ce21d4c6d44c4d873a0e7c1d08c69189a09946084e41854e38e21fec5c90076001c1fe8e409cb703f472d4e8f8b9200ec10d4e89852a39e62e4803b298d396e35184809c2b385470548c1a9a2230270acda31c2a383a72bc15300e1385601d85c91c2a200c42b8e4f8b9200ec1e74e1584360a4414994b51bdd37f614894c69bf3)))) (q (q (ReplayFast.packedGroup 6 0x1e14930802d27f61adc0838112ac5b02ac32384232c86029c04e841d0c261e343bb87852cf201cc07480e52d2a178433786d10e1a1104ae183f32ace1474b51962cad2b59e403986470846590c053809d0f0a3adca2396a4acf3191c21180a7013a107430996790cde032c220825704165a52b72c79b07595b8e870889d1fed5b863cd867cadbf31f42258c72a3ff47fc7d556dd820a04cab6dc20b04b95b662258ca2a5cf1e64973556182365582b6bc1f12dab1e742bd921528315b4e3cd8678ada31ddc3c296cf8da21c2ab66c40308815b2e3cd86792d9323949825651ad3e1adaaefc09d2bbd2cd6b1d8b34966758ec0a294092c2a2cca7cad2912ca23e52567d69303d2078c567532f8e3605ac3a2452f8e3205b42a6852e8e8b4cbc3a2483da70620f40bb56b7ad6e0be2b63c36f05c958b6b1682f4ad8b014411353098aaa4c22543c1e903be2a1ab61c36f06995b062a28b6aad7f07c42bd42b984c60ae2b52c26104b2015cb3d506bad4a00b216ac77f20d6192416a928ead7b044424c56bb86f60ec2b5cc11505e95ade1b795f6ad6b1dfc3c2836f2ceb0b5cb3a834a85ab0e2416a56b3822a0be244ec5c91139576602895d8ad6300f403c56af837e1612a69d4d300e15ab608384dcad57070418b56a98c1e36b2b53c2db0d6d59aeb358b1ead4b1e343c581092bb957460c095d0ad47083c0869196ad43169c2d6866eac870f0cb21569f820e04ca183c137060d5a761ab8b60ac870f14b21969b81961102b4cc32b22dd5a5e2448506ad2b0f0c3c282572d22018cb3d569383e207940f58ac6ad2355b4a23568f8a8e154466a568d8a9632f2b45c5e907d95a265b78547197d31de09c813718ed41ae1c486cb20d55826b0e9608ac9b0704b2656879626077c5b656738d5659cab42c5c10f81123e3bf87850b5e1adc247802cac871694b21567b8f1a1dfc3c587772cf55a0e045808903b55a0602280b6acff01741f8567d8c3a0a2ab3dd27d047959e62f085eb04bd4f060df93c0acef0b5c759967583920c52b39d61b09c159c60118132abaf046c2aa87950a2a575aaffc5150aa257fab37c37f248d515e09a8318a39f151c0b691cea453154c9149456acdb1874144566b88962c5a9fdc5b10b5e0b8416f93fb005923f615e88fcab4f0dc416f95a6acd31454578566780ca057ab32c52128f1598e4d889af0b6510de2f48436acc31784304565f803e0fc2b2ec20b04ad596e0f7844d0af559662d185a90cdd595e1be924682c3046c0f483630aaa241442288490fc21fb40b056558382141ab29c3150626050411c55278692549c1a5565183020a2ab27c77f0eee592ab26c1d101dd592e3238754ac93072434956478a42591636b946aac8716ac337448b8916100c29c56418c26194ab1fc71b27fd58f60bc837105ae0d2ab1dc20b041e0c4ab1cc61d2a4158de3bf87770eb1575e0ef8577116622c43f087e902c3575c0b05635a8c60d740b593e2ac671ae426356318dae1c32aafc6692abd58be16f834aa573154408d85752572057a60ac31d182958b63c6878b020604cab15c2292c49588e28e9622ac5308a4a045627808604cab12c2db06254aee3bb87852575588e24396218a0e140c0a183f0ac3f308c18e8c0eac3b0f1c1e18502ac37083c1e386b50b6530be2898c2eac3308a447e56179862112c615494586fe0ec24a1c943128a16ca4ddc9b9137616cab0ac2db0629584e01e807ca5771b24385528d8a2a07ac08d92bb251958463bb87850d921c32b07c71d02e614bab06c44927bd582e106820b2b4958268d28508abdb1424af68502ac0f0244145532fa65e064ab02c21d04b14cae1b18b50a57b4cac95e56038236065ab00c7cf107557fe95d8574abfb0b5c8ee55fb828a0c629ccc37d27312a560f581e7152948a69148576abf30d9cafbc2e505e957d602c8440abe706fc29e55f18f0a1ddc38555b58aa60d8cada55ef889607ac33b55ed827e1262af5c22904b106ce28d8582832306cc0c855e983920c62979c53f0a7205fc93c48a18f3a4bcc45055e78f3215ea3efc1df0fbe0582af2c5db29ad34062898d00a4e700ec1e84d55809e49cc6aa55e385ea0b741c755e18206051aaefc0a7234519de3cc86770af5577608681daabb7032c045808f2ace570c22055d98bbe0f9aa81c18502fa1262a04c145062d4f9628f87109ce300ec10c489d8076540a318c6310ffd1fbe2ef8e70835b2274421419982da4f94a044197832e06ac0cc41678abe1fbca2b416382ce06b40b155d78366064aaeac3f101a20b0aae9ccad18fa0c7459055d182fa465aae7c33905e9573602f823a97732b945e8831d177156f604595bc97f3010403c4bef95ca2fbc28a8bf8ab971ccc36055c98a263382ae3c185069d57160318238ab6f0334adb55c380c213f41f955c1890a1372adfc05700aa0c62a21c011288556f60cf80b6a3bf00d48ef47f583e21fd221bc43700c60fc2acfc0132b3d56ee3bb87850daa18143854f2980623ca2adcc80d10c647f2adbc08d058556d68b2921511411fd63ce87f5114149ce939806eab67148423755b1804602daad7c229062d1f0601a87c0ab5b016493755aba3d6240a3e0c06f0f82240aad4c3d323c25632ad3c1790695569606482c28cef22d446c8676ab470af433755a183e603baacfc01b00f1) (ReplayFast.packedGroup 6 0x119c34846a58d4e1a943c757b983c20d940ca448b8e4e122abdbc1ed2f6b0d848cc57b38f4e47d2bd8c1ed06a64662bd7cd1506ae327a968c0c325a15eb637586e90b655eae3b58740af53196448457a78cae113c33e530383da4c0c07047e38fc65b92bd1c7992f455e963cf8754af4707bc228857aaf4313fc03083f2af3f1bb428444f186e213c2bcec045295d5d3688f9125096643a2ba3d7472e9a093c1248fd6af370fb4b4597998bda1e3abcbc5e704ad07d63d881f4af2b42f4bc9d0c10e72430abc8d3d1059219b4b45578f88b650a2bc6d47f005a4a6c02b82c8af17005c00f807aaf1301741f7578783da46624d8c9b1138e27d49718a3eaf0b4c0c06f578388b6110a990c1ed2642036abc0c3c5078216ac2ce8653084d5dfebb7843eacbf169cb2f577d8cae5b824d7c9af136200b2b3fc5a32cfd5deeb9490e3224a13147d757798e3606aabbbc2f905de1aac17257758b2e1684329577380f6014c02c8444aee3113ca415747a17e5d1c7f4576f87e601748de576d80b201eabb5c6150ca55da63bf87730d155d9e36e875caecb464486557638da25d861c4875caebf1dfc3b9868ea84b180c2ff922683570d4c132879b0cb206ac15a81af036a50920d5c81b103220dc420833703564c12a92d397273a21d44104e37aa4a38da999c79b26660e9abaec6072eb71e9c34841238b9212bc07c94a6823b048c002811caeb31794304575786ae2cfabaac37b248d5d161e1974496130c8418d8b08977b2d045e9835d177933163cc879519892dae2a8854316d52ce62e38b38a5ff07c497f55a38c3a568a9abc62726ad2a1e0f38a86aea71c8c29f49458f4a2512b0ac6f32c2958ae379962aac531bbcb14534b8cb64d2aac7c0352b1d569e39495a6aea31c8c98d54098df25022ae2c5f12b894fc69fb93f0a6d34fdc9b4574f8efe1ddcb8486d10ead4fee9fd95e6ae9b415c1208ffaae9709045ce57098d065c22ba4cceb19ce151c5bd5747848a4112ba2c5e90b655d0e8f083caae8307ec2c2573ba17e3fa4822973b21615cfe00a801d00f95cf62f085cf0c1130e65798c3d0a2630e257ac50f0a2a2bd2b9dc24525155ce600b801f00f95cde2258a34ae6b0164ab857338bc219ba680cd011a155cc665a8b690a8e32cab97c1650fc60e92b96c5e90872566ab95c0572e395c5e3bf87850a164d660e4853c914f229c429528b8b924d62538c5c50072131453851ffae2e47fc9455729ae523ed425f8fa2ae53130c26090e88bd717ac11b48e591ca5b92680cd0116522cbe2878b2e9a03145468052db8f324b6c33e56178a222fcaad1c5eb2b4541867a490bf049641127efd61718653cee79d900f1fbe3cc279dd0611fbe090479d50619ece090c8304fdf849a091c7ef55ff83ca046caff56d397aa2f742258bde91cb2394b69572797922e741af8b42adc35b84982566bacd62c82b70c8e52dc1536e04394daa5db30945a6835518353e0625f84a71f0147e625f920894e34bb41e74a63a3f2084a4aac95514c6144c5384fc19f6e3f042568fb8ae4b093479a559d806a5672b91ce791e995c8617c96dd05e13d9625692089e73171c8954f379e6e093c1208f389e6f3cdc7b2571f848e3f5ab8ec5eb0471480e3da950c9e6f091479b514b899a5a7a8a0d2030b8e17248744f239e461314257914a9e47450425891389e2f5c7478b8f1d095a3c8ab8ed71d098a12bc7c0571d9ede12c47b556f584865bd2b8dc6731eb55c5683e8295223949ae9358f592e2a3c92935d71924d63f5ab8cc2510486415aa28d44928a23d641278f24ae2f4a2c25884c521bd5c5612882451e695c4e34d86c0ae233d6c792970f852a3cf2b86ccd9198e112c66b570ba08a3d241218fe8adef3cd479282411e915bae7aa905304863fdab68d10d052a41e24a5c94b2dd525364d796f7144a28c428a894c9297191c4a596d12e131784b83c5cb0c115c1612891faae07420486982931ff55c06b2693c101de559cb3f56ff9eaa3fdc128911aadfb2c3c28a8ca4adf7337c2888b1e8db71b6c365928e8af31e642bc56f98da255327e2c9f5129e28cc5148a0d1f8a25aab7bca31144a282c94e8966adeb01348fd56f3857a59f2b78cf9302a2402a8fdc03323f60862835c20f20d55bbe01c84c524115bb6027804d2095252e4a596eb8efe1ddc3688754ad7b1ad4b5e56e98882100c0c356e7806e3c5ab6cc5c304315a9601b94c8a6af170480e4db1806a560c9ab8db0ad2b1b743aa562d852e58b2b43cffb21020a548935643a0e60a547f64acf9fde0a5483a4a6b94d62d9c611835919190a5e14b908305263ff250dcacf143558b683890d5052a3faa9fdc79926254bbe3cd92ef260d29ce40c939694d729ac1af8355183129ae5a5835316c120e641c881f272d286eb499686930343bc88d90e129da3fda4a5c4232c5a0324328877f0eee252cb6882550da226040139361142f0dcc3ac49818da2252cb1686512c1619344c09260942332acb6c8cac930301d4064960b0f1a1dfc3c58785013a03a48cb93fb28761ada4a5d62d0192582c336864d0ca2191c9b18777286a189c3bf86550f0a02ac07793c12c9a107404e80a703ba14fcb6885f50da21c34b1b850d06a20dcc9b0822b2c862604508894b143657bc50b4981ad9629cc4c08a6b2cf3151c94456438efe)) (q (ReplayFast.packedGroup 6 0x5d4a700c7270e5616ca6ffc661237923de2e384a90e7a5c4a474d4c1278121fe2b1856510fe100c664851f0aca157c43f8403199923563d0964a9157032c22248838ac2339243fd7e110fb15842af851f19c921e62b0855f19c921b600b80290265214600996708de3178c37885b288a719cc700402f90da00bc47b86731c7e15942af845310a212742648ef3301223a44434851805e114c47b80031c39114e47b86731c7e000c2b2855f10a25fb4229887f115229c424e84c31052011c6b84851800638fc428849d09860f64c0948519c7e16e447b86730e7229c445488ab11aa23bc8f7402f9c7e23dc4288ea51c7e23dc42895631d3a21e443686730aca157c01784530b46220ca6188051a8239446d948799c7e23dc42886730aca157c43c887d1d1521e647b8673000615942af8dff07b2114c43c87b5298a351cbf68db89bff21b447b86731c7e15942af849d0992602c43c845290fb531442f887d08a521b671f88f710a219cc00185650abe38ac229887f113221b424e84b51bfe38761ec8d612fda37326ffc86d1be312d47524ccb808e134441448518b7245a443d8851274123de71f980f19963aac47b84bf1e1523de2dc8eab11ee3c0c22483cb109e1ed444294c530123b0c9658ef69997603cc0a8e11083a38742b2855f1c7e16e4c0d83cb10a221ec229867110aa22a4427885b000615842248df107f260043058ccb0ca637fc3998556b03716e422484bf098a12b47688d931de637c471a94c51d7e56242d185a92986332c6b08dff1206219cc004e358aca158471a5819897e3bfac0bc03f27216056715980f1c7e16e447b8e10b027524c6914ccb8aca1584aa895212616110c6655811808a20a2c07c4251c7560363d4857eb0171ed444294c530123aeac03c87d10bd37c62dc82a5300e0f3c427885b300237c2c03c03b1b4923a643d8452912f225c47458018aca1584043861108015ffe3d1857eafdf5fdcbf78a70afdb19cc2b2855f08a6220c4028e509c0315942af97f708a6156643d88688007000c7008558afc71bb43844e018b9e174cbf184490d1a19cc70057e38ba638ea700c5650ac2157c6678ceb2aba339a468c01d026521b62b1855f0a2d156600185cf1b9e174c78685b51c7e15942b0855f008a106c7848ed30e725fdc436886910b622a443d88d10ab211548df818901b20a4414a80811c01000e0018e10805f15942af86732ac6114c74e887910fe1ed445494c514e23a2c26184b51b02562475040039c7e000c01752cb89ee5f8421384032a8545a62b2855f2fd9000e2da85650ac24e8442788590f6a216c40294c522d20fdc1fd83f90006020c04385931b4a5f8c9658e16afc70a4474752cb8b6a4b2c47b8e271c56166427b97e126160a348fc8dfeafc315842b18cdca743393c1e584bf1b9945a670b85b511ee387471597e12fc645a49d08dc4afc700ec9658e26afc315842b184f72a86100c66e55438aca158c66453a1b012222c91cc855079538d642f87b510d6213c1fd8003079d23de2b1855f09720f2c0ddd3a10a2d00be71f802f1c6a172c0dd85b51206359c694803b247106ee42a88a90376359c6b084bf14e106ee42787b50b3616d42b28563006a4b2c0dd84b9097e131477f8ef31b265624bf38ebe837721544548e3b14e238ba017ce3f037616d42b28563005e012402c88f70796213c42a87b511520f845388ebe91ef00bc02c8049037615942b184bf11ee213c3da83e12ffe36e247bce4f1b9900be017940711ee369268fc0f705fa550a538c5610abe600247bc1bb2f7e23dc3168a711aed23de7278859100a23dc6bb41bb9a3e5f8cbdf806503751dbe11f928a83771dbc0d881bb0ece19e447187cf01b54b2e25692ca9a3f601c6e7402f81b200bc02480590aca158c2af97e308aa21e43da83e11b7100be06c859b0aca158c2af8d1f09721314256802f2fc6115443c887b0f6a214491c800107c236e46b88dc52b123722017c0d90b6a15942af802f2fc20f3a68fc0d90b6a347a965c3d1259660262b085630d3611ea017c03b005e601e2e58dd09a3f15942af84552f760f2a017c039005e167c2ce855d1a3e365407480e502060274016580581d2559aab1c5610ac61a6c25498052ac611eac02c5610abe1ce42548556b007023c01657ff807615842af97ff07a621544548ebf30031ce42ab57ff897e3afabfec5630abe054c25285192fe2221444a57fb81125fe604791bcafef15942b0860d07f11f1e03787c7110553162b2856329895fd612793aaafe74b2cbf8c5610ac603e423e57ef90b62292bf6c67308a55fae083802cafd3157c2b28cccafcf013c1f057e590fa232abf1c5650abe393cbf0d7bb08a95f7e24e8e78af7f15942af97beafbb1a8c16957db8f4a0ec2becc4a71cf10ffe30683fea76b579c9da84f4afaf154c1b19344914307c445057d58d8a1b34aaf57d3873e1bbc3c757d18dbe1e14184821d0591191631e8644af9f13fcab357c980c65f22be6c6030bfe16cabe5c6ed0e15463e8c7823caf9317c41f857c78dea1422be2c33f28155f0633191c12f820b12a4cc5c729314f8e0b593e302ed5f0e00d80cd04764702356c6b10d5a1e3a80cc4a9203145a625f9031895a40c27e4cfc922d612ac8b457c1819a0a32bdfce4f2f76114abdec5e704755eee43e88528d4f) (q (ReplayFast.packedGroup 6 0x6196330843ea7ef05ec9fb58638efe111ac30d45b26a24e5ac2fcec7016a108cbc0475f81aa1d7ac2ec5970b4617fc92a585b8dde0c4c95196528d631ac42495859ab9e0be2c2bc2d725896156bdd8456b0a71b5438758518d5a1262c27c44b17a94b1e2a981e5258d61363cf870b0e221b3c29154c18bda1bb4a60584b8c2618543c758498c9e19042d953a585764e94a8d5847a4c216cc30c82c6b08b184c30c9300b08709ec1544d138a2a344ac20c4bb26bd60fe3548498812702440498624ad2f1bb4b4b583d8f0a1ddc388440f819e103ac1dc6c50d9a16cac1cc38124cd60de20291bcb06b0a2c1438621069509c60048270b0671bb4283487b8f4e21ea47fc61911fd60862d49820b06300e41e7582f8f421a42c16c09f10a140d604682a8a02740d480982ed1f2560ae3ba87850d2123fea8d828901220b22207c40f2379204ea6d881311fd60a606482c888cb032c33084652379609e323868eb04b186415295509f0f3e1c08e5823973a2a740368af0abf71be4afd5501aa02560ac10c27b23a53a6e2ee8e9ab03f056ca79581d886a5f22c0dc6032f59605611d9813a4da016c163580f8d365262c05c43507e153fea7f8802a75b078cb7288490f9e07b49d6580986aa4c1a0cac16b06ba06520ccc54d0331600e33083eb08894e8e18e93a2afdb1b5c41457eb85da08829cfc56b273d0ec61b383b0afd31abc17257e18f5a192cbeec4670d1d52c622796e0891b1a6c07c94b082ff05fc246853a86770cec17241afa0de427c19590ae81c700fcbf540dd81ba06bc07157bf83920d2abd7c79702da1534136577181825dc296bc0c125ae5552a11c355260e05aca1157ab8f560ec23d7c7af076158be394962eae4b0e0cbed56718bd649b4348564b8482090c7a455e1ae4a4112aeec6d10e1d558e3778710a62719643cc97a308a24c4a925d7a308a2492aaadc1e126a53f067918fc0aab35af4168552982c64ef60f493bca98703f4bee53e98b7a08529f3c6010c0a16ca8a3d5e103b53eee89d9147095e3eea9eed4012b8a50229ebc3a10f5a198c3c753a18c0e3aa2999c39f027a5774962c6ef06294956947868aa40f1e9c34751a183d207b454251698da25fb277bc31b043e41126f8c4e30a45343e2b5856d0ed9327e210868e97e7214c4698d50971b171ca949712965b1e5c31697ab2665297e07c84b109031a6c24049058aa6079496249018a92468247dc54b27ad220e0e0921c90ff1bb4281487d8da61b1c2d9487ba51e1a42001d55b000521e617491dc8edb17941f64767830660223a0c03d300510363da83de80075fa4206800308924faa206d80f10f100be0fd85808007157c001802f1105000e206802f0006157c22484032742121466b443d88064fa2206c02f27cd0cd670085b3081a14fa0dbd47d006e03dc92a402f889200bc2bf851b00061584aae8cd4805f5574bf04003887a158c017855f00062cb20d8c90110964662001c02f087a000c22485630abe21f45c68a5f14c2158468786b90eda15740db81b10ece1b5436886c9287a3454aaf8cbb10f621fc9038c9f0e8223ec480883510960cd448282cd06420c745f98c872fa60c4c1188e008e8312743a0862708066044213487f8efa4d9243dc5630abe345452f8a610ac2343c1a897af06c221ea43ec5630abe297c53085611a1e1ae43b681b703621d9c36a86d10d923454aaf887f06a20d741b28c9f10f73104771827d2f5a481a21ed55d0879114e2f294c0887b5f84017c449005e070c21e88790a3e161a21ec43d0892100c21f83e9078600bcaae81d70aba000c352849d0abe1bb43c7872b10f6109c2e88a310b6510f601781d10006157c3c286690cca10f4284850b078e1aa428f8a3108a500be43e84492d5e21f40178df109ee10e4a614df188925b3243fc55527ba4c2243ec87d005d21ee2ea8829002e16ca229c6d50b6500be017845289230f142ea8829002e3bda229c4490afe21e2017c4492d5e00bc2018452805f000c22484910d521e14b0e86650cd200bc2d94453800617542e6887f10f63a442298ea690f721ecbfb8ed31b7a19ccbdf487b90b6213c434887b22d2393c6e7487f8006174471d44918f0a59c428384392ab100be2af955d1461000e224887f092215fc001844910fe558c24898150eea592cc098e3f0aca37c46634003889221fcab18491302a1dd4b259813005e000c71f856510520044023858103821424937980b198d592eb25940eb02b15942b18cc930271244c07d55d2ac5602e78084bd1b2960260bf802c9be3602425c8df0b013606475057ed8f3e1c32248c5650abe3334ab1887f0006157c22497ed078e4f9c2488a312abe60241f48e010b6610349f45809aabe10fc222840d03a25f1c2d958018eee1c32bf6d563080611249d09562aab307240e895590a815abe20191bcace3141428181d10f0a1112b2ac5c50d7d4dbe2c086ed2ca90ea69b783a8ac9707042c0556390f2556e43f84493019550e01f969ea5fb1bb4a354ef7880a16ca43fcef70ac2157c67292fd10fe11249ea8ef72a86158c2af84f719bd550e97e887f298711249d053e78ac6157c66f53d5887e11043bf93d4a74314e429d877f27cd4bf62b2855f1dee3332965c18525f947be3d485849c3b1e8c70e4ef78a3e5f8443f84492ab6147caa14e1dad5e) (ReplayFast.packedGroup 6 0x9c2d58371068e02a414544c78dde59dcc6081e9078e0f149658951098e5afc2bb85452f0225e2263c2d7062608a4c2b81c9026a07a44a888b311761f8442584c705220dbcbdf93f305e21c1408a966704c1131e01385ab05160d1c1a89418856324cc190881f13360f1c1e182d1056624cc1908329131e28ac16b8313043a615c09a86ef2cee07a41c983c7078a4b2c4a8876331820ac4b2d88b3115e223c40c92d1139e27548e78545242a256c4d2837127e60bc408a812f0d72272c23984c685631bbcb3b98c105ae0c4c10e9857026a0f1c1e292cb07860b4452e85af0b3a16ac2d28a6713a229dc9688989103225f442083712f6e26ec9f9812f14b211cc2a482b08ec7271c377964705ae0c4c10e9857039204d4b3b80d9078e0f1496589510042009c2d5801925a2207440c889110821d8cbc38351068e0a2c14897bf05e21c1403c82608ec725443b1879709e629bc2398a5a9393087415b499b804e0f0c1e2985705ae07240e88313144261fc2234989872605b462842b185ae0c4c10e98570392254401385ab068e098c14582b1103a4fcc178888f022a58ca159c2b3126624ee18e89de923b1c941b982ce856724cc18e81e906420acc40fc2d7062608a44cc42b3923a1bbc40f96770565207e05c80270b560f0c1e280bf01822724c2b82d714810ace48e86ef07860f1c16881b501720f1496589e105661e9cc34881f127615bc4c480c31336365c30395230e1526263d38951139e26244e685450c0e459438588af0dae226c96f89ca92771e9c49d92eb13a124ee05c98690186288240fc919018624aa159c91d0172009c2d583c3078a274c40f8919127661acc2b82d7056629060e48447113f1dfcb5a9326903f24747ea98b3138e0ace3cb86ef036a0f1c1e292cb018629245228a4330ae0b5cb2381c90626290410e854908e64b2444f88a3103e212c159919904c60d441a349e1804e275449f80c330ae0b5c52881c9316a0c4a4e9c91d004e618c4f089d330ae0b5c06181c906262934c5ad8b530ff1dfcb5a96f3069d618e37780b912a20f0c1e2891930fe4a2406183511256618cb3a49e1923a06d41e383c5259625444f089cf139a151416b9165115e226c964847313961b5c4a8928906a20bc24f0c0c30cb20f1c1e292cb12a2615c16b81c9062608747ea8a450a8a459494488af06a220641a38263056524764e080bf018624747ea89e09243254449f989f124163463778316b12b1e542bb589386d64a9a499ca0d06ce5eaa490c3c5078e24cc9658920a4ef0b444ef498fa4ee263c16b831291830e64460578188920f041e2842701565e02c2fd89514415e0605a985f127e5e04c498a76b19f430c85c84ad216127f61e183c713fa0b444ec58cd8efa1d62c64c94b0d1d62cec6498b31391632e0f496e4b18f0f041e298c7084d61ae32b8659125661ac48c58c98cae196c4e958c7804e00649bd93630ca202dac62c94b305162f61bf8758aa8b5514b5f58b7924e11342288a21312a28dac5ac3c3078a62f2c3cc88511ce5c4ac3ac3950732270aa58d06f1fd20a54860524b83de492a949c1ef252548563ca97b7242a596a9f9c36f05ae0bba41ec265107926c6c6189b0a52b0dc49f94a5d8ac6158452e516788b611027eac3c3078a61d2530c35d2529290e1e183c713c20b4452149cd87860f1c4e082d11399230632d88c092a314347ea895094a712948b349758cae52c24a8c50d316a62dc53094670a1a61e4c5b89750b5616942ce85af12a200ac1e08019078e294c099811b1f9e3f1c7e1c49f1f8562de2869879316d630e1e183c50892112cb4d8a20b1831e743cb8a76b17f3fa444e90b0b17b032c22358bb8f3619fac5cc54114cd62de4a78511145162d65158513129d62ce32c8a4c8327078c0b68192b1631c643cb8742b15f09349af58ada842518ab8ad7151fed62ae0e7878e84e700ec2e482732a2162a67fb824120a5629e2e48e70904f39c4256949686271bbc189480985fa530c41388092d8962960bc8346b14712bc88858a19f3a1afa241c5630ac2120ac4fc795239d5efebdf94bd1fed5efe1e090e09adf00cc2e18d6f042d48a63ca9228a8e31534a5f53a185ae0c4c188877d2f7d365e37793a088eb3fdc7aa83c10786627c11f90e1006a43bc02783c72222172485d94f11f5a51c417d82d1145611d488f84ad26bd11d61e090e10b920f1c888935f04320bac23a84770ff6365c855547193be623418e9470b13f266485d988d0642253ac4ec5c11205626e8f583d0b1331df43b9870cad8b177cb6258978efa1d5ac49c449089a624c510587f8aa61514c3f589588ba624e1e183c530c961d622f969a930b118cb4d497992f261d44c258918a4635f4285588f92964c02c46d87b31172d4c506588983ce4ecac43c02b0042009c00c89aeb10b0f141e389f5259628bac41c367248d62060df83b2b0ff244c9fb8932b0f72834a1e987ab0fb14747ea587b941a009c00c9877016d61d6c3a8a76b0f30f041e386d709b961de3d596bab0eb151c53752e78cae4b9ab0ed347270525e64bc854d0aa6299a4bcc97d0a8a25e28c2c7bf00e13f56376961c9f933f247ea84af230961ce16b82f0b0e31484bff586f8dda147cb0e586d878a0f1c70a586b8cda0f0c1e280d5088d61a61e183c50cc2111ac33c26530c1))))) (q (q (q (ReplayFast.packedGroup 6 0x20c61c4820d0ca20aa2413c20f05e90ac60c282b08e93083c106837325211d1e3a487610e8d207e0ef94630aa620ecb1a88b702aa625240ec77d0eea0d9cc40834a8fe7005c00f80788fc70e1c17c47dd8b925bd23dec5e704aa4a023b1c4f727a11c0e1a583470dcb1884a90402183e2112c32b80208be71474bcf45af8dfa1c0c3c745aba9f203ac8ed805500a6478a2d2cced16f21534672459d9fee12947fa44f58bba16f412285f8898f17242dd8ffa88f31bac2f94477808201ea23ac2932d3111b600787290e5a5f321e3c60f23bd0f0e2a585550aa234621e0c1e503c6078455542b1841e0834397834e851f078c0f0892282af05440aa8f5480431e6c9ad401983d21f8c4a9400f82ae266400c802100fa16742d282b10ce21824007944882af0a3c11f83c30782003c85883c7217208fc38290c32282055c7f443e38d36525c738432d88a24e2a158c32d056208fc1e142b185620cb21e1c00f07820f0c85f90b1216653b47f4432d946e0f8c4cc8021065a169411d846d001e0f0c4ef892724264a6451089c70186196c10f82b7103a2064417884128b223b4515986f146511b65069433124d0f8e00c802101b201ec1f1800f1e910f8e19683e3146e1e9ca1a8a0d0042169411d92991332277c77b89c6876f1e74aa2432d946e0cb41db9283001e3d241f1c927133201b44a743c585425f121dbc32d0786623414783c705a2008400c807d076e003c1e083c7217242c47a490c3006a1a6c7b2432db11a0a3c37783c3078e0b4451b8477065a0edea91852108da0edc4a7432d924e003c4a881ed065a1e749088849116e62dc2bd432d865a253c5198521076f28a40078951318e3b1c51f816112d50cb62338a328567220cc6842b18c0e28da147c00f12a242ea054c2550c1101a634d803b056500ae37782b8804f111c237400f929e003c01389990642622a013c00f004e00ac9a18a368057003c5a98a0d03d20c7401384c730de0ac405489f513be28ac51080690272195c0b789c70186534441082b7043a095a013c951056211d400780a90b5e00ac1e2802705ca0edc0f598c32bce22c43f48b53141a0c7419689d907c626a417882f506a20e241c3811513de257c0b585532a91009e0078b53141a0c844cc82b104c2003c1e280a905622d4c50681e91466630c4a880270b5617d423c825704520a3caf388b511b25b5433d83511b9511e64a898c32bce22d446c879b004e16ac14687bd310e5b5433f83530cb2270a1e2c00f16a60f141588a0d064226644a8847507860f1c16885230dae1bbc51b84778f4e181c38543c5878a24ec50643c596a6003a1dbc00f13d20c74c45432d87860f1c35c86d10dae148c27382d113fa27a44f789e306ae58fa158c00f015a0064010807d001e2d4c5068321063a02a401385ab051a0cb41db82b104aa621c51b95a5138e2d4c50683c5078e11dc50189e90356634438a871d039262e223bc1e912a227d4c6183e386a65b52158c0270032008403e802b056211dc1f189af08f228da1f1d87d004e16ac1468b53141a0f8cc268785260111e601385ab051a2d4c50689df0f7a26c450189d12ef229da23bc3c3078e49dc29143e3b0fa61b4c2686ef13b226a44e089e925fe279a1dbc00f08d60064010807d0c0e003c05487a7065a2d4cbae87850e1602ac36b8fc4865b3a2400743238cb2272215cc79f2d9d0ac64a883c1078626020b8d64b2bc1003e007988d06422662007c021003201e4007988d063a277c0b7c22904ad003e4a88021003201e405483c3078e61d415882d1001e27d449389c7145601a40f380bf0ac604e43dd87d30fba1f24451815f02de28ccc5b80e082df04544a8847507820f1c2908a291e2e046c368896b147e4fdc4808a2e82af1a6c413414d915a4d4448440ff90621ff2007c9c7001e08740a6815707860f1c15882d1015261d44fa8927145602fc2b180ff146e01a40de882125a2617a07fc0bf0cb20adc41081bd00d305cc0b58a2f27ee25aa007c14d02ae054415883c3078e0b4417d8027015216ac1479875047e2544010801900f211d4c68831303820b34493806700d227d44e3890b145602fc2b1825f0bea181c382800f146e19649898a330a4228a4196816f04ca09bc90f80ff057228320b7c3c107860f1c84a9093095a425a007c0bf121608fc4a883b70bea181c3828a370cb24c4c5198521065a5b142ef880d1016218c41983e30646113cc5d88e3037a05bc0b8800e865b28a401583c100320f1c15b8f99104204cc0de93f702e628ba15cd40d0dca13d4449884b0fa60cb498240ff8ac60edc1e083c3101a202c403800f11861fec0b782130fe603fc80b902308f211dcb2a42b3895a5262158c93b30f502a6499831d13be0ac437782b312660c841c983c7078a4b2c1e1985705ae59dc09a81c903a20c4c4cc822905721d8cc60888f088e24ac054881e911f615c0e482d7004e16ac44f481f92a2291452491cf12dd1d8e744985703a20f0c1e291671255131e1e183c513090ae6158893306420acc4cc82b91d12249a15cc329310a0b5c1898229043a615c0e481350dde59dc1c9832912a2131c49f8919126e151432d892122ca244c457837110320ae41a344c78dde59dc16b83130452615c0e48135078e0f1496583c305a229740f484c714ee02a44c4897c8153) (ReplayFast.packedGroup 6 0x2976007969094b7003cb514a59801e557a52bc00f2ae5295600793d894a3003ca344a4d801e51ea524c00f288d2916007920e9487003c9304a41801e4f0a51fc00f251d28de00791d2920f003c4834a33801e48d2517c00f244d28ae00791a29453003c8d24a21801e465a016c00f005916ce00785b28e8f4db43a34a15801e4724310887c941b059c1bd89229407147438649ff8b62167c2d685a7128527f650f973714610c06180898314da151c53a49fb83d25cba4fcd7cf24dd27d63bf869093df0734c5549e9841e082c18849818b3626024f3c1e5245125f628a897c84e7129c13949e58cb262ea4f1c3632f5d2786391875493bf5c6479b49758dd225d2480c7a91201276e28e969693b31e74b5f43918722368a4eac0d330050cee086833a93a716f4bfa49d183e246824e7c1ed2dc927362b393d69397147c9b749c98f3a33121e2c08d0789103e332840e938f000c6c549c58006388a4e1c0031d2d27060018d52936f000c77349b180063b924d7c0031bc526ae0018e4c9353000c73349a5800637024cec0031dd1266e0018ec89333000c76e498f80063ae24c5c0031dc1262600782ab115a4a6a4c2c35d265d123e2d8848e9303168cb39497d83be4ae24bcc1df261125d62d1962292e7195caf7433d8d523a52111c223067925c60b88fd71fd2091c792496f841a25aeb688ff292af0df44d649519fc240f4121807b1e79253e0b993e09243032c8de469384165d1a0b3c20f02ce1b4417845318e461b443ac43a78f4616c4014857f0b0a147c29081bf145a49e434942afa83248ac15b41af8892609a0b3c025002e06bc14882af016e059c0d788ad0a624d0c1d3884b84ca27ca1d3c59f0b5a06bc1488653055e059c1d38a3b129e0834847862d140a25fc50c817728424e22298c2af0a62059c51d81af115a212c4b085531401244e4b1855314290abe45681af055e212e132820d074e41c221dca151246113450742af835e253c0b389f114761e5c29883a70522167c2d682af0ca63b1c50083ab0a9e212c422884913f205ec44887cf0156247c456820f04161074211934128b614ec29f857113ee12143be877f233610fc4fd81d108760c6409d89d68a630e9c86841679226083c10683490ee60d1c0bc82b11476059c97583018a62154c1804167841e08341a38179035e059c51d879702d20d2438a83a704da2484313962c92434dcc0f48940922706bc107820d068e05e4485c291117700943f9c017016d14c64bb854512f50c062a68a6482cf059c157c96b035d059e107820d068e05e44a7896314760ac4509854d12de276c0df816906921dcc38a83a7115a0e6410584230b0a44c48469065142a0c04157879502cd0e9e51d81af0522253c107820d06c20d9448598a512c50c0e420881910920e6405f81ed12120c140de41b38f2e5e1c9c48910835f224c0d7820b04ae02b43f941af929e083c10681b3060626444d689f1074e14c445d832b035e3f8245dc20f041a3f9c0d7c241035d14c6107820b041a40f41959042874f253c4c880ad0a610c0e45d80ad060606cc4a785b10b3e16b410585a7137e26ac4908797208e38347f58241074e2124420891303d2250a45dc3030366253c45d89bf1356245c490879703da5e1c70689569177253c29880b52b0914c600f820b002e411c4a88fea860706cc4568399041e082c10689a3130e26342988797015a24548238e0d20e2428405f81ed11760abc1978849108206f4a42813506061b7c18c898a92bb02ac0568958924324844d6495790922104489c8ad0732083c105820d208e41c4850821f055e0ab419789a7290a06f436f94569097281c2a289fe8a63268c1ab898c836706cc4d1896f13da22b44a78a1d04163bda0d9c20f041a0d1c0bc896f129e22b410581b30a62212c4898ef712c5244e456894f041e08341a38179036614c44b7884b043e0ac41b18a130a9a082c82a484b93b60d8c4ae453193220d8c4ab41b3929e22b442581b3043e14c44c3484b841e08341a3817912de0ac44ed89e52f5e25720d9c20f041a0d1c0bc82b1129e244c0d98531841e08341a38179056226444ce89570f2e078c42541b3929e0ca4158820f041a0d241a38179041640fc0df81690ee622b44ba896312ee1e5c18d83a7108a2124420882f107e2064a2c92d112e606cc8b78530836715142a4897b036625c24bac20b12ea419c832820b1fb2083c1068347037e0d243b982b10aa615542a68a651cf2161420f906292eb253c158820f041a0d1c0bc8dcb1227244c4d6496f841e082c1068349068e1df4af4496b841a58b24afc01f0416005c69d43b383820eca4adc59f0b4e18224a8c241048601dc7af494fa87a083c17782f10dae21b249fc20f04160c4a49dc7990cae4b34a2d433189d624ba17fc33105fe0c0491f49378dbe0c62499d34525ea112c494492b8bea4bba493c92714ca25ec2a58a56924f249c4bb854312e1249e2a3855114a924861ab89aa923324644bf8a792f5e29a248cc79b1232260c536816d04d92466316891392b25ebc4db490b935a28741ad89f0920314842bf48ed83da25d245dc3572f0d22b64e2888f84160834b0591f7003e082c00b8079111e227e2cf820b0b4e095c30448938b62167c2d685a72cc5223e935825b1329220e158838e9097083415486270331)) (q (ReplayFast.packedGroup 6 0x7bc294852b28b60c148d388b52bcd0c160f788ad017e1e642af86590732516c49d87f10f9217d42768819117e1a4c15b83051d710cde19e8331065a0de4978828f115a02fc3cc8659066e20844719245056e521c33f85dd0bea16dc1c643819bf246bca5f437982ce22b45278a0f07060e141b689b312da556c4fb433783de22b405f8336867b0cb40b3893d067a0dfc491433d865a24f4494828f115a0cc432c816706a224cca0c81f12dc22124420884710ea206446c939d272e27941fb85b71272244445d8547123e52fc132885b23650cb6198828f0f32157c456865902ce0d441cc832d12520cf449996d7283207c4b70854f0a8a1cd42868849108224b449888bf10ea1b7c9a583db09d650dc497433d915a248c19e8911270622d446c91c3141a245a196c331051e1e6445681ef11ba0cb41bc88ad0aa649221bcc62d115a196405f879906f20e0498788ad017e07bc3e888ad017e19641c08821056e4914314862b0f32157c1cc820125e255541de80870fe6092ca2d92490f92151439a88bf08621b8c3708eb88fe722b4410924525e202fc32c82b70bba17d43158ee70a8a0e3634994bf119221a21c0c1ef066d0de60b3896d141e0e044d9436b83de02fc99e43378f9e037a147c28f115a0cdc05f833102ce0d44a418a0a851f0de41478331076a059c4568a7512f60e041b58fd513710de6147816706f20e144b34379866e0a3c4b38733115a02fc198816706a2520c4854337851e0cc40b388ad122224a419b893d070a0de41c6890b123e245c13281ab2a4a1c5438e83f7263624c219bc337067b059c456838106d63f6448b4337915a19640b38351124602d448b862d2dc207a4487428f915a0aac19886712d421964012801f01ae1fcc4258929126a247c19b8917067a24f43c988f902d622b4061856502ce0d44107820b051e248c8cc88491082534440c9485026a0adc36f83050632246a19ec831122d0cde0b58567115a19640b3835125c6099449e9525272e1e8c1fb881b103220dc42088db066e60243b087150e3a248c33e8931073607f431385390f1e554c3aa84f90679212e19887f3122a078445680bf01be1f2440c9245115a212c449491582ce0dec50588dd82ce0cc41a888ad017e520a3f9c3310fe622ec45680bf02ce0d44a41874906ce287245dc18902ce009400b893d06ee02da3f9c2b10662059c45d836f0fe522ee45683310cb202fc917898d11251fce3c9816706a222b449889170e32153431688dd23850cc60b388bb12fe0cc43f9891506de280248ac167122a0dec0b3836f13e126463f497b8866325fc19888bb02ce244449a891f056224c42a3836702ce0d4497a8922931b0dbc0b3497f866222ec0b38351115a0e643f9897f122224a449a81e502d623e42b280c312465b5ca0c92f51092154c2a3855110ea06f449e8931125a4e749a584ed0e460fdc98c892e92ff1fcc0b3837b12fe0cc44c6891512c64e1c50e498d90621fca4bfc8bb146123e61d18a0c8fe7009419887f29073099441c937c8663059c1be88bb02ce0d4445688f9125224d449185650cb61e74b6b941925ea21244208875273a4d2c1fb8939127a153c2a2892d126205ec158853b123e121419894849273059c4568379071a5d4448f891725fe24c247cc167115a23e4485891514ea291c1bc838d140226e41329525272e0fdc40d9751106e509c5324915915a059c1a8879d26810c0e18189dc9217059c1a888ad141e28741bc838d13e226b41329525272e0fdc40d9751106e4cb450948f99462282c3ca816706a24d0445648bba02e22ec52588f914f224e44bf81e1115a059c1a8890b14d20ac4502871b02d6245450c837b137a4dacb009384922b24e44bf81e1115a196c2b2816706a20e64107820b0f2e06cc424884129a222fc09a86df06060c644f5490b927225fc0b687190a9a242c4f18a189217059c1a888ad06f60d9c4de8a0526d6486c41d48f9917624e480b897f03c2292c0b388ad106226f49c287c910324e5c1328373140922ee80b816711f20e2445d48f9841623e4485978b13222452485d01711f2242c4c6891691f3405c47c8025002e02dc4c6c23f041a0a44233864b20f23fccb54910c91f323e40b3820b2f1622ec1b7898d1323119c910498d915a02fc4c689a31aca264280bcec714693f66971891e9fab4b8c5004c398b96194a57acc3915ea2bdc2888c409f8b0184ab74f998f4a1b74c5e4f658132188c1454f5f81a600b279bc1b902c93c5e1af92f49dd31214b24940e88ef016423b4ee788a207bc9614ee58002002c08f4ee180760934a6a98a69dbb57c43454ec98a36160c0e0940e9d7356e4b624e978d52133c93c45fd8bce082c2e6870123921a9431085b28153179c05445fb8bfa16242fd4e578062395a2f4c5e92f3121ee0bd80b126d1003e007887a9d2b003cc234e71801e60ea733c00f30913936007985c9c47003c9fc4e0d801e606a700c00f3041038e00780e29bc7003c9f3487d801e21f23a0c00f0e810cd600783349b97003c70046f1801e1bc26e0c00f24a91d9e00787669b2f003cbc64175801e05d26c5c00f2849354e00797ac9a77003c9a64cc5801e5f52628c00f2f9919160078644966b003c83546db801e1b6a599c00f2bbd29de0078b3494df003c59942d5801e0b52533c00f2ba1) (q (ReplayFast.packedGroup 6 0x10c40e381d50f0e0ba418a837106fa02ac1a885670ad615742b68545157632d464e8cf319fe320459381e707261e5cbc38173018204ec626452b8b8a4aa2218d43f086112566ce84a9097e363c24a8d8288e712d46c844318ef21e1c38643b3838e1de43c382ed287e1c320e7c1c70ace0ecc0e784310a920e1c1c58c468863073c0e385670ad20e1c62141cf8766071c2b483870716073a1d9c1c70ad20ecc1c38c3a8767071c1d98431070e30fa218c38b038d0ece0e385670a8a0e1c61e41c78ad202d41d98431038e073c61f85451875073e2a785431889071e1d986490862344405585690ada071c2a785430a1e33ec21d81ef0182073c349857a839f1e74a1e8cbe838f073c0e381a9076619242188d1108e602ac2958545157a15b467a80c10ef248b49538cb913b21a4e45a91a7060914ae3bc85691a120d8492f8cb288e748c42b48e831d02108420b84231cf639fc74284a70a4e53946848e5b0e7239141758e868863192405a85670ad21a4c239852b1d02108420b8e7b086239fa239c5670ad615a46208c4308e630f2295c3b30d2614ac3c0856706c20d6c39a85270a921b8c64e948909e11cd63bc85670ad21d22349c6490766071c0e781a9246202d42b38e831dbe1d6c20b84232a3a1cfc62382991b8d19261d981c7039e06a491880b501561de42b384ed0c923a0c3ad8735187a1a4c686475b8ef2159c2b48c431a320d843a4d25f19791cd62b3854919d919261d980ab09da159c3248cd68dc7159c05a8c3d0ef239fc349c35b06c23274c498cb48c9313b429585670ad215b42a4957a8a57159c2b585691a2a34642398d0c89db15b427685430a8a33d42268abc89db15a42b6843b089a547a21dcab90a9e2b021d9c1c7039e06a491880ab0f021de42b3856d0eb6189c211841d0c8e10941d98aad087513ae2b4856d29ba33c221dc5690ada3b2c74c8edf0a4e129c6788d0727522ae21d9c1cf038e1e043bc875b084a107421181a92462159c2b483b31d963a6476f84318a4e129c68243b381561e043bc875b0c8e159c2b68aac874f3b3c2938ef0871b0b2c10e8e18870b07c4b7043838d9e41b21bcc7850eee19a4332836b84de1c3219ed69d16cd0cbe40e9675062a1dcc1d9432d8c76190c2d942ff8ca25d8a16ac56912961b443cf87230eaa1e3c147c63f0c9a354a137c6d50d9216ca0d9c7a103650806bae8607257628fa0d9c64905aa1a3a0bbc25900fd03ee0a8848c81b7171425f87390f720f4a025c33d115a059c105804b01b60dec1b789f1127e03ea06dc0db0096059c01280170876251a07dcef713ad036e19e836b047e007c105801700da03ea025c025002e012c06d8189016d03ee03b96f681b7012c19e88ad0416083406d80fb04ca40f47f0824120dd03ee1bc895881b70cf41b5804b01b622b4106806500da03ec12192b713fd03ee10595e11fad036e19e823f003e082c00b80db00ee3cd206dc33d047e007c00b838d067a22b41b581ed009608fc0b38351041e007c106801704820e9442480771e7a3d1c132832f0709012e19e88ad06d602fc1d3816706a20dec1c3832d0096260c4b181b310921f3c06d806d1281012e1b5816706f60e1c196833d115a02fc147804b070603ec0ca87eb234e036c036894881f7244c2a6955d1425012e1b5816706f60e1c19683a7051e0a9c02582ff14f21e9c8e3404b82d60cf4456836b017e059c1a8839904021e5c0d98d6504da212442080030aaa1fb43e788350f76063c06d817728c603ec018804b00da09bc08f87d5121a1eca1b5c3a702ce0d4449e8431141a0dbc1c381b3123e244442481e30fda0dac0ca44318862059c4568025002e245c132891f08770dc405b4431867a08fc00f820b041a005c4a843a7906210c419e823f02ce22b400f820b041a005c3a4838b12b20e9c4b0443182ce009400b8189071202da1d3c26512a10e3603b8f24870b22b405f87cf0732083c105821f048627fc4d380e12bf6000ca0189b4856b099405f882110920ad2196c1ed03c2258a15ac2b50eca5ec217fc16b03da22b405f816706a20e64107820b0cb21e6c98388491082206441a8909248a0cb45368561241a1c740de82ff117e04d449b89ec865b557453a845106590e0e0b3837b071228721bcc167070e255c0b3436b851e154c49a854d2aba24c219ec95f13290cde376870c86633f447e78fc6865b0dac456430583de037a181c7a9237a10fc0e185870a3e0fca147c28f060a28d2147c33102ce0c0c3a483890716287c44989f314162494147844d089207b40b38351115a0cb41328761272e206c41b936b284e05ac1d3897a86070cc4492828f0892059c1818371070e0cdc5278a1d140e26fc22681ed065a29d43c8931c866f287c147844926ea0a3c492844d087626e450081ed0f2e0cb2181c967147624941988a1f02ce0d4418182b1066e21240d9833114150cde0f0816706a21fb419b8a130a9a4be219bc9e314590c0e492828f115a196c22681e10006059c1a8820f04160e3c50589f314621e5c0d9816b2fc2212442094d10f0a521409a831906050cc60b38025002e0df41bd80b6865b059c1a888ad04ca4e4c8cc4305851e24942278a1e851f059c1a888ad06620a3c19e80bf065a520c182432d83de21da182c331065a0cf41bc828f25e2555419b88ad2492) (ReplayFast.packedGroup 6 0x3baa1c6c6490356048426b807d099213543c087791b1e39ac6ac8151071a15743aa8b22871b19240d581210992135477e8739084a3be203ec64903560484264807d1b8e01f41c683b30d3215aa03ec1ab0c9204841eb807d0992135c26a8d0f093a0e9c7318ec51b0e3af46ef8037071a09045c643a7835604841eb807d074e1574275838d09020eca275c0370c9206ac09084c909aa12747358efd1bca3be42e382410e72086440088c30d850e9e0d586490242132426b84d51b1e13ac1d3407d80ae095403e44818d3219240d5812109aa1de43c086270eaa120420d8ed88903120459c46998c9206ac09084d50ef21e0431387550ad2149c674456b8242106c6df43b387661576212812089d7048420f84190c9206ac26b8d0f0ad215b46c38d8d2a6a3622239d8791afd0ece1c686490356048426b84d5093a3c3c6cd869b1ba6171cb8988e7110a106c6bf8ed6871b04841c6818b0e7210946e9438d8c9206ac09084d7093a109420d818b0d361ce46cd8ed703ab494c6bf418b8242106c21086490356135468785670ad215b47628eef1db2149c215957b19f202ac2a9950882431924090838d035613640c58eb1099a3a7c34d86e3093a1e043bc85690ada36d42e386bf11ce23ac41288d303aa0b9c3ac8e7b0e7a0ecc7568423083a3a647498527085633ea0eace5f03aa1e1c18a8e490f7a3774a61438d8c9206ac09084d903163ac42668e9f0d36397c24e8d431b6a076601985c7049a525c10c4199806609345c6418b831604840cc838d0b8a06ac24e86bf0b8a06ac24e8f9c833319240d584d91ba9062e0d5849d0b924d74704823f049a34cc32481ab0242136401f92af08e5053e02b927082431b8c0d5875b09c64a9470987490ec213ac3b0803903aa1e1c95283150f7a06ac24e81211cb237b417e814f07a217246ea414f81ee15ac2b4884f100e2094b6282d3047e1a54b9f849a824307543c392a5062a1ef432481ab093a15ac2b485c523ae2154461812101e2126c34a86be824306ac24e91d710aa230c42c87db0b8a00e4286878b03b2159c2ae85690ada20ac090814b029e062c0c686bf0d860b2434c86970e6e1ce44f3819918c6230467c4761a54a06ac24e8d9d1af61714a7b92731ae51d2670981ab0eb6138c95287610e9236746bd869d23f11d26952874909d739dc72185c509d51d2695281ab093a159c2b585690e9203c407b849b1a72396434a81510b8a475c7c388550312230cae58acc8e931d240d5849d1a7239640a8882a8e9306ac24e87490d3a1d923a4c1ab093a35b40a887488ecb1714a7a91d68ec31d8401c80351a491d866c180311a851d6e38286488e93513c08f4735852a37e2371cd0f0dc636ea38ec0ad00fd1b8e6878e8d035612742e4935d0c92343c73181ab03aa15ac3c38569047e09041268ddf1a921c143de8057062a49c49e3469385fa530a33ec1550072506a239cda71bb2090423946498ef206ac3c396308a6735b439c8d688a53179c30444ef99da071c591448183121202276d4c7082113ae0d5849d0796215446188590fb61a7446f86c103121ccc24043b385321cfc8df8df90765125627491fc8903159c2b485a52a82151c2a28b7c88e706ac24e91411b4e4d7470943ff87fe003424044318b8e53f21d9ce93291237da1d3c7790f021d540d585670ad60e9c6cd94d909ae3be478284e908620eca1d3c1ab0ef21e043aa8569074e135c2648d9d0e7233a46c785270877106c6c443a78ef21e043aa85670ad60e9c6ce8f0729b20ecc77e84e9086310c42a28cde886315ac2b48cdc874f15a439c83b31b225364674841b074d0ece2b3856b076634540e38b308767159c676851316450e3634d869d1b8e4a946d5433d900a629a0e7c33d16f9071e2898ce2835706ac36881c683571de43c081c70eaa10740d541c7838e073c21894ba839f159c2b483c3039e150c2a48b94839f15a42b383c31722153c5c741ab838e159c2b481ab039e0e341d983c30aa2191c68b43b38ad22dda1c6c5430a92152c5ca86471725073e0d585670ad2073c2a5855119c9073e0d581cf038e159c1c6844b16f10e362b385690ada2e0c2a18b80839f10ec1c692310766130c0e743b39b3a3bbc26083b2887712a42538eef0767107c758438d9dfa3b7c25f841f1d3d06ae31381c70f021de42b385690ada10c4a5d87590c8e0d441d981ab170e2dfc5c4844b0cae0e141bf97308357071c21894bb0c8e189c2b481ab0a8e07942758d070f3215a42b58cfd071a238c45b857b0a262c921c6c5690ada33c432b87990cf906ae31381c7086252ec3c087790eb2159c3238d0b0ca230f42b48d050a5215b42b38cf30cae0d443c581d906fe0dcc65a8c9d03564cd4a118c610856098c1c643b38f021de40e3843129761d6432386510f1607642b3856b0aba15a42b68d1d076630f41bf8373170e33cc6828cff1a1632d464e816d0cae562c3cd871d2846212442081ab04c620fc45f8c610a6613bc1c64431838e159c2b48431170a2e1a218c5670ad2154c2a68d04876715a4b4781c716e5073e24a8472838f0ecc2189241287e071ca978d91093e363a0e3c1c706fa0e2c05581cf0ace15ac2b4856d09da19246828cfd19662c94678843b0a264852276c1c706fa0e2c05583510ace15ac6868cb91a0613b491696d68c93)))) (q (q (ReplayFast.packedGroup 6 0x430a247c05704aa50e223fc09d14410ffe39c8b8c877f2404556426985ea083c52d8a210212076a112c0e9013a0394056807304aa52342e78041041a52d451089112afe299c0ed8109044a60a42478a42844b52d4a9096390c4218e2028c3ff04aa56b4a4680410bb201cc210823f128225b424e805109ae134411290531fae4144825905b20aa171c274869b0ae21afc44b8516844b134426b849d044a42ec85990bd12be42e2112c4d7005e134406c823f093a09a423f83bf101a202c40388631102230c3fd8225092a54348898ff521f215c42e3841908b21b0c10a862d222911fe7f790ed21ea171c34d86bf11ce209434990a5041e0414205c09d00590efe11f849d2d8a0bf41df8fe7215213a424a90ad0b8e1a6c23f43bf85ce51543038a11063a59aa134c205077e43bc7fb911f2222177c2e3869b0d7e239c4788807104a1fdc40287ef0d2608548558269041e041483e808d0059089688f90f5092a445a028c23f128225b47cb8fa51d123ebc2e7805109923eb42b88a31199a0bd4300842b2c3604447d3840b005901467c48fb50b8e0eec2ef8051040a35d411f849d0b9e137c7d5869b0c02181c38386bf11ce0bd440387f7041e089430582ab0b6619bc357447f90ca2184402888b08fd25b624e8dc309b6133c7d68f971f4a3ebc7d5895f8ae213a424a88611132145a4acc7890ef61c3249dc6ed2c41176649d948d2b5a0ffc11f85d91282181c2374941893a3fcc8758fa909ae136c2689107221e44142e384e90d361afc47388f1110a201423fc47f000a086249dc5d9127220442108fa892731ea4210857e877f0eec1df90ec923b42cc82290c1040a177c48e492990fa15aa48ed0c3125242f245ecca3089e32b22ecc44907fe52342cac9010c0e2ab21ffc07f2b5a50e402a89591276015c00e801f00361084a46849d0b9e03640558425083603a44af802f12da136c268859512821824b9e890f0bb20ffc45e8787123a626429c893920aa090485e494189b625022cad0ef20a6177c2ca496d8842257c017841b084a02b449d943900a6015c4ab801b2b5a173c4b08fad1f4a3e247cf8faf1f663e9c2b88295085630da4afd43900aa015c4088707286a257a4b1c94b071d099e32e826692c35074145967d0b42481c304495fb1a23e6c7d049598be6523249dc42100fe24ec7d44939959a24e42d2493ba91a108426b9107291a108426b802f2872136c00f80ab0b9e2d4c49d89418f4e1c343c282671aa524eead6943900aa5e7c210948d0b9e18242f1946d127625045ba8ce306c6329a4abd1c12e7a0b224a8cbd917ba144c56d4949805e01fa4a3c69d23d124ee49d95ad28720154bcf842100fe441c21095ad1282338c66f8b750aa64bd45a98ca6928325042898b231592154c884494199da43ac27491051d5e443c8848739084a443249ec29126c20a1c212896a927702ac03f49399246071a48ec1cd003a007c00d891d05aa061a49bc61f082114de29b89ee8c6b1cfc31a4935952211345ea4933956e33442268cec870316fc39c83809263372c29f43ff800e081471c8e1b1c5a38f41ff8e24925f1c8c0c3492d873a11b434c4929a16a0ffc85c4595a23a444487d90532232165488f4925a0b25d2c86048bd9ffe3fc47fe8fd71ff23fd42cac20507ff16fc30683bd0a4e1a6c45e859510d6222c1ff4409881214ea491c5530a8a2dda488c09d09be1e2c0164181830205f4016407b8b9e247c02089110826117c22380d300f5247e330966092375ecc2754917a38e245620e846492270d4cb6b491191565dca487cbdf15222f74455984e8de31bc4b04432f85ae0d9c1974281850206049bf82c6921b172cbac490b80be016c0ed490584a24d7a47cc4c526bd23ae0cd81da86db1c941b6875891bf02540ed48dd8dde1c2a464c71b06ba2412460c5cb120e5daa45dc8bb1182056c0a98f8a91833c9c0aa8f1091775bc479648938b86085203ec07d1f8917f603e85fc8bd301f42f445ab80fa16aa2d7c07d0b5d21de03e93a4909701f4c25483780fa6142418c07d228d20ae03e97e8903b01f4999481b80fa5a0a356c07d0d591a9603e86a48fe701f4bcd47eb80fa463a3edc07d25c11f4603e97d28f8f01f4a2e46af80fa1aba3dcc07d285d1e3e03e8a448f1701f4a1d478780fa29023c0c07d27351de603e924e8ecb01f48f1476180fa462a3adc07d24f91d2603e8a328e6f01f48e4422380fa088a371c07d241518e603e8638820701f4081469980fa1e3a0edc07d03b51926589850f162115b62b6864917da144c5f546498a2a585a2b6cadf15c2143c571456b9aa61c322b4c42b009e1f1c22b456780fa187450a455d80fa082c3a5874f0c7e49f42d945338f52147cbf1407d80fa38c2275c05704aa4c8a240c5a30b36182221dc03329ad0eceb7d850f0a2a2c6a1d3cca70a262c3a1c6c0331a7d099e31d868e8357099c3d9418b8066013412180708243008c146407d9c6e0484212807d0c9206ac09084d703160e341d38d68871b0e3432481ab0242135c0c583b30d3213ac240843a89d7048403e841b1a9d12060a8841b1cc90ece0c5807d0c9206ac09084d709aa14cc1d387391cee05446ce43a79b36054473a418b8c9206ac09084d50ef21e043aa838d0992159c2b4856d159a02ac210841b1646062c39c951d2af6) (q (ReplayFast.packedGroup 6 0x439a6a7cfeb21a63d2c1288d4e9ad337bc71c82951b452d961a9836116c90d2e6ac87b90695324e1af836506b2324a6accd59195e0d6c6464d658f421d5a6acc36106a6326a6a7cfeb21a63d2c86385bd006635523dcc98305ba07cc0528a510f7121de88e82991fed0b8e43b82e29a933fac94590c49a8b37bc1498da29a871acc178420188d65d743038eb7040257c269fcff72516438269ccfe9251642c2699c7a1319134962dd85b721cd347601c8f889a33170c79c4cf181d233c2546c1e71519345e428952c9a23185c8de4d0f8d5e3142685c28d2f82179cbe14d0783a24b52532c6a514c9340e31285b299ff32fc12b4cfd8b9630ea67cc5ff125a1d241c74cf5aa4216644b04cf181ca040c5104cdf8b8a17249ab903a99bb0d3c3948a4e997f179c3f5412382a2048a65ec3a125a619b41e2863899770b5c1c74cb7857a095a658c7853001327607182210f15320e394872d1bc52ae61ce86990dc62ae2631c129005930de3be8c3698c31e849d84c458aa65b02100c6d508d60802620c469005d30ee4258652986f189437b4bf3813a28a25f5c72f2b8d2eee326863f0ded286600d8a18972747749e84b8b8d5a49e25c3c34f071d2e163d38edc93eb1dcc4fa4b838f561f424b9c62d12e52e063d588dc96ef242c11a4b29a996070c5944b31a5e6124a594d6070b421faa592c26f0e152c4602d823a93b3006c4ec48fd8f56487c47e87d095c31eac34c47f597921fd45ee4acf8f3e1f42560c663055622b41d087a71aa61a6255ec31d17752aee3ad823a954b401c801842b20092a0e5548a83063a2a9255cc7290b65276600889d894f34e7c37a85b294eb5f2c2914a6d85da5942324c649163232c42898cb48c93192428a8511197529a60f58a7e8d4f1eb43534a658d5a138a52dce712be1293e39685b293e327c479081551f05292e3568a478f1649e2522ccb716520c746414a419f7a454c25891488def1bdc37985b29467175436b83d88c3f187c34c4a2d84de0bd250fc62324d209bcae74a1d91fe0b1250cc023028d21960718864874f0e9c6554a158e9a1d4434c4a138cce290cad3828c941f252cb2049f39096194c4a589f2941b02ac4c14a0799ae5a3c5b94a058f4e09bc500cd530e1527fe4f8914c93ef27b43be82b88117022c05b49f3931a194a4f8c15b02a23f4a4f7c21d000e1abc187884b0b6527b636889eb8f3e1d5a4ecc01d1b2d275e2e09855120526fe28e93d0937b1df43b9870a930726f44c18b66937b0d841af8b7c8f03059c06487811d2926e64dc836106be2e2a3c0c66325ee4f043c09824937332e41b28b6890ef198cabe803d1b2e0e840b3982510ee05f451581090f7a0d2c3b98690936b2dec1af8cac936700fc17c49adb00e115a22ac57109661154bdd83cc934f051c0ed49a387420af42f3898d9aa61d224c1c365195d13f627e83ee92db16ec751493d809a17746a242e3807a015ca90808d0b420b8c1434915922a5f22492c9152b5918ce13795f0892b3aa438785d11aa50b8e0b3802d047a05f41718702891f0414016438188d6190c31d8c51001d0616235808b0cc24f043468051084e55d4ad685352e2e06149a1866309d658e40558671070212542478705129650cc61a838f0a46127431985671ff239e48714633924a3ff22b3c7390e7e435a24ac49520f241fc83d863320e912562b390e32246444c25084948acf159c2598495221a43cc88a86338ae213a462044958c1e12522b3d0dd21b215c462084e921bd12562e097430c65123e888907d1fee446488e90e1094e17245f9927287030614b16894b28660e3a112c0532be9088e3cf8113945e1d52028c051022a0e0424a8223044a027407280e9083601cc212948d00821b5c17a820f14b62cd451081090226076c6f187830c490896300948d041a52d4112856710f9088e24a8425047e0e042478051291a0104acf807900a61654210841b016e06248868ff312da0a64b68893d0446432a4b6c49d221a3fcc88490f70b8600dca6491cd0e7225b24bfcdcb126d16562248594850b0b8c142802c92f7472ca3e496da21e03e4267910492bf28a4285495792961d2224ac49500fe2d4ca1c848f00aa255a2ecc5d91539255ec688f9a870352341c08449015a165403f45df9b9614e21c0c425091e0144ad68381291a108420d8041015a218c36b8291022a137c2ef91812056460c4a4895e8bbf0a44b5982a1221a177c35a81112d8d251e3ba87850d1d177e843896d1fb640848178fe32002177c1dd85bf0e72251a1c0c41b084210941488051291a13542648957221a0e044b6d10f12bf00dc2e1821b0ffe234c4af909b2a1642624afc5c30e6a1ce48844381a05640948138fe5205e149c1c0495780a2523426a811512930a8417c4941803a5ac23eac0f91ad613a4a9f87d4923b1474488c109028d225e36b84de90cb52dc17a4863b1a2015403c48618dae5232406c037301d202e39c96a48bb3176461547ef959e43ca38ecff920fe0a548914495891e523424e95ad084a106c24a84d50992247224ac495047e1084a1c801f0fde16844a48425091e014c4ab90b70e3a54842ff94b11fbd1fbea4685cf0c121e9c13389288bb3113461844958836125421090b6892b125424780512b5a42cc85a904524061fec7f485178b8e4eaa24ad48d0dae) (ReplayFast.packedGroup 6 0x1a424c3c60717351a463d386910c663adc4c34a7994f21a625d9c7a71c992e6e0c280c317392b4e5698c26922f198c2f544ebae3e3c92052c09b014a00b2122d0e11cf23fda061c46b0f4e08fc061824509d61a3c32e89172c9a27a4b0a8c50922f08fc061824509d61e9c34791f52e725cac06186ef0f0113ae2ff860316a61bbc3d3839f0d121a0c42589172c9a02ac4f48cf909d6363248bc7a70dde0e7c42586832e72314435795bf2c25091623582448cbf1434a0087dc848b09143d386910cbe030c377839f0d1a212cb2689e9164909163d386910cbe030c377839f0d1a212c11f97391649030e06181852866308a061c46b0186191c69940c388d602ac0c28aeb0746030ca3c96650a1a0912061c23f122e4a6406149178f4e082cb3892f70cc65eccc2292bf233e24f468540c381560e8c0c28923030a1e9c48b80c295d70c8418d8aea972f30b4b348c3097230d7460b4b8786aa3082569d32b188d2836092812b0059249609c934e924730d41b18b4a922b308c1908af08187308c6018c0f1862030c61547dd95e230bc61847b98d5628fa3c0cb33062d1d6e01f973f02651c0e5cd8ad3063a2e5a343cc232dae30c2319c65d0cbe18ca1c0c21d046e0b8e003875a848b30d45788c23169605846164201991e0d645b44185830a191c1c0923b02ce061414882450d120b8c9e0964d09d6507c1008d590f721c0a275c6870b961a2494c85e70f0108061c082e3030a109486282450d12432c7f582010ce2036497b907112463d2c06c95c50fba411a171c185048a1a0c34385cb070248ec0b382e30c7602ac49e8b5e85c70b8c97b84eb030a1a241c08915083a0d2a48ac92503090d2e83890cb208e431c04390c8848b06141228a0d283e0d2c94c8381030a19c406c89151a9d28361228381040219c406c92f72e0628341a5c46b048a0e0491d816713ea4f04b26834a941b3fac7a58d4f0b7a00ccae2824b208d09161c0923b141a06141718425070200f41008671218a4abc7f582452e050b8e07580e907020614148941f05c64a62491c41d218e10ac8644245848a411a2d2c5a512462df42a38ce896df2f845ee8553168528ee3b3853a93f705d44184643892e128a18cc39f145600b40ed810d063115a62a98b72870315a44fd82010702082c9358994870306142b4863b0f4e190c1c04a3197a60c7c63849fb8ad21e9c0c286430c760804b9c838194021b241c049adb0561c424d3c13713f5003e3d3982b001e1744385497f95c62f3c18e8bb692eb2f3418e8bb292db040c09949678ef2269a48dc0ab071d030e10f80c28cb742c485a90bd213e42e41398fe88ad30d440c2862704020a4433880d90d12172c34386830ad24f04b26841d0156191c31d891712364d0c49e820d0416083c456965f13d20d3c38a8a31132a27744b38a3b258e087c32d4569830a1a0c34385cb04020a442b480ab0c76246cb9c893d9aa624b248dd435071d1f0e7f9904f048242da32dd04d209610ac81e4611a1c63d5c7fc87dd20a915a6323818588d6061434642af834e0aba2a1c543172111962328f448ab34c947eb424580761774122896c852f16f401982968497092c49e42af85ce2e1a14bc2511aa9061623582910bfe180cbd98185055e0a5c3c6865d0cc258e4ab8968b2e6a597c7fe962d00220074b8093c12e8a07e40f9869512ea258c414962724ae590c7c496ef1ffd0abe909846b2f66180c2ff829104020abc0478f65052e1dfc32e9575135a58b2157c18508d65ecc148867101b20a5cb1c8fef1fe23f84215896a81f700c407d418588d65ecc10080d90ad20614ae282af08360a5cb96855888cb0a4c7b442af830a11ac30185ff0f4e119493783ed2cbe0044157882912ea099c62842af830a1194ad6846b2f660804ae2856901b2156214bc46b240d06162b4861112fe0614909846b2f66180c2ff87a70522080433880d92ebe43cc14b90830d1e43549e0865d015602742159101083655d42ac853d055e1f0a0c2d2130f4e0a44100846b007a03a4072891b210638e48799059052e1a3c86a80872202023caba80ab030a1de4a198b350cb525fe23597b30c060a44100808d12c118462b4846b221915a623597b3040203642b487a7238a49bc00d80490022597c2ff83ed2b5a571414a86030f4e0a443478cf51e7a1974ba2903d12ea090c414968520e515a614a846b2f66180c2ff87a70522080490986110ad22dbc0478f6504160abc936897f0fa255d451f93c12c5a02ac29e89630d6a0d3a5b7c0d905220a54308856908364a647b28b6f05224a647b2970e8ad30a5430887a7052211ac33880d90d1e5eccb1c87ef1e7a25ac83b80330ad20934a584611a426180c2ff87a705220804235867101b2246cbaf868f2f661974b1c87ef207a25acb16861120ee023caba89ad8156061429e94330f87586c32dcbeb12c515668738c931eb510ae21584570ab2536a308d50d085626b2157c1f92579030e061865b055d021e308808708561f0ca864c938fba41625b7c295207a35b402682432d092d96310828896bf324c5b28b5f06b62dba6c6c39f0b661bdc35796529b13188434c4d8797925b5c5ee4d83a15e3fa414c90c092272f245ee8913177d35fe3d38e4d28ee1a2c3858d7b8cba09ba27ec07d09fa076a6b9c39d06721cdc17a4d6dac86))) (q (ReplayFast.packedGroup 6 0x4774166881e82e72fbc57286d70a266264658895917ea1bb48b4869917fa1eac5dc8bd12b3257f49e991dd07562f146508bf7059a21040b991e69ddf477443c836105d63c522f7ceef0e1e1ae436b86d10ada2fbc37687110f562f7434885ef15b214545e64eef8bea2f7456d81eb0a2a25445ef8bd70dda1e6436b91690e1a2f843d58bc91dbb0d8476e4c638262318a775c5dd2a010cb6375832c9dbf09945e14edda422211c46c8843118a18b433d88e50ae24f2a76ccf55049a3fda596c90b264517be9088843118a0d845968571288114168ce95cd2f3d140e28193d0875323943b583a88a0747448ce85030a0a17bcae64ed79ec6090c82f4ecf8722173438086fb2cc2182434c85e71a023cea33dc62d0cf53b2e9ee82352b8a08dc0a197c69d8b173cbac432d8dd20cb275ecd130b96194c30485e314293ae606496069d632b9c5728ae315ba2b6431681f10cae5b2a746cd131872360a743c62d2ad52f4e806913305324542529ca59087d087e5e9821e8a870f0c2a7854286633f3c19884b71f850cc67e78a530661377e2d48dde9c0b32bc65585451951313694f8758969b0e2475849b988964b9a3adc9b9187e30941b18b4c885f10bc1cf839b09b73e6c703442f989a01fc21780e92c261de40cd875b09ae136c02c807b0e1d3136217807f01d2584c3bc819b0eb6127402a803d00b203ac06192af2e7e487c2f986d731a231342408f9b21623fa482290b3216e430c47a803b109e48243da869b2a1a42e485a8535093531367cd8e87216110be03f80eb085e584c02c807b084a0154061803d255e2d4cc689747160f3e6c5838bde88ab3a3485f442f80fe03a421780eb23dd10be03f80e9243e01fc07496130ef20154061803d255e10bc22a84810e0a634419d4455ac2600f4957805531a23e6cb9d442f80fe03ac0619613138a03a43bc816900aa016406c803d255e5e7cc688f9b216238148598fa1216e42ec01c80ab074e286c85e857108aa33ac58f842f2dca31dc6264eb18ca25d9a756c167034e21b22acc55920b13a8e6e5853c9d3f19cc8914e998e062ee43168abc9d2b06940cf81da986f1e1461b46358ce618d2749c085021131c60168109821231c2746c67321813a1eba38e85a6be3fa2741c7a92ac53a063c4877b0e1534062e8884b0e96194a597cb2f1a011a465f8851515cd14de29b86909cff485cbd34e7b9fd652048624e778f3e1c2a73ad0bb216239ae25d8fa08c3f186c30f4e65aa6e2c62731ca59115536a643e95f089eb13d42de8da89cbf1f4455d4e5b8e9228540b346cd8d9a1d22159c7ab056539661cf86ef109539363b593729c931e7c5004e459aa645a2585c79f0eb10c6e190831b1615207e56d8bdd16862f8440f8bbe957b2af451843438686390e77d82e49c734b4c934875e9c6f1bbc5244aeb83b60aecc68470395d61c0a287c50f12e938c65f08bbf17ba23245a14d138b4216643044cbbacc21b546584c0d84de32c2584c5cd0c112c1e86090b70ce642fa287c6490ada2c24190831b0a1e2c1a575caeb181a0c7c5774b3785f232ec17a4b2f9a262cbc59b4d138a22344a711c5510a9e2df2487c449121d386e985838e9c333ea4261910e9c271df43b987089c131e14636c77f0d6e29625d8c1cb058d2c1656e8bb1063a2f2a565c55315952b5e56b835715cd0d1e3949503068d25d64ba8b0518da0c7c58c4e0186422c62568cad116f137e61b18c8c94db5b745364dedae9a37b487084bf223137de97490c29bdb12e425a90e28b3b16747c44de585725dd26efc59b0ca5248e4918c229bbb1a742954dd9893613726eaca590889374e52182c89b8f504c52a498583be046c2aa89849b871cc417140879aca52f486c90db2092437404390729b7f4a2c7f44dbba5163fda6dac45f124136ae85894bd1fd12eee5dd894b1429190e24e8642925b1e9c4964285841a0a122aec64d0ab910ee128843a9b4f0d7c99f40fb896203ea610c88f1d292ca615d8b28941f030c50747358b861cd25ded47f1c4529be2cc8e00949b1be453749818b52260251bc88f14991e964478a368e531ca46104409977a381a140c1e5240101ee03d80508307060c20440cd819a0a021b6c7a506d936763d19740865b365c1964d9b889e4bc24aec95d0095276e09f89da9b2f030c02542e3843a0b8a6c8c44f27591236258848c965b0d84596426d86be09b26c7c35d27c52926b1d8a4890ef21dc8674d559aaa3edc25291389acb3fbc7f88fd71fe6021c7f04b9b8186012c5cd4d55894212ec7dc4d4fa1c23eb4c51824486770bd419d82f89a770c54b1d8a2a9a671ecc42783d09a1f1e9c10786831a1d342eb1d8d3a9a0758942d94cf9a016520489d4cf5863a3202649ccb916560c746424c8f98f62c7c18e8caa98e304340ed48a196de2f744508bc892eb25d456f436b8bfe1e9c706836a977b001c1208da2960b0c8418d8b0496932d0c5f0836317912d063d3870a962b2d245a04a3194622c5255ecabd15cd2d265de836306aa2f1a5a0cb492eae2d02617d3c106990b7616e834698430b7c1a443a98f2e0ea260bca290a0d2fae242853a97a7073c1b18bb786aa326a5cdca3f1a05087e5e48c53043e31aa4c3cd8b1ac91a463c58836818702b4061446baf921794a0483ec830b49bcad6933a8187261c061818508d6) (q (ReplayFast.packedGroup 6 0x102e7f98f51049a42da203c0a7081505662d484071bb101ae03590bb02b21c3cc2986d730223d5488d82531a7d0566035883d1c5217b43a38cb102b241f47148ff705263af486741598b9608340ac45ed8bea01ac85d883d223a1af42e78ed91fee21dcb8a8299041a023402284211a26106c4b086092aa2354c72284430bce0d9c6858eb1177225fc55e897316090fb6a0483ed2aee17b418b456d8cda15b241ec06b0186012c35e883d0f4e0dac32e8425193d20f67fb90bb1db23d54338911b1ca21ff43db85fb22351af603590e121763b646dd459d97ba2e945df8be1107a2d0a2b6c0d50595143e09784e489e32b8c53e8ac315ce505c56e43a98bce60520b9ce85216105c66c194b12aa20234a96985880d70ea436b806b09e201ac061804b07521b543648a3f0dae05cc3d385ff0df60dac287856d02e252d46b441718df61b5436486d70e6e0c7c6e5962d2e2257b443c815b233a05c456d456d80d61e9c1d486d70df6030c025836b0daa05cc364850f0bfe28fc4a883910e6e0c7c6e5962d2e221ac4176815b049a167458c450f90960e440cf43a980d61c3c3d3870d0dda25443748cb131321f442ff895902e615b428787a702e21ebc55d83a906ce0074afb456d80d61c3c3d3870d0dda25443748cb131321f4406186030bfe25640b981711576573411b801b00b630843b284e508425eca0d2cff9049a3d5a0b9c06b02e61b5c0d284f19d521bb4a28856c834b01ac061804b02e6381c3d386fb06d6212c18f94b0833f2b6c5ee851517ad05ce03587a70186012c4ac870f313232c438685ff06d61f4437486ed12a2067c17c82f1020a0b94b85823702e60a0c278419f834a01ac38787a70e1a1bb44a886e9196262643e889590d7a0bd4b8587a70fa2067c55d46bd92a217fc3d3970b07532aec00883a9033a068c4854465802a56c20d2c06b0f4e1c343768951196262643e8895908ca069417c44658f4e1c343748cb131321f44387895908ca0bd40cf97bd2e15067e00e819f06e20b92232c7a70fa20696097819fae1605ce0619443157504c600d8187121501ae232806b02e605c40d286c90b9a04c40cf816702e60e442f385b3063e58b20d2c06b02e605c40cf82f119626264098806b034a58b40468d13051a0b5c7cd419f80d605cc0b885e7161205cc0358171313232c40cf81a58f5650f43e88ae0833f32c40b9806b02e2179c105813107222cbc17a86bd034a067c4858b2d047655f416c80b100591af665898992f4a0e3c59b86bd30b2604a597ccb1313205c42f3820b0086069c1d481292f4a344c597808d2a4200b4a098f9a965f5c440ad824d0c223ff2570d7bd16a6510a4f8c15b02aa3c4a275c31f04dd05c60b884ea91fb173c294421184223cba324d65324d9084612682471fb904c62e5821102e60e443a3813080d71194324806b1b051d1e2e686fb0e021b4461d421182ce05666898e45187101ae232815900d605cc1c88b2f078a0234b858f491f423fa4b798031042217f46b982f5218652b48ca848d217252dc56788fd061a3a5459b46bd9cbe1af4bde431f8c3a188439b415988ca0c7c0ac8d828d8727b43be916882b30bb41738159216237dc8618fe90d3b377484f415982b205cc2e784210a521a72308cb210c5a2c8a18fc611063e059c2e5863f1c8918460b9839105da04c66588ebc80d705cca28925d00d60bb44f8406b8d8617d40ac85150a2607ac0b98391313232c4035956919a633643ca8edd0dda2b84652406b8d863a340b981590a261b0c324874700d62e0c376812f2b82169409882e723ba2cbc106808d0102582406c919d0c212e0e671862d19c12cbe32494b093e319246c14747b1321b0c0ac81730722011c2e785f50a2607ac30488290bca1f1c26887910f5621fc6538ce31dba3382361c64922d21b4483646bd8f562cda324c649063d1a7691085711dae4032324c5cb22d21bac30445ef8206589a0acc15908cb51440b943ab9eb609347fe43a990a204cc00e8e37047505660ac8b1e863f344c61c41598d7a05cc1c885ef1a2655ac61c8ceb0c5a0564190815b063e119476783aa82b317bc35e956b19d618b46898c390bea05cc32486ed1d9e33ac316870d0f563d9c8aa815919d6335c65584b506c20ea2324d53d19ad0eae376989919621c341d587ab198231bc31691dd05ae27c41738c9106b63da2232c31f02b60c84361864913e250f4428869d05da3cc479d84652de617f234ed899196219243d587d10d391b0e597862d1a1a144468a46bda2d21bac3be86d10c12172cbd2469d9902144464345ef82e61b5cc4c8cb10d7a17bc190831f0d3a1b5cc4c8cb10bde0c8418f83ab02b6344c61c862d1eb517be6758d13187217bc3618fbe8bdf1b5c6898c390e8e1b0c035cf67201e01ac10885ee8e8f173c30485e71e761b0e3168cec8d7b1b5cc4c91690f3e1bac36c86088d3b33045c18c888d231b0c2c686bc8bdf455424e913f0bde482442a869d118644bc36182e7226a1cf45e945ef9ece4554ac7913e8757330c5c18c8a82e717bc5ee8173178a1c3c35c86d70da215b434886ed0c5a1c443d58bcd15be2b642a783ab06c21d1a5e6c6d10dae1a4428a815b02aa25d47778bcc978b2b6c2f78bdd02e6344c28a895117ae1bb436b91690e1a2f8461c87ab0c5a27c47cd812f2bfa) (ReplayFast.packedGroup 6 0x5c2196c0c3009635fa0b8c171065a0c4c3d386ef0e161aacc6881d10e2207040e49409073e030c02584f11cb217440078a3f0b6611e422e84fc89e31e9c377870b0d561c44061804b1b821b4c291432d82e2030c0258d7f0c960cb40b8825f1f3642fc8588f49208a4184775432d8f4e05c4061804b0c6635fc12f874307361ebc1b38a1d09e20cb43854715893a49e47e045ed87ee1d7a278c5ed06ce0dfca1e80c3009618cc35c86d50dae16bc93587150c2a20f4502847909e21db61f4852289e30d9c1bf835109e21db43dc8a9527fe2ea45a38bc30236155449c47b9974e2f0413287b8903f46f452980d307e51fd657c8c15185119166578b23063a31fa31ecaf7184e0c7460944dbac3e2bc21a4c6eb15850c6e5a5835d183105c60b898d1073e17fca0487a706361bbc3868523027a0c4c30180c300960b6c51f87d11b96136c1a482e714c9136e0a080a314610d260b8839f063650243d386ef0e1a148c061804b06260b6c6288e590c0628fc3e886210ec20b5c303874312e20be4b16812f10790c6e2ff86070f4e030c0258705063601ac34186a50c8905c60b8839b0c0e136a0b8c81f0c0e3e6c0b84247a1ae435439c90d08367411c1238f4a82e3207c0b8860708921d0c0d9835112e21fd20d9c1710c0e1a2418d86ff0186012c3428639125a1c1453d4171903e05c42ff80c3009606cc31e82a71a1e09bc17841b38c0e1a0c30185ff0f4e030c02585ed0dfe1c1431c892d0e92212c53d838f1a1e069c17a41718c06030c02587a70d1e28fc32e860706361c14bd991c52ebe207c1a494e902e206cc4b08351070e25c47cd893511412586382834929d205c405a8f9b043f411410f90ae82e305c44b88a7c86930b7cad3834906de0bc21a4d63912c20dcc1a4481f8c0617fc30387a70186012c3d79877243a50f44a283670bda070c37f91c112ea1a1434c8dcb16ca1a24303874312e220f440f94b092eb1e9c90e81c32382181cc3b87af06ce2514a1e8743150a1a0c4ba481f975e207c2d282fd20a925d63d7836723824de44a280c3083a25c48de883d126a1db4884897520f12a16061868f238a59b44b0c97112c229f649a896a94f7350c1b54a658a3a29949fe4a31816629221e6c84f079925fea5a8d892aa125d64ba85531dbe2ea24bacb3d04ca2cfa4b0cba1151e2e7c59d941717451db61bf83670ed924e61328d8e90f30784542487783de079453d47b9974e2fb4549986117c51db65d68bc7152e2fa4c338bfa8e87095c3a1850d0c9625823a1c50d04ae0c6a318c3eb00590c6e18d94771d510c6e18d86118f5a119c2bf45738d5a124a29bc27d2d850c6e061804b00d62ecc18d821d0f72001c342861109d61bec1d482a905d24b14683965286d70bc4a7d82f8863701ac29b86312dd60c6c03598770186012c1b5865d0f4e62643e88f9a86371e9c061804b06d61974347844930ee38a45d986b90df61b5c36884eb0e6e24b438a831b06260ba4154431b863625fc4ba87950a9e15cc45888c50e8602d458a453780d60a443b687b9084221dc29b47b98c06030c0258bb30f4e5ecc4a3868f24da594c3dc870c90ef1db430180c300962ecc03588770d0a21e4308c7a70186012cc4c870d0fa23834308823690f3087400385fd0dae0ea41d98879055121de061804b17661e9cbd9868f1d9621dc1d9491588ba49ba43bc65d12511db685d86318f4e25c44a886ed0e1a1b5c0cf427f811e09fc312461184f60ea2226caaf19ae113466343b3876639922c3c5cf292516061f9876d00ba60da193c60d1add0b26bb7876c842f18c410b4171b0461c0c7a44131803a04c2035c06b02e251445ce406b864e01ac1da858108d20b222c0c06b0f52344c1da8171005e161c025982303822cdc7a4432780d6030c1da82c982e2608c7a48915173905c6164842302e10b26c06806a82e301ac0b88e83076a3e6c3d4983d0d16514443b94b1165e2c1c0468b0881ff0c9c07f821882e301ac49c861100d60b24a3586eb0c12167c6898581076a1ea4234858303822cdc0b842c98c22173430485e7059216044b8835100d60ed4a33846908b61b5c68b815715ca2b6453e977115b90b2603583b51b060b24a3586ef1f350b2630885cd0c12179c3088d13197601ac3d4962d011a0a2c16489f18386160a308c58108ce01aa18dca3106362af22c0c06b076a1ea40178581009607044f88d13166e43046c197ff0c22055c17682e715d52cde7cd86ef31a251ac2f3826e93e31a3c2ff8d7b196121dea2888771b062ee43618abd0c5a3d6c86a815b06c22b620abd25d13e2055a597d25d15b52c26234952c960b18b466d4af597be18b45f045018a02291a1f6d7c907d92bae6fb90c3213e42c4ace8f48926b24d45ee4ae78cc2030c9ed845d2ff52b86b938d8689d708342754ac38efa1ba45cd4973a5aa4c8a235d8992f4901ae0358b9d08d65bfc4b0c46b00d61c3c35ec6d7172d17b635e85ec907b2e8459d8ba317324d1c14046bd88d601ac3878ea90dae1bb457a465fae463c922f6c06b0186608c7aa446b88d601ac2f68b9c82af42ec0ab8fac8bdb3b6485d4537a01652f489d45058a6e076a235c06b173a25c40358b970dae1f74376870d0f4e344c3d589590bce3b2c28286090cbe11acafe81450b9e4b4c9f7828d012a2bac22f850f03fd)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa841b54ddda1623fa485e90c3097e52026ecc51f005d20c60ff88309ba701fc0354dc38b9626326e0c5e5301536ee25388f49b1f121476485830efa57ca6c6c03329a52b4ea668ad3047936266198a9d08a230c26c3d28b21d13136663844f155d0bde62682f69adf06fc29f43e987d214221cbc397072631aa476ccd9194a331c4768aae9ad32f845eb854917b5356639c86911bea46fa664d50f19913556310828a98ef2b241b18b0e93d7059caa68e13051e27aa5b5c08d27752d865b58b60988732b45bd8ce713c633ba614cf851e850336066802c8e7b310c2a68c468acf1cf42b3912a9723448c39d912496072e44614413b98ee2c6c09d8b02926f278449b87548eaf1ddc3bf87569a8735547dd4a318bd20fca4b0ca31049a258268ac66704dd09c630782709a1b47fc24b82f49a0f55648ee4cff99fe0982681d5f905f1337e66f901c9a03082c031802c96bb154c5ae4cf7a57656ec52c4b6d99da5b5c6574b61ad1a2db257acaf517392b8601a9506927349acb698ae086b7073c857431b863624e45be835b16c10c6e18d8c34990f0e0ca3642cba7a20b2c2b6968a812f043c04b44ed8efa1dcc6804097812e14d42764a6994d22f72146d46f24d20a34395853896272d3c6434a6997b6151c5a149d193a229a2555c9d11626079c5554cc3a6be3ff25d0cba30aa62e8243cc1df10f1311613e82a8962727445348b12983b3114b444b5196a2311c1ae8c1c994343746509106898f131c7f685bd21c912260118489182d330611493f494d307bc5344cbba1c64d7c7fc4cb3897e129c88b42c5a5aa2c4416240d78112035a563d565158d328625d8fa8993f157c2b1856519ed32768858ff3049e42da648d113095a44925a0cd531681284e3bf853e80e31f14005807093df24fc5094343841a27ba198c50d0661025604a83429917223c6e9487b9b2e21ea10fc7a9043d14de396853699131e5cbda4b2983962ca25d9c5a7176529be4478a6e857f187415f448f841e123a51ac04b018628d24cfc04b0186267a4f9c0c313e52c960148c9c943f083450f49a38416268a4fcc9f9293d003e007868c94271bbc59249ef942659f21dfc449077d1f5625287d4934f083c4f7467d897619f24bac31d134d150e776854312e9321e6238c430a9a2d42640ca5308820b840674c4991861a4260fc0b52c4d2d8e6249347183d2cfe2668b3e86a70d4c5b14c71ac6e5902637cff318a34a2c86e4c21aeea377c610412dab5e0744a154127825a049c0164c158c2e30e2609c6191f2a4de2090c1210d3121de0f5887697fb1e8c83442bf857e581a53bc5a30de6594a4c4c98914860b1a49ec775127928c65188f6c8def1bdc53b4bfb85ca033411e4b99887e11043bb8b9883af075c3c691bc97ef46f4220866907e52fd635a811117d92ce659c910497e3089403c4b7596f22dd42898ac897df38648844b45888657145a24bed819e29648de4be995122dec2278b7097a7444c7d784b1224929561158a54979b443c88484a922092f1e0d1819d0ef1141627d84f90a092f168ab935f20292f0e067844497833fe4a4090e28ecf2a4c53e4487890e13822a0c7670a812ee6428969f182d2ede01680cf2ff12ebe3d294cc975b12fc9af4ba99f1239e47d14ba7826208e25cac4dd172a126a5cfc7a926391e9696987a481a35e4406880d507dd1e963d297c90b2e57525cdc51b27f92e660e18584972b5ab42724b8f93120b0a4fdc12b13f52e2686f90e90952438a1aac3551e952e0e01a80391e212dfe106822d057a26325bbc04f0bb6139c1f24b65a97a43a215dc21d000e083415d822b04f231c25a3d3d123a253325a2c441087e034cb8e4b3f89ee125a59ec89d21b12cee7ff889d21d11e9696997c90f4a59fc1614b37a1a63d2c8628eeb208d2cbe10e800696133fcc88582511ea129f67fc889d21c50ca67fc912104a23d5a0e7c1cf14fa37e4194835d039d2c1e6568cef06c62dea575ccef19da112c6684ae595222f7c2288bdc957b2af434c40cf819e3d7a56ed4950d212b4e02d844495871dd4c664abd85c619ba54bca2f0eb12a2e5c48b69151623b45bf46b18e461ac2542cab719de113c6684a799b8608e24b0ca7912c22a12549ccdb16e6153466a4a8f8d5a49ea542d019203d29f65db8cae94f340e4818901a94633e047b584a91edd287658c8bd700da2aba1a3cee32d7a0d1a502c17b0a7525d65ca8549171d009e20a802691a300444684961897e129c819493d8efa1e143c48a78925f08dc1718725043a001c11b823516ee0b8c00d801d125d24e61ac836519350d16061804b0c665d6a090c621068a0484415492381862d145498bed17e24e1c5e048df92262e722a0cdcb0a81228656988a119860d945b648a186c20d7c5ca483d83de50523dcca2f0ead1ebe2a895188123024446f46a790364f6a10fc6ed27c905c60b8821f0186012c31986a68e8735646118c1906ae30d227ec983124513c65b48cb30a9a32e210fc25702e213c410f85ff076a172c34187ad0186012c76386470c9618ec035893d0e0a0e3c50e8d8d0e062d7c7058a7b0c71087e0b884f10bfe0ed42e586830f5a030c0258ec70c8e192c31d893d143a0e3c6c6821e89e305c423381710f5a181c27e85ff0c0613c47cd80c30096099c4a38d0289fb25c469c44f1876a) (ReplayFast.packedGroup 6 0x2fdc10485210086022c26b8427009618fc147864d0f3e613415788c1157a14a47cc822910610abe097812709ae4f6c04785210a3a0224a218bf7155a567c26c84cd244212741804127882e147429082090b56112426c84d7099a127428685d70e0e1bfc21189592b66049c157812f28850abe2fa804b0412010c51d949f088e1d7c32a877f2a9e1994b1c873d039207040808147005a0284b538de3165a1674c2d897114360abc16b962d0ae91cf6aa7877f009608243b280a1103607fc2ce823f1bc61adc17382df159915d65a58575169e1cf22bacb4b178a2d449fd8b630ae91676b8e89712f560d9c2ce8b4b17422f02093c04b0412070c0e8808901a6049a4acc2090846012c30385ff0d0a180c0b88ab90226177c4bf895903860744044805b024f049c353495984120b1c53c801b00be1d922ebc51d0a4208242d584d909ae010c097808b01024f6ca2184230112175c4de8a972f4a4f44518895924d609743d582e7166e0d3458a4a97809657c44de84470c4a2d04ad94959a7a228c418987ab1061214630387070c022a5c4fb456790a24f6a123c2470ace2e42188c141062110ee642831d19710e463d3870c84130e4470782090812368c71e8bad1c590e46104895910223a02195c42f02e108261958209000e10bc6d18e331a5e177421d432b8e0a38a4104839f05d6001c19583911c0e380c69782fd02b62b52195c42f04133b6476b94b5047e0bac17681670c0209bc3058da3000e381c6f78e031c160cac17e8d4504113b66b0280069d9f010c0998941010a3b3a76bd49b1c1e08fc148889d1b453b3e07480e50bde2cbe5978c6c99fb02ac01f807900ae20446364bd1ad622f3e02b8c6c9797565c84f478d8f1a1ddc3c2868319f91d1e06487469433286426084bb223128667d684b31f5d27ee0689428857f10fc15f844093ef1c1c37f8cfc937345fc7bc902b120a458a4b3c0c313722b62225c9fb12d90606084882b0302259a1c2c65708960e124dccbd1179e2f2c0f589b8930f0b6c53b4091943202424b1c69b2a551f960b386d1130d1ee63dc89f68a9704e40ef854b12c6046c3f24e5fa4b660f472f4ecba7a250a45694ec98c0e192c75ec0c31ba53ac659285e712e13a4e2ea84d53021312662488549d1b05145d74123849a048a742c24d3081063625b818d02393a0e266927a9ccb171c019824d0431115ebf284569c8b012c01f894117853886042976c9c3300fc8a54df984aa10ba23bc08500fd01ee23b807a936726cc03c43278ce60c9a3dcc1670f3e180430287b885cb00b411782e49bef1dd4c4b4c919b165da210bc5c3042d2cd6648838b16691f6e01e80eb0fb532ce3aa83ed0e421c7c6f14c9188464dea453c8a707a12e265c48cb3192131b612c842e87db26f43aa42d187da0b4259ac6d10eb92c9611f842f28a12b3eaca846e959b0c6c2d28bc48a0314040ed49f98ba2172c38749ef807e2796217953904b12776130806a93771d74be297a488c311848e24975814228aa4b1c16d25b91b3610e800704161b324afd6cb194922f645e8aa692bb09549fa494d990627ba4a1cacf0e3e1c846f1802a924f10bc7aa491b885e01aa441c23902e11e0e675951919591d1e21780ee8e8362b49c44085885e01cc0428051291a117c065841b17ee248428e85b18dae32c22d6d6c913c914d6151951487c7030c656408581d602121a0c0c319d509a6061966b14220c74b6f80c32cd60c7463d408584d21bec38280ab01d203942178e8900ea1b5c04285ef1d5a2ee41d98e28810b09a436b86c90da202ac07480e5085e2d4c11080850f161264056847f0563220c0b34085885e088413487010df61804042802904de187c4258426810b10bc300808504d21c1449d82b1085e0884072860504aa09a43648c8b0da203a40428b5300e601d4061831305de051c4b3881b005a5a8439b80ad0682246a158c42f041e11fa134c0ab010a56b42178e890562027413442b1856203a4072842f047e38842f7849d06773fcc9af90dc860345048878ff321ba0f8c88242b1885e01cc03a80c3013a09a44fe8c6319e2038c4ac81d70a4509a607480e5044209a20ebc6ed12bd0216217860500e601d406580e9010a1c1437d81d7004600a45928c1708a600a406586c91ba9075e217847f010a1c14217860516a61804744823f018608342d685b102ce5fac17686d10dae02ac0568747071e0ac4493871d1bee26ec4ae95611285021621780730f0602143c681d70442256445587411d5a14742294085815a02ac1808e89085e2d4c3c1807500e618040748b35005a09540428313019608fc032833b17ee14744a6433b815a02ac2868167166a032c201841d067622ac31c95c303b60d040c3433b82ce0d442d8820d0efe258caa7834f0676589c24e8df7159a27744ba8a0a860310bc5a986010f06021403a807301d22cd401681670b62032c744823f19626264455892108a65304386879f18da5e844fc8e950a6a107424c849d060237de106871d178131b6106850703920d3c0558167015a0e3a042c0e9041e02145108b35aff6576c658478381d2032c749842f019601cc0748023164a01d43028029166a22aca608921085e01cc06580e9004600a45928c6d0f061adc6fb4c6d885e008c0148cf105e92cd63c28b3518d937de2028de29beb)) (q (ReplayFast.packedGroup 6 0xa5c03786750ce61efc46787b51a424404727841b1ad906ae0729711073e032410295c50fde013c1dd80e7041625ac0c29687018603647fe8fe10ce616dc103842b1fe2106c0538d6d14a200d44818c5d01e206ac427420581ca5c44073896b030a5a1c1cf962d018603649358559040a1774026839d1ffa3f84b4286730b6e36dc3078d6d1342267c12588c7008a1fdc52880311f120b9c0838fe70d463fd21cec0d90b7a5bd20c2c007073e0394b8880e712d6032c06481c3039603645968559009a0e740c287ef08363594019824300de1efc3da950d20ee0a54880439d800e0394b88839f0192070c0e58b2d018e032c06c8d6d12e249bcb76839c873f039413080a701ca5c4406380cb01b20e7c6b6841b0b9e095c00380c9018a070c0e5820b197e30dc52e439f847e0e74027926f0fdd0e76b4287c10b923ff21cdc9d31002230c26187390d210a2640088c312c50926a49859b2b1108869de8952841313442c341cd8b8e01c20e2c289150e2b1a003ce07038a38cc0e68e3d04121e243bd870d102235d40038da30812171c28b87fb1002209446189631c4a52e468f8e02839b07147198209000e0e741cf839b0e0a38a420481cd00f634bc0ad8ad515b21b4417e8ad71c060ba470541cd838a38cc1048007043a218412b41c5800e08741ce81c5039a0e6c2fa82490442380c5978b4f05d2096470581a90da22c525a7c5f50442380c5978d752972389471e85b912c623c440289d31b452cbe1758e8084430824110949b0bea3a02110c00705fa2cbc6ba8221000d2cbe2fa8b2e844309242fa821d073e097c69a8d2e841308241104b41928204ca59bc6a92b1119262f3864894ef082c51f866314ee245a573c4f727712b360428078957b094c6ad4aab819e110249ec93d182d1ece1dc804f1a650f363d983cc952f16fc6ac49f193e2322a517ca2f1f1e00c47954a7f98fa0cbc64c4a798dda1f7215bc659056d01c601b8517294e01c44014a65849a529a507c20919e11256764849493f31d1c95e45f38da217ca2cfc93f0b3d122600a84888de71bccb5345ab841216aa3c7c2090f1d27a66aa933093a31e8c4f041eb8a9e07aa230c7ad08c11bd6020939087d31bd41f442dd8a36363a0bec17d05b921e6555856f13a104360f28878812b043404a407b810a01ea09fc0c3027d268e02180b711d7068410488ea93132994272493980362fea40fca59103d05662098158867f0cfc6b94863810a218a47fc20f1901223e4368bb88b0317942c0487b911e2622426c20f17e91a9e10486a685931794164478b946a4d9c9b284032aba21ec677877f140a05fc675878b0f2a1d4423884850ede2ad4670844703de0f6c9db8b208f1711240558aad26ca100c3bf817f2d5e1dbe05880ce8ea3100c6da46338d9e5e922f9c3890f71167e3778a5c88ff22c43f4819487e3012c3038632874317d413041eb83d61454c4a42d1818624d2144c1df03c2078c53f416589523c7209fc165027e1934168413f854a04fc03582892a2a186410683a126f2304c16f85b32f2e27721d0c619054a04fc035951529662dfcc6242898c320a94a59820d07425454507874d0ea22eec1b982892a3623fc00d847f15750e86152813f0b962772168c2a5027e27e4a8a4165827e0b44042870e827f3a2421183f10c9a507c1f882d10ca2083405583a1019260940468425027e11fc912850d083a110c2cf8165090224e22cfc20d0c32354cc128725283e0e8416882bd142a2c2a23fc61904c2095c2e589a2827f10bc0748a67144233c40ed813f0f1637c21f8c2a50c3230e4a8a85d307e211fa285c76f085d11fe89090e31ff2393c01d8859100a544c85e43f1b04a02ac2d2841d26150b462e882a50da254520b2c0c91915058e52c892082bb142c0568a79018659ac04280650dda0b442178b531d6e08fc03a8a1104d22fcc0ae81650a12143485f90b1152e42cc2dd8845294a1f84466816310ae60c20b2c42f00e602140618de507e1057613480c3142259ac0f490bf2162430454b8673108a31f42fd87e1026e23340b2815d10ae2132168c42f14f2051416886ed062a04444f4847e8a172b342f983d90b2e566c2cf9491008229e404286ed137a142c55e83152812341c08892af27da288255eca790dda02142f994910e1e2b341ec85972b36142caf88041085e31b4039823d01562af49804acd8be60f642cf804117e629e22f9c08514f201042178eb717e617ccbe48c6c957b452c39e4a7994f22d4c13486ef127e10bc03a809d14b92ae611f842e94f3030c5a98a11010a0194061966b03d2332453c931f0fc2211454bd8cb242233aa53cc50d2a960eca517c033006e3c6a4a8c951220d26e658f8a8108a22c824b9ccab08a232b24acd011052a422a418c669087e17942f88c6c82ef05dc12f4765a7ea17c4a14473d85ea6164a5b45d7945e18e22cec25302b649d22bac15b049a36322b6c63900d50b2e28f979e855f4d7c7f9418383a20c545884127a7a215b4bc482ca81171484097812709ae4f6c047842701162b9c02184cd03060224a2180812b3e191c26b849d055e0c063038260855f05c44b985a513720ca449a408b825e049c26b93db011e109c10484cd03060224a21849d0a421474acf8bf7155a022c4fb85a51371022e0979443024e4f6c047851d0112) (q (ReplayFast.packedGroup 6 0x1c5234837800e3a52415c00712ad187e003861e9047001c72d481b800e343a40ac00714291fce0038cbe8fd7001c55d47c7800e26323e0c00712151eb600389f285ab001c16a407d800e01f22f4c0070bd116be00385ae8f13001c4254787800e20da31cc0070c711dee003882a8ef3001cc024771800e206a356c0070d591a9600386a48ec3001c3f94749800e1faa39fc0070f8d1abe00386ae8e6f001c3c346db800e1de2350c0070ec11a7e00387488d33001c39b4103800e040a346c0070d31076e00381da8ceb001c525466788a25b5a2fed40f090a4d622a1c007033628340d0807c833f067c130428b841a0a2c116826e833f001c0cf820d0a85067e0cf870500d5067e00382a12f56067c18f94e90e02083413785e71d621f1c9d0872f1ad23e6c85e419f816a067a15ec0070579067e13d8277000e067c4b882bd857a17f20cfc7010e0a173435c820d0d9209bc2f389f1033e38c22a1c31f0d92378a1e1c543288a0f0c68485531a09197e8b5928b206d135626a93768c5f2abc66c8c9519aa253c62b455d800e15722b6cb5f0ad917de201875e8bbb07a49d1456d96962e1c58145598cce30322abca4326011186003856c826700fc099444d941e10ba009c01300460e72218c0c30cda568c65b808504b10eee388860512510e7652a8bbc86b315f427243558a3a341a199c79f0d9e0a6e3768a02852f0dbc1ce41f5a50e1d947b241af853606bc3258c2d0c8e336c0fa8f57052e2dcc549855306ca335c7a5841d27be386a14bcf57018607d47a8937519ae11342b885450cc23d5466a96af08064c6c50293d501a652844fa41af884a3d340d7885b109e23d479241af83ea06bc20e8f4f1eae336c14b80ab027e2dcca388f3c852f07d420e8f4f19b23d445578c4d052e110ca6d941f1e790a6e0fa81af19b63d447ad833319b218b414d8c2d19ae02b405a8c4d1eae557454943338ce23d6c79285c303ea1a34bce8f4d11ea214c46983bb1e7a02344a3975f0cbe0a441998cd708c2273421389e928e50cce0fa80c31ea215bc22687a723890a6e228862d155e02b461641f58536336c0fa833319ae154c7ab433388463d6c0fa829b19b61124234846708b62abc66c8cc703c2481431691a7185a211c9c4975519490a6e00384490e6607d421181891eb60a6c2b7846908ce116c3d18aaf19b2331c7ab81e1240a1f2443984211b363d34a71885510a622a446985572b1a149429382911ea61194c1f954f106d0a6e2118f5b03ea06243998cd703ca108420b8f4d23ca3d3c7ab83cb140e214cba9930b11a605a464a958d06b20ccc7a541af9ea206bc5b98b35015610c20d7cf510a924d8c5578355035e0a6a1aad46503fa32949b18aaf1ea206bc66c879b0ab251841c4835519291566616835f1e964c841b980bf27de315a2a4c0070312335c21880c3015a4f04b26970d185a4c54ab38cd5140e07e40b693bf194910c666b8aaf089a114466c86470f424712199c35108463d6c20b8f4f0c1a10848f28f4d29c6214c46986370c5e215446184491e4a5c4439a84311e8e0ce464a8333107620d43e7884101ba4c14557845996a63292218cf2519b610c43688f5c83eb108c5b984491eb61164234846708b62cd45578cd9198e3d5c66d8b190c5a03043c9873f03ce30b407081f5234e3294423919888b33d5c66b8b7308b2151466d85491eb615641c58f4a8ab30a647924549816a30b222ccb7308b2156c21088a91e9a479491c44599eb61cfc7a5845919b218b41c38c2c88b3335c22480c308ba2abc66381ef240a469c423941927323292216c3f30b4e00b2215c403088d102600385cb0e021bec300884b1ce230ea1fac4a126bd0afea148f65057d0ef69e889db1a010eee14a8d50873f0c740f483a318f231d41cf8849116e4f1463d8b3518fe152476d862d1d8e574a1cfc31d03d20e8ca0c8c8918f62cd4322439d82ce1bbc9d098732cea08c436a86c9149d06be3d684490c8e06bcb27868e835f1eb46cb86db035d0a6e6638297889e3362143c66105926192142c75108063902125ca572be106ae28e887e830b08ac5c740c781863f7a062c0c303560a440c28eb901ca344c12b8291030a074459492c501920a440c28eb9018a2ca414380c7014e0a120d5c291030a3ae42d080c901ca039c06281c3039606ac7f98ffd1ff619cc2db8297306a0e740728f251ff6031c06280d91fae092c0538031091e3e2214bc0c50192031c148829704c6032c0618351073e0a6c12d8815175629cc5f341ab840a080c06280c901ca031c1488185052e3ae43058f65050e098c07389c50196030c06c81ab1a5a3d6c7ac8f511e9e0a6433983bd1e960ce41cf8f4704b63cd45d58be70bba17dc9cb842d118e233446588230fee220446986a10d3e116431787950ee108162e185bd224d06ae14881851d72168407280e7038608141dd81ab009a0e7482c41ab835608121ddc29101ca039c06c83bb073e5bd482743bb8ce6031406480c705220a5c061839f04b62f7a1cfceb90b42070c1cec26113f1081606280c901ca031c1488185052e3ae42d082870196449c14c90d306720814027804d21e2415c1fa91dd16510a5e11f8dfd24d5081606c91fa83570364b82418581ca032407380d912d65c441cf81852d0e0814ae287ef009e06ac01982510b7a) (ReplayFast.packedGroup 6 0x3b42231ce651cd9074e0e98097006a118c71f85c5138a0ce420b83d110b2201473286231e1617bc76846239c7e0ce43118e7288c70ce471f8dcd0c4637420e9c9c5067238fc75584631d49025e4e283391c7e074c7558ea5012e118ebf7835f882e3a4204bc1d31a823a9404b8e3f096a130c2548ea11b02118c74e41d3812e38fc0e984bf095a0d7c2a48d611de6118ea038e1908b3015402988ea83a7271419c81d31e16373401d85ef0e8d074e19c8e3f03a600e43118d67067238fc01c8623012e11647868df91bd600f42318ec30daa0fba231c0972721116601e8e3f0072188c19c845927223b0a0e9c09708c61f1c0e9803b0f0d074e4e283391c7e188c22c8d991ace074c76147c7867238fc7868dcf0076188a231c09708c61e1e19c8e3f1ba235c46948a71280e349c45280591b3e1ed41f78db888c7271419c8e3f0076188c6cc8d6729f237e42d580591bd60a447618e8f2a620fba04bc097138a03ac69840979c2238fc04b8463006a271471f85ef0c461d1e20b8ed08c47171431146d5a3d6475a366c4171a99188e4538a708a6715942b1855f0a32225444c87b510aa14ca2f7d4e72fed155e2b2855f193e121467943ef8aca158caec4097867238ea03ec4f7086a0fbc64f80970afa01f22a4c4b9303115062b2856310d2216c42e884f0a6754cc1f04463897e38ba22cd581089747aca62443b887634a41298dce8877093c1268d62873f147c97e435f897e13146c943398846271218cc5650ac65f9a14fc8672fed0a76310863885170a3c15c426396460c84657421f95860ae20f8c1ed2f0903be22d931c8123378c92d402187025d1a003c0ad000e00845eb4073818a03ba010c0c319b2116403980911c020082048c1f103d22c9a010c0c308b25b9442388d900e630b462b8cd701225c3466383b70cae008428683b32aae17d437696f919b5024666b96e510862314336809119b619b46da92d3027e49a40cfc72506e627b2048c361285a1d4466a4073985a11640038c571c0203240398091033e07a458c419f9632067c2348dd8833f5b944218817108a1f841d18cd3198e195c0cf931f00ca11a49b195a119b61d6c316829f04a223920cfc50d188102460618cd880e7118c0fd8746800f11644568c57015a098c00380c90186336458c98cb108a20bc2998c75026e5f4461680730cd63452039c0c319b24c04c14813f045a43043668b04800f0e8c003853313120d843688c92800f001c36486d50da2067c2ab400781920e8c042807300ea14cc4c4829d0d921ea410f86d50da207ec2ab883b089602446458a43051608b4003862305060bbc2a0838f073e2c6214ec33901860c64055829c8673030c0f99619053b1ae41d189890f0e2914a0c86d11092210c21d88b7118a4594a20956a84c722b422c8c57015a1f1c1af80ab134217bc1618229047e0a74969844327de098c20d83391a910a7606188ed2e1a42da131d3c10746286c06180d925a64fbc131813f0a921e1c522898928323acc4248843087622dc40b91651d0e0a722a4c443083610a41d290b71e924304858884913ae1fb45b98cd7185a4c442a4862d2a8e33a23e3c8ad18ae03a406480ab00ea25b404e87c68bdf268405580c9246602740fd85ef0f8f1f1c5104319819208a4c1495b70f0a0c624d0c46906be02ac4d0823f1fd210844f9d35f2161268622485330f0e26842868cb131324c0497a813f2f4a10ea4d0d6d70f0d2626608831d15e51f1e08482f486bf0b0c1a8822b06be026c50682f886bf0d441d1875b311e04fc3ae435387464bb41af83528863296c3e342c3819260a421882c2863301cc03a831891db2c6418e8c7488770e8c476831d16ba10ea476cacb16551e1e67a8b268c8f18b496d4533819208a4af598290586021465b43fd8b860ff217bc6d105ed0fb612b806a85ef0bdc24e83ed292614cc17b858597a626247d584a91f6914ce17b849d07da14cc20f84191c3a5af4a4982f48a670bdc24e83ed0f462784aa795170f0d0bde17b841f20da191c15c42f78c8e0bdc18bd06d05710bde3d1831712020fb4a498829002a0bdc1a880110c8e14cc2c281c313424d8cb37862708322fdc47649cda00a4024293900c9343119c4e64647934210843d1831726c659bc1f6857f1202204428f882905ea0be4008801506a20dcca4f877b2a9e189c20c8b9911d90c5e1f6936300961e8c18b841f022600ac2f398d1062e116c1f6841f0f464d8c0258113005601440e085830a4218047588bd6862f00ac3d1858503820fb4323936300960c5c31f86f711fa634218bd06d0226179c18b4647a6c6012c3d1864708ce273483681130b0a179cb5549f18ca25d824e6d64f305d26863d1964f0c8e5f720b2d2511f6a059478f499f9696078c0f08a9a931b394401994fe87db19343d185d50b9e0fb24c4cbd30956130c88b41819ea2443c7d48ff3220a171c07d4007800e0602225c007089525b6003896c8123001c0484957800e27da2ebc0070bad2146003885092a7001c5e34501800e14023edc0070fb5242e0038e5e919f001c6e148cb800e28c22f7c0070bdd22060038cfe8243001c0904505800e141243fc007174d21860038a8e8ae7001c2b94853800e2622425c007171504c6003813089d7001c275431f800e0c7a084c007021113b600384ec9077)))) (q (q (ReplayFast.packedGroup 6 0x26744cd927f236a188a002c0050b9200142a4405d834e059c2a140058a1a000403e80050d5235dc02184d324f6017405280770ee2039c27f8e7d034e5a7a03bc07d09a61aa493d80770096010c052969f0b06150c3ba960881cf01f426986a924f600042b2808f011a0bac3b884ff1b72392c6fd84751d6902960fb969e80bb01f4269804300ba02940d0969e80bb01f426986a924f601dc02581072916010c0008089019e00b42ab805d09663afa052c07d09a6010c052819b2d3d029603e84d30d5249ec03b804b00861434000855f03b614040a184ff1452223c3c78db91d7e60b40d38dfb096639f41498c3c80ef041c021969f1d5a066c0d080a514a2050c0ed4061853e6272004c0592d6100166bb85630abe0c6400281bb11e90016002800902b6128473440098a1a002418c80e700c2128403b40e781ce021407589b681cf030c021800100fa358c4e08d470b9a03b407385e50206182412b8437168e55f46804061807600041ef8d631382351c0308dc107c1018600d806087bf0004a038059131e0f7c75d43e1884635342f78d6680c3018402e826b13450f7e025804323b600042b285610ac6105c47a884f10b6221423e800d01e20fec01680591d6901de0008ebb1aae3bd40429816800b0c6401d8077000a0ce62b1855f274e23d203bc5630abe128403b8518863326942b1855f1b8a128418c8d29006a01dc28c815b1b5d01de2b08563112a226444288551be611ea004c00900ee269418cc00101d6605c6dc40778012010c03b8ab907e901de0008ebb23b22662004c07d0012355c2508d2911ea213c442846305d634da004c5bb0ac6157c01a800907a2215444c851902b624146d74009894200162598ef280030004002840100ee00244c589b7138216ec01a859d1351002600080050012120a002c001000a15942b1803d06320ce477a89b71b2a03ac083804b07be0f8402491db00590f7e0008339001226da19cc077063216ec2ed94c50f6a231c19c89c713523a6c93289af047e053a19cd4c5001301dc2008541082e002218cc0770002100418c8f010672130477f435f88463c0a18cc077000215942b1855f09760ce473781550a32103429940778002127c4e18ea70a165312000c49f00ee00040e9886910ba0d7a000c077082e1504200800100131ed4427831900123b3218cc85f10d615942b08e350b160fe2004ced51da2170425983ca800301dc20b85650ac2158c18c83ef07c20f7c00480010b120f3c427885b07f635346fc8de080ef1504200849f0aca158c4e1898b133a170430a803d010a26c425983cb109e1ed41f783e1135e012412a80768a83100424f85650ac2158c211841d1386262c4d8899b096615042c5858907f246ec1ef45418aca15842b18e350a820f8400483fa8d9b1d2c34c409794ae173404b85b28c2b127c4e189c10b8256ac18c450b90be21ac0e9c423082e074c75544018a16185424f807d0846105c7558e912fee21a442e94c50801142e30a850b0b76210ca62450b8c2a142c42f87b510d6213c72784231ba25fdc3a3450b8aca15842b1831907c20f7c00480010b120f3c427885b07f61b34285807d0e0a373a366c6cd0c29210e3da8e35109e1d1e72784171b7918563a387b5109e18523a3c07d298a210a30ac49f1386393c4d2449f800a002e03e85d5302210842678998800b002c002849f0842262a24fc00507cf011426a807c800b001424f83e71b01127e24f800b000a3a844e185652fe2221c42e87c70c2a3a9c0758d791a8118563e385651d4e35e45e88d40893f00141f385c909563a921f3c00b000a3a844e183e708c6221c42e83ef1bb6127c4468d40893f01f42b194ab08031c1475343e780fa0bac723400b800a002c24f84a50b920f9c231874708423a92005c00b07cf2224435888710ba00142b2835f084a10844ce89b1083649fc4cd435fa98a1854753400b800a01f42b285610ac65fc423e847b001a002c2c9859107ce217c43584010b92526c1af89c2902f01f42e482eb1c8e10844d545c99b0210844e340058aca15842b185c90942219c23e847b000a205a433c5650ac6221c445885d10aa0f7c1f085892a6517262e484a71dfe172425384af114a118c443885d10cd1d1e3a3807c914b364c03e82eb1ca520ee1758e548b93172442787b5110a0c641f794c52fe220ea2e4c5610ac6172423e847b000a37ca2e4c88710ba0c641f785c9298a20ee41d8867a98a0fbc03e88670e0a36544db8de9111b03ac69348678f8e120a2e4c88710ba0fbc18c807d067220ec2e487051ac5172619c807d0b92210e38289b68b9300e419c888710ba223440288431b9e10bc2e4823f2755210e1f78df908460f4c6f5483b9aba379c6fc8f00902f002c2c6989b07c11f1e382807c8f0f12bcbf8474f8ba21d3c31f85e90b651b562178eb0867b0cf443842dd85ba1dd436a474785d626aa36ac7730bf91a8e27696410b5d188e25597f08c2b0fbc18c8ddb1bf235022a4ce11293601f2241d4c50632358a206c589081a2252231c6a301fa120a225c5bb07a10ce622592b0812f185434c407d80fa10844e2407d938a0ce471f809700fa3aac6d984630ff6399472e446390b6105c0e9d7f71d2101f60e98097138a0ce471f84bf095a15247858ef31b9a118c3fd87b510b60c64bfb8ebf00fa) (ReplayFast.packedGroup 6 0x30c303868504660cac1a491c10396070c3ed817086930014061804b0c0617fc303842f08c21df46e58533162201ac0c183552372148c04584e2866313743568b948657030c22e80030c0e1a1411985ff08420caca2188b911050cae30380c3009602c40508ebd0c721b9419583a901ae28ac063c837018d08ce3828dd28007119c2108009000a1e9c22480c3009602d405980a317660cb4303868506921c1400184eb0df61a6435286a10dc61cacb0482330dae124c1e18607052219c415482ed05d2192421a8d43066262a42064435924610d482a82411ff108ce5d98a6f04660b121a4c32d082e1e9c236870d04fb180c00280c300961ba470686ef069209f46fa446d865a1a1405180b3016a119c2108009089211b4303847688db030c025863908da181c00281710a9208cc53d83c5075108ce1198e368a9305c4061804b1766180c31c8dcb08da1bfc3d381130c0e0a449c78237047219241548355003a0b9c8dc885323fe0f0c21a81a512450cb6002832c8a87030c025800517661e9c6bd868a81af016c06b45418e1626f41c0c6ef070114ce3d380c30096198c95682c7125a25fa28cca191f4612dc870400988ba5f2421080c3001205c2265c77d0dda232a248c5d51052005400880c3009628fc2ff86990df61464937949f0922372c24c84ca8a3320a400889148a17014c22341778c0e030c0bb4507848e30d2280d59f0322501c02989a287ff45ec81491791eee45cc8be803307fd1226061804b237a0a1c24480ce89ff11140e885088997588428381d11bfd038e01f86f1127a0164071449f8c4a586a241d12b052a421223ec0332dcd11ee86f935f1fe911d601b847488e71a6c2394175926605d223ac51710061f643fd8885171a297c2a691d488c7044417a4459808602d4b6e444b8116159a21dcc351192306221bc04b007a567cade88e10db625040164435a01a39e489e440d9f223f244498dad0ff6183c412908920821a4c84e4401a146437c824880921b10ff600f80110b9e179476288290f4e32c4c4c833712521d8422e858087f7478439a43f9861e095a1fac45b0afd0fbe2028a5287d73d34a408f2487cf00cc1fe43e1913a3ff21efd1a92f4507c605f81f086bf030c0258a3e867b0aac4568a428003000491f43398002521218cc0010fe106f600081bc853f00043dd429380021f4a139c001117d040e368810283a7074c68e8fec83a700ec01b8fa28377107421f41af8f3e32ca0d4c953280d064602a940682eb3fcc7d48b39221d050e50e81ae8207040c1c58143024a0bc494f8b0a82870e2c17c4103871602ac02581030396070c05881a901120e2c5068ac300b6342a081c38b0206010c17c41038156012c081817512ea0e2c0ed81a105f1048e0508a0c82070e2c055801b0282031e17c80b5134502968a191510ce6453a03ec7231f3101de3cc81912bfd003e06385d88017002c6768b790aaa335a005ce230ad2336a002c00500161c14764400b8846030c025800b001d018626593b880171b24002c423000a57c4bad40058f4e030c02586070bfe3b2434184250dfe24b43c4982510360cac0c182c70c91000e2e686a50b6500060028e2b0f8e0004001898f00161084745400b8002000c76080771b6236e2001c00b00ee00144c583e713862694032800316124a2a005c077000a002c08180611e0237240dd8efe80c3040c005807700ca01f42b280a500c23c247378ef50876048c2538d9509b2050c7698435303a09745f1414380ee39bc0918d9500fa09cc41d4061814a040c005807700ca1594128814303763b4403084231e1506ee71384a71209050e21a981d04ba2f52052c103001601dc03e85650ac2158c6e78dc51b9a02942538d71008613646638a2519a633541f584351475040e03b8065000a158c0818dc91b9e36bc27b876304a6050a081c00500ee019408196ff0ec6277a0a1c25d17b1043e2658ae682074a2c005c07700ca01f42b1800b07ce3a9c6d98e5d1d4a09440818e9d099613dc5738763092e09746ed94051c8e0bf45da410380160f9c75380771b6609442de8e5d0136002c1f38ea700ee36cc72887fb110a118c40b409b82a203e425594a680ef000403b8d3d1352375c730407780ee0014000807d013635746a38d2908763584c53880310ae23d46dd849d0982355c69186a92945026e03b8103000a026c6e4824f067a00144c584171d9a5fdc1af409b807a040c03b800100fa050c4c789a500b2026c4e389d30ff622143c38999099613dc57391ad0216043c3bc8078813710bc03e84d9280e3ab4767809b141d050e000807d1bae050c6c284d929f2116446841438206000403b8dd71b72274c40188570286130475f414380ee4ac4081c0011d8226dc6eb8d6280ef000403e800b020652744e18e8b1b66016403b94f910e2360472e880513a63a9a081c00b00fa3a4c6a040ed97262eba052c4af2fe64632005c00513161084750400581da0294002800b0976045428685610ac622ec69497fd163a2c6458d84851b8903b60528d31000a002c25d81530671029600280ed014a26dc0818155135102966eb80a48207001400584bb0072158c2af93a7089503b6052803d000a002c25d8e21047e4d7c6d240e783120472052c0011c2d01de0e989c280173844002842113621594212841b0016)) (q (ReplayFast.packedGroup 6 0x2dd41d38c4325de562c32b8849108e1fb446c818f0cf605b467d42438c02181c0fd979d08422404062835100a2022424e84250bea22b4025882701562d4c40884d1143624ec1ff83a70b5a25520fdd79d0842240407d808903f6181c4fe80c506a210842e7979d011203ec48081fb0b2a2d4c022809d0b3e09a430380ad0156286c50883a510921fb45688601084a106c0d7838f2616320c12181150b4a065a121c63905ea0cfc24f84de83f70b440fd40fb80a20224146979d08421e143bb80fb2e7a030c480893504735e7424e842508421c340ba84c9013503ee2f084252a9e1ddc3c2805101120a34bce849d0b9e106c02284210c0e240438681750a1a132441385df01361654575809d01562d4c2cf8ad1142209a44f195b519c9026e517809b0b7e08e447888052db23cac8038f8f01f6409a11cc5bf0d221afc39c869b22e9026e7bd902d230245147e591770b8e026a0fdcec512020efc06c890e818b5e7417c84d1084a1d740288089051a12742108247018a3d4485b910503323fca062c425084208e45758a85278259340fd81db015a031461a42398c0e2f820eac1d5087d084665884c91c1107568de82c90227276c06740c7990618e2044c089047e01ec210840a811308fc03d808911fa25c2044c5cf0842011420d979d047e01ec13e82430a3a1c1c48083910992109441381d5051a030c2ff82870bbe044c499957b139a031cb4094430102022411c8f3b0e72084211cd2d504710e46bce84c905f2108421285cf104e08fc03d841b016a02b41bd836f12e2179c47e85df12025ecc0ff887e84870bd411f84df00d6240442680ad048509f611f807b0b9e5e7420d8421102201ac48080a3015a012c63183fd0856090e556822384fa0e420eac23f00f6090c12681d51eae173c056804b01461094bb0807b051a5e7420d84210446204463183fd08562404972893284470a447898f5b10163d3a0eac243049a08fc03d828d2f3a1274212841b00d6204426481d504460ea401b8f21152e3c621d4c5c70436200446183491ee6542c7bf4223849a3df44068f1e83ab08fc03d806b1022090c120824d084a106c1e483a90446075461442239eea0a5479f41d5af3a01ec03584c910220a3424e842504461ce47bf8f210d360752111c3c92f3a01ec03584c910220a342e3849d084a088c14a8f7f08e63c821e4c07b084a5cf432e86632a425c42111d79d084a173c03d806b1022209c264841b07523ccc7a085e70a4e088a1d4c3c905f1090e11f807b1e920a342e3823f00f65e7421285cf08361084019824307522044268806b05225d8405180ad0436012c4008c6311860ff42159795093a24ccb89861111fa41721d4c23f00f60ea44b843c9878a11821d4c4212f3a10942e788270836179c5a288fd12021e9c06181132f2a24ca146c3c9051a3ffc12690c2851b1174303828d05ea0be4210979d084a173c41384350752106c0228901035e119c05580ad013a2d4c1c7859f30b20b7c0b1826912b23f7a233c607051a0bd418d83a92f3a173c20d804508420efc47f884d09be14749e8825688bb0ea4bce841b008a1084480845d15ca24d43d398650cc20a1c4ea84cb0a3a122222ec0c32e7a2484b694435884a44aa215c91f087d0f267ae831b88360f22146c41b07923d7420d979d079204bc268881107521274212804508420a347ff91252256440c01985c304361fec44294c9048e10ac88b428d9ffe449414884350eba11741469189230e457c2b885270636260ca37955319c90a361488295053242448ae915b011a020414685710a4e00bc672445da2e20a648ac443585220b9c856806b047e440c89580332db21fec4429511222d10aea8882e721590f26022842100a2089456643a98842443a162c807104a0f24a0640e39022012c2e780512b3e101465880e308a6391213dcfff1cf243a20c1c3a90bfe3b2430380c304f61bbc1c884eb25aa47dc0c182e90552374a13dc3a90c0617fc303866301860b142759899158209ec6e943a98f4e4ab431d80c300961252111c5df044633a203bc11b0aa201da0c0c181047e10bc4b84181847e10bc0c0926d28a1060611f842f00d6487c0e197ab03020b1ca2897bd0c72006cbe24181847e487c0fc87ab24be1dfca2187ea828316947fc40d78bca1cfc2158730818f181c21780d702e2179c061804b016a374c37f81810c06181c21780d702e2030c02580c7147e0b6c53b40c78c0e030c05a8dd30e0a10bc06b81710bce0ea411c801b0282016c06343a98c0e10bc06b81710bce180c3d387d10752181c06180b51ba61bfc025892d0f4e1f4421780d702e2179c0c182c70c4255421d4c9a7046f000cbaf4181846e245c1d497c308c224b4a0540d78b9e035c097949281af181c21780d7016a01aa06bc0d70c0e10bc4b884210e0a1e9c0619375000a5e748e284c9126a060206bc4210206035a0bac81129361c3206bc5ff0f4e173c30380c300960624002979d008a5ecc4a391c52b0e02d405082670c92035c9368a2b1346586c43e8175106e091a181cc8324b5034e8de80d3060510c66c58638881b193431f843086ab04fc98040718b720944038434989525412195d10b04a63d4214ec29d1bc508ce2d68c2680130dbc16f82f28007002400185428013000c0028b848007000c23384210012) (q (ReplayFast.packedGroup 6 0x4c47a88ff3161200cc0b990dd0492579487541b782623d448858ff31ca21ff43db85bd1612356c87541aba1ba12fc884414783563ea40db8147008e442c7f990b70432135488742198b7a05140988f511cca20043fe88c30f6e523c55e90a7167e43aa0dbc1ab1f5220440c141ab82623d440d58151216d06ae09881ab08162b7a0d5cff3028a04c426481b721b905168828145221e3fcc2e381ab1f520a247f98145221e04c47a88e65216d080e20c910c835744140a281ab2216443c7f9869b02623d4485b8e651002230c5e69592836f102c9af41aba20a0514887881121ba12b40c1c13108160cea089c11325d905160a28fa90e0a05cca4d90dc828b051488284ab221105160a28131081505160a28fa929360cea0a3c131028d051688280f902623d4401890b702a2047c3eb88010e0a442c7288ff28263060c0a2949d035601eca46823f093a1324098910883570514a4e910f1fe6171c0c18fa9216e442c4e988011186258c88294cf0ba644341cd9108828b060c7d48145029d060e0c180850356135c0a741ab830602140b990dd19fa3b3a0c1c03f00f2015c0c181ab0b0e31b20d5c42f1fe608fc6284183893a135c86e842f047e0aba0b9cc9d25163fca0a7cc9d18dd051e85b832b067505163828ab91fe6437447c910e8223442c42b90dd2b063d42026d0a701ee08fc17e81111ea200c40a8804d058a4612088d0a705fa087407b823f04b23fcc01b8c69221e0444a46949d099e441c88294c3246e35aa088c2fd01ee045486e98a70ff6200c40388250fb25b14a6182d321d644142c88d5f044e441c65081551dc9042e24e977b250a2e22084c6cb0c9a18fc0258a590b66157436684788203009c22240fd8f3215dc96c867881e3196460040c9a9361c3a041c057028a14a2016c01d0bce5ef411e802d01e2020c3de86070bce082c38288bb0e021bec15e820116324b4c43e81a3162e187c0e180c9159e2a92041c0fd01e200b400e97bd0c0e08fc2f3823d0f7a008c00a820b0e0a1bec15e82012c12020c14884092961020e7d08083290233e40db8b1b226e44b42748111227103f607885cd002a5fb2078c02d003a5ef411f87bd1f4203c400a8fe92186145c2e38801294e230c0ab81730b9e20a426489632171020e67c8fa11176054ca408f60805b020c00e85cd093a179c11e8015005a082c07e8a4302021c141008d430e021a64bcf8dcb0ae504062e6882881fb12742e680150d5220a43828d428107127400a94af1f42118c791402d81fa00b408582910106017c0e881c103920bd417c830d021224441c3836f07125adca5b86950d660e7c0808a410a7a0f0a080cfa10a7a04041e180372019040629e83c3201a52648a940fd805a020c02f85e7020203f411d4101805a020c2f38101028e1814016810b0106017c0e88229146e0bd448e8980828f042c0e08605005a020c02f81d10bce04041148a3705ea1ad448881ab05920f5c15d410183820724080402d8382017c01697bd03921fcc08585cd03a228dc2d485e7041609ba09ec6a9093616cc30d8930805b082c09e810b00be051c051802c828f02cc085c1470bce017c085860704760c34041809a828f017c0858607028b060c991410b8216051c044410b829e042c11f80830289053e085891a828f042c0418fa1041637e4035823f08120a340ab8fe91e924304859803729fe5b620a2cfe91cea27ca085c705021623040418fa10bce082cb838957047e18e4399824b1fd2430c34a85c70d76145a085c5e70106017c382810b047623f42408145027a0c3438a8fe921861a74858410b847e1c140418fa100be3fa486180371a3208643fd8801104a230c4b190b909f6042c0a382fb061a2f2a080c74901fb0c3417a409b8e0a0bd2041c05f058e4c8c04181d103821e3c96a40838086017c08082c70136179c11d830d028a053c105802d04f2570c30480830b6a166c2e68e831e923fa484f90b32162430c85c8033040603f425687b284f3082c080805f005a0b1c0a780a300d5026e0a793230416173c408804700d600b413c809a85933a349e842c784aa08fc7a48fe9006634e42e7949b1996430c85c85c7217a0864a4a8348854317dc237428d80be179ca4f97a123a208020d1c5cd057a1b1c19e82c6833b06740d181da850f147ca33427d80762e0a121c039006e3ca211cc42f1ea1088e24b9409296d0846290946a8403533415e8bae83f7310c74f9120826344148878ff308ea3ea2089c353040103ee2e58260818b18341f3409baf7a4c8c6e3961110f50226022842108365e74044809b018a021404e969b077a095a062c0890136108420d84432f3a01142e7804b03aa1dfc52c82110d6a1bcc47f831b299a095a04dd79d0836011421085cf123e10ac49091bd0592012c089408981f603140288089051a5e7421285cf08360114210890103f6026c09884610c72028c05682a10446012c3128ec50de22542098c77d0ee608e204dc1fb01f603140288089051a5e7421285cf08361084300824301362044098989916a61eaca9d86251251026e24e804505ea026c264961b31321894046859f0e7904c62128243035e180430381fb2f3a173c2108901018a0144044849d083617d408a881109a204bc2ef893b04fa028c056836f18c607fc098825684fb286c1a883ff0fba) (ReplayFast.packedGroup 6 0x105c22342c58aaa580a0edc55303b50af6b8d8f58857716642d4861714a50abe38586e91a050246393872b012100060b5871b0001093e127803309e90ab6153945484630dc49d082d72c7a08c48c9872d12990a9637686d70f56280a146cd530e2109e62908278835714740d541ada71206b498b428988a225f40dc8ee6850b06e44be42798dde5912091c1a702ce048a13ac247171230fa125cbff18160d5c6004249806a00ec792423b89063ffa11cc95311a106160088184844f00ec23e42198d0a5cf20ebc51b05b906a62e58850830f2e6c2724177841e0b92011c02312710496288854a818f141433a404d809a06a4063803f1681031e02682e705da1334094812f018e0dec1b7940700ae31b4217959f0096148437f860103fe399c36d86b70e4e061a063c4cd009a0b9c176804b085e501c02b8c6d0c0e172c4ab86ff0c021d3441186b70495013602680c7044e0862063c2a5009b012c01f842f024a38640bb8d2703ae501c4a08b4118da107402c8b8f09b2172c431864108460134b9980c714f618e20ebcd27024a012c01f842f18da2d042e584d910a105de6938177085d0496a038057024a1c14636412580ae016400d812f009600fc092852303ae0d1c11182f0824b049400d804b03ee066c39b4227ab3e507433196f327ea1dfc3c2804b007e31b40a787050b96295c6388343042229b210cd4072b3e2764a0e420988062d12101d70912ae1bfc40a417f80961124556840327aa05fc2cb83d5084e193c101877f26ca14e4a2193ce8407100cb57977f03962faa0bfc40302fe122c52c8bed087a0f5c6e5842701665dd20f2c1e50892080c2018751050a4f543bf8669090a23a429f4203818615bc575855301562b420f2c7230dba23542b781e50e4611240258aad27d6122c21e86d914b107964a5875113fa0b520f1ce4d2dc1076e41e9383036a264445841d988b600320a6c6590299075617c80432e4106de9c48363275e25e20d8c36503ca154c31686470ed64b1a0d5c6ed1dd1063673590ba82e702fc98997a30bea22bc40c832304b9053e2378aad0019051e5c9831282630eccb71411f991a2c3418e8c66823b1ea446e41118dde181434f410f880a111a07fc79f051e1a3207bcbcf17f103d62ed93c881e71bbc68540e394ce28a40ed408d8da21ee203dc797036262c2038c1030a0d0146ae285eb0889013621f8aab020a3822023c0590a150036028804d221601c4006910f008e3ea47f985bd00f61274267910501f23274a53405180a2011c7d4810f220e054c11c407b801a443c03885d507b2014402680471f52043c8838f511612054c88484b715bd014603d8051001a443ca48807080f7013413040519fe6043c023800d221e01c47d484cf220a03e424e823f009a442c88385bd216e0554a53404d801a443c03885d5008e3ea40879107216e055403d823f011a3d440208051291a021412a8eaf093a3fcc025904f220a013407c86ab294e29642e1820303a902360469105001a443c03884cf0baa6042046c06500f642dc0238ff32cba3ea4303823f021e441c0aa800d221e129407c8a6512f6170c1488409221901ee0238fa900e201ec7a88031021e01ac1489107216e00348878ff3081651f440187d90f8a35acc0f910521d61aa426784911d8901c60238fa9021e441c0388155216d020e12a808280e33fcc006910f029e173403880471f52437401c810f1942441c04687d7023e03dc85382e921960634884408d9002629c11f80830f8501c608780471ea2328486e8ff3315e42da006c00d008e3ea40879107097a0cec0238fa9216e3fcc0879107097a003486e98af15723d42006c071001a08fc03d8c9c801b011c7d48ff3006e043c88390b702aa171c24691050d720bd416684bd1c3e145c07f94a70ff6200c400800d01ea03cc40787d9118620cc08e86910d7e0c943a081e32712164c34b82fb108a212439e882f037a41e418582ad04e901c60238fa9021e441c7f986b91ea201c4044910a80e3054c25e8070808f04442128047193a038c7f9910b0b7a04c48878147214e523c47888051ca24fa47a8896f270225ac21790cb011a283ca9d4147808e04c4887910d193a038c7f982e721964e0439d8add112504c6a4d811081c7038c088c047029d038e0879107221212d40714047821e441c0a39105008e12742508110808f44247f9804721ba42dc09898af1ea104c6042804721ba051c8828ff32fb204c49c0896b2a76432a098c10f1d9205cc2e68047026243720b9cff3008e43740a39105221e1a6c2954047828e44147f9810f2936443c023869b1ea2076485b40e3a936443a023c047010a523402880e3009632c40ea41479fe6043c8839109028e44340b9910f096a1ce434888ef10ae060c10490dc830700ec1e94173a212043c88384d30b9a060c2598172830717342698ff3028e0bb486593811cf205cea4990dc828f08240879107221243742598ec90b9604c67f9935f047e14a43e141118b0e4372087c10f0262044488781458e0a0982088c1450222132408881472f3a06da0a3c111021e051409887632f3a096a088d0dd221212fc0c1410f828e043c382811110222fba088c147021e1c140d5910e821f051c0b981b717de04c47a8910b1fe605147288803021e005426a811082e7442c0a3849d028a))))) (q (q (q (ReplayFast.packedGroup 6 0x4cfc22e80c1199d06560f487970e660e8c583919910921fb445b8b7b18860b1466c831719d60a042a9850d0a26065c0ca8ce1022a326436b848509c2106c965445d83d21e5c39983a3160e466442487ed16f6310caae8ceb0aa606549868c9883b330cc0f48c8910921fb41b087970e660e8c0ec8b7b18860b14aae8cd9199e030418b933e83b330cc1b0879708ba4cfc06081d9199d11762248b9e82030014bc7810080a3001ca14805119ee22aa205c0071cc50b7689391290e72448208ec11d09c9087e20584da83f733ac5bd89e719dd05765b09730823b13dc27140f5880a058a074c6d1043d039608e8f9a81c70b745644075815a01d2042c2590be209ba03ac42f00ea3a24042800701d2039404e800d1d6e28840ae881d01ea038ca668c6c81eb3a24003800d02ba02142178eb7015603945a980c3058e5a6cb6695f1198a10742d281fa80df074c037928b1ff603d47f740e38196001c9f780e301a1113617d94cc888f2a242288b7a87f70fec1e9443d97ba2f245b78b4925e910d6061807f0c0e012c0028d7e8857352c46b4419800a47d21ffc4c50b8a2b84a7543fd800a5c1a1afc35f07e3001434743e382f602c49f8438ba7ea053a1c2c6d9103d0d562278b168687030c1f842e38e960b8a1a0c42300190c5e2248900861700744ed83f284cb32c407f425f8b5e27720f1c35128a906f6ba3825f02e22b92037c34521ca43642ed800d098e3fb459285f9118e23343da87c5037a3d34130804f1af200cc5ef844f00dd06f685890e521b2176c0de8fa318da015ca0390b1085e3adc87290d90bb606f47d1809d089906f608a81d3272a3fb20c2caa715220c84540417d8cda333a08fccef02062dea066c27706de05f40c280cc81d705ac0de40d38eea13e4425400b801a001e056800b01a603ac003806a81a702b4069813f0016083436881ae81a7034c075965d0a1a002c368832281a7002c4a59301015611a418b8a1b0892030c00383410f3e1b440f19169061642ec2fa8ac306a2047c61980d30c79047e234844920fa323c08f96d704ca314a1a0c93f12850c5e4a2800a83c7002c00395dc801702b45a9800a8363108c860400b88d206c41a0845f08d202ac0d888a10016286c655846908925b8432b8ccc8363002c05584691436112418b81b108be0d0c0f18b4b06c20e145b8434389fa0e1466841e38aa60d8c0f141b188922d9c61181b1195d0c5e06180ab07c633bc0618c3308920d0a005c46901860c5c005862d19d602ac22480c3195a0d0e1b092f50aa62dea005c31728a602ac210846908922df427e8caf1e2e2db400585a50a1a13bc36b95c0862f30d461180ab169611a42249389109222dc9c18c3085b31b5c287411399d614543c140078a1a11a407586d10f3e50c4089800705b2097c15c89bd15860d4418b96951af90c5e313845f07f90b6636889f1129618e439286d101d6030c44f82ad2862044c22484690a1a237a003d43112961b4410583170c72179c15687230e4a175c1a1810305b2001a18bc20b05160c5c1c182b8862f11a43cf86d114e9044e11f80eb022625c416cc79f12961b4421080c325460c5c31c86ff1a2614a4b8387230e4a0d0cbb3835524da192416c82e710a50d56aa89300862f1e7c2a08355062d044e3cf894b0da20e2c561868d0e4a1c8c11f82b92862040c4f8800788d2286c2fa850d0892030c20c800719b2044c1ff441981861204210810a871708fca18894b0da211a41c58a1b164a0d44286842108d2112406185f50c721204391810b000e33641ffc6590b5a0ffa205c0c32ba618b432243ffa7f632d21fec4690892030c5ef89672dae2b8c5f281e92ef90f9e4b098ce842f16dc2c7821687b3178c2f088152ee90f5e38784cd2be25f2c43043c9b0e61fd21e1c15b06490efe021848e877b2574ad643a985f20bd41b394b686471e7c19143a5a9de125c178439b8946138419d42dd85ba2c8a078c72327d9034e9fd96d701e100be017804b06f2034a1c8c1531f41062e0198a6303150dde7c494811f45090e1218f8c86e3093494543698a5225c21a1c3890b9637dc3ab83690b361664154903529d20daca098343008629221b4c5cb06ee1d721a9c6ef24d90d268f8821a86870e2417c433f8d121a14061804b0f42324434c875486770ed466b8aaf19b21144a1e87ab2d762dccbd5837f06ce0cec60d961d187d0cee9a48cda865739fc146432399621c34c4c80ff20d90c2e3688725142d0bf6302985285cb56ec19e42dd961e1d0458642d394222b441b18aea821b043443b8a8c855b1c8438f8de313790a362279204846b2f54548844f17bd03ee93687a7130e0d7c3e84051846a016c028404180822fc206bc94501f6246c06b80ad00961904327864b2e0e0a3206bc5970b42168c2d380fb055a296448d97ab0f56487c14683690386035a013ca59004e3752156c91b2aa6192c156814e81f703ec2e886050e1d03ee90f81c316a6012c3d580fb2aa60b4c30b86130c761e24a608447029d0b560d38d1681f71eac90e81c3286a03ecb2e955305a60b54309863b0c3239640138baf04ad0b5690e81c3286a03ecb2e955305a6185c309863b05a90b4e14682c905a50b568de814e851b1eac14642d38f5615aa168ca190a32438a164c2c90c021b2404b42c980960214b2e42c7888a) (ReplayFast.packedGroup 6 0x8fc6df407380ea02940618e890016036403985cf1d8a5cf43048eb1121d01ce0f280c31d12002c039966b04da0c845a98a1080e707cc0f2807300ea06920f9c00703e60294061848100e602b403a806b0e0a08240858cba83e70794056807500d6029406186ff12b61e045a98f9a83cb42f4039c07306a202b403a806b014a1c1406180ab03ca07cc4ab8725161507ce055807306a2515405680a500ea01ac382875d09f907961a89455015a29aa09fd5510c3a25fa039c073027e02b403a806b014a1c14744800b000e030c4ad8fdf01960914ad085cf084e100c589875d2a9e22ac06180ad00163a24052807500d6256c7ef82450b9e1bfc3828b53197a57144b887810e06377209fc0a5015a3a2400580c30b96256c1228fde80e702b403a806b014a1c1400380c300e604fc20e820312ae24341a58907161501ce03a8e89000e09949e0807303e60a040f28a6885033a24136c00b01865b4a132c0a5018602b403a806b0e0a001c039897103e623f466f826d03c609241e888551186099407990c284cb099434841e383c642c2136c0ad014a01d403587052e520f9c021914a84cb5e4c39c83aa83c73fb41268f4c81e73ffc1268f5c814b2c9456d8e89164a2f7459280c317be02ac5a180ad00ea01ac28680a501e609b428e8bd681e72c940568b9d01562d0c1a883652e4e490c5f040a5964a002c0618bdf132a3a24b69879901562d0c04e80a7015a01d4035850d000e03642918265121e24843a893d1083a2f6c53480f3014a4bec0f18f9a84db1e642a892972c05091606184812eb2102a09ec6d7011104ce03a826081f31c141f640eb872a03aa048c07513dd01fe01e807500fe01e402b82811466015402c82cb0f522504acf804b0b064b040df82b50c020b2430286fb01223a8c136941101f20a4403a807f047e25042f985b102660b443b340f980ea567c03f82c928220a4402a805731a21bec300828100b208fc4a0804b0d1a13ac18182a90ef60bb432d82d1048a0ddc200847b01f219f2048c6a9093604f4048868c856b01d44f242818e0a0962136c61f08b61042132c6650cd236a211bcaa3089e31ca0fec45327a209620fcc05903e301d4a03403b80761ce425f83fa83d702c403e41df86a619220edc67300f907661a28bde83571e9c0028ea924b64ab41c041958da200148f98005046d05fe0058a9116862f740ed8b9c82fb0c849554113817206e4695411183ce2c3a058c435060101f6058807d16f502c60898189022202c208fc51124c501f6590943d195a01f4677811303ee047c14891ef000e076455a411f986602d461981132eaa32b4088c07d035633ba03ec6d100fa27c4619407d8da2044c3d4807d19b20bdc0888bfd0eb21c7c085411182262cd49b18ab5023e26d4656839316422dec0ef807d19b2046c51a86d106e60e7c1918c9919c214340b58139031e1f7c3f387ed2ba60c8414f82b500562f7c0608c5d0c0205f4088411facde044e08981eb02fe01f46758b21022650f45bd8cd90f2a575c946835d026e29fa089c07d02fe33646758b210a2a32b408987af0a9e047a0bfcceb00fa3364590851502fe2dec0ca8cad2ba60c847e6929d17be326414b8c32832b33ac0ca81eb928a33ba0cacb2100fa33640bf8b7b03d622c43f4987718660d94162417fa87a01f466c810319de153c5908515146a32b4ae9832125122f7c1ab8231193102c61da8cac80fb07ec05897db03e207e4619817f16f633bc1b2819519d61e5403e92fb19cd07c60f88b2083f305fc5bd81f919320994677835d03f909964a280b083f302c499b8c5d03f60cbc63e826519de07e41d741f183e202c20fcc39900fa339c0bf8b7b032a33ac05881f9156a2c8405f813703e2627a132c6dd06d907f60fd807d032a05fcba490d083f70d4403e8ce702fe2dec0b680b1032a33ac590837f054a57240fd417fa87a02c60fe819519d601f46738cef0a8a05fc6568a351886028405a80b118660d8497a9289155a1434590851319c228a437689db0c6214220fec103032a33ac656879d00fa339c5bd974902da09b418b417f995a0654675807d146a2c840559749050233bc0568c33136a4a24286817e83e306546758513054a33820cac5212b0e554c5908cad032a0a0467741958a4228d40bfc6cf064501f603e8a3502fe33bc39186330a421b3c132417f82fe065465681ab85022c820cac07d03fa56520bfd58700fb065406c814f00fa33bc51a819519d605fc3c5930d16f6587464c407d835601f465641ab946a0654675817f07461e740d582cf19de2c1c1ab8361193230cc1ba872f2c7a3174ae981f0859f06ac1a88723059d0c5e5a68c32835728d40ca8ceb02fe5b5c0d5831719de100c70a848519c2144c59043178356065467581ef0f3a466442488b7146a05fc9c1878b16f506ae0ca8ceb03de1e748cc88490f9e516c667417f81b205fc5564195956a001c18b8cad032a33bc6ce81aa862f01d400393c1286202ac67781e5199e2dec0038075244a3174056809d186627a441c8c990e5e0d9c1a641e58806284c3a84195956a2c8400580ab032906ae39181ab06a20b3a0d5d431195a06ac0058ceb03ca4a220d5cb2119d6144c0d58ce082ff0364224848b08064fac0bf93d51c2a1c8c2f4848507090a060ca87970e660e8c583800b156a)) (q (ReplayFast.packedGroup 6 0x33c031841d08810026211800d028e001404285cb010603542128601043e035c11f829100fa62fc0048451191e218ca048313007e26040984147800a00342038425010a0354164823f05225b8cc5f815b02034b3c1f540d58b960014294842f084600344b882be810b02141a0842f000a514415f408584c21c3c2e8800501aa00340cb8641041203dc11f983d0e1e0a44aa5808509fe04c206ac0f704b2015c0f883030e1e174492d8291000a04cc20a86412a9609943648085004e072c0e8853f07d260fc1d98d4e802719b4b3d40098012035c0c24009828e004c0dd86010592533412b831b0392114c02c80d7043e07c4243800904de128c1404013859232c400980d50f4a0ef4151810081ab0354002814e828f051c2e58005121a14a4240814f31a2074401341478dde172c300956d0376051c0f983f283770b24002814f1962108c0dd401f8cd6007a0f9d1d10c82586a080c257045607ca06ac66d01aa04021ccd62f0a6e0362149c4130ebe04ca0f9c2f1077e0be2087c0d903e6043a13ec399017e0a4a121cb2317c201b4055419d8bce0b9c8ee97bd2b9a2c440ce88d0844f09f41138242846f0f848734007800e08da205c0071179007e00f85588203001c0804085803e0212204c007088d0f8e00f83e281ef001c07b4407800e26e2066c01f01990e2e003838a837b001c0de4185800e06121cdc00707350aee00f82ba85ab001c16a433b800e0cea086c0070219009e003801f004d01060038040846b001c11a4323803e0c8a156c01f055908c600f82308803001c225404d800e01320a7c007029d03fe00f80fe87df007c1f743fb803e33da1f6c007159d0f9e00f856a8213001c08442a1800e0a821e8c0070a010f0600385668777001ca9d43af803e10c21d5c01f08190e3e0038436853b007c14e4143800e050a0c8c00703210e16003899e812f007c04b4381803e1d3a145c01f051506be00f81ae86f3007c2044377800e28721bac01f07750d96003862e86c3001c6c441c5800e07121a9c01f14190d3e00f876e8117001c045434d800e26ca1a5c00717a106a600f81a88693001c37a4345803e392219ac01f119d0cce0038c4c851f007c147432f800e21e218bc01f0ded0c0e00389408603001c54542d3803e2f0a168c01f176d0b3e0038be88587001c54240cf803e033a15fc00715c90ad600384648563001c353429b800e510a140c007150509be00f886484db007c5004269803e24a2132c01f04dd097600f8378848b001c1e0421f803e399a107c0073045083600f8de28417007c19a4209803e354a0ffc01f14b907d600396b083e7007c52c41e5800e2a520e4c0072b3d069600f8a56832f001c5564169800e50420b3c00727b5058e00f87368103001c04040b7800e02da099c00708dd03d600381fe80f3001c03c40d9803e16ca065c0071531030e0038aae815b001c55340ab800e2ada053c007152102960038a80813b001c5514099800e2a72046c007156101d60038a9e80e7001c5594051800e2aa2025c007151100a60038aa0804b001c55f401f800e012a00bc29506921cd2005cf9f1f123ecc14a8ba8800f02740398b53011a0d4405280ad1d12002c03a800704d202ac50d8051041a082c10796db141603e417a811510da005c28e829b066616c4c4c8791071e0ac4490834f23320fdc0b481c9109260cc3f6883f08e204cc0cb852d12ed005e028820f00ea01ccb6d80ad041603e417a8b531d12002c5058029003e009400b809d014a09a405580cb000e2fdc216840311561e143bb894b0f1a05d42d2808d06a201cc11f80ad0186246432f405180e62d4c005809d1d1202941348075000e01443c286ed0dd21bac4908ecb01b1014603a807316a6002c04e8e89014a09a4055808d000e03d402892d3058650a4336844301a209841e28099045618e40538c63111d0146046807316a6002c04e8e89014a09a407a82e700ea02ac06580ad000e0144302860110560e3c5b593c119b904ce74485a481eb01d4055809d00e62d4c04680ad01ea007409980510c0a180411e882b01f2578a099c0ad000e4b4c3b28a1f088503d6039840701ea08ac16140f5815602740398b53011a02b402886050c0220ac1c780f50b520b7c51640f5800e2964569807300ea001c0b180d9880a0822028c07300ea0974a668050811b02ac06c80e900e6059c05686d1011a1e7c302860115861eb206cd455014a02b40d281e501b204cc0f9821f21a903660f2807302ce03643028073000e2cccb0a80f50ded03660d281e503ea10a4039823f01b2002a0fac07302ce02b400381f319ee107449041f3800e030c60a878d1241036686991910016036422b85fa83cb079404ec0730dde55b4053809d1c6d0796a2a80a51d1209a400541a5a8aa3a2400580c305a606940399455015a15b40b38e8903ca1df43b9872d0606320c385826f0dae1db20f2c07300ea0794302826083cb02b4a2a856d03e6001c0d281e5124201d40fa8c2e8413378c12e41f5815a001c0fa41f3815a01d400385a92c5e0b7c0df92232a4d07960b38073015a001c3bf84390cca19b4add952705be058a0d2c07328aa02b42b68167000e069445582bf0e5256ec20541a59d12515400580c305a50296052807500e6098409ec13d2f39029605290b0826704cc03940a580e6) (q (ReplayFast.packedGroup 6 0xdc032944b0296106c8808421001a3ff489390c104c2012414891ed049e1fec82c87b5168a3484be490f28093019401b944b0092052c20d9101084200340188ffd0066449c20080a111e601743fd8d1b21e5012601b80652896012411b829113b901260188037019100e6a4d8030806f430401b90e706e23ff201bc03129360222018c031223a3ecc01b8f5b218205447fe824d00720124893826113a606f440090f31066467417d8324809300dc7ad824d1f660544382912b28ea07342588049009e4454a5090f280733ff47ad905903160e34148820501f23462018c0371f663d6c860803121ce3a147fe4031806243cc01b8fb31eb643040a88039224e094c1308ada8073000c7d980371eb60544762823f1ffa00e424e86d7039a44aa01ccfb3163212dc89140319f6600dc7ad90c102a200c40278ffd29e20934770858d0b1216d468c8e5721ce1f543df91150f6a133ca5484e72a2e3a5a01bcfb3085e00dc88e8039224e03ec1a490f30bb643040ae8ffc81f73ecc01b911d21ce10bc11f98411ff900e611f831b1ffa61048734037806e0c6c07d4037885e08fc7d991271ffa00dca6f80f70071057601b939482973ff494590e681f700e442c88051f663ff407d870522562ae428b40fb9ffa3ecc89389d3218100e68738fb30072475c8958705224e34941e740b18e0a0be2001c43500061e9c1f8814b065a1c1430180b10efe198c07d808902e1052e00187a7135a000c0a581710f4e180c2ff979d04ce09a20a5c7a7016210640d5860324da077c377870d0d560d7a0a4c115217606340a980728247048c20040df83ce2df464d839526a605ac06f8c5f06321f2c09c81370fd2338c63f818f2c52052c0a4815c800f01f4205831d000d001621282910416002438782a3000a116c01740058522002438785cb0f1a09643d487d105466034148800928ce1ea419b8259028e08ac0028627089206c46f6945f037e070c29f8323172a315c3ad8cd906020a0432c9339017e48bc65c415d885e3d22039c073216103566198c2b089e0262039cf49084200342178073063642fc33981ea811b0c6c07b4073884a4302028c26128a20762015c6010dd61c42010c55308fe48f2007c0510a1a03a41bf838906a20234286800f075e3182007c0e906fe0e241a8879f0efe01cc5ce808d0cc61984007800d067e00ac010407381d20e2432a878502062d2c1bf8a1b06a20d0c15c8c3306c217d49fd92ef184d014602880090da206bc0ca810301d20dfc07a838906e614343cf8073005603544979747057e244a06ac14f0716467471c407381d2127429186d100e60e2c47e819d2ef501ce3cf80090da203a41bf89e1020603d41b980730bce21fa039c4810f3e002436880e913c212746be8373021601cc0ba822305e901ce08581750b0901460ca810301d20dfc1c483730a1a00241a886d10f3e27840398050811b0d843434073829e1474068850d06a202340fd80732dae0352046c14f01a2143403e80730812114404196790119014666c8cd700a205fcb6b405196d201440ae87cc81d303a4368879f055a1d62074c0e90da21d74ba7879f068a1bfc346872305c2120436880090a420bdc0858142868b1b443cf834d05c2344c1a286c2869b1b444f543458b960f9a1a0d3b317bd080e0028202828710bc0a14323800a3082185c36f07310c1628e83e285c700144ab42e1800a1f92088c1ed0221034e3c280d2857700141ec42a3800a30520f9c59903e50a3e9ef800884df001429a425f851e0e0a12cc0052ed508e60029640845700146ef421f800a13b2105c0052ee907ce2d483ee837b09444c640d181a238e2066c043019906ee22883df060906ce19d8c24835333b422880aa834f069c20041a585ee00220b3d46b0dd21bac10f4147876a0022098c23903e103fe22892932f4503f68a08fed21d23d3436094951cc9035e00284ed034a1a6204bc0050ba21a8a031c4012ef5009e03582c913b90026004800500c65dd46ef80ff12ae30e42e58097029e10940138341089204c420780d71bda05fa06bc42506160d3c0b384e4804f018c004800501fe30e430c814f25a610944ab80d71bbe5dd404b85cb0bea189c1f78027089207446f680fd2f3e2e5466c8cd718ae196419783b30ced03fe07f8147030b01640fa41478012018c00281470ba25904276825e828f0d040a3870f084a001407f81bd0ec626fc5c4817f80fa030c2288cd6828f002407f8059071e0d32098c0050ca65904688410982fe2f8207fc423083a00240318005029e0aec32985d12be210fa07ec005004e072c105406380c61e7c07e82590c9a18fc1d582e3068903f60318009000a0de415680ff029e19b419181a906a2195428685f50206189c03e8109243e0db40ee81bf262a01cc33b80fd081211442a3808c80e701cc62d8ce5192e253c618410981aa286cb6540d598a602b49258caa810b0d94616408392e602b2031c103001200140a7864d051e018c73b832304065c2421785290c725eac392872314d642bc86881b314d1018e362874b07020422004c423000a0024327842f001a0afc002836928a10026002814f0c82193c004825907f60984211841d088620c4bbf843f149a5332004c423000a053c00482a705921904106870705f20bc4021804d05b60b8435782570026) (ReplayFast.packedGroup 6 0x19467687b1015602fc03e96bb248e30d41a8836706fa583406f40d1815601f44e788450fc2079c0328ced2176147c2908ce319b6034408f40ff80fa01dc657879b18be090c0328ced017242ec110852119b6034608d80ef16f902e609a8137027231fc67186f92b5d01de03283b519d90196055807d0ade114459180650f5650f4b5d8b7d017201dc66d82a509de492c0dd8c5f018233441d880d081730194a1e8b7d015602e4591807d08a207bc0ad81512bce06ec45881b50fd25eac1a8818e817302ac03e845103de02e428695e701bb22d48d380dc81730194591807d0f3202ac22881ef038e579c9aa80ff116633440dc87e102be045405c8cdb023650f45be40b9815602fc62f866d03de01f422895e7116622440dc80b900ca1eac2b7820319c6068c36f93b509e6044c1ed84710dae06bc0d041a383461c32101c6ed066e068e38886c70da6068c64541c780ca2c8c0e382a52ad105ce969804e829b2df427e818e80cb32bc59180ab00fa080c131864517c20534032815b02de05cc62f414d80fa1e6405584510ade0534277935501fe334405f8cc118bd0536055807d281258a410e814d18bd080e65780ab00fa114490888490f9e037459180ab00fa114465783b7038e1bb4ab4850d236215bc0a986d731323e842fe812f0b4907ee3f6816b031d077e2fa960483b707a41d688450fc23cdc98141cd885e090c7a440ef82062c8cb2b8caf00fa07343d481f7016a519c07782870a1a3344671813903b6045400c86450dde55b409141db995e01f405592950e865dc20eccf5d1e9a12fc7ab41cd885e595c0818caf17c202ac0be8b22837b065406584511811025ea288261012e001e2128009076a001c69c409784c251441488651001200342128a7d033255742908d68800f0024145809701c9000e001800681ab000c06a41b380060d020d8c0030365020e0018082810b000c04241af80060a4a0d5c003081506a60018af480fb000c03e41a780060e2a0d0c00307350676001833a8337000c66c4199800608d20cbc00317bd06560018c32831b000c1f6418b80060a820c4c0031d89060e001836082ff000c167417580060afa0b8c0030901058e0018d1282bb000c4e4414f80065cf20a5c0032cb104ce001819681fb000c30440f9800619ba07bc00315fd00a6001802881cf000c63240a180062d62024cb3d1fdd011600182c2802f03dc050870f01fa42fc07c91291eb2399440187d90066171c3138045083643fc16e9121002e0124a6490811f620a4404084c302a2039a07ec00328a209845ef80fd0842003207ec42501f719cc01840a18006108400680a11ff503e6212803081533d7439c8f56814310940ed80308117000c09940718006101a027c003029d00e640880130e0a01c402780391ffe028401892b300623c947f683c71fc101c6009804f01421c1404582d500e21002050c291034e58b2028c051084d013e00988110e0a028401c804e8143000c00987050776091c3ae8811001a3ffc7f68ff900fa06a425f852119b50176468823c8027000c00483b50b96189c2fa800d0e0e148437f878900fa01741719465173e03a40ee81c111a20d441018815062e095c32a80132d96102a02ec0090a421c140218b9f054e5c8201cc29100722d9401d8303183d014602780b5082e0a44028810500ba307c01cc49d007209ea028c04300ba0bc41dd80310b86452c5c4805104f639e421790e320e608fc39c842b0e69017600680310b861c141768b25042a1ffc4698d49251629f431a90e480a32e2401d827a809f010c20080a10342066c02e841701520034200819b0342022c16a803105e20f44382804f08aa0142054c105091e0bac0b187c112e200ec6c3405d8802066c0d080a10206022c16a80310086109c2d5805d091e0bac3e0824704ae25c401d8ba30532435a02ec4270b5610040cd81a10142022c16a8031009e360c6d5404f8006499c081835305e21f04188870504b625c474c40498076204401c803108420034024804f1eae0ca4890832721f9012614882d50091013e0188739001a00ec40885bf009e0af4028404f8066086ca6487fd21fe1edc1288673042d012614c976500a100ee01885bf00763d3401990e30e72012486d8017299241cc14c83bb21890126018803b21c61ce47a68033007216fc35c801720e60eec862875d0e260a6440088c311ee437c024840124d242c4a1e83c88093041c60f403b806216fc01d84bf0092092410d880310ae240c7ab4049809e00c201dc003049200e40188cd90076012473c804f85321c741dd90d08093060c06d87391cf2215434a829111524a1420085250312156a01dc2490062012406d803b1cf21a6c83d829907764332024c03122263d5c73c862d033242f201cc49d09ae133401c804904d6022a024c0310d72438c86f87390d3603f48584039899a135c24e80310b7e10bc11f935f21c6437c39c869b0d8223c4402808b05220852018c049225600dc7ad803100721c140484049806e3d6c217823f1ffa0124893831b21ce4d7c25f9122809317d401b8f5b012200c201cd11d006e3d6c02490e706361c3c88e80490072439a024c0490966448a024c003218201248958ffd006e3d6c02785cd198609040549058809f3ff4893944d2b21012625c8ffd006e3d6c55c935e806f)))) (q (q (ReplayFast.packedGroup 6 0x2dc0ae8015004a286c0558c1d0aee02b404188b5234e2f24587806d05120a140d94083802a020a055cbc9015602e45b38015010602ec0bd81a7009e00340c593290ec6249a05dc0b7015a07bc0ae8015010615ec45a91a701c202fc62940b9815a00540418015048a02dc0ae80dd0af502de6558015802a2f24055c0ad011f01b45874015800a308c00a80b516cd005603e8013008a1e4c0028c23015a044450480150772023c2e08629015615342aa8ca9194a0f2caae81d7109e06ac6518ca70cae0a3496b83dd0f921fdc43986e11b360ce41fb930b191902ae2178f56811f004c0228793015a04441958ca308b6557458789011952329438c854d02da04944c2811b194e32343a289cb06a257f4238834718d614bc13b8137114609f46294015885e01f405b80ab038600540068425057a06240a784450355005605b808f017200541ea80bb112e133c38740bb8f52058c1049630802b023c21780b9016e02ac20981f7037e1ea400980bb017a0864a57801510963d5429d8f571e2612dc27840bd811e10bc05c80b70176104c3d480bd0e12384c3748b3102ca329205ecbc9011e10bc05b87a926ee0044485926a817702dc5e4842f0156116c0e082cb2f92062493540b98172058c3d4808f016e173ca4d83e68173023c06480b7885e3d32055d45f011f10bc7ab852100260114652855516ce009600280b51845006608d8161003204e40124085887630c2040d43d07825eac1768043287a02dc0478401028e020448d87ab0b620bf4c4c862507cd01de9c188b1118a1fa445788350aa61c6c1ae946314c2496416681150d720dec179407180e24bd2037c1b718ad019e06086570f3607b41c988491082211c3e7887511b20a3421997a700ce176c31586290ff217e438b88c704e61ed437083e480c7196441088e31212077c33f402183de0082013c5ed262d00060f08000802703a40318651010a07440e5800500c601dc013801300de107c2be8753166a2e24bbd9543020e0b9c0ec80d3041e205418a826104ae0b043f94085800a065403183b5166a0e14013801300de107c2be87530c4e0d4422487a300ee2e2406386552dc2308a03bc027185901be0318753004e0e2417b80051bda30b2031c6d105ee1e8c3aa871f13a2009cbb08005021630b2013c6dd04be0842009c0130ca20014a3281dd00261b4431f97ff051e06943138b35032a61c4074828b06a217d415d83350caa018cb658c248027004c3d182f72ffe519421381c3011e1b4428f987105fe03a40cf954f0eaa24dc16a86b113760d4416391ff024e0212009c7a30a620e24006955d000a0352003c0070019002e0028194800f03ec8724005800e004c21181850026002c013800505221094026842f047e0b8c03740078016004c013800505220b8c5928261000d009e00582910026174411c80770522004c005822b01ae0d2c01340778522087c2d740138062002c022862d00f9002e36880890da2002c009875d078a5e92005c0130522040c03b83c1056a002c01881d32c861c7411d80db0d2a1a6c93c80aa80170a44081807707825dec15a80130062139c00581d32c861c7411d83d301b6213c2c886950d361ed405580bd093203c40b4400b8522040c03b83c12ef60ad4009803103a6590c38e823b0016036c34a869b0156126427b80f12e2a05a4950971081573fd414a907a80ef004c0188733093a1b74bb3906d06e601dc05580b90176590c11d824918920f4a05ed71129521fba05dc291027e52b41dd87a3023a38e402740898112005a05cc0130dba0bdc007846a8157004cbb38291071d01de03b800f0026321a03bc0130dba1e8c3aa871f13a2040c14882f7172a0a6c15a8123030d004e36880090f46108c2bf842300ee004c212810300120ed40e2977b01d217d4004862706a21d3431c89010caa257c0cd407788460d2c04b4013809a004c04b4073a8c6298416696b8808b2c8c0328ced076a01cc02280ab00fa32bc131864517c20a5c11882d7186a2df4189958b043a08a44208c5f10325ea2039c0450156079c0328ced00fa326c0688b7d00ee32bc32281cf30121bbc424964719b6046c0fd404580ca33b41da806519da03bc03e8caf01562df40228d9119a101165be8073008a02ac03e8caf139e210440c839303ce0194676955d19d205b405d8c5f017e0adc05c829e81774f341ad4073808a30d40688983215d01160328ced00e603bc0224073815601f465789cf1082206442481cd03ce0e1c1b78b7d193601cc62f80bf056e03ac05cc21d026e04e463f940919c501ce1b78c9b06a202ac03e89cf108220d4422882f1092079c05c8d9101d633449fa866d198208743408c7f0ed20c22022cb7d06a202ac03e8caf139e21243f68841008a14340f38a3d147230d448d977119a2037c05c80ff036a02ec05e814d02a6052408c8117079a01ca07fc07d0f360e4c0558da7053e11240b68443080633a206fc0ab008a143448d807d195e273c420881918be02fc15b821d071e095a068c06501de33b2022c0ab03ce01f406880451936037c657879b139e24944228ce30fc21774afe8c7e81bf011464d8065310633b2022c0d10156079c0328ced00fa42ec0398077195e1e6c4e79529124a076c4248ce3008a20fc28d8cdb2aba1304257960f19d1034607f80d1195e) (q (ReplayFast.packedGroup 6 0x2f6a01fc025007e5574bc183f7035a2f6a01fc84711b2009401f819680bb2b6c007802500a2029c5f0819703d24c1442388d90f52148448083f5089200fe4c98997007e2f52015c00f1692029c0288adb001e01140058197004a07a49828841103249145a182070cb21ea44cb805d0a420fd40cc802b17a901760cb81e9260a21243f682c517ad0146007805117ba065c05384510879013605a804c80a302d4004800f035200c2007c01305fe003c48d404d800a2e72014d337249a002a013c14b0ef5008622897a3116e018a005c00b076a00a2005cc5b004e008403d804d00a20dbc0054051804e0084028807a804300841b3804daf5600a60138c52801700140054027805201b40028075009a009c5ab40298052013600280b5180500ae03392ee8053316c0368061000a01745d28afb00ca0134601802b189e00a40b5890100dd0136032806d00c2001402e8ba5169600ac026406595f614342908c5716ae0184002805d174a06dc0b0816b063a313c6018297189500ae3d4802b05fa0c2c0df945e80c301140098c5a807f019c01f40518026002402e85f3174901366278061000a00a40068075089e3154aae8c59009a02d45ab404d8e36508c40981ac805301d462783572ee2116c62a400b808a01745d2800b03d60084b498c4f0e3601d4228802916aa0d742a99383115e22c441a87e9118a01cc35c925880535f5c5ab400b816a15bc010800b0496302c06581bd00f6199c97a80690a9e15145a58c57180e0c146028513009900866278021000a00a45748b0101ee02941da921f30722bf40ee8065158900a6b928ae8804300844a2800530ee302a010c005287a0ed4086802130ee2d2a010cc4f076a00a43d580212d763022010c02100a201da010c021019500a601480e7000a0654c1c80a12c3a01745d2845103d501ee0028c0080db01740f58ba480d300140ca97d71801017611f805c80cb114403b405d80c261dc02e4061800a300a02ec075004a2e9457d842f02f9009ebeb8027180501462288074809b0014574403f8cae21ba01dc31f055100e69c48849107e1fb41b185550e3201ec0c984b111f5009e17f804480330bd416682f90fc60dbc071401782b60e4200ac15715e1000e2f38405021e1d7c0e581c303a24b143f9400180020244000945104c2001400a84d929c229f45eb80170a3e000a00bc005173a2f742a880b51685005600280150002005ca288261173a2cec01d80090c82193c3d4826c802b0054000945104c2065c013800d1fd200e400b80190012051c0724039800251441308ff91e4a005426c94e11fda560c5eb884f094e1ed47fa8107166e01845bb8fee803300c495a8417007d00560008091000244840028ffb28a20054a70889d21c9005600b9129175a4392000c0150002002200ac015007220440188705003100e600a8039082e20440188705000a00fc02690c31eba03cc0629102809b20443828031002a00e420b803b007f00147fc8fed1ffe3fc425f82492b5100560c881f100a623ac01f801508ee08fc0278429102200c43829141000a3b3c70c849d08f632ec13d869b0e721b0447388f110b6201493f8215082e3fc201fc1f100a60c0c01f81f903220054027870510220b4cb6688eb00a2553c0a040019022001402680011b55005600a80310e0a2044009804500335e5405492b5049a001459d873914f900563828811000a11dc11f8ddd0e0a14842c3851f000a004c00081311d9e013405a80188003147c2908705002a1bfc009800100ba010cc1681fe80bb1c142c3800505c60b5400cc3a504e9000628f85210e0a161c0028001074a2e2400c804b931206c200cc2f10a421162000c51f0a421c1400a82570c0200641c3800100b9006600283b509b500562c3800502e249ec5c483771eba3d347a980691e49000e00285210a1a0ed4009811500061bf4175826128a201f4022801517b22b6c5ce8793027208840218f9b305a34ea001c5210f520ed41eb8261002e0394c678142800305bc290851f076a000c286800d08b6004c02281eb047e01940008a23198e030c5138c75194a0c7402589ce800307ac0328013008a1e4c1cb813b016a00640368ca3194e31ac5b3865701821b9c2aa811b00023ebc0668c8c80db07ac11f806d063a2d6c639826106c6195c495406d82c2273c4b4896516e2012e0339370803302b404e804b063a0062032c013008a2c5c05a8b0f014a31dcbb840038026143422481eb008a0ed428f852113f60ccc5cf816f02fe000c1aa80a4800706ac0018160804f11242fa809701f5009601380252dfa02da013c065015a009c00a8bc9085e023c7028f5680cb009428680150dae0e9c37694372b8217f40c48e12804b0094013c2ff000a308a012c0bb00fa02b404180b702ba00540128a1b015630742bb88b5234e22bc44d8bc92432019403683db01722d9c6298027194502e60609889161d01b601280b70156307405680b917922c3c217806d1ee102e65e480b7002a009450d80ad02ba02ac60e8577115e21ccaaa8083243202e405e89bf19464fd462940bd979202dc00a8025143602b40ae80ab183a15dc45788732aaa019404192191136328c5b38c530a5e11c428193f480cb019405b40bb815632a205cc02516ce02dc01280ab183a02b45e480b903362c6403691aa8173) (ReplayFast.packedGroup 6 0x8343c480030061011e1a5826080372c94007400b8036002a001c003256900fe0b9800a807b0e7400540359982002a019d5af001500be0019012805b58ac005402b80063682014c0031fd9008e0018f92803f000c7fb401d80063e2200bc0031e4900560018fe88027000c7ff401180063fba004c66d0015001e01a80db0e72164c8ef4003800e000ca28813d007d000e007801d000e098412b85e7002a0024008801700260bbc1788f4b0102173401586c904ca1b4418f8003236e013ca33856c802f001c13082570bce004400982f109d60aa2009c00704c204f400a801305da005a009c00704c204f40028009047e089c009401d80460054164813d002f0014004823f000e0402009c2131006215c00940158022000404d4013800e393c7a64009802e005401182c900220bc400480130b9609bc09e8033047e00140148212802f004400a80230592000417a40158062007400a8033047e5b6440187c5000e0014130803d00220bc400f82ab000a007400a8017077600ba00fc01d002a001c12b823f00665b64400883310061f14002801f089a00b201ec00704ae00cc11f802b003d00be11f928b00665b643fd880f0b8634fcc5f907304e215d2014c8030f8a00a2016cd3f078662fa014c00704ae00cc11f801101da007e69f98bf303e012200ec001002f00cc11f800700220bd412b80050426200c3e2801d0052005c00a94f3003e4a2c8b0802b22d9005e00b89fe8053004417a800704ae0074014802d002a170c019823f000a084c40188570f8a53ccc18802300564362016c01702a242ea015c01127a247741004029847e001444e80151f45007e00383a0803b001c008814505e9004600e80470112004200ec011002b04f40114011807e003c01580110052001c12b822d0452005417586ab0b9a0b2406c801d30865ddc01697ab000a136a00ac0292f5600440038257045200a401582f9003e0b340038257043a001400a401f820a00a401780110086007c1ce402f800202c2015c00f0047001c130401d85be036419e828317624e3200dc2e50dde0a740964015832a02646078c2315e2136c4e7882d060d00460088029000e005405a806b0002006a00ac0110052001c081801505d602d400e80ef03ee008c440817906d608ac1234023802200740fb80150256001c12b83f903fe0c343b8401d80220054003826104ae179c00e823d00b6017c475401d8022005409582eb000e095c13082db07f207fc186800900026264658820d012623aa00ac00704c200a400282f90e0a0054003826100520be416485cd04ae179c00880af003a012c04a82a8803b0c3c04f81fe802300a4bd5802900220074175800500560754bef802e803b0044014801b808e0be2008c0292f56001c00d82eb04c21c1412b85e70d56173406c82c9000a00a401e823d0046004400e8177188a005201ec005047e001c00d82eb044e084c3ff88d304c2095c2f386ab0b9a0364305870505920b3416b803d169600c40ab85c315de2bb43a08636807b001c01e8256803700a4bd5802905f2001c13082570bce013411e88d1093a001c12b82610bce08f401482f90002041411f800505fa03a400d84fd1cf5006e00d80510552059c0044051812a0c2c721404d80520be4003825705b60fe4117830d0002001c130989919620834a35800901ea0ac413f83be809708f4185801d2eed00f605980a3007900a617382e90051011e003800f28a23ac42e680fc80832c3c0388b1e807f0014a5e802e807b0c3c0ff402f800e078a014c02f005200148588fa302a2009a017c005297900a60038f4c804f2bc41bd83890031001e00383d1004d001e01381f100ae31b455c800f0002001c014807f011a07c418186050f520e7ca338cb131320f9c468833102b235bca2f4029804e07c4000957912022342003c02703e201640298001000e022c12e82c6800f2ae401381f1001e002405a88d100b2014c000800d026600a422281f3000e1e143bb85e106e900a620d8040800f01f49458006804f0d2c55c800f000a095409e860100521ea4013807f0df61c14132831f0c3e00bcad68086804f00a409e802708b600f41ac818c807b2ae40078029073e0bd4002813d092e47fc73c90b1007a0b6c0258ab9001e180401487a90606009c17a803d0b52116c35780f904aa011a01ec2f90606095401e838f10c65ada013cab9001e00a41cf81fd05ea1ea4302813d001a240401383e70c8607cc199819a804f00a417c8013004e0a9c1714027801a00a43d48ab9001e0c0c0028255007e03540138047807a25245c7402785f20dbc17a803d10c6009cb5b403f9572003c002813d19be085440088c305ea00a41cf8901092e07f40f9820d0d2a47fc73c86bf21d100a655c81c90606001401482f900720034099818330ee02d41b780f5007a07d406780592dd21b6a01cc00f05ea0c0c3028601011600f403c80cf00aa016408786b5007232c41634039827a138cc4840299572003c1818601000a1bec382870104ca187c014800d0116097402381f4805311240998183044a097405982d0801f00e41da8175009a003c0848adb03ca013401c800f02ea065c5ee80a7008a2d0c9c1807700522efa01cc04d0072003c5a4403996862b6c007802500a2029c5f0819703d24c14015805d007e06645eb955d0072))) (q (ReplayFast.packedGroup 4 0x136c00186d70df604f4002956d003e00a46168af10976056c00e81f1002d004600187a9000a32c4c4c87d109b5002e0018047001204f42fa80050026004435e800a8027000c0278005006a136a005c00303060cbc0ca865900222e5c53c87dd28da0b64ae08b130af222841194009801214840238705073e000409e8003000a343461640098006011c38386ff0e0a000428685f5000a013c008800b007e002409082f48023000c0c1832f032a19649fd8c30801700b40054007803a00a400a801300220ffc00b40038006001c00c817102c6173406c86d5001d0066001801a800f0064000870f0026000c09e80290002007c25c801505fe0114c3b80250522003c2178f9b02860c84758801704f204bc1fe8037000e31dc0204019800661dc012800f0522005417c8321004d000e02386010032000c164826505da00ea001c0190002007c023813d0052004c25c800330ee329400c8001003e010c00a8b1902b60c7400b8c7500f21bbcab640038032000402182ff008a011c09e80290bea01f424e86d7025216c40099141007a1964c5080130f2600ac38b869704e6236c00186788033011c09e8029002a0074018801f0976055458c8015003a00c400f815505fe61dc36b80188063007417f8045008e04f401486ff0e0e1c1400996ef0d2a) (q (ReplayFast.packedGroup 3 0xdf4015837f06ce000435c80028003002490f81c10002143400580350752003c0068005002e00041308257027a47fc01b89bf000d0036002802d0606009401c800c8017002415986ef170237e4002801100fa001401980210015009e08d802e804b00243d58b81055d005e1d180088023009c00b40098012003c01d8025000a009c7a48321002100ee004842e8007000c0424037800606c201ac003030100c60018b96805b000c0c1402b80062d2a014c0030fb9009e001820e803b000c623401b80062bb200cc00315f100560018af68027000c04c401180062bc2005c0031861002600a80030012011c002800b0022) (ReplayFast.packedGroup 2 0x20ed40044001800a004c00497ab00fa0024002837f000e00743cc801906fa00ac1a8800100061ae436b819d0062009a003c07d001200143c9837d00560d9c00080030d721b5c176819d0062008c08d80151192006a001c00500121eac19b8029003d000600480050a1a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35318 : (runProg 6 (evenMask 217) (s35318,get4 s35318 0) p35318).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H4 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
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
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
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
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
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
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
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
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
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
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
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
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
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
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3935 := (m.poolC true [35] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4149 := (m.poolC true [13, 35] [16] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4213 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5973 := (m.poolC false [3, 23] [30] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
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
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6171 := (m.poolC false [17, 18] [46] 0 0 (by decide))
  have Z6177 := (m.poolC false [17, 23] [30] 0 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6263 := (m.poolC false [18, 36] [46] 0 0 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6295 := (m.poolC false [20, 23] [46] 0 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6315 := (m.poolC false [20, 34] [46] 0 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6353 := (m.poolC false [23, 27] [30] 0 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6415 := (m.poolC false [24, 34] [46] 0 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6471 := (m.poolC false [27, 40] [46] 0 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [18, 20, 45] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [18, 27, 40] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [20, 23, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [20, 24, 45] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [20, 40, 45] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [23, 24, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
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
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  intro h24 h36 h70 h76 h82 h88 h90 h92 h100 h102 h110 h124
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s35318 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3493,(R Z7220 u82 82),(R u1 Z3 1)⟩,⟨Z811,Z4498,Z811,Z811⟩,⟨Z1897,Z5316,Z1897,Z1897⟩,⟨(R u124 Z2682 124),Z6339,(R u124 Z2682 124),(R u124 Z2682 124)⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),Z3694,(R (R Z7408 u24 24) u88 88),(R (R Z193 u76 76) u100 100)⟩,⟨Z1063,(R (R (R Z4741 u36 36) u76 76) u100 100),Z1063,Z1063⟩,⟨Z2108,Z5634,Z2108,Z2108⟩,⟨(R Z2885 u24 24),Z6508,(R Z2885 u24 24),(R Z2885 u24 24)⟩⟩,⟨⟨(R u65 Z434 65),Z3879,(R (R Z7544 u24 24) u88 88),(R u65 Z434 65)⟩,⟨Z1356,(R Z4965 u76 76),Z1356,Z1356⟩,⟨Z2231,Z5840,Z2231,Z2231⟩,⟨(R u124 Z3108 124),Z6679,(R u124 Z3108 124),(R u124 Z3108 124)⟩⟩,⟨⟨(R u79 Z658 79),Z4180,(R Z7828 u110 110),(R u79 Z658 79)⟩,⟨Z1540,Z5167,Z1540,Z1540⟩,⟨(R Z2502 u110 110),Z6131,(R Z2502 u110 110),(R Z2502 u110 110)⟩,⟨(R u127 Z3255 127),Z6873,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3542,(R Z7258 u82 82),(R u65 Z27 65)⟩,⟨Z925,(R (R Z4560 u36 36) u100 100),Z925,Z925⟩,⟨(R u102 (R u70 Z1963 70) 102),Z5362,(R u102 (R u70 Z1963 70) 102),(R u102 (R u70 Z1963 70) 102)⟩,⟨(R u113 Z2744 113),(R (R Z6374 u24 24) u88 88),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u102 (R u70 Z282 70) 102),Z3739,(R (R Z7490 u24 24) u88 88),(R u102 (R u70 Z282 70) 102)⟩,⟨(R u70 Z1110 70),Z4810,(R u70 Z1110 70),(R u70 Z1110 70)⟩,⟨Z2138,Z5699,Z2138,Z2138⟩,⟨(R u49 Z2930 49),Z6551,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R Z484 u26 26),Z4004,(R (R (R Z7561 u24 24) u88 88) u110 110),(R Z484 u26 26)⟩,⟨Z1411,(R (R (R Z5018 u36 36) u76 76) u100 100),Z1411,Z1411⟩,⟨(R u124 Z2280 124),Z5958,(R u124 Z2280 124),(R u124 Z2280 124)⟩,⟨(R u127 Z3152 127),Z6746,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u70 Z708 70),Z4243,(R u70 Z708 70),(R u70 Z708 70)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5204,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2530 113),(R (R (R Z6177 u24 24) u82 82) u88 88),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3292 127),(R (R (R Z7083 u24 24) u88 88) u92 92),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3614,(R Z7303 u110 110),(R u65 Z65 65)⟩,⟨Z972,Z4624,Z972,Z972⟩,⟨Z2025,Z5404,Z2025,Z2025⟩,⟨(R u102 Z2789 102),(R Z6402 u92 92),(R u102 Z2789 102),(R u102 Z2789 102)⟩⟩,⟨⟨(R u15 Z309 15),Z3769,(R (R (R Z7510 u24 24) u88 88) u92 92),(R u15 Z309 15)⟩,⟨Z1174,Z4897,Z1174,Z1174⟩,⟨Z2154,Z5747,Z2154,Z2154⟩,⟨(R Z2990 u26 26),Z6591,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4050 u76 76),(R Z7651 u92 92),(R u79 Z555 79)⟩,⟨Z1483,Z5062,Z1483,Z1483⟩,⟨Z2347,Z5991,Z2347,Z2347⟩,⟨Z3199,Z6787,Z3199,Z3199⟩⟩,⟨⟨(R u79 Z743 79),Z4320,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5251,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2547 49),(R Z6207 u82 82),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3352,(R Z7117 u92 92),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3647,(R Z7341 u92 92),(R u65 Z129 65)⟩,⟨(R (R (R Z1022 u82 82) u88 88) u92 92),Z4680,(R (R (R Z1022 u82 82) u88 88) u92 92),(R (R (R Z1022 u82 82) u88 88) u92 92)⟩,⟨Z2064,Z5490,Z2064,Z2064⟩,⟨(R u127 Z2840 127),(R Z6459 u92 92),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R Z378 u24 24),Z3830,(R (R Z7526 u24 24) u88 88),(R Z378 u24 24)⟩,⟨(R u90 Z1271 90),(R Z4931 u76 76),(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨Z2186,(R (R Z5776 u36 36) u100 100),Z2186,Z2186⟩,⟨(R u63 Z3030 63),Z6635,(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨Z588,Z4142,Z7739,Z588⟩,⟨Z1515,(R (R Z5128 u36 36) u100 100),Z1515,Z1515⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6015 u110 110),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3232 63),(R Z6819 u92 92),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 Z760 15),Z4440,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1787 u36 36),(R (R Z5276 u36 36) u100 100),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2621 113),Z6263,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3434,(R (R (R Z7188 u24 24) u82 82) u88 88),Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3500,(R (R Z7232 u82 82) u92 92),(R u1 Z8 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R Z4513 u36 36) u100 100),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u102 Z1906 102),Z5323,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R Z2696 u100 100),(R (R (R Z6356 u24 24) u88 88) u92 92),(R Z2696 u100 100),(R Z2696 u100 100)⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),Z3701,(R Z7419 u110 110),(R u70 (R u65 Z221 65) 70)⟩,⟨Z1071,(R (R Z4758 u36 36) u100 100),Z1071,Z1071⟩,⟨Z2113,Z5647,Z2113,Z2113⟩,⟨Z2897,Z6534,Z2897,Z2897⟩⟩,⟨⟨(R u65 Z446 65),Z3886,(R (R (R Z7548 u24 24) u88 88) u110 110),(R u65 Z446 65)⟩,⟨Z1366,(R Z4987 u76 76),Z1366,Z1366⟩,⟨Z2240,Z5846,Z2240,Z2240⟩,⟨(R u124 Z3118 124),(R Z6691 u110 110),(R u124 Z3118 124),(R u124 Z3118 124)⟩⟩,⟨⟨Z671,Z4196,Z7848,Z671⟩,⟨(R u90 Z1544 90),Z5175,(R u90 Z1544 90),(R u90 Z1544 90)⟩,⟨(R u49 Z2509 49),Z6140,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3259 127),(R (R (R Z7039 u24 24) u82 82) u88 88),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3557,(R Z7273 u82 82),(R u65 Z31 65)⟩,⟨Z948,(R (R Z4564 u36 36) u100 100),Z948,Z948⟩,⟨Z1977,Z5372,Z1977,Z1977⟩,⟨Z2755,(R (R Z6382 u24 24) u88 88),Z2755,Z2755⟩⟩,⟨⟨(R u70 Z287 70),Z3746,(R (R Z7495 u24 24) u88 88),(R u70 Z287 70)⟩,⟨(R (R Z1124 u82 82) u88 88),Z4852,(R (R Z1124 u82 82) u88 88),(R (R Z1124 u82 82) u88 88)⟩,⟨Z2142,(R (R Z5712 u36 36) u100 100),Z2142,Z2142⟩,⟨(R u113 Z2946 113),Z6562,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u90 Z495 90),Z4018,(R (R Z7565 u24 24) u88 88),(R u90 Z495 90)⟩,⟨Z1447,(R Z5039 u76 76),Z1447,Z1447⟩,⟨Z2303,(R Z5963 u82 82),Z2303,Z2303⟩,⟨(R u127 Z3163 127),(R Z6754 u82 82),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R Z720 u110 110),Z4264,(R Z720 u110 110),(R Z720 u110 110)⟩,⟨Z1629,Z5218,Z1629,Z1629⟩,⟨(R u113 Z2534 113),(R Z6182 u82 82),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 (R u124 Z3296 124) 127),(R (R Z7088 u24 24) u88 88),(R u127 (R u124 Z3296 124) 127),(R u127 (R u124 Z3296 124) 127)⟩⟩⟩,⟨⟨⟨Z88,Z3618,(R (R Z7310 u24 24) u88 88),Z88⟩,⟨Z979,Z4636,Z979,Z979⟩,⟨Z2030,Z5416,Z2030,Z2030⟩,⟨Z2794,Z6412,Z2794,Z2794⟩⟩,⟨⟨(R u79 Z334 79),Z3794,(R (R Z7514 u24 24) u88 88),(R u79 Z334 79)⟩,⟨(R Z1180 u88 88),(R (R (R Z4911 u36 36) u76 76) u100 100),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2164,(R (R Z5762 u36 36) u100 100),Z2164,Z2164⟩,⟨(R u124 (R u90 Z2995 90) 124),Z6603,(R u124 (R u90 Z2995 90) 124),(R u124 (R u90 Z2995 90) 124)⟩⟩,⟨⟨Z567,(R Z4078 u76 76),(R (R Z7674 u92 92) u110 110),Z567⟩,⟨Z1495,Z5072,Z1495,Z1495⟩,⟨Z2354,Z5996,Z2354,Z2354⟩,⟨Z3203,(R (R (R Z6794 u24 24) u88 88) u92 92),Z3203,Z3203⟩⟩,⟨⟨(R u79 Z747 79),Z4340,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1712,(R (R Z5258 u36 36) u100 100),Z1712,Z1712⟩,⟨(R u49 Z2551 49),(R Z6215 u82 82),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3392,Z7135,Z3392,Z3392⟩⟩⟩,⟨⟨⟨Z152,Z3663,Z7356,Z152⟩,⟨Z1027,Z4698,Z1027,Z1027⟩,⟨(R u102 Z2071 102),Z5591,(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨(R u127 Z2849 127),(R Z6471 u92 92),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u70 Z390 70),Z3843,(R (R Z7530 u24 24) u88 88),(R u70 Z390 70)⟩,⟨(R u90 Z1321 90),(R Z4937 u76 76),(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨Z2191,(R (R Z5782 u36 36) u100 100),Z2191,Z2191⟩,⟨(R u127 (R u124 Z3045 124) 127),Z6647,(R u127 (R u124 Z3045 124) 127),(R u127 (R u124 Z3045 124) 127)⟩⟩,⟨⟨Z618,(R (R Z4151 u36 36) u100 100),Z7757,Z618⟩,⟨Z1528,Z5141,Z1528,Z1528⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6024,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3237 63),Z6837,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z764 15),Z4456,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1808,Z5291,Z1808,Z1808⟩,⟨(R u113 Z2632 113),Z6283,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3452,(R (R (R (R Z7203 u24 24) u82 82) u88 88) u92 92),Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3521,(R (R Z7237 u82 82) u92 92),(R u65 Z19 65)⟩,⟨Z877,Z4524,Z877,Z877⟩,⟨Z1923,Z5345,Z1923,Z1923⟩,⟨(R u49 Z2719 49),(R (R Z6363 u24 24) u88 88),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3719,Z7443,(R u65 Z232 65)⟩,⟨Z1076,(R (R Z4774 u36 36) u100 100),Z1076,Z1076⟩,⟨Z2121,Z5659,Z2121,Z2121⟩,⟨(R Z2910 u88 88),Z6539,(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨(R u65 Z452 65),Z3978,(R (R Z7552 u24 24) u88 88),(R u65 Z452 65)⟩,⟨(R Z1388 u92 92),(R Z5006 u76 76),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2246,Z5856,Z2246,Z2246⟩,⟨(R u124 (R Z3122 u92 92) 124),(R Z6731 u82 82),(R u124 (R Z3122 u92 92) 124),(R u124 (R Z3122 u92 92) 124)⟩⟩,⟨⟨(R Z693 u6 6),Z4210,(R Z693 u6 6),(R Z693 u6 6)⟩,⟨Z1553,Z5186,Z1553,Z1553⟩,⟨(R u49 Z2515 49),Z6152,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3264,(R Z7047 u82 82),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3582,(R (R Z7279 u82 82) u110 110),(R u1 Z37 1)⟩,⟨Z952,(R (R Z4574 u36 36) u100 100),Z952,Z952⟩,⟨Z2001,(R (R Z5378 u36 36) u100 100),Z2001,Z2001⟩,⟨Z2775,(R (R (R Z6388 u24 24) u88 88) u110 110),Z2775,Z2775⟩⟩,⟨⟨(R u102 (R u70 Z291 70) 102),Z3759,(R (R (R Z7502 u24 24) u88 88) u92 92),(R u102 (R u70 Z291 70) 102)⟩,⟨(R Z1150 u24 24),(R (R Z4863 u36 36) u100 100),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2146,Z5732,Z2146,Z2146⟩,⟨(R u113 Z2955 113),Z6568,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u90 Z505 90),Z4030,(R Z7584 u110 110),(R u90 Z505 90)⟩,⟨Z1465,(R Z5046 u76 76),Z1465,Z1465⟩,⟨Z2319,(R (R Z5975 u24 24) u88 88),Z2319,Z2319⟩,⟨Z3175,(R Z6762 u82 82),Z3175,Z3175⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z4276 u36 36) u100 100),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R (R Z1654 u88 88) u92 92),Z5239,(R (R Z1654 u88 88) u92 92),(R (R Z1654 u88 88) u92 92)⟩,⟨(R u113 Z2538 113),(R Z6194 u82 82),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u127 Z3300 127),(R (R Z7092 u24 24) u88 88),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3633,(R (R Z7314 u24 24) u88 88),(R u1 Z104 1)⟩,⟨Z986,Z4648,Z986,Z986⟩,⟨Z2050,Z5447,Z2050,Z2050⟩,⟨(R u102 Z2799 102),Z6430,(R u102 Z2799 102),(R u102 Z2799 102)⟩⟩,⟨⟨(R u79 Z343 79),Z3810,(R (R (R Z7518 u24 24) u88 88) u110 110),(R u79 Z343 79)⟩,⟨(R Z1257 u26 26),(R Z4920 u76 76),(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨Z2171,(R (R Z5767 u36 36) u100 100),Z2171,Z2171⟩,⟨(R u124 (R u90 Z3004 90) 124),(R Z6615 u110 110),(R u124 (R u90 Z3004 90) 124),(R u124 (R u90 Z3004 90) 124)⟩⟩,⟨⟨Z579,(R Z4098 u76 76),(R (R Z7683 u92 92) u110 110),Z579⟩,⟨Z1500,Z5084,Z1500,Z1500⟩,⟨Z2361,Z6002,Z2361,Z2361⟩,⟨Z3218,(R (R Z6799 u24 24) u88 88),Z3218,Z3218⟩⟩,⟨⟨(R u79 Z751 79),Z4356,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1736 u36 36),Z5265,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2572 113),(R Z6227 u82 82),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3399,(R Z7163 u110 110),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3670,(R (R Z7400 u24 24) u88 88),(R Z165 u36 36)⟩,⟨Z1046,Z4710,Z1046,Z1046⟩,⟨Z2083,Z5607,Z2083,Z2083⟩,⟨Z2859,(R Z6486 u92 92),Z2859,Z2859⟩⟩,⟨⟨Z406,Z3849,(R (R Z7536 u24 24) u88 88),Z406⟩,⟨(R (R u90 (R Z1336 u82 82) 90) u92 92),(R (R (R Z4942 u36 36) u76 76) u100 100),(R (R u90 (R Z1336 u82 82) 90) u92 92),(R (R u90 (R Z1336 u82 82) 90) u92 92)⟩,⟨Z2211,Z5818,Z2211,Z2211⟩,⟨(R u127 Z3056 127),Z6656,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 Z632 15),Z4162,Z7817,(R u15 Z632 15)⟩,⟨(R u90 Z1532 90),(R (R Z5149 u36 36) u100 100),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨Z2465,(R Z6103 u82 82),Z2465,Z2465⟩,⟨(R u63 Z3247 63),(R Z6852 u110 110),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z768 15),Z4470,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R Z1814 u100 100),Z5297,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u113 Z2636 113),(R (R Z6295 u24 24) u88 88),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3460,(R (R (R Z7207 u24 24) u82 82) u88 88),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3536,(R Z7251 u82 82),(R u65 Z23 65)⟩,⟨(R Z888 u26 26),Z4542,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R u102 Z1956 102),(R (R Z5353 u36 36) u100 100),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u113 Z2733 113),(R (R Z6368 u24 24) u88 88),(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3729,Z7461,(R u65 Z239 65)⟩,⟨Z1094,Z4784,Z1094,Z1094⟩,⟨Z2134,(R (R Z5669 u36 36) u100 100),Z2134,Z2134⟩,⟨(R u49 Z2917 49),Z6544,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨Z470,Z3992,(R (R (R Z7557 u24 24) u88 88) u110 110),Z470⟩,⟨Z1393,(R (R (R Z5014 u36 36) u76 76) u100 100),Z1393,Z1393⟩,⟨(R Z2264 u36 36),Z5865,(R Z2264 u36 36),(R Z2264 u36 36)⟩,⟨(R u63 Z3127 63),Z6740,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R Z697 u6 6),(R (R Z4216 u36 36) u100 100),(R Z697 u6 6),(R Z697 u6 6)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5196,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2526 113),Z6163,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3272 63),Z7058,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3594,(R (R Z7289 u82 82) u110 110),(R u1 Z44 1)⟩,⟨Z966,(R (R Z4585 u36 36) u100 100),Z966,Z966⟩,⟨Z2015,Z5397,Z2015,Z2015⟩,⟨(R Z2779 u38 38),(R (R Z6394 u24 24) u88 88),(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨Z300,Z3763,(R (R (R Z7506 u24 24) u88 88) u92 92),Z300⟩,⟨Z1155,Z4884,Z1155,Z1155⟩,⟨Z2150,Z5737,Z2150,Z2150⟩,⟨Z2965,Z6575,Z2965,Z2965⟩⟩,⟨⟨(R u15 Z519 15),Z4038,(R Z7646 u92 92),(R u15 Z519 15)⟩,⟨Z1478,(R Z5053 u76 76),Z1478,Z1478⟩,⟨(R Z2342 u110 110),Z5980,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3194,Z6776,Z3194,Z3194⟩⟩,⟨⟨(R u15 Z735 15),Z4298,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5244,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2543 49),(R Z6199 u82 82),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3324,(R Z7112 u92 92),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3641,(R (R Z7318 u24 24) u88 88),(R u65 Z118 65)⟩,⟨(R (R (R Z1018 u82 82) u88 88) u92 92),Z4660,(R (R (R Z1018 u82 82) u88 88) u92 92),(R (R (R Z1018 u82 82) u88 88) u92 92)⟩,⟨(R (R Z2056 u36 36) u38 38),(R (R Z5468 u36 36) u100 100),(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,⟨(R u63 Z2815 63),Z6448,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z353,Z3823,(R (R Z7522 u24 24) u88 88),Z353⟩,⟨(R u90 Z1264 90),(R Z4926 u76 76),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2178,(R (R Z5771 u36 36) u100 100),Z2178,Z2178⟩,⟨Z3008,Z6628,Z3008,Z3008⟩⟩,⟨⟨Z583,Z4126,Z7711,Z583⟩,⟨Z1508,Z5099,Z1508,Z1508⟩,⟨(R Z2372 u38 38),Z6008,(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨(R Z3226 u110 110),(R (R Z6803 u24 24) u88 88),(R Z3226 u110 110),(R Z3226 u110 110)⟩⟩,⟨⟨(R u79 Z755 79),Z4424,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R Z1762 u100 100),(R (R Z5271 u36 36) u100 100),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2594,(R (R Z6240 u24 24) u88 88),Z2594,Z2594⟩,⟨Z3418,(R Z7177 u82 82),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z3689,(R (R Z7404 u24 24) u88 88),(R (R Z189 u76 76) u100 100)⟩,⟨Z1052,Z4726,Z1052,Z1052⟩,⟨Z2099,(R (R Z5612 u36 36) u100 100),Z2099,Z2099⟩,⟨(R Z2881 u24 24),Z6494,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u1 Z415 1),Z3868,(R (R Z7540 u24 24) u88 88),(R u1 Z415 1)⟩,⟨(R (R u90 (R Z1340 u82 82) 90) u92 92),(R Z4951 u76 76),(R (R u90 (R Z1340 u82 82) 90) u92 92),(R (R u90 (R Z1340 u82 82) 90) u92 92)⟩,⟨Z2218,Z5828,Z2218,Z2218⟩,⟨(R u127 Z3063 127),Z6668,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z647 79),Z4172,(R Z7823 u110 110),(R u79 Z647 79)⟩,⟨Z1536,(R (R Z5153 u36 36) u100 100),Z1536,Z1536⟩,⟨Z2478,Z6118,Z2478,Z2478⟩,⟨(R u127 Z3251 127),(R Z6865 u110 110),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z792 79),Z4486,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R Z1892 u38 38),Z5307,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R (R Z2671 u36 36) u60 60),Z6314,(R (R Z2671 u36 36) u60 60),(R (R Z2671 u36 36) u60 60)⟩,⟨Z3467,(R (R (R (R Z7211 u24 24) u82 82) u88 88) u110 110),Z3467,Z3467⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3495,(R (R Z7229 u82 82) u92 92),(R u1 Z4 1)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4500,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u102 Z1899 102),(R (R Z5317 u36 36) u100 100),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u124 Z2684 124),(R (R Z6350 u24 24) u88 88),(R u124 Z2684 124),(R u124 Z2684 124)⟩⟩,⟨⟨Z194,Z3696,(R (R Z7409 u24 24) u88 88),Z194⟩,⟨Z1064,(R Z4744 u76 76),Z1064,Z1064⟩,⟨Z2109,Z5635,Z2109,Z2109⟩,⟨Z2886,Z6512,Z2886,Z2886⟩⟩,⟨⟨(R u65 Z437 65),Z3880,(R (R Z7545 u24 24) u88 88),(R u65 Z437 65)⟩,⟨Z1357,(R (R (R Z4981 u36 36) u76 76) u100 100),Z1357,Z1357⟩,⟨Z2236,Z5842,Z2236,Z2236⟩,⟨(R u124 Z3109 124),Z6683,(R u124 Z3109 124),(R u124 Z3109 124)⟩⟩,⟨⟨(R u79 Z659 79),Z4186,(R Z7829 u110 110),(R u79 Z659 79)⟩,⟨Z1541,Z5168,Z1541,Z1541⟩,⟨(R Z2503 u110 110),Z6132,(R Z2503 u110 110),(R Z2503 u110 110)⟩,⟨(R u127 Z3256 127),Z6876,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3543,(R Z7264 u82 82),(R u65 Z28 65)⟩,⟨Z926,(R (R Z4561 u36 36) u100 100),Z926,Z926⟩,⟨(R u102 (R u70 Z1966 70) 102),(R (R Z5363 u36 36) u100 100),(R u102 (R u70 Z1966 70) 102),(R u102 (R u70 Z1966 70) 102)⟩,⟨(R u113 Z2745 113),(R (R Z6375 u24 24) u88 88),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u102 (R u70 Z283 70) 102),Z3741,(R (R Z7491 u24 24) u88 88),(R u102 (R u70 Z283 70) 102)⟩,⟨Z1111,(R (R Z4828 u36 36) u100 100),Z1111,Z1111⟩,⟨Z2139,(R (R Z5709 u36 36) u100 100),Z2139,Z2139⟩,⟨(R u49 Z2932 49),(R Z6554 u110 110),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R Z485 u26 26),Z4006,(R (R (R Z7562 u24 24) u88 88) u110 110),(R Z485 u26 26)⟩,⟨(R (R Z1416 u26 26) u60 60),(R (R (R Z5020 u36 36) u76 76) u100 100),(R (R Z1416 u26 26) u60 60),(R (R Z1416 u26 26) u60 60)⟩,⟨(R (R Z2290 u76 76) u100 100),Z5959,(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,⟨(R u127 Z3153 127),Z6747,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z709,Z4250,Z709,Z709⟩,⟨Z1606,Z5207,Z1606,Z1606⟩,⟨(R u113 Z2531 113),(R (R (R Z6178 u24 24) u82 82) u88 88),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3293 127),(R (R Z7085 u24 24) u88 88),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3615,(R (R Z7307 u24 24) u88 88),(R u70 (R u65 Z66 65) 70)⟩,⟨Z973,Z4628,Z973,Z973⟩,⟨Z2027,Z5408,Z2027,Z2027⟩,⟨(R u102 Z2791 102),(R Z6404 u92 92),(R u102 Z2791 102),(R u102 Z2791 102)⟩⟩,⟨⟨(R u15 Z320 15),Z3771,(R (R (R Z7511 u24 24) u88 88) u92 92),(R u15 Z320 15)⟩,⟨(R Z1176 u88 88),(R Z4904 u76 76),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2155,Z5749,Z2155,Z2155⟩,⟨(R (R Z2991 u26 26) u60 60),Z6595,(R (R Z2991 u26 26) u60 60),(R (R Z2991 u26 26) u60 60)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4058 u76 76),(R (R Z7669 u92 92) u110 110),(R u79 Z556 79)⟩,⟨Z1490,(R (R Z5063 u36 36) u100 100),Z1490,Z1490⟩,⟨Z2349,Z5992,Z2349,Z2349⟩,⟨Z3200,(R Z6789 u110 110),Z3200,Z3200⟩⟩,⟨⟨(R u79 Z744 79),Z4324,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5254,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2548 49),(R Z6210 u82 82),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3355,Z7131,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3649,Z7343,(R u65 Z130 65)⟩,⟨Z1023,Z4682,Z1023,Z1023⟩,⟨Z2065,Z5499,Z2065,Z2065⟩,⟨(R u127 Z2841 127),(R Z6460 u92 92),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R (R Z379 u6 6) u24 24),Z3831,(R (R (R Z7527 u24 24) u88 88) u110 110),(R (R Z379 u6 6) u24 24)⟩,⟨Z1273,(R Z4933 u76 76),Z1273,Z1273⟩,⟨(R Z2187 u110 110),(R (R Z5778 u36 36) u100 100),(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨(R u63 Z3031 63),(R Z6638 u110 110),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨Z589,Z4146,(R Z7750 u110 110),Z589⟩,⟨Z1516,Z5131,Z1516,Z1516⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6019,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3233 63),(R (R Z6825 u92 92) u110 110),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u15 Z761 15),Z4444,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z1788 u36 36),Z5285,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2622 113),Z6267,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3437,(R Z7194 u82 82),Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3503,(R (R Z7233 u82 82) u92 92),(R u1 Z9 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R Z4514 u36 36) u100 100),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u102 Z1907 102),Z5326,(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨Z2700,(R (R Z6358 u24 24) u88 88),Z2700,Z2700⟩⟩,⟨⟨(R u70 (R u65 Z225 65) 70),Z3703,(R Z7433 u92 92),(R u70 (R u65 Z225 65) 70)⟩,⟨Z1072,Z4761,Z1072,Z1072⟩,⟨Z2115,Z5649,Z2115,Z2115⟩,⟨(R Z2907 u88 88),Z6535,(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z3934 u36 36) u100 100),(R (R Z7549 u24 24) u88 88),(R u65 Z447 65)⟩,⟨Z1367,(R Z4990 u76 76),Z1367,Z1367⟩,⟨Z2241,Z5847,Z2241,Z2241⟩,⟨(R u124 (R Z3119 u92 92) 124),(R Z6695 u110 110),(R u124 (R Z3119 u92 92) 124),(R u124 (R Z3119 u92 92) 124)⟩⟩,⟨⟨Z678,Z4202,Z678,Z678⟩,⟨(R u90 Z1545 90),Z5177,(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u49 Z2510 49),Z6143,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3260 127),(R (R Z7041 u82 82) u92 92),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3559,(R (R Z7274 u82 82) u110 110),(R u65 Z32 65)⟩,⟨Z949,(R (R Z4568 u36 36) u100 100),Z949,Z949⟩,⟨Z1978,(R (R Z5374 u36 36) u100 100),Z1978,Z1978⟩,⟨Z2764,(R (R Z6383 u24 24) u88 88),Z2764,Z2764⟩⟩,⟨⟨(R u102 (R u70 Z288 70) 102),Z3747,(R (R Z7496 u24 24) u88 88),(R u102 (R u70 Z288 70) 102)⟩,⟨Z1129,Z4855,Z1129,Z1129⟩,⟨Z2143,(R (R Z5713 u36 36) u100 100),Z2143,Z2143⟩,⟨(R u113 Z2947 113),Z6563,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u90 Z502 90),Z4020,(R (R Z7566 u24 24) u88 88),(R u90 Z502 90)⟩,⟨Z1452,(R Z5041 u76 76),Z1452,Z1452⟩,⟨Z2304,Z5970,Z2304,Z2304⟩,⟨(R u127 Z3164 127),(R Z6757 u82 82),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z726 15),Z4266,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z1630 u24 24),Z5219,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2535 113),(R Z6184 u82 82),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 (R u124 Z3297 124) 127),(R (R Z7089 u24 24) u88 88),(R u127 (R u124 Z3297 124) 127),(R u127 (R u124 Z3297 124) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3619,(R (R Z7311 u24 24) u88 88),(R u1 Z90 1)⟩,⟨Z980,Z4638,Z980,Z980⟩,⟨Z2038,(R (R Z5433 u36 36) u100 100),Z2038,Z2038⟩,⟨(R u102 Z2795 102),Z6415,(R u102 Z2795 102),(R u102 Z2795 102)⟩⟩,⟨⟨(R u79 Z335 79),Z3795,(R (R Z7515 u24 24) u88 88),(R u79 Z335 79)⟩,⟨Z1181,(R Z4914 u76 76),Z1181,Z1181⟩,⟨Z2165,(R (R Z5763 u36 36) u100 100),Z2165,Z2165⟩,⟨(R u90 Z2998 90),Z6604,(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨Z568,(R Z4080 u76 76),(R Z7677 u92 92),Z568⟩,⟨Z1496,(R (R Z5078 u36 36) u100 100),Z1496,Z1496⟩,⟨Z2355,Z5998,Z2355,Z2355⟩,⟨Z3208,(R (R Z6795 u24 24) u88 88),Z3208,Z3208⟩⟩,⟨⟨(R u79 Z748 79),Z4344,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R (R Z1733 u36 36) u38 38),Z5260,(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u113 Z2568 113),(R (R Z6218 u82 82) u110 110),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3393,Z7156,Z3393,Z3393⟩⟩⟩,⟨⟨⟨Z155,Z3665,Z7361,Z155⟩,⟨Z1031,Z4700,Z1031,Z1031⟩,⟨(R u102 Z2072 102),(R (R Z5598 u36 36) u100 100),(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨(R u127 Z2850 127),(R Z6472 u92 92),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u70 Z392 70),Z3845,(R (R Z7532 u24 24) u88 88),(R u70 Z392 70)⟩,⟨(R u90 Z1324 90),(R Z4939 u76 76),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2197,(R (R Z5783 u36 36) u100 100),Z2197,Z2197⟩,⟨(R u127 (R u124 Z3049 124) 127),Z6648,(R u127 (R u124 Z3049 124) 127),(R u127 (R u124 Z3049 124) 127)⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4152 u36 36) u100 100),(R Z7764 u110 110),(R u15 Z621 15)⟩,⟨Z1529,Z5143,Z1529,Z1529⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6026,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3238 63),Z6842,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z765 15),Z4458,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1809,Z5292,Z1809,Z1809⟩,⟨(R u113 Z2633 113),Z6287,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3455,(R (R (R Z7204 u24 24) u82 82) u88 88),Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3524,(R Z7243 u82 82),(R u65 Z20 65)⟩,⟨(R Z885 u26 26),Z4534,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R u102 Z1951 102),Z5348,(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R u113 Z2727 113),(R (R Z6364 u24 24) u88 88),(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3724,Z7444,(R u65 Z233 65)⟩,⟨Z1081,Z4777,Z1081,Z1081⟩,⟨Z2130,Z5662,Z2130,Z2130⟩,⟨(R Z2911 u88 88),Z6540,(R Z2911 u88 88),(R Z2911 u88 88)⟩⟩,⟨⟨Z455,Z3980,(R (R (R Z7553 u24 24) u88 88) u110 110),Z455⟩,⟨(R Z1389 u92 92),(R Z5008 u76 76),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2249,Z5857,Z2249,Z2249⟩,⟨(R u124 (R Z3123 u92 92) 124),(R (R Z6734 u24 24) u88 88),(R u124 (R Z3123 u92 92) 124),(R u124 (R Z3123 u92 92) 124)⟩⟩,⟨⟨Z694,(R (R Z4213 u36 36) u100 100),Z694,Z694⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5187,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2518 49),(R Z6155 u110 110),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3266 63),(R Z7048 u82 82),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3585,(R Z7282 u82 82),(R u1 Z38 1)⟩,⟨Z960,(R (R Z4576 u36 36) u100 100),Z960,Z960⟩,⟨Z2002,(R (R Z5379 u36 36) u100 100),Z2002,Z2002⟩,⟨(R Z2776 u38 38),(R (R Z6390 u24 24) u88 88),(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R u102 (R u70 Z292 70) 102),Z3760,(R (R (R Z7503 u24 24) u88 88) u92 92),(R u102 (R u70 Z292 70) 102)⟩,⟨(R Z1151 u24 24),(R (R Z4864 u36 36) u100 100),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2147,Z5733,Z2147,Z2147⟩,⟨(R u113 Z2956 113),Z6570,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R Z507 u76 76),Z4032,(R (R Z7639 u92 92) u110 110),(R Z507 u76 76)⟩,⟨Z1468,(R Z5047 u76 76),Z1468,Z1468⟩,⟨Z2321,(R (R Z5976 u24 24) u88 88),Z2321,Z2321⟩,⟨Z3177,Z6764,Z3177,Z3177⟩⟩,⟨⟨(R u15 Z731 15),Z4282,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1656 u88 88),Z5240,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u113 Z2540 113),(R Z6195 u82 82),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3317,(R (R Z7093 u24 24) u88 88),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3635,(R (R Z7315 u24 24) u88 88),(R u65 Z115 65)⟩,⟨Z990,Z4652,Z990,Z990⟩,⟨(R (R Z2051 u36 36) u38 38),(R (R Z5454 u36 36) u100 100),(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨Z2801,(R Z6435 u110 110),Z2801,Z2801⟩⟩,⟨⟨(R u79 Z344 79),Z3813,(R (R Z7519 u24 24) u88 88),(R u79 Z344 79)⟩,⟨(R Z1259 u26 26),(R Z4921 u76 76),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2172,(R (R Z5768 u36 36) u100 100),Z2172,Z2172⟩,⟨(R u124 Z3005 124),Z6619,(R u124 Z3005 124),(R u124 Z3005 124)⟩⟩,⟨⟨Z580,(R Z4100 u76 76),(R (R Z7684 u92 92) u110 110),Z580⟩,⟨Z1502,Z5087,Z1502,Z1502⟩,⟨Z2364,Z6003,Z2364,Z2364⟩,⟨Z3221,(R (R Z6800 u24 24) u88 88),Z3221,Z3221⟩⟩,⟨⟨(R u79 Z752 79),Z4360,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1737 u38 38),Z5267,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2573 113),(R Z6228 u82 82),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3403,Z7165,Z3403,Z3403⟩⟩⟩,⟨⟨⟨Z173,Z3680,(R (R Z7401 u24 24) u88 88),Z173⟩,⟨Z1048,Z4712,Z1048,Z1048⟩,⟨Z2084,(R (R Z5609 u36 36) u100 100),Z2084,Z2084⟩,⟨Z2871,(R Z6487 u92 92),Z2871,Z2871⟩⟩,⟨⟨(R u1 Z408 1),Z3854,(R (R Z7537 u24 24) u88 88),(R u1 Z408 1)⟩,⟨(R (R u90 Z1337 90) u92 92),(R Z4945 u76 76),(R (R u90 Z1337 90) u92 92),(R (R u90 Z1337 90) u92 92)⟩,⟨Z2212,Z5819,Z2212,Z2212⟩,⟨(R u127 Z3057 127),(R Z6659 u110 110),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4166,Z7818,(R u15 Z634 15)⟩,⟨(R u90 Z1533 90),(R (R Z5150 u36 36) u100 100),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨Z2475,(R Z6104 u82 82),Z2475,Z2475⟩,⟨(R u127 Z3248 127),Z6857,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z786 79),(R (R Z4474 u36 36) u100 100),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R Z1815 u100 100),Z5299,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2645,Z6306,Z2645,Z2645⟩,⟨Z3462,(R (R (R Z7208 u24 24) u82 82) u88 88),Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3538,(R (R Z7253 u82 82) u110 110),(R u65 Z24 65)⟩,⟨(R Z889 u26 26),Z4544,(R Z889 u26 26),(R Z889 u26 26)⟩,⟨(R u102 (R u70 Z1957 70) 102),Z5356,(R u102 (R u70 Z1957 70) 102),(R u102 (R u70 Z1957 70) 102)⟩,⟨(R u113 Z2738 113),(R (R Z6370 u24 24) u88 88),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u70 Z275 70),Z3733,(R Z7470 u110 110),(R u70 Z275 70)⟩,⟨(R (R Z1097 u6 6) u24 24),Z4788,(R (R Z1097 u6 6) u24 24),(R (R Z1097 u6 6) u24 24)⟩,⟨Z2135,(R (R Z5671 u36 36) u100 100),Z2135,Z2135⟩,⟨(R u49 Z2920 49),Z6546,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z472,Z3998,(R (R Z7558 u24 24) u88 88),Z472⟩,⟨Z1399,(R (R (R Z5015 u36 36) u76 76) u100 100),Z1399,Z1399⟩,⟨Z2269,Z5915,Z2269,Z2269⟩,⟨(R u63 Z3128 63),Z6741,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u70 Z702 70),Z4224,(R u70 Z702 70),(R u70 Z702 70)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5197,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2527 113),Z6164,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3273 63),Z7062,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3595,(R Z7292 u82 82),(R u1 Z45 1)⟩,⟨Z967,(R (R Z4586 u36 36) u100 100),Z967,Z967⟩,⟨Z2016,Z5398,Z2016,Z2016⟩,⟨(R u102 Z2782 102),(R (R Z6395 u24 24) u88 88),(R u102 Z2782 102),(R u102 Z2782 102)⟩⟩,⟨⟨(R u15 Z302 15),Z3764,(R (R (R Z7507 u24 24) u88 88) u92 92),(R u15 Z302 15)⟩,⟨Z1167,Z4885,Z1167,Z1167⟩,⟨Z2151,Z5739,Z2151,Z2151⟩,⟨(R (R Z2987 u26 26) u60 60),Z6579,(R (R Z2987 u26 26) u60 60),(R (R Z2987 u26 26) u60 60)⟩⟩,⟨⟨(R u15 Z531 15),Z4040,(R Z7647 u92 92),(R u15 Z531 15)⟩,⟨Z1479,Z5057,Z1479,Z1479⟩,⟨(R Z2343 u110 110),(R Z5982 u92 92),(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨Z3195,Z6777,Z3195,Z3195⟩⟩,⟨⟨(R u15 Z739 15),Z4300,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5246,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2544 49),(R Z6200 u82 82),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3325,(R Z7113 u92 92),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3642,(R (R Z7319 u24 24) u88 88),(R u65 Z126 65)⟩,⟨(R (R Z1019 u82 82) u88 88),Z4672,(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨(R u102 Z2058 102),(R (R Z5469 u36 36) u100 100),(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨(R u63 Z2826 63),(R Z6454 u92 92),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R (R Z374 u6 6) u24 24),Z3826,(R (R Z7523 u24 24) u88 88),(R (R Z374 u6 6) u24 24)⟩,⟨(R u90 Z1265 90),(R (R (R Z4927 u36 36) u76 76) u100 100),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2182,(R (R Z5773 u36 36) u100 100),Z2182,Z2182⟩,⟨(R u90 Z3009 90),Z6630,(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨Z585,Z4132,Z7722,Z585⟩,⟨Z1509,(R (R Z5117 u36 36) u100 100),Z1509,Z1509⟩,⟨(R Z2373 u38 38),Z6010,(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨(R Z3227 u110 110),(R (R Z6804 u24 24) u88 88),(R Z3227 u110 110),(R Z3227 u110 110)⟩⟩,⟨⟨(R u79 Z757 79),Z4426,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1765,(R (R Z5272 u36 36) u100 100),Z1765,Z1765⟩,⟨(R u49 Z2597 49),Z6255,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3420,(R Z7181 u82 82),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3690,(R (R Z7405 u24 24) u88 88),(R Z190 u100 100)⟩,⟨Z1053,(R Z4733 u76 76),Z1053,Z1053⟩,⟨Z2104,(R (R Z5613 u36 36) u100 100),Z2104,Z2104⟩,⟨(R Z2882 u24 24),Z6496,(R Z2882 u24 24),(R Z2882 u24 24)⟩⟩,⟨⟨(R u1 Z420 1),Z3873,(R (R Z7541 u24 24) u88 88),(R u1 Z420 1)⟩,⟨Z1341,(R (R (R Z4956 u36 36) u76 76) u100 100),Z1341,Z1341⟩,⟨Z2219,Z5831,Z2219,Z2219⟩,⟨(R u124 Z3099 124),Z6670,(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨(R u79 Z648 79),Z4174,Z7825,(R u79 Z648 79)⟩,⟨(R u90 Z1537 90),(R (R Z5154 u36 36) u100 100),(R u90 Z1537 90),(R u90 Z1537 90)⟩,⟨Z2479,Z6120,Z2479,Z2479⟩,⟨(R u127 Z3252 127),Z6867,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z793 79),Z4490,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R Z1893 u38 38),Z5309,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R (R Z2672 u36 36) u60 60),Z6315,(R (R Z2672 u36 36) u60 60),(R (R Z2672 u36 36) u60 60)⟩,⟨Z3488,(R (R (R Z7212 u24 24) u82 82) u88 88),Z3488,Z3488⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3496,(R (R Z7230 u82 82) u92 92),(R u1 Z5 1)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4502,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u102 Z1900 102),Z5321,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u124 Z2688 124),(R (R (R Z6353 u24 24) u88 88) u92 92),(R u124 Z2688 124),(R u124 Z2688 124)⟩⟩,⟨⟨(R u1 Z212 1),Z3697,(R (R Z7410 u24 24) u88 88),(R u1 Z212 1)⟩,⟨Z1069,(R Z4747 u76 76),Z1069,Z1069⟩,⟨Z2110,Z5637,Z2110,Z2110⟩,⟨Z2891,Z6528,Z2891,Z2891⟩⟩,⟨⟨(R u65 Z440 65),Z3881,(R (R Z7546 u24 24) u88 88),(R u65 Z440 65)⟩,⟨Z1361,(R Z4984 u76 76),Z1361,Z1361⟩,⟨Z2237,Z5843,Z2237,Z2237⟩,⟨(R u124 Z3111 124),Z6684,(R u124 Z3111 124),(R u124 Z3111 124)⟩⟩,⟨⟨(R u79 Z660 79),Z4188,(R Z7838 u110 110),(R u79 Z660 79)⟩,⟨Z1542,Z5173,Z1542,Z1542⟩,⟨(R Z2504 u110 110),Z6135,(R Z2504 u110 110),(R Z2504 u110 110)⟩,⟨(R u127 Z3257 127),(R Z6879 u110 110),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3553,(R Z7265 u82 82),(R u65 Z29 65)⟩,⟨Z940,(R (R Z4562 u36 36) u100 100),Z940,Z940⟩,⟨(R u102 (R u70 Z1969 70) 102),Z5366,(R u102 (R u70 Z1969 70) 102),(R u102 (R u70 Z1969 70) 102)⟩,⟨Z2750,(R (R Z6378 u24 24) u88 88),Z2750,Z2750⟩⟩,⟨⟨(R u70 Z284 70),Z3742,(R (R Z7492 u24 24) u88 88),(R u70 Z284 70)⟩,⟨(R u70 Z1112 70),Z4831,(R u70 Z1112 70),(R u70 Z1112 70)⟩,⟨Z2140,(R (R Z5710 u36 36) u100 100),Z2140,Z2140⟩,⟨(R u113 Z2940 113),(R Z6555 u110 110),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u90 Z491 90),(R (R Z4010 u36 36) u100 100),(R (R (R Z7563 u24 24) u88 88) u110 110),(R u90 Z491 90)⟩,⟨(R (R Z1418 u26 26) u60 60),(R Z5037 u76 76),(R (R Z1418 u26 26) u60 60),(R (R Z1418 u26 26) u60 60)⟩,⟨Z2295,Z5960,Z2295,Z2295⟩,⟨(R u127 Z3154 127),(R (R (R Z6750 u24 24) u82 82) u88 88),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u70 Z711 70),Z4256,(R u70 Z711 70),(R u70 Z711 70)⟩,⟨(R Z1627 u24 24),(R (R Z5212 u36 36) u100 100),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2532 113),(R (R (R Z6179 u24 24) u82 82) u88 88),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3294 127),(R (R Z7086 u24 24) u88 88),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3616,(R (R (R Z7308 u24 24) u88 88) u92 92),(R u70 (R u65 Z68 65) 70)⟩,⟨Z974,Z4632,Z974,Z974⟩,⟨Z2028,Z5411,Z2028,Z2028⟩,⟨Z2792,Z6408,Z2792,Z2792⟩⟩,⟨⟨(R u79 Z328 79),Z3773,(R (R Z7512 u24 24) u88 88),(R u79 Z328 79)⟩,⟨(R Z1177 u88 88),(R Z4906 u76 76),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2156,Z5751,Z2156,Z2156⟩,⟨(R u124 Z2992 124),Z6600,(R u124 Z2992 124),(R u124 Z2992 124)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4060 u76 76),(R Z7671 u92 92),(R u79 Z557 79)⟩,⟨Z1491,Z5066,Z1491,Z1491⟩,⟨Z2351,Z5994,Z2351,Z2351⟩,⟨Z3201,Z6791,Z3201,Z3201⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z4330 u36 36) u100 100),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5255,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2549 49),(R Z6211 u82 82),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3357,Z7132,Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z141,Z3651,(R Z7349 u110 110),Z141⟩,⟨Z1025,Z4694,Z1025,Z1025⟩,⟨Z2066,Z5503,Z2066,Z2066⟩,⟨(R u127 Z2846 127),(R Z6464 u92 92),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u70 Z380 70),Z3832,(R (R Z7528 u24 24) u88 88),(R u70 Z380 70)⟩,⟨Z1287,(R Z4934 u76 76),Z1287,Z1287⟩,⟨(R Z2188 u110 110),(R (R Z5779 u36 36) u100 100),(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨(R u63 Z3035 63),(R Z6639 u110 110),(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨Z590,(R (R Z4149 u36 36) u100 100),Z7754,Z590⟩,⟨Z1520,Z5137,Z1520,Z1520⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6022,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3234 63),(R Z6826 u92 92),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u15 Z762 15),Z4450,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z1789 u36 36),Z5288,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2623 113),Z6272,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3439,(R Z7195 u82 82),Z3439,Z3439⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3505,(R (R (R Z7234 u82 82) u92 92) u110 110),(R u1 Z12 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R Z4516 u36 36) u100 100),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1911,Z5341,Z1911,Z1911⟩,⟨(R u49 Z2706 49),(R (R Z6359 u24 24) u88 88),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),Z3706,(R Z7440 u110 110),(R u70 (R u65 Z226 65) 70)⟩,⟨Z1074,Z4764,Z1074,Z1074⟩,⟨Z2116,(R (R Z5653 u36 36) u100 100),Z2116,Z2116⟩,⟨(R Z2908 u88 88),Z6536,(R Z2908 u88 88),(R Z2908 u88 88)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z3935 u36 36) u100 100),(R (R Z7550 u24 24) u88 88),(R u65 Z449 65)⟩,⟨Z1381,(R (R (R Z4992 u36 36) u76 76) u100 100),Z1381,Z1381⟩,⟨Z2242,Z5849,Z2242,Z2242⟩,⟨(R u124 (R Z3120 u92 92) 124),Z6703,(R u124 (R Z3120 u92 92) 124),(R u124 (R Z3120 u92 92) 124)⟩⟩,⟨⟨Z690,Z4206,Z690,Z690⟩,⟨Z1546,Z5179,Z1546,Z1546⟩,⟨(R u49 Z2511 49),Z6144,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3261 127),(R Z7043 u82 82),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3572,(R Z7276 u82 82),(R u65 Z34 65)⟩,⟨Z950,(R (R Z4570 u36 36) u100 100),Z950,Z950⟩,⟨Z1980,(R (R Z5375 u36 36) u100 100),Z1980,Z1980⟩,⟨Z2768,(R (R (R Z6386 u24 24) u88 88) u110 110),Z2768,Z2768⟩⟩,⟨⟨(R u102 (R u70 Z289 70) 102),Z3756,(R (R Z7500 u24 24) u88 88),(R u102 (R u70 Z289 70) 102)⟩,⟨Z1141,(R (R Z4860 u36 36) u100 100),Z1141,Z1141⟩,⟨Z2144,(R (R Z5714 u36 36) u100 100),Z2144,Z2144⟩,⟨(R u113 Z2952 113),Z6564,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z503,Z4022,(R Z7568 u92 92),Z503⟩,⟨Z1455,(R Z5043 u76 76),Z1455,Z1455⟩,⟨Z2317,(R (R Z5973 u24 24) u88 88),Z2317,Z2317⟩,⟨(R u127 Z3165 127),(R Z6759 u82 82),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z727 15),Z4270,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z1631 u24 24),Z5221,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2536 113),(R (R Z6186 u82 82) u92 92),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3298 127),(R (R Z7090 u24 24) u88 88),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3620,(R (R Z7312 u24 24) u88 88),(R u1 Z91 1)⟩,⟨Z984,Z4640,Z984,Z984⟩,⟨Z2039,Z5436,Z2039,Z2039⟩,⟨(R u102 Z2796 102),Z6423,(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨(R u79 Z340 79),Z3799,(R (R Z7516 u24 24) u88 88),(R u79 Z340 79)⟩,⟨Z1235,(R Z4916 u76 76),Z1235,Z1235⟩,⟨Z2166,(R (R Z5764 u36 36) u100 100),Z2166,Z2166⟩,⟨(R u124 Z3002 124),Z6611,(R u124 Z3002 124),(R u124 Z3002 124)⟩⟩,⟨⟨Z573,(R (R (R Z4082 u36 36) u76 76) u100 100),(R Z7680 u92 92),Z573⟩,⟨Z1497,Z5081,Z1497,Z1497⟩,⟨Z2358,Z5999,Z2358,Z2358⟩,⟨Z3212,(R (R Z6796 u24 24) u88 88),Z3212,Z3212⟩⟩,⟨⟨(R u79 Z749 79),Z4348,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R (R Z1734 u36 36) u38 38),Z5261,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u113 Z2569 113),(R (R Z6219 u82 82) u110 110),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3395,Z7158,Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z158,Z3666,Z7387,Z158⟩,⟨Z1032,Z4706,Z1032,Z1032⟩,⟨Z2076,Z5601,Z2076,Z2076⟩,⟨(R u127 Z2852 127),(R (R Z6479 u92 92) u110 110),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u70 Z394 70),Z3847,(R (R Z7533 u24 24) u88 88),(R u70 Z394 70)⟩,⟨(R u90 Z1333 90),(R Z4940 u76 76),(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨Z2198,(R (R Z5785 u36 36) u100 100),Z2198,Z2198⟩,⟨(R u127 (R u124 Z3050 124) 127),Z6650,(R u127 (R u124 Z3050 124) 127),(R u127 (R u124 Z3050 124) 127)⟩⟩,⟨⟨(R u15 Z622 15),Z4158,Z7766,(R u15 Z622 15)⟩,⟨Z1530,Z5144,Z1530,Z1530⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6028,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3239 63),(R Z6844 u110 110),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u15 Z766 15),Z4466,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z1812 u100 100),Z5294,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2634 113),Z6292,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3456,(R (R (R Z7205 u24 24) u82 82) u88 88),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3527,(R (R Z7244 u82 82) u110 110),(R u65 Z21 65)⟩,⟨(R Z886 u26 26),Z4538,(R Z886 u26 26),(R Z886 u26 26)⟩,⟨(R u102 Z1953 102),Z5351,(R u102 Z1953 102),(R u102 Z1953 102)⟩,⟨(R u113 Z2731 113),(R (R Z6366 u24 24) u88 88),(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3725,Z7455,(R u65 Z237 65)⟩,⟨Z1083,Z4780,Z1083,Z1083⟩,⟨Z2131,(R (R Z5665 u36 36) u100 100),Z2131,Z2131⟩,⟨Z2912,Z6542,Z2912,Z2912⟩⟩,⟨⟨Z459,Z3982,(R (R Z7555 u24 24) u88 88),Z459⟩,⟨(R Z1390 u92 92),(R Z5011 u76 76),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2255,Z5859,Z2255,Z2255⟩,⟨Z3124,Z6737,Z3124,Z3124⟩⟩,⟨⟨(R Z695 u6 6),(R (R Z4214 u36 36) u100 100),(R Z695 u6 6),(R Z695 u6 6)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5189,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2524 49),Z6159,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3267 63),(R (R Z7049 u82 82) u110 110),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3589,(R Z7286 u82 82),(R u1 Z39 1)⟩,⟨Z964,(R (R Z4578 u36 36) u100 100),Z964,Z964⟩,⟨Z2004,(R (R Z5381 u36 36) u100 100),Z2004,Z2004⟩,⟨(R Z2777 u38 38),(R (R Z6391 u24 24) u88 88),(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R u102 (R u70 Z293 70) 102),Z3761,(R (R (R Z7504 u24 24) u88 88) u92 92),(R u102 (R u70 Z293 70) 102)⟩,⟨(R Z1153 u24 24),(R (R Z4865 u36 36) u100 100),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2148,Z5734,Z2148,Z2148⟩,⟨(R u113 Z2958 113),Z6571,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z512,Z4034,(R Z7641 u92 92),Z512⟩,⟨Z1470,(R Z5050 u76 76),Z1470,Z1470⟩,⟨Z2339,Z5978,Z2339,Z2339⟩,⟨Z3185,(R (R Z6765 u24 24) u88 88),Z3185,Z3185⟩⟩,⟨⟨(R u15 Z732 15),Z4290,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R (R Z1657 u88 88) u92 92),Z5241,(R (R Z1657 u88 88) u92 92),(R (R Z1657 u88 88) u92 92)⟩,⟨Z2541,(R Z6196 u82 82),Z2541,Z2541⟩,⟨Z3318,(R (R Z7094 u24 24) u88 88),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3637,(R (R (R Z7316 u24 24) u88 88) u110 110),(R u65 Z116 65)⟩,⟨Z1006,Z4654,Z1006,Z1006⟩,⟨(R (R Z2052 u36 36) u38 38),(R (R Z5465 u36 36) u100 100),(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨Z2806,Z6439,Z2806,Z2806⟩⟩,⟨⟨(R u79 Z346 79),Z3814,(R (R Z7520 u24 24) u88 88),(R u79 Z346 79)⟩,⟨(R Z1260 u26 26),(R Z4924 u76 76),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2176,(R (R Z5769 u36 36) u100 100),Z2176,Z2176⟩,⟨(R u124 (R u90 Z3006 90) 124),Z6623,(R u124 (R u90 Z3006 90) 124),(R u124 (R u90 Z3006 90) 124)⟩⟩,⟨⟨Z581,(R Z4110 u76 76),(R Z7687 u92 92),Z581⟩,⟨Z1503,Z5091,Z1503,Z1503⟩,⟨Z2367,Z6006,Z2367,Z2367⟩,⟨(R Z3224 u110 110),(R (R Z6801 u24 24) u88 88),(R Z3224 u110 110),(R Z3224 u110 110)⟩⟩,⟨⟨(R u79 Z753 79),Z4368,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u102 Z1755 102),(R (R Z5269 u36 36) u100 100),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u113 Z2575 113),(R Z6232 u82 82),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3412,(R Z7168 u110 110),Z3412,Z3412⟩⟩⟩,⟨⟨⟨Z179,Z3686,(R (R Z7402 u24 24) u88 88),Z179⟩,⟨Z1049,Z4718,Z1049,Z1049⟩,⟨Z2086,(R (R Z5610 u36 36) u100 100),Z2086,Z2086⟩,⟨Z2876,(R Z6488 u92 92),Z2876,Z2876⟩⟩,⟨⟨(R u1 Z411 1),Z3861,(R (R Z7538 u24 24) u88 88),(R u1 Z411 1)⟩,⟨(R (R u90 (R Z1338 u82 82) 90) u92 92),(R Z4946 u76 76),(R (R u90 (R Z1338 u82 82) 90) u92 92),(R (R u90 (R Z1338 u82 82) 90) u92 92)⟩,⟨Z2214,Z5822,Z2214,Z2214⟩,⟨(R u127 Z3061 127),Z6663,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z645 79),Z4168,(R Z7819 u110 110),(R u79 Z645 79)⟩,⟨Z1534,(R (R Z5151 u36 36) u100 100),Z1534,Z1534⟩,⟨Z2476,(R (R Z6114 u24 24) u88 88),Z2476,Z2476⟩,⟨(R u127 Z3249 127),Z6861,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z787 79),(R (R Z4476 u36 36) u100 100),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1817,Z5300,Z1817,Z1817⟩,⟨Z2647,Z6310,Z2647,Z2647⟩,⟨Z3464,(R (R (R Z7209 u24 24) u82 82) u88 88),Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3539,(R Z7255 u82 82),(R u65 Z25 65)⟩,⟨Z917,Z4550,Z917,Z917⟩,⟨(R u102 (R u70 Z1960 70) 102),Z5359,(R u102 (R u70 Z1960 70) 102),(R u102 (R u70 Z1960 70) 102)⟩,⟨(R u113 Z2739 113),(R (R Z6371 u24 24) u88 88),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u102 (R u70 Z277 70) 102),Z3735,(R Z7475 u110 110),(R u102 (R u70 Z277 70) 102)⟩,⟨(R (R Z1100 u6 6) u24 24),(R (R Z4789 u36 36) u100 100),(R (R Z1100 u6 6) u24 24),(R (R Z1100 u6 6) u24 24)⟩,⟨Z2136,Z5689,Z2136,Z2136⟩,⟨(R u49 Z2921 49),Z6547,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R Z482 u26 26),Z4000,(R (R Z7559 u24 24) u88 88),(R Z482 u26 26)⟩,⟨Z1400,(R (R (R Z5016 u36 36) u76 76) u100 100),Z1400,Z1400⟩,⟨(R u124 Z2271 124),Z5922,(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨(R u63 Z3140 63),Z6742,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z703,Z4234,Z703,Z703⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5198 u36 36) u100 100),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2528 113),Z6168,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3274 63),Z7067,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3596,(R (R Z7293 u24 24) u88 88),(R u70 (R u65 Z62 65) 70)⟩,⟨Z969,(R (R Z4587 u36 36) u100 100),Z969,Z969⟩,⟨Z2022,Z5399,Z2022,Z2022⟩,⟨Z2783,(R (R Z6398 u24 24) u88 88),Z2783,Z2783⟩⟩,⟨⟨(R u15 Z305 15),Z3765,(R (R (R (R Z7508 u24 24) u88 88) u92 92) u110 110),(R u15 Z305 15)⟩,⟨Z1168,Z4888,Z1168,Z1168⟩,⟨Z2152,Z5743,Z2152,Z2152⟩,⟨(R (R Z2988 u26 26) u60 60),Z6580,(R (R Z2988 u26 26) u60 60),(R (R Z2988 u26 26) u60 60)⟩⟩,⟨⟨(R u79 Z550 79),Z4046,(R (R Z7648 u92 92) u110 110),(R u79 Z550 79)⟩,⟨Z1481,Z5058,Z1481,Z1481⟩,⟨(R Z2344 u110 110),(R Z5983 u92 92),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3196,(R (R Z6779 u24 24) u88 88),Z3196,Z3196⟩⟩,⟨⟨(R u15 Z741 15),Z4302,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5247,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2545 49),(R Z6203 u82 82),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3326,(R (R Z7114 u92 92) u110 110),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3644,(R Z7337 u92 92),(R u65 Z127 65)⟩,⟨(R (R Z1020 u82 82) u92 92),Z4676,(R (R Z1020 u82 82) u92 92),(R (R Z1020 u82 82) u92 92)⟩,⟨(R u102 Z2059 102),(R (R Z5470 u36 36) u100 100),(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨(R u127 Z2834 127),(R Z6455 u92 92),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R (R Z376 u6 6) u24 24),Z3827,(R (R Z7524 u24 24) u88 88),(R (R Z376 u6 6) u24 24)⟩,⟨(R u90 Z1267 90),(R Z4929 u76 76),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R Z2183 u110 110),(R (R Z5774 u36 36) u100 100),(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨(R u90 Z3010 90),Z6631,(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨Z586,Z4138,Z7726,Z586⟩,⟨Z1510,Z5120,Z1510,Z1510⟩,⟨Z2401,Z6011,Z2401,Z2401⟩,⟨(R Z3228 u110 110),(R (R Z6805 u24 24) u88 88),(R Z3228 u110 110),(R Z3228 u110 110)⟩⟩,⟨⟨Z758,(R (R Z4430 u36 36) u100 100),Z758,Z758⟩,⟨Z1782,(R (R Z5273 u36 36) u100 100),Z1782,Z1782⟩,⟨(R u49 Z2598 49),Z6256,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3432,(R (R Z7184 u82 82) u110 110),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),Z3691,(R (R Z7406 u24 24) u88 88),(R (R Z191 u76 76) u100 100)⟩,⟨Z1058,(R Z4734 u76 76),Z1058,Z1058⟩,⟨Z2105,(R (R Z5614 u36 36) u100 100),Z2105,Z2105⟩,⟨(R Z2883 u24 24),Z6499,(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨(R u1 Z426 1),Z3874,(R (R (R Z7542 u24 24) u88 88) u110 110),(R u1 Z426 1)⟩,⟨Z1343,(R Z4962 u76 76),Z1343,Z1343⟩,⟨Z2224,Z5838,Z2224,Z2224⟩,⟨(R u124 Z3100 124),Z6672,(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨(R u79 Z656 79),Z4176,Z7826,(R u79 Z656 79)⟩,⟨(R u90 Z1538 90),(R (R Z5156 u36 36) u100 100),(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨Z2498,(R Z6122 u92 92),Z2498,Z2498⟩,⟨(R u127 Z3253 127),(R Z6870 u110 110),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z794 79),Z4492,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R Z1894 u38 38),Z5311,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R (R Z2673 u36 36) u60 60),(R Z6334 u110 110),(R (R Z2673 u36 36) u60 60),(R (R Z2673 u36 36) u60 60)⟩,⟨Z3489,(R (R (R Z7213 u24 24) u82 82) u88 88),Z3489,Z3489⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3498,(R (R Z7231 u82 82) u92 92),(R u1 Z7 1)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4510,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u102 Z1905 102),Z5322,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u124 Z2691 124),(R (R (R Z6354 u24 24) u88 88) u92 92),(R u124 Z2691 124),(R u124 Z2691 124)⟩⟩,⟨⟨(R u1 Z213 1),Z3699,Z7416,(R u1 Z213 1)⟩,⟨Z1070,Z4757,Z1070,Z1070⟩,⟨Z2112,Z5639,Z2112,Z2112⟩,⟨Z2896,Z6532,Z2896,Z2896⟩⟩,⟨⟨(R u65 Z441 65),Z3885,(R (R Z7547 u24 24) u88 88),(R u65 Z441 65)⟩,⟨Z1362,(R Z4985 u76 76),Z1362,Z1362⟩,⟨Z2238,Z5844,Z2238,Z2238⟩,⟨(R u124 Z3114 124),Z6688,(R u124 Z3114 124),(R u124 Z3114 124)⟩⟩,⟨⟨Z669,Z4190,Z7842,Z669⟩,⟨(R u90 Z1543 90),Z5174,(R u90 Z1543 90),(R u90 Z1543 90)⟩,⟨Z2505,Z6136,Z2505,Z2505⟩,⟨(R u127 Z3258 127),(R Z6880 u110 110),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3555,(R Z7272 u82 82),(R u65 Z30 65)⟩,⟨Z941,(R (R Z4563 u36 36) u100 100),Z941,Z941⟩,⟨(R (R u102 Z1971 102) u110 110),Z5369,(R (R u102 Z1971 102) u110 110),(R (R u102 Z1971 102) u110 110)⟩,⟨Z2753,(R (R Z6379 u24 24) u88 88),Z2753,Z2753⟩⟩,⟨⟨(R u102 (R u70 Z286 70) 102),Z3745,(R (R Z7494 u24 24) u88 88),(R u102 (R u70 Z286 70) 102)⟩,⟨(R u70 Z1122 70),(R (R Z4849 u36 36) u100 100),(R u70 Z1122 70),(R u70 Z1122 70)⟩,⟨Z2141,(R (R Z5711 u36 36) u100 100),Z2141,Z2141⟩,⟨(R u113 Z2943 113),Z6559,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z492,(R (R Z4012 u36 36) u100 100),(R (R Z7564 u24 24) u88 88),Z492⟩,⟨(R (R Z1420 u26 26) u60 60),(R Z5038 u76 76),(R (R Z1420 u26 26) u60 60),(R (R Z1420 u26 26) u60 60)⟩,⟨Z2300,(R Z5962 u82 82),Z2300,Z2300⟩,⟨(R u127 Z3162 127),(R (R Z6752 u82 82) u92 92),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u70 Z714 70),Z4262,(R u70 Z714 70),(R u70 Z714 70)⟩,⟨(R Z1628 u24 24),Z5215,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2533 113),(R (R (R Z6180 u24 24) u82 82) u88 88),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 (R u124 Z3295 124) 127),(R (R Z7087 u24 24) u88 88),(R u127 (R u124 Z3295 124) 127),(R u127 (R u124 Z3295 124) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3617,(R (R Z7309 u24 24) u88 88),(R u65 Z70 65)⟩,⟨Z978,Z4634,Z978,Z978⟩,⟨Z2029,Z5414,Z2029,Z2029⟩,⟨(R u102 Z2793 102),Z6411,(R u102 Z2793 102),(R u102 Z2793 102)⟩⟩,⟨⟨(R u79 Z331 79),Z3793,(R (R Z7513 u24 24) u88 88),(R u79 Z331 79)⟩,⟨(R Z1179 u88 88),(R Z4910 u76 76),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2159,(R (R Z5761 u36 36) u100 100),Z2159,Z2159⟩,⟨(R u124 Z2994 124),Z6602,(R u124 Z2994 124),(R u124 Z2994 124)⟩⟩,⟨⟨(R Z562 u76 76),(R Z4074 u76 76),(R Z7673 u92 92),(R Z562 u76 76)⟩,⟨Z1494,Z5069,Z1494,Z1494⟩,⟨Z2352,Z5995,Z2352,Z2352⟩,⟨Z3202,(R (R Z6793 u24 24) u88 88),Z3202,Z3202⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z4332 u36 36) u100 100),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5257,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2550 49),(R Z6212 u82 82),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3359,(R Z7133 u110 110),Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z146,Z3661,Z7351,Z146⟩,⟨Z1026,Z4696,Z1026,Z1026⟩,⟨(R u102 Z2070 102),(R (R Z5588 u36 36) u100 100),(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨(R u127 Z2847 127),(R Z6467 u92 92),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u70 Z383 70),Z3842,(R (R Z7529 u24 24) u88 88),(R u70 Z383 70)⟩,⟨(R u90 Z1320 90),(R Z4936 u76 76),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨Z2189,(R (R Z5780 u36 36) u100 100),Z2189,Z2189⟩,⟨(R u63 Z3037 63),Z6643,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z591,(R (R Z4150 u36 36) u100 100),(R Z7755 u110 110),Z591⟩,⟨(R u90 Z1527 90),(R (R Z5138 u36 36) u100 100),(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6023,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3235 63),(R Z6827 u92 92),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u15 Z763 15),Z4452,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1791,Z5289,Z1791,Z1791⟩,⟨(R u113 Z2624 113),Z6275,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3451,(R (R (R Z7202 u24 24) u82 82) u88 88),Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3517,(R (R Z7236 u82 82) u92 92),(R u1 Z18 1)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4522,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1913,(R (R Z5342 u36 36) u100 100),Z1913,Z1913⟩,⟨(R u49 Z2707 49),(R (R Z6362 u24 24) u88 88),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),Z3710,Z7442,(R u70 (R u65 Z227 65) 70)⟩,⟨Z1075,Z4768,Z1075,Z1075⟩,⟨Z2119,Z5656,Z2119,Z2119⟩,⟨(R Z2909 u88 88),Z6538,(R Z2909 u88 88),(R Z2909 u88 88)⟩⟩,⟨⟨(R u65 Z450 65),(R Z3974 u76 76),(R (R Z7551 u24 24) u88 88),(R u65 Z450 65)⟩,⟨Z1382,(R (R (R Z5002 u36 36) u76 76) u100 100),Z1382,Z1382⟩,⟨Z2243,Z5853,Z2243,Z2243⟩,⟨(R u124 (R Z3121 u92 92) 124),Z6712,(R u124 (R Z3121 u92 92) 124),(R u124 (R Z3121 u92 92) 124)⟩⟩,⟨⟨(R Z692 u6 6),Z4208,(R Z692 u6 6),(R Z692 u6 6)⟩,⟨Z1550,Z5183,Z1550,Z1550⟩,⟨(R u49 Z2514 49),Z6148,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3263 127),(R Z7046 u82 82),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨Z35,Z3575,(R Z7277 u82 82),Z35⟩,⟨Z951,(R (R Z4572 u36 36) u100 100),Z951,Z951⟩,⟨Z1984,(R (R Z5376 u36 36) u100 100),Z1984,Z1984⟩,⟨(R Z2774 u38 38),(R (R (R Z6387 u24 24) u88 88) u110 110),(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u70 Z290 70),Z3758,(R (R (R Z7501 u24 24) u88 88) u92 92),(R u70 Z290 70)⟩,⟨Z1142,(R (R Z4861 u36 36) u100 100),Z1142,Z1142⟩,⟨Z2145,(R (R Z5716 u36 36) u100 100),Z2145,Z2145⟩,⟨(R u113 Z2953 113),Z6566,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u90 Z504 90),Z4026,(R Z7576 u92 92),(R u90 Z504 90)⟩,⟨Z1464,(R Z5044 u76 76),Z1464,Z1464⟩,⟨Z2318,(R (R Z5974 u24 24) u88 88),Z2318,Z2318⟩,⟨(R u127 Z3166 127),(R (R Z6760 u82 82) u110 110),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z4274 u36 36) u100 100),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R (R Z1653 u88 88) u92 92),(R (R Z5237 u36 36) u100 100),(R (R Z1653 u88 88) u92 92),(R (R Z1653 u88 88) u92 92)⟩,⟨(R u113 Z2537 113),(R (R Z6187 u82 82) u92 92),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3299 127),(R (R (R Z7091 u24 24) u88 88) u110 110),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3632,(R (R Z7313 u24 24) u88 88),(R u1 Z92 1)⟩,⟨Z985,Z4646,Z985,Z985⟩,⟨Z2040,(R (R Z5444 u36 36) u100 100),Z2040,Z2040⟩,⟨(R u102 Z2798 102),Z6426,(R u102 Z2798 102),(R u102 Z2798 102)⟩⟩,⟨⟨(R u79 Z341 79),Z3800,(R (R Z7517 u24 24) u88 88),(R u79 Z341 79)⟩,⟨(R Z1256 u26 26),(R Z4917 u76 76),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2170,(R (R Z5765 u36 36) u100 100),Z2170,Z2170⟩,⟨(R u124 Z3003 124),Z6612,(R u124 Z3003 124),(R u124 Z3003 124)⟩⟩,⟨⟨Z577,(R (R (R Z4084 u36 36) u76 76) u100 100),(R (R Z7682 u92 92) u110 110),Z577⟩,⟨Z1499,Z5083,Z1499,Z1499⟩,⟨Z2360,Z6000,Z2360,Z2360⟩,⟨Z3214,(R (R Z6798 u24 24) u88 88),Z3214,Z3214⟩⟩,⟨⟨(R u79 Z750 79),Z4352,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R (R Z1735 u36 36) u38 38),Z5264,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u113 Z2570 113),(R Z6223 u82 82),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3397,(R Z7159 u110 110),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3668,(R (R (R Z7399 u24 24) u88 88) u92 92),(R Z164 u36 36)⟩,⟨Z1037,Z4708,Z1037,Z1037⟩,⟨(R Z2081 u100 100),Z5604,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨Z2855,(R Z6483 u92 92),Z2855,Z2855⟩⟩,⟨⟨(R Z404 u88 88),Z3848,(R (R Z7534 u24 24) u88 88),(R Z404 u88 88)⟩,⟨(R (R u90 (R Z1335 u82 82) 90) u92 92),(R Z4941 u76 76),(R (R u90 (R Z1335 u82 82) 90) u92 92),(R (R u90 (R Z1335 u82 82) 90) u92 92)⟩,⟨Z2203,(R (R Z5787 u36 36) u100 100),Z2203,Z2203⟩,⟨(R u127 (R u124 Z3051 124) 127),Z6652,(R u127 (R u124 Z3051 124) 127),(R u127 (R u124 Z3051 124) 127)⟩⟩,⟨⟨(R u15 Z630 15),Z4160,Z7768,(R u15 Z630 15)⟩,⟨(R u90 Z1531 90),Z5147,(R u90 Z1531 90),(R u90 Z1531 90)⟩,⟨Z2454,(R Z6102 u82 82),Z2454,Z2454⟩,⟨(R u63 Z3244 63),Z6847,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u15 Z767 15),Z4468,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z1813 u100 100),Z5295,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 Z2635 113),(R (R Z6294 u24 24) u88 88),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3458,(R (R (R Z7206 u24 24) u82 82) u88 88),Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3528,(R Z7248 u82 82),(R u65 Z22 65)⟩,⟨Z887,Z4540,Z887,Z887⟩,⟨(R u102 (R u70 Z1954 70) 102),Z5352,(R u102 (R u70 Z1954 70) 102),(R u102 (R u70 Z1954 70) 102)⟩,⟨(R u113 Z2732 113),(R (R Z6367 u24 24) u88 88),(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3726,Z7460,(R u65 Z238 65)⟩,⟨Z1085,Z4783,Z1085,Z1085⟩,⟨Z2133,(R (R Z5668 u36 36) u100 100),Z2133,Z2133⟩,⟨(R u49 Z2914 49),Z6543,(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨Z460,Z3986,(R (R Z7556 u24 24) u88 88),Z460⟩,⟨(R Z1392 u92 92),(R (R (R Z5013 u36 36) u76 76) u100 100),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R (R Z2263 u36 36) u60 60),Z5863,(R (R Z2263 u36 36) u60 60),(R (R Z2263 u36 36) u60 60)⟩,⟨(R u63 Z3125 63),Z6738,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R Z696 u6 6),(R (R Z4215 u36 36) u100 100),(R Z696 u6 6),(R Z696 u6 6)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5195,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2525 113),Z6162,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3268 63),(R (R Z7054 u24 24) u88 88),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3591,(R (R Z7288 u82 82) u110 110),(R u1 Z43 1)⟩,⟨Z965,(R (R Z4580 u36 36) u100 100),Z965,Z965⟩,⟨Z2009,Z5393,Z2009,Z2009⟩,⟨(R Z2778 u38 38),(R (R Z6392 u24 24) u88 88),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u70 Z294 70),Z3762,(R (R (R Z7505 u24 24) u88 88) u92 92),(R u70 Z294 70)⟩,⟨(R Z1154 u24 24),(R (R Z4867 u36 36) u100 100),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2149,Z5735,Z2149,Z2149⟩,⟨Z2961,Z6574,Z2961,Z2961⟩⟩,⟨⟨(R u15 Z518 15),Z4036,(R Z7643 u92 92),(R u15 Z518 15)⟩,⟨Z1471,(R Z5051 u76 76),Z1471,Z1471⟩,⟨Z2340,Z5979,Z2340,Z2340⟩,⟨Z3189,(R Z6767 u92 92),Z3189,Z3189⟩⟩,⟨⟨(R u15 Z734 15),Z4294,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1659,Z5243,Z1659,Z1659⟩,⟨(R u49 Z2542 49),(R Z6198 u82 82),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3320,(R Z7108 u92 92),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3639,(R (R Z7317 u24 24) u88 88),(R u65 Z117 65)⟩,⟨(R (R (R Z1017 u82 82) u88 88) u92 92),Z4658,(R (R (R Z1017 u82 82) u88 88) u92 92),(R (R (R Z1017 u82 82) u88 88) u92 92)⟩,⟨(R (R Z2053 u36 36) u38 38),(R (R Z5466 u36 36) u100 100),(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨(R u63 Z2814 63),Z6442,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z349,Z3817,(R (R Z7521 u24 24) u88 88),Z349⟩,⟨(R u90 Z1262 90),(R Z4925 u76 76),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2177,(R (R Z5770 u36 36) u100 100),Z2177,Z2177⟩,⟨(R u124 (R u90 Z3007 90) 124),Z6624,(R u124 (R u90 Z3007 90) 124),(R u124 (R u90 Z3007 90) 124)⟩⟩,⟨⟨Z582,Z4122,(R Z7693 u110 110),Z582⟩,⟨Z1504,(R (R Z5092 u36 36) u100 100),Z1504,Z1504⟩,⟨(R Z2369 u38 38),Z6007,(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨Z3225,(R (R (R Z6802 u24 24) u88 88) u110 110),Z3225,Z3225⟩⟩,⟨⟨(R u79 Z754 79),Z4422,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u102 Z1756 102),(R (R Z5270 u36 36) u100 100),(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R Z2593 u82 82),(R (R Z6238 u24 24) u88 88),(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨Z3417,(R (R (R Z7174 u24 24) u82 82) u88 88),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3688,(R (R Z7403 u24 24) u88 88),(R Z188 u76 76)⟩,⟨Z1051,Z4720,Z1051,Z1051⟩,⟨Z2087,(R (R Z5611 u36 36) u100 100),Z2087,Z2087⟩,⟨Z2880,(R Z6492 u92 92),Z2880,Z2880⟩⟩,⟨⟨(R u1 Z414 1),Z3866,(R (R Z7539 u24 24) u88 88),(R u1 Z414 1)⟩,⟨(R u90 (R Z1339 u82 82) 90),(R Z4948 u76 76),(R u90 (R Z1339 u82 82) 90),(R u90 (R Z1339 u82 82) 90)⟩,⟨Z2217,Z5824,Z2217,Z2217⟩,⟨(R u127 Z3062 127),Z6667,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z646 79),Z4170,Z7821,(R u79 Z646 79)⟩,⟨Z1535,(R (R Z5152 u36 36) u100 100),Z1535,Z1535⟩,⟨Z2477,(R (R Z6115 u24 24) u88 88),Z2477,Z2477⟩,⟨(R u127 Z3250 127),Z6864,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z788 79),Z4482,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1871,Z5304,Z1871,Z1871⟩,⟨(R Z2670 u36 36),Z6312,(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3465,(R (R (R Z7210 u24 24) u82 82) u88 88),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3540,(R Z7256 u82 82),(R u65 Z26 65)⟩,⟨Z922,(R (R Z4558 u36 36) u100 100),Z922,Z922⟩,⟨(R u102 Z1962 102),Z5360,(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨(R u113 Z2743 113),(R (R Z6373 u24 24) u88 88),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u70 Z281 70),Z3738,(R (R (R Z7489 u24 24) u88 88) u92 92),(R u70 Z281 70)⟩,⟨(R (R Z1102 u6 6) u24 24),(R (R Z4803 u36 36) u100 100),(R (R Z1102 u6 6) u24 24),(R (R Z1102 u6 6) u24 24)⟩,⟨Z2137,Z5694,Z2137,Z2137⟩,⟨(R u49 Z2927 49),Z6548,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R Z483 u26 26),Z4002,(R (R Z7560 u24 24) u88 88),(R Z483 u26 26)⟩,⟨Z1402,(R (R (R Z5017 u36 36) u76 76) u100 100),Z1402,Z1402⟩,⟨(R u124 Z2274 124),Z5943,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R u127 Z3151 127),(R Z6744 u110 110),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u70 Z705 70),Z4242,(R u70 Z705 70),(R u70 Z705 70)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5200,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2529 113),(R Z6171 u82 82),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 (R u124 Z3291 124) 127),(R (R Z7068 u24 24) u88 88),(R u127 (R u124 Z3291 124) 127),(R u127 (R u124 Z3291 124) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3613,Z7296,(R u65 Z63 65)⟩,⟨Z970,(R (R Z4588 u36 36) u100 100),Z970,Z970⟩,⟨Z2024,Z5402,Z2024,Z2024⟩,⟨(R u102 Z2787 102),(R (R Z6399 u24 24) u88 88),(R u102 Z2787 102),(R u102 Z2787 102)⟩⟩,⟨⟨(R u15 Z308 15),Z3767,(R (R (R Z7509 u24 24) u88 88) u92 92),(R u15 Z308 15)⟩,⟨Z1171,Z4893,Z1171,Z1171⟩,⟨Z2153,Z5746,Z2153,Z2153⟩,⟨(R (R Z2989 u26 26) u60 60),(R Z6587 u110 110),(R (R Z2989 u26 26) u60 60),(R (R Z2989 u26 26) u60 60)⟩⟩,⟨⟨(R u79 Z551 79),Z4048,(R Z7650 u92 92),(R u79 Z551 79)⟩,⟨Z1482,Z5061,Z1482,Z1482⟩,⟨(R Z2345 u110 110),Z5990,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3197,Z6785,Z3197,Z3197⟩⟩,⟨⟨(R u79 Z742 79),Z4310,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5248 u36 36) u100 100),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2546 49),(R Z6204 u82 82),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3351,(R Z7116 u92 92),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3645,(R (R Z7339 u92 92) u110 110),(R u65 Z128 65)⟩,⟨(R (R Z1021 u88 88) u92 92),Z4678,(R (R Z1021 u88 88) u92 92),(R (R Z1021 u88 88) u92 92)⟩,⟨(R u102 Z2060 102),(R (R Z5472 u36 36) u100 100),(R u102 Z2060 102),(R u102 Z2060 102)⟩,⟨(R u127 Z2837 127),(R Z6456 u92 92),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R (R Z377 u6 6) u24 24),Z3829,(R (R Z7525 u24 24) u88 88),(R (R Z377 u6 6) u24 24)⟩,⟨(R u90 Z1268 90),(R Z4930 u76 76),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R Z2185 u110 110),(R (R Z5775 u36 36) u100 100),(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨Z3018,Z6632,Z3018,Z3018⟩⟩,⟨⟨Z587,Z4140,Z7732,Z587⟩,⟨Z1514,Z5127,Z1514,Z1514⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6014 u110 110),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R Z3229 u110 110),(R Z6818 u92 92),(R Z3229 u110 110),(R Z3229 u110 110)⟩⟩,⟨⟨(R u15 Z759 15),(R (R Z4432 u36 36) u100 100),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z1786 u36 36),(R (R Z5274 u36 36) u100 100),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u49 Z2610 49),Z6260,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3433,(R Z7186 u82 82),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),Z3692,(R (R (R Z7407 u24 24) u88 88) u110 110),(R (R Z192 u76 76) u100 100)⟩,⟨Z1059,(R Z4740 u76 76),Z1059,Z1059⟩,⟨Z2107,(R (R Z5616 u36 36) u100 100),Z2107,Z2107⟩,⟨(R Z2884 u24 24),Z6504,(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨Z429,Z3875,(R (R Z7543 u24 24) u88 88),Z429⟩,⟨Z1355,(R Z4963 u76 76),Z1355,Z1355⟩,⟨Z2230,Z5839,Z2230,Z2230⟩,⟨(R u124 Z3105 124),(R Z6675 u110 110),(R u124 Z3105 124),(R u124 Z3105 124)⟩⟩,⟨⟨(R u79 Z657 79),Z4178,(R Z7827 u110 110),(R u79 Z657 79)⟩,⟨(R u90 Z1539 90),Z5165,(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R Z2501 u110 110),Z6130,(R Z2501 u110 110),(R Z2501 u110 110)⟩,⟨(R u127 Z3254 127),Z6872,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R Z810 u76 76),Z4494,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R Z1896 u38 38),Z5315,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u124 Z2678 124),(R Z6335 u110 110),(R u124 Z2678 124),(R u124 Z2678 124)⟩,⟨Z3491,(R (R (R Z7214 u24 24) u82 82) u88 88),Z3491,Z3491⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35318 ok35318)
