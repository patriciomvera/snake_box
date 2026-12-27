import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1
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
private def s21288 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 7084369463003828371480) (lf 57349) (lf 57349)) (node (lf 127005338443943) (lf 13556768842) (lf 127005338443943) (lf 127005338443943)) (lf 1794139) (lf 2056439)) (node (node (lf 11342585993) (lf 7822284270745919422504) (lf 11342585993) (lf 11342585993)) (node (lf 65424633258023) (lf 630578717978099720) (lf 65424633258023) (lf 65424633258023)) (lf 15906676933) (lf 3326247)) (node (node (lf 1543675923) (lf 119858981978166) (lf 1543675923) (lf 1543675923)) (node (lf 1459221260487139394) (lf 13153894420) (lf 1459221260487139394) (lf 1459221260487139394)) (lf 13429788191944845590572) (lf 3490139)) (node (node (lf 10478164980977407000588) (lf 122604673761288) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1071978770998050958) (lf 13154287684) (lf 1071978770998050958) (lf 1071978770998050958)) (lf 8121147507) (lf 13087801408))) (node (node (node (lf 1204363) (lf 9150512885654113337368) (lf 1204363) (lf 1204363)) (node (lf 11342766217) (lf 950367) (lf 11342766217) (lf 11342766217)) (lf 1810525) (lf 17249050873)) (node (node (lf 7453250302387237781643) (lf 100067101294636) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 66524816023593) (lf 120955406614536) (lf 66524816023593) (lf 66524816023593)) (lf 16577781927) (lf 3326259)) (node (node (lf 1237015) (lf 8855392024062220468288) (lf 1237015) (lf 1237015)) (node (lf 13893165191) (lf 11140530214) (lf 13893165191) (lf 13893165191)) (lf 110620845065368920025317422) (lf 3244397)) (node (node (lf 778263) (lf 122604942393356) (lf 778263) (lf 778263)) (node (lf 133605361361107) (lf 120960372670546) (lf 133605361361107) (lf 133605361361107)) (lf 66528440295481) (lf 83572547584016))) (node (node (node (lf 2617319431) (lf 9297915703657241051164) (lf 2617319431) (lf 2617319431)) (node (lf 1053944579064422538) (lf 1004411581708681284) (lf 1053944579064422538) (lf 1053944579064422538)) (lf 778331) (lf 3178761)) (node (node (lf 11611119757) (lf 136350985551916) (lf 11611119757) (lf 11611119757)) (node (lf 2072763) (lf 945832893064839180) (lf 2072763) (lf 2072763)) (lf 15638257833) (lf 3522881)) (node (node (lf 1253401) (lf 136353267253326) (lf 1253401) (lf 1253401)) (node (lf 12175328519691862294538) (lf 120957688315946) (lf 12175328519691862294538) (lf 12175328519691862294538)) (lf 13577312605488510992464) (lf 3539321)) (node (node (lf 8191210140627507527822) (lf 127550328922132) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 64327135158341) (lf 990902974870536248) (lf 64327135158341) (lf 64327135158341)) (lf 16980599003) (lf 9150404794865009737744))) (node (node (node (lf 13745036271623) (lf 131951865233436) (lf 13745036271623) (lf 13745036271623)) (node (lf 1433647) (lf 1062960569982378058) (lf 1433647) (lf 1433647)) (lf 1925351) (lf 3326229)) (node (node (lf 13892968591) (lf 7822257256844736544822) (lf 13892968591) (lf 13892968591)) (node (lf 1581121) (lf 945832893065134092) (lf 1581121) (lf 1581121)) (lf 16846266603) (lf 3293515)) (node (node (lf 10537361555) (lf 136355548954736) (lf 10537361555) (lf 10537361555)) (node (lf 15906414733) (lf 13153894456) (lf 15906414733) (lf 15906414733)) (lf 8255332403) (lf 13087408144)) (node (node (lf 417827) (lf 93462716678186) (lf 417827) (lf 417827)) (node (lf 12617996332616565440534) (lf 127551134302288) (lf 12617996332616565440534) (lf 12617996332616565440534)) (lf 17249050861) (lf 6420223625954293252120)))) (node (node (node (node (lf 548869) (lf 9150404799263056248856) (lf 548869) (lf 548869)) (node (lf 127005875364007) (lf 1826896) (lf 127005875364007) (lf 127005875364007)) (lf 104576584825608357357895706) (lf 2023647)) (node (node (lf 1006739467) (lf 9298023796645367906344) (lf 1006739467) (lf 1006739467)) (node (lf 104465886920854) (lf 630578722407284744) (lf 104465886920854) (lf 104465886920854)) (lf 7449944167) (lf 3440941)) (node (node (lf 14161207443) (lf 105565599039546) (lf 14161207443) (lf 14161207443)) (node (lf 11953940565910645915652) (lf 14093533204) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 139104396091621) (lf 3514795)) (node (node (lf 14832345243) (lf 1004411577682149384) (lf 14832345243) (lf 14832345243)) (node (lf 184725470322766) (lf 127556637229126) (lf 184725470322766) (lf 184725470322766)) (lf 7986667575) (lf 1080977167783411747))) (node (node (node (lf 1409359877) (lf 9150548914451132366872) (lf 1409359877) (lf 1409359877)) (node (lf 1400875) (lf 122608834625586) (lf 1400875) (lf 1400875)) (lf 68725718556701) (lf 17249018049)) (node (node (lf 24740957921293) (lf 9150422824656682041388) (lf 24740957921293) (lf 24740957921293)) (node (lf 1531963) (lf 74772159856648) (lf 1531963) (lf 1531963)) (lf 66528037642343) (lf 3359035)) (node (node (lf 5838675991) (lf 8855401031261475225664) (lf 5838675991) (lf 5838675991)) (node (lf 1630405) (lf 120957419880486) (lf 1630405) (lf 1630405)) (lf 16175194287) (lf 3375473)) (node (node (lf 1319063) (lf 1062926485121916940) (lf 1319063) (lf 1319063)) (node (lf 120410953375891) (lf 14764900444) (lf 120410953375891) (lf 120410953375891)) (lf 13872496543863466164280) (lf 7822122127965194256400))) (node (node (node (lf 4765048839) (lf 7084369465202851627036) (lf 4765048839) (lf 4765048839)) (node (lf 164933992292394) (lf 1004418178778546244) (lf 164933992292394) (lf 164933992292394)) (lf 1827031) (lf 3293449)) (node (node (lf 5301739535) (lf 100067235512366) (lf 5301739535) (lf 5301739535)) (node (lf 1417373) (lf 9395650572) (lf 1417373) (lf 1417373)) (lf 15638241449) (lf 3227973)) (node (node (lf 10330320810210796666888) (lf 8855419056655101018196) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 13893197963) (lf 93463857479722) (lf 13893197963) (lf 13893197963)) (lf 132507192107241) (lf 3391869)) (node (node (lf 2214797329) (lf 12819152934) (lf 2214797329) (lf 2214797329)) (node (lf 51132995510293) (lf 990907372917112888) (lf 51132995510293) (lf 51132995510293)) (lf 16846250171) (lf 116557896908816))) (node (node (node (lf 9740061023700435124228) (lf 7084324435803647606824) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 96218744414351) (lf 1044950569250971730) (lf 96218744414351) (lf 96218744414351)) (lf 1925315) (lf 3522841)) (node (node (lf 44531361882121) (lf 7600923349557583544374) (lf 44531361882121) (lf 44531361882121)) (node (lf 1441222253865320480) (lf 76973599031308) (lf 1441222253865320480) (lf 1441222253865320480)) (lf 16040943787) (lf 3211601)) (node (node (lf 14698111123) (lf 122606687084582) (lf 14698111123) (lf 14698111123)) (node (lf 129755929673868) (lf 14093533240) (lf 129755929673868) (lf 129755929673868)) (lf 137455464243410) (lf 1116999920173121560)) (node (node (lf 1417349) (lf 122606955954218) (lf 1417349) (lf 1417349)) (lf 16577650899) (lf 1056887) (lf 7822176175558769311768)))) (node (node (node (node (lf 155659) (lf 9150422813661565763608) (lf 155659) (lf 155659)) (node (lf 1035927981128999046) (lf 15570821224) (lf 1035927981128999046) (lf 1035927981128999046)) (lf 121510733439131) (lf 9445859000902036996286)) (node (node (lf 5033517067) (lf 117659019165736) (lf 5033517067) (lf 5033517067)) (node (lf 1107989974220062870) (lf 91268592222216) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 7986798631) (lf 3440943)) (node (node (lf 46731190509587) (lf 116560715481146) (lf 46731190509587) (lf 46731190509587)) (node (lf 1630279) (lf 950292) (lf 1630279) (lf 1630279)) (lf 16175177901) (lf 3309923)) (node (node (lf 990879889489084556) (lf 122604674252808) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1728595) (lf 120959835799626) (lf 1728595) (lf 1728595)) (lf 16712130743) (lf 14362894422))) (node (node (node (lf 4630683653) (lf 138548666662936) (lf 4630683653) (lf 4630683653)) (node (lf 96218878664843) (lf 122608700391480) (lf 96218878664843) (lf 96218878664843)) (lf 16980353243) (lf 3187075)) (node (node (lf 86321394720907) (lf 8855301941074556616748) (lf 86321394720907) (lf 86321394720907)) (node (lf 12550758555) (lf 909801899304763400) (lf 12550758555) (lf 12550758555)) (lf 13282160193960349040680) (lf 3506491)) (node (node (lf 12282175639) (lf 136352327729216) (lf 12282175639) (lf 12282175639)) (node (lf 1613961) (lf 91264834273318) (lf 1613961) (lf 1613961)) (lf 16040911023) (lf 3178869)) (node (node (lf 1269911) (lf 1826836) (lf 1269911) (lf 1269911)) (node (lf 8043744303020015894674) (lf 120952453529650) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 17249018089) (lf 7084306408210998558736))) (node (node (node (lf 13355786375) (lf 7822284264148849655836) (lf 13355786375) (lf 13355786375)) (node (lf 11611234445) (lf 122608700784708) (lf 11611234445) (lf 11611234445)) (lf 827427) (lf 3326221)) (node (node (lf 9731956875) (lf 113261375242286) (lf 9731956875) (lf 9731956875)) (node (lf 532543) (lf 111060070252556) (lf 532543) (lf 532543)) (lf 16712016041) (lf 3162439)) (node (node (lf 10330428900450345582600) (lf 9298239993616737894484) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 14832722117) (lf 13153894450) (lf 14832722117) (lf 14832722117)) (lf 132507124990184) (lf 3359103)) (node (node (lf 10805813393) (lf 1004410480183771174) (lf 10805813393) (lf 10805813393)) (node (lf 14832804051) (lf 129750157590584) (lf 14832804051) (lf 14832804051)) (lf 70926889558125) (lf 136349106503696))) (node (node (node (lf 9731907719) (lf 95668786282536) (lf 9731907719) (lf 9731907719)) (node (lf 1071961176664260774) (lf 1044956066809110620) (lf 1071961176664260774) (lf 1071961176664260774)) (lf 7315726437) (lf 3522845)) (node (node (lf 88520417976457) (lf 9298023804341949300790) (lf 88520417976457) (lf 88520417976457)) (node (lf 581699) (lf 8117513225325939146764) (lf 581699) (lf 581699)) (lf 9224444023324234301610) (lf 3277139)) (node (node (lf 8043618171440365453450) (lf 630578720997998600) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 44535523139655) (lf 950328) (lf 44535523139655) (lf 44535523139655)) (lf 68727329300565) (lf 11543085091)) (node (node (lf 1368103) (lf 1826872) (lf 1368103) (lf 1368103)) (lf 9076798001593970114710) (lf 974959) (lf 8855193843688383250456)))) (node (node (node (node (lf 1204357) (lf 8855301930079440338968) (lf 1204357) (lf 1204357)) (node (lf 57728185999399) (lf 15839256684) (lf 57728185999399) (lf 57728185999399)) (lf 8191345281055680184474) (lf 8658067521)) (node (node (lf 13624254603) (lf 138549740404776) (lf 13624254603) (lf 13624254603)) (node (lf 31339772715033) (lf 107761266884616) (lf 31339772715033) (lf 31339772715033)) (lf 15638257831) (lf 3162419)) (node (node (lf 10182981046451145187346) (lf 113262583201856) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 12027736546106338197510) (lf 7785086996) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 1957999) (lf 3260777)) (node (node (lf 778273) (lf 9396019212) (lf 778273) (lf 778273)) (node (lf 102158438020456222141603906) (lf 14764703824) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (lf 16577781943) (lf 16913031292))) (node (node (node (lf 1613957) (lf 6862945485923151052828) (lf 1613957) (lf 1613957)) (node (lf 837765199746654346) (lf 14965932088) (lf 837765199746654346) (lf 837765199746654346)) (lf 14832803997) (lf 3285391)) (node (node (lf 9731940485) (lf 117659287601196) (lf 9731940485) (lf 9731940485)) (node (lf 12953542829) (lf 945830696323792904) (lf 12953542829) (lf 12953542829)) (lf 16175145191) (lf 3408193)) (node (node (lf 12282159239) (lf 8043735292514105196622) (lf 12282159239) (lf 12282159239)) (node (lf 58829979607051) (lf 11408965674) (lf 58829979607051) (lf 58829979607051)) (lf 62129856946281) (lf 3375481)) (node (node (lf 1564823) (lf 122608834625556) (lf 1564823) (lf 1564823)) (node (lf 1744981) (lf 1062957271447273528) (lf 1744981) (lf 1744981)) (lf 8389615675) (lf 95667175669776))) (node (node (node (lf 13355901063) (lf 116558702215196) (lf 13355901063) (lf 13355901063)) (node (lf 130303739125901) (lf 1062958370959122502) (lf 130303739125901) (lf 130303739125901)) (lf 1892581) (lf 3522833)) (node (node (lf 11745222795) (lf 131953073193006) (lf 11745222795) (lf 11745222795)) (node (lf 1581247) (lf 129751768203276) (lf 1581247) (lf 1581247)) (lf 7315742795) (lf 3342663)) (node (node (lf 1269787) (lf 9150666042126304673878) (lf 1269787) (lf 1269787)) (node (lf 14832722061) (lf 14764703794) (lf 14832722061) (lf 14832722061)) (lf 1990771) (lf 3473791)) (node (node (lf 12953329809) (lf 1004418176765280294) (lf 12953329809) (lf 12953329809)) (node (lf 1761367) (lf 8707908145663846449220) (lf 1761367) (lf 1761367)) (lf 14020102025499227553884) (lf 7084252369413516525592))) (node (node (node (lf 92919001325701) (lf 8855256902879259574312) (lf 92919001325701) (lf 92919001325701)) (node (lf 11289920813158002606098) (lf 129757338304620) (lf 11289920813158002606098) (lf 11289920813158002606098)) (lf 7315693637) (lf 3490079)) (node (node (lf 87970662170764) (lf 8855392018564662329398) (lf 87970662170764) (lf 87970662170764)) (node (lf 1630403) (lf 11140382740) (lf 1630403) (lf 1630403)) (lf 62129722662957) (lf 3490135)) (node (node (lf 51129505521685) (lf 12818907144) (lf 51129505521685) (lf 51129505521685)) (node (lf 100949364644899552838074382) (lf 115461874925636) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 13724918087124272316500) (lf 11677491246)) (node (node (lf 56628540137479) (lf 13289119814) (lf 56628540137479) (lf 56628540137479)) (lf 2040021) (lf 2105591) (lf 7084324427007554584600))))) (node (node (node (node (node (lf 90117) (lf 7600878297068635340824) (lf 90117) (lf 90117)) (node (lf 100616656707719) (lf 14966931530) (lf 100616656707719) (lf 100616656707719)) (lf 51133398278219) (lf 2056431)) (node (node (lf 11342651529) (lf 105564391079976) (lf 11342651529) (lf 11342651529)) (node (lf 93696104730989123407855638) (lf 630578718380752904) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 1941733) (lf 3424553)) (node (node (lf 3422724115) (lf 131953610063926) (lf 3422724115) (lf 3422724115)) (node (lf 1459212463387459588) (lf 13288128532) (lf 1459212463387459588) (lf 1459212463387459588)) (lf 139104396091627) (lf 3539291)) (node (node (lf 10478164982626875768844) (lf 882780300131205128) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 1071978770998018190) (lf 13288210502) (lf 1071978770998018190) (lf 1071978770998018190)) (lf 8121147495) (lf 1116999922857476160))) (node (node (node (lf 1597579) (lf 116558433779736) (lf 1597579) (lf 1597579)) (node (lf 15637749927) (lf 1826932) (lf 15637749927) (lf 15637749927)) (lf 68725718605909) (lf 17249050865)) (node (node (lf 1155085) (lf 9150404810258172526636) (lf 1155085) (lf 1155085)) (node (lf 66524816023577) (lf 127552476479496) (lf 66524816023577) (lf 66524816023577)) (lf 15503777959) (lf 3359031)) (node (node (lf 1677910035) (lf 9150539929242110165056) (lf 1677910035) (lf 1677910035)) (node (lf 14430036103) (lf 107763280150566) (lf 14430036103) (lf 14430036103)) (lf 16175194347) (lf 3342701)) (node (node (lf 516111) (lf 1004418175020449804) (lf 516111) (lf 516111)) (node (lf 120410819158163) (lf 14093811794) (lf 120410819158163) (lf 120410819158163)) (lf 66528306077753) (lf 8855121781696298680336))) (node (node (node (lf 4764803079) (lf 94568469331996) (lf 4764803079) (lf 4764803079)) (node (lf 1417261) (lf 909834883244310596) (lf 1417261) (lf 1417261)) (lf 778327) (lf 3211529)) (node (node (lf 6346382602072256233604) (lf 138550008840236) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1581229) (lf 990868890009632780) (lf 1581229) (lf 1581229)) (lf 16175145189) (lf 3547567)) (node (node (lf 13745439023113) (lf 138552290541646) (lf 13745439023113) (lf 13745439023113)) (node (lf 99740291233317385788735498) (lf 127554758180906) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 13577380161132323242064) (lf 3187075)) (node (node (lf 2214830105) (lf 129749620613140) (lf 2214830105) (lf 2214830105)) (node (lf 46734814781461) (lf 111058459639864) (lf 46734814781461) (lf 46734814781461)) (lf 16846315739) (lf 102264245534736))) (node (node (node (lf 22541666230281) (lf 136349911810076) (lf 22541666230281) (lf 22541666230281)) (node (lf 61026049777679) (lf 122609103437898) (lf 61026049777679) (lf 61026049777679)) (lf 1990887) (lf 3408153)) (node (node (lf 7600842263877932630150) (lf 8043618185729653817398) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1441187619047669792) (lf 990868890009927692) (lf 1441187619047669792) (lf 1441187619047669792)) (lf 15906726091) (lf 3359055)) (node (node (lf 10537361547) (lf 138554572243056) (lf 10537361547) (lf 10537361547)) (node (lf 15906611341) (lf 13288128568) (lf 15906611341) (lf 15906611341)) (lf 7718199347) (lf 878294296514854936)) (node (node (lf 1417385) (lf 1004418177033715754) (lf 1417385) (lf 1417385)) (node (lf 12618104422856248672278) (lf 129750157590608) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 17249050845) (lf 6715371531134182948888)))) (node (node (node (node (lf 90119) (lf 9297978751853001097240) (lf 90119) (lf 90119)) (node (lf 819750800968704134) (lf 14966997074) (lf 819750800968704134) (lf 819750800968704134)) (lf 104576584825607806998102042) (lf 2023615)) (node (node (lf 2885787659) (lf 113260972589096) (lf 2885787659) (lf 2885787659)) (node (lf 135252682399910) (lf 9126969352) (lf 135252682399910) (lf 135252682399910)) (lf 7986815079) (lf 3457325)) (node (node (lf 14161240211) (lf 9150449853951027707962) (lf 14161240211) (lf 14161240211)) (node (lf 1745093) (lf 14764703764) (lf 1745093) (lf 1745093)) (lf 16175177957) (lf 3162467)) (node (node (lf 10805813389) (lf 909801897895477256) (lf 10805813389) (lf 10805813389)) (node (lf 184723389923344) (lf 129755660517446) (lf 184723389923344) (lf 184723389923344)) (lf 16712130803) (lf 14227767331))) (node (node (node (lf 4630585349) (lf 119856968712216) (lf 4630585349) (lf 4630585349)) (node (lf 32438747504683) (lf 122609640030258) (lf 32438747504683) (lf 32438747504683)) (lf 1567320846287716436) (lf 17248952513)) (node (node (lf 9887580933094851559428) (lf 7896071249239915102252) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 67623924949035) (lf 990866690986672136) (lf 67623924949035) (lf 67623924949035)) (lf 66528037642341) (lf 3391803)) (node (node (lf 5838921751) (lf 9150548936441364922432) (lf 5838921751) (lf 5838921751)) (node (lf 1908935) (lf 127554489745446) (lf 1908935) (lf 1908935)) (lf 16040943823) (lf 3457393)) (node (node (lf 1319055) (lf 122604942688268) (lf 1319055) (lf 1319055)) (node (lf 133605092909203) (lf 129757942218856) (lf 133605092909203) (lf 133605092909203)) (lf 13872528070710259417144) (lf 85771570872336))) (node (node (node (lf 9597689991) (lf 100066027552796) (lf 9597689991) (lf 9597689991)) (node (lf 1351139264859291660) (lf 990899676537126980) (lf 1351139264859291660) (lf 1351139264859291660)) (lf 1827023) (lf 3326217)) (node (node (lf 5301723147) (lf 102266258800686) (lf 5301723147) (lf 5301723147)) (node (lf 2072749) (lf 9395699724) (lf 2072749) (lf 2072749)) (lf 16712081641) (lf 3260741)) (node (node (lf 10330428900450345598996) (lf 131955623329876) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 15772377291) (lf 882798990016839722) (lf 15772377291) (lf 15772377291)) (lf 141303419347177) (lf 3416479)) (node (node (lf 4362346521) (lf 14966636582) (lf 4362346521) (lf 4362346521)) (node (lf 64327672045589) (lf 115456506216504) (lf 64327672045589) (lf 64327672045589)) (lf 16846119099) (lf 117657408552976))) (node (node (node (lf 9740061028098481635332) (lf 94569274638376) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 131403384971431) (lf 1062964968028889170) (lf 131403384971431) (lf 131403384971431)) (lf 1990851) (lf 3375389)) (node (node (lf 10035389081661512728588) (lf 7822284278442500816950) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 140750441922720) (lf 891789699818504204) (lf 140750441922720) (lf 140750441922720)) (lf 16846250187) (lf 3244369)) (node (node (lf 12550627467) (lf 14965792824) (lf 12550627467) (lf 12550627467)) (node (lf 1062970471896088716) (lf 14764703800) (lf 1062970471896088716) (lf 1062970471896088716)) (lf 68727597867123) (lf 13087506460)) (node (node (lf 1876141) (lf 1564722) (lf 1876141) (lf 1876141)) (lf 14430134423) (lf 1056879) (lf 7895963151853741735960)))) (node (node (node (node (lf 77978150488493595035746308) (lf 7600923333064909127704) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1035927981531652230) (lf 15570108511) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 138003542139083) (lf 2105473)) (node (node (lf 9597722763) (lf 119858042454056) (lf 9597722763) (lf 9597722763)) (node (lf 35737953558569) (lf 93467615510536) (lf 35737953558569) (lf 35737953558569)) (lf 6912794663) (lf 3457327)) (node (node (lf 15944596496389) (lf 117660227125306) (lf 15944596496389) (lf 15944596496389)) (node (lf 47834057990151) (lf 107756703383572) (lf 47834057990151) (lf 47834057990151)) (lf 16980484325) (lf 3342691)) (node (node (lf 270363) (lf 76972189450252) (lf 270363) (lf 270363)) (node (lf 50033618231379) (lf 127556905664586) (lf 50033618231379) (lf 50033618231379)) (lf 16577880279) (lf 14631329882))) (node (node (node (lf 9463472261) (lf 9150666008041444212760) (lf 9463472261) (lf 9463472261)) (node (lf 129204361732267) (lf 122608834625592) (lf 129204361732267) (lf 129204361732267)) (lf 14832853149) (lf 3195139)) (node (node (lf 9731940491) (lf 9150449846254446313516) (lf 9731940491) (lf 9731940491)) (node (lf 16845856939) (lf 1044909887320621064) (lf 16845856939) (lf 16845856939)) (lf 13282196222757368004648) (lf 3522875)) (node (node (lf 14429659287) (lf 138551351017536) (lf 14429659287) (lf 14429659287)) (node (lf 1908873) (lf 8117459196424061763622) (lf 1908873) (lf 1908873)) (lf 16040714415) (lf 3277173)) (node (node (lf 1269903) (lf 107758515421204) (lf 1269903) (lf 1269903)) (node (lf 8929188018558074372242) (lf 129749620293682) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 140754200477928) (lf 92368640737296))) (node (node (node (lf 11208351879) (lf 105563585773596) (lf 11208351879) (lf 11208351879)) (node (lf 15906218155) (lf 909835982755938374) (lf 15906218155) (lf 15906218155)) (lf 876647) (lf 3375377)) (node (node (lf 9731956871) (lf 116559910174766) (lf 9731956871) (lf 9731956871)) (node (lf 516155) (lf 9395896332) (lf 516155) (lf 516155)) (lf 9150666052579048063144) (lf 3211591)) (node (node (lf 10268893321) (lf 119861129461846) (lf 10268893321) (lf 10268893321)) (node (lf 15906463941) (lf 13288128562) (lf 15906463941) (lf 15906463941)) (lf 140753663541484) (lf 3383707)) (node (node (lf 12953329821) (lf 1004411579695415334) (lf 12953329821) (lf 12953329821)) (node (lf 14295916741) (lf 1044942872669454404) (lf 14295916741) (lf 14295916741)) (lf 68727329366109) (lf 138548129792016))) (node (node (node (lf 92919001325703) (lf 7084369471799921393704) (lf 92919001325703) (lf 92919001325703)) (node (lf 1071961176664260750) (lf 1062970465587028060) (lf 1071961176664260750) (lf 1071961176664260750)) (lf 7852597349) (lf 3359007)) (node (node (lf 720655664502898824) (lf 113261912113206) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 614467) (lf 945832895347048460) (lf 614467) (lf 614467)) (lf 1941613) (lf 3539285)) (node (node (lf 1286173) (lf 122604673466376) (lf 1286173) (lf 1286173)) (node (lf 61028331806791) (lf 108864805060676) (lf 61028331806791) (lf 61028331806791)) (lf 112434676557187077582389332) (lf 11543273516)) (node (node (lf 30239724216359) (lf 13154902084) (lf 30239724216359) (lf 30239724216359)) (lf 1761493) (lf 974943) (lf 9150341748868272947224)))) (node (node (node (node (lf 1597573) (lf 9150449835259330035736) (lf 1597573) (lf 1597573)) (node (lf 57727112241161) (lf 15838576735) (lf 57727112241161) (lf 57727112241161)) (lf 9224371956933029675162) (lf 8658034801)) (node (node (lf 11476787339) (lf 9150666016837537234984) (lf 11476787339) (lf 11476787339)) (node (lf 66524279136297) (lf 108860778528776) (lf 66524279136297) (lf 66524279136297)) (lf 16040911047) (lf 3227955)) (node (node (lf 10182981044251920580612) (lf 9150512907644345892928) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 12027736550504384708614) (lf 990900775847247892) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 7584211023) (lf 3309929)) (node (node (lf 221207) (lf 122604942196748) (lf 221207) (lf 221207)) (node (lf 102158438002440724053245970) (lf 15570108496) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 16577650871) (lf 6198790635077291409424))) (node (node (node (lf 1105927) (lf 7084306414808068325404) (lf 1105927) (lf 1105927)) (node (lf 1053944579064430763) (lf 129757338239032) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 16980353181) (lf 3318163)) (node (node (lf 10537279629) (lf 9150548925446248644652) (lf 10537279629) (lf 10537279629)) (node (lf 16980123835) (lf 8560280116893024223240) (lf 16980123835) (lf 16980123835)) (lf 132506789404841) (lf 3440961)) (node (node (lf 14429642887) (lf 116562057658446) (lf 14429642887) (lf 14429642887)) (node (lf 12175328519692063694914) (lf 107763548586026) (lf 12175328519692063694914) (lf 12175328519692063694914)) (lf 62129722695761) (lf 3424633)) (node (node (lf 1826967) (lf 111057050353684) (lf 1826967) (lf 1826967)) (node (lf 51132995625029) (lf 107759924707384) (lf 51132995625029) (lf 51132995625029)) (lf 8255135803) (lf 6863008529720864587792))) (node (node (node (lf 13356032135) (lf 8855392004271011168284) (lf 13356032135) (lf 13356032135)) (node (lf 1417357) (lf 122608835002438) (lf 1417357) (lf 1417357)) (lf 1925349) (lf 3178773)) (node (node (lf 13892706443) (lf 136351119769646) (lf 13892706443) (lf 13892706443)) (node (lf 1564859) (lf 9396191244) (lf 1564859) (lf 1564859)) (lf 7315742763) (lf 3162443)) (node (node (lf 3959660571) (lf 131956025983066) (lf 3959660571) (lf 3959660571)) (node (lf 15906463885) (lf 15570108466) (lf 15906463885) (lf 15906463885)) (lf 7852679251) (lf 3506559)) (node (node (lf 864779649611399312) (lf 1004423674323501094) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 65426781003847) (lf 1044942873474957380) (lf 65426781003847) (lf 65426781003847)) (lf 14020102025498824900700) (lf 85772107743256))) (node (node (node (lf 11342520453) (lf 9150404808059149271080) (lf 11342520453) (lf 11342520453)) (node (lf 11289920815357025861650) (lf 630578715964833800) (lf 11289920815357025861650) (lf 11289920815357025861650)) (lf 7852564549) (lf 3522847)) (node (node (lf 87970662170760) (lf 9150539923744552026166) (lf 87970662170760) (lf 87970662170760)) (node (lf 1663171) (lf 11408850964) (lf 1663171) (lf 1663171)) (lf 68727060930605) (lf 3539287)) (node (node (lf 51129237020685) (lf 9127583752) (lf 51129237020685) (lf 51129237020685)) (node (lf 131405532717255) (lf 120959433146436) (lf 131405532717255) (lf 131405532717255)) (lf 13724936101522781798484) (lf 13087653934)) (node (node (lf 88859811120682653817520134) (lf 13288333382) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 1745049) (lf 2105583) (lf 94568200896536))))) (node (node (node (node (node (lf 155653) (lf 7822239225953552613400) (lf 155653) (lf 155653)) (node (lf 127005875314855) (lf 1564752) (lf 127005875314855) (lf 127005875314855)) (lf 67626206978123) (lf 2056415)) (node (node (lf 6198790635083801870468) (lf 8855301938875533361192) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 93696104730989123407757334) (lf 7231754255613330292744) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 1876165) (lf 3375405)) (node (node (lf 5570207763) (lf 136351656640566) (lf 5570207763) (lf 5570207763)) (node (lf 1459221259480481796) (lf 13556596756) (lf 1459221259480481796) (lf 1459221259480481796)) (lf 16175177963) (lf 3277149)) (node (node (lf 10537361549) (lf 1004410478170505224) (lf 10537361549) (lf 10537361549)) (node (lf 8781650092016033906830) (lf 115462009143366) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 8121147479) (lf 954876376337989667))) (node (node (node (lf 873778601320824964) (lf 9150539907251877609496) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 15637749897) (lf 14965735474) (lf 15637749897) (lf 15637749897)) (lf 51133398294557) (lf 17249050817)) (node (node (lf 15944059559947) (lf 7084387488397454164012) (lf 15944059559947) (lf 15944059559947)) (node (lf 66524279021593) (lf 129751499767816) (lf 66524279021593) (lf 66524279021593)) (lf 9076870068535266164902) (lf 3424567)) (node (node (lf 1677910023) (lf 9298113881832055013440) (lf 1677910023) (lf 1677910023)) (node (lf 127008023109831) (lf 108862791794726) (lf 127008023109831) (lf 127008023109831)) (lf 16175194343) (lf 3211631)) (node (node (lf 86441664369572614215221262) (lf 990868890211549196) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 133604958691475) (lf 127558113624156) (lf 133604958691475) (lf 133604958691475)) (lf 13872528070710259515496) (lf 9150269686876188377104))) (node (node (node (lf 2617368583) (lf 7600842270470639566876) (lf 2617368583) (lf 2617368583)) (node (lf 59926403964941) (lf 122608700489796) (lf 59926403964941) (lf 59926403964941)) (lf 778319) (lf 3227913)) (node (node (lf 1171471) (lf 9298276000423524368428) (lf 1171471) (lf 1171471)) (node (lf 1581213) (lf 747674507715854348) (lf 1581213) (lf 1581213)) (lf 16712016101) (lf 3178821)) (node (node (lf 18143619751945) (lf 117661971955796) (lf 18143619751945) (lf 18143619751945)) (node (lf 14698537163) (lf 11409457194) (lf 14698537163) (lf 14698537163)) (lf 13577380161132323209296) (lf 3219847)) (node (node (lf 2214830097) (lf 14966226964) (lf 2214830097) (lf 2214830097)) (node (lf 64327135158293) (lf 127550328799288) (lf 64327135158293) (lf 64327135158293)) (lf 16846315707) (lf 105562780467216))) (node (node (node (lf 79790579942186610048679940) (lf 138548935098396) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 11142328850567594852366) (lf 129755190755408) (lf 11142328850567594852366) (lf 11142328850567594852366)) (lf 1892547) (lf 3424537)) (node (node (lf 1187857) (lf 102266795671606) (lf 1187857) (lf 1187857)) (node (lf 1441222253865320504) (lf 1044912086343680012) (lf 1441222253865320504) (lf 1441222253865320504)) (lf 15906726059) (lf 3490127)) (node (node (lf 14698127515) (lf 138555109113976) (lf 14698127515) (lf 14698127515)) (node (lf 129757137682628) (lf 13556596792) (lf 129757137682628) (lf 129757137682628)) (lf 16577880275) (lf 878307490654584856)) (node (node (lf 1384581) (lf 990885382885965866) (lf 1384581) (lf 1384581)) (node (lf 12618104422856248573974) (lf 1062977063193772136) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 16980484317) (lf 6862945483724127797272)))) (node (node (node (node (lf 155655) (lf 7084387477402337886232) (lf 155655) (lf 155655)) (node (lf 1035927981531660455) (lf 14764703807) (lf 1035927981531660455) (lf 1035927981531660455)) (lf 121510733439179) (lf 1958111)) (node (node (lf 5033271307) (lf 116559507521576) (lf 5033271307) (lf 5033271307)) (node (lf 135252682399894) (lf 945830694041583624) (lf 135252682399894) (lf 135252682399894)) (lf 7047274567) (lf 3359023)) (node (node (lf 115459056910483) (lf 113262180548666) (lf 115459056910483) (lf 115459056910483)) (node (lf 1876165) (lf 15570108436) (lf 1876165) (lf 1876165)) (lf 16980517101) (lf 3195235)) (node (node (lf 121506840682637) (lf 990866691188293640) (lf 121506840682637) (lf 121506840682637)) (node (lf 1513271052884099088) (lf 13288505414) (lf 1513271052884099088) (lf 1513271052884099088)) (lf 16712130791) (lf 14227767363))) (node (node (node (lf 1409392645) (lf 131951596797976) (lf 1409392645) (lf 1409392645)) (node (lf 32438747488267) (lf 129757338239026) (lf 32438747488267) (lf 32438747488267)) (lf 14832853205) (lf 1157563659344281792)) (node (node (lf 9887652990688889487364) (lf 8043645201829859950636) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 11585104751532957909018) (lf 74774575775752) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 66528037642281) (lf 3440955)) (node (node (lf 10268893331) (lf 119859653066816) (lf 10268893331) (lf 10268893331)) (node (lf 1630345) (lf 129753513033766) (lf 1630345) (lf 1630345)) (lf 16040943791) (lf 3482023)) (node (node (lf 1564833) (lf 122606686879764) (lf 1564833) (lf 1564833)) (node (lf 133605361344659) (lf 15570206824) (lf 133605361344659) (lf 133605361344659)) (lf 13872528070710125199416) (lf 6346436645261274316816))) (node (node (node (lf 10134560903) (lf 9150404801462079504412) (lf 10134560903) (lf 10134560903)) (node (lf 164933992292364) (lf 1044942872669577284) (lf 164933992292364) (lf 164933992292364)) (lf 843877) (lf 3178765)) (node (node (lf 5301723143) (lf 7896071250339426730030) (lf 5301723143) (lf 5301723143)) (node (lf 2072733) (lf 107761535320076) (lf 2072733) (lf 2072733)) (lf 136905372803241) (lf 3293509)) (node (node (lf 10330428896601853558792) (lf 136353669906516) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 15772246155) (lf 93466273447978) (lf 15772246155) (lf 15772246155)) (lf 1153054011731837160) (lf 3506557)) (node (node (lf 4362346513) (lf 122606686978086) (lf 4362346513) (lf 4362346513)) (node (lf 64327135043605) (lf 120954064437304) (lf 64327135043605) (lf 64327135043605)) (lf 2072701) (lf 119856431841296))) (node (node (node (lf 9740061028098951421958) (lf 9150359772062875484200) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 131403384971407) (lf 1062972121699680338) (lf 131403384971407) (lf 131403384971407)) (lf 1089999768121016514) (lf 3391773)) (node (node (lf 10035389081661512728584) (lf 105565330604086) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 1597507) (lf 909804098328018956) (lf 1597507) (lf 1597507)) (lf 16846250155) (lf 3260753)) (node (node (lf 14698111115) (lf 122608700391487) (lf 14698111115) (lf 14698111115)) (node (lf 129757137633420) (lf 15570108472) (lf 129757137633420) (lf 129757137633420)) (lf 68727597867109) (lf 878307491728326696)) (node (node (lf 1876101) (lf 516152) (lf 1876101) (lf 1876101)) (lf 16577650887) (lf 1056863) (lf 8043537104443686584344)))) (node (node (node (node (lf 1106053) (lf 7896071238244798824472) (lf 1106053) (lf 1106053)) (node (lf 1384489) (lf 15571083368) (lf 1384489) (lf 1384489)) (lf 120410684874907) (lf 8658067577)) (node (node (lf 10403029131) (lf 131952670539816) (lf 10403029131) (lf 10403029131)) (node (lf 35737953558553) (lf 9127215112) (lf 35737953558553) (lf 35737953558553)) (lf 16040927463) (lf 3506479)) (node (node (lf 46731190542357) (lf 131953878499386) (lf 46731190542357) (lf 46731190542357)) (node (lf 12027736550504854511682) (lf 115454224302100) (lf 12027736550504854511682) (lf 12027736550504854511682)) (lf 16980484269) (lf 3178857)) (node (node (lf 270359) (lf 1004393985764278284) (lf 270359) (lf 270359)) (node (lf 63227757764691) (lf 13556940874) (lf 63227757764691) (lf 63227757764691)) (lf 16577880247) (lf 16107724912))) (node (node (node (lf 1122437) (lf 9298275989428408090648) (lf 1122437) (lf 1122437)) (node (lf 102816082649227) (lf 122609103093816) (lf 102816082649227) (lf 102816082649227)) (lf 139103053766813) (lf 3219847)) (node (node (lf 10537246859) (lf 113261241024556) (lf 10537246859) (lf 10537246859)) (node (lf 1126004372998013082) (lf 1062924286098538504) (lf 1126004372998013082) (lf 1126004372998013082)) (lf 13282196226605860044840) (lf 3350935)) (node (node (lf 12282159251) (lf 9150666030031676768320) (lf 12282159251) (lf 12282159251)) (node (lf 127556637982856) (lf 891803993469665318) (lf 127556637982856) (lf 127556637982856)) (lf 8855513644349823500462) (lf 3309941)) (node (node (lf 1826971) (lf 122608700391444) (lf 1826971) (lf 1826971)) (node (lf 8929206032956583854226) (lf 945863679390810168) (lf 8929206032956583854226) (lf 8929206032956583854226)) (lf 2056315) (lf 9150341744470226436112))) (node (node (node (lf 13355835527) (lf 9150449837458353291292) (lf 13355835527) (lf 13355835527)) (node (lf 11611234445) (lf 990900776048754758) (lf 11611234445) (lf 11611234445)) (lf 942183) (lf 3408145)) (node (node (lf 11745239183) (lf 117659421818926) (lf 11745239183) (lf 11745239183)) (node (lf 516151) (lf 120955675049996) (lf 516151) (lf 516151)) (lf 1925227) (lf 3227975)) (node (node (lf 10805780617) (lf 136353804124246) (lf 10805780617) (lf 10805780617)) (node (lf 13624713357) (lf 655410) (lf 13624713357) (lf 13624713357)) (lf 140753663541480) (lf 3408255)) (node (node (lf 10805780625) (lf 1004413778718703654) (lf 10805780625) (lf 10805780625)) (node (lf 14832804037) (lf 1062957271447371844) (lf 14832804037) (lf 14832804037)) (lf 14020102025499227619436) (lf 6198808653873847435288))) (node (node (node (lf 11342520455) (lf 7822239234749645635624) (lf 11342520455) (lf 11342520455)) (node (lf 1071961176664227982) (lf 1062977068226936936) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 7047258181) (lf 3408159)) (node (node (lf 720655664502898824) (lf 9150512902146787754038) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 680003) (lf 990868891620835340) (lf 680003) (lf 680003)) (lf 68727060930667) (lf 3408215)) (node (node (lf 15944730714125) (lf 747672311309844488) (lf 15944730714125) (lf 15944730714125)) (node (lf 100949364644900102929465358) (lf 111063828348996) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 13724936103172250681444) (lf 13087637548)) (node (node (lf 30239724199943) (lf 13154115652) (lf 30239724199943) (lf 30239724199943)) (lf 2040023) (lf 115457138689183988937637950) (lf 9297915701458217795608)))) (node (node (node (node (lf 1138823) (lf 9298023787849274884120) (lf 1138823) (lf 1138823)) (node (lf 57728185999369) (lf 15839518828) (lf 57728185999369) (lf 57728185999369)) (lf 9224371956933029609626) (lf 8658034753)) (node (node (lf 11476885643) (lf 95669054717996) (lf 11476885643) (lf 11476885643)) (node (lf 66524279136281) (lf 111059801817096) (lf 66524279136281) (lf 66524279136281)) (lf 16040911015) (lf 3277107)) (node (node (lf 10182981046450943836164) (lf 8043735284817523802176) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 14430101703) (lf 990902974870536212) (lf 14430101703) (lf 14430101703)) (lf 7584210991) (lf 3342697)) (node (node (lf 221199) (lf 882782499154460684) (lf 221199) (lf 221199)) (node (lf 102158438020455122562727954) (lf 15838576720) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (lf 9150697582724241866934) (lf 6715299469142098378768))) (node (node (node (lf 1006706695) (lf 92369446043676) (lf 1006706695) (lf 1006706695)) (node (lf 1053937981860438154) (lf 14966227000) (lf 1053937981860438154) (lf 1053937981860438154)) (lf 1135028616763703452) (lf 3326211)) (node (node (lf 11611021453) (lf 119858310889516) (lf 11611021453) (lf 11611021453)) (node (lf 1532077) (lf 990866692597579784) (lf 1532077) (lf 1532077)) (lf 16712016103) (lf 3473729)) (node (node (lf 14429905047) (lf 117661569302606) (lf 14429905047) (lf 14429905047)) (node (lf 12175256455500754599946) (lf 111062083518506) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 70926084186193) (lf 3449251)) (node (node (lf 1564815) (lf 115455096930324) (lf 1564815) (lf 1564815)) (node (lf 64327672045651) (lf 990900775847247928) (lf 64327672045651) (lf 64327672045651)) (lf 16980599027) (lf 7084369458605781860368))) (node (node (node (lf 7305658333200028598407) (lf 117658213859356) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1941677) (lf 1044946171204460618) (lf 1941677) (lf 1941677)) (lf 1990885) (lf 3277077)) (node (node (lf 11745222791) (lf 138550143057966) (lf 11745222791) (lf 11745222791)) (node (lf 1564855) (lf 76969572450316) (lf 1564855) (lf 1564855)) (lf 7181262891) (lf 3195211)) (node (node (lf 6107144219) (lf 136354072559706) (lf 6107144219) (lf 6107144219)) (node (lf 15906611397) (lf 15838576690) (lf 15906611397) (lf 15906611397)) (lf 7852679219) (lf 3539327)) (node (node (lf 319523) (lf 1062972118746890278) (lf 319523) (lf 319523)) (node (lf 65426780905495) (lf 1044950569250865232) (lf 65426780905495) (lf 65426780905495)) (lf 16980599021) (lf 9150287705672744402968))) (node (node (node (lf 92919001391241) (lf 9297978760649094119464) (lf 92919001391241) (lf 92919001391241)) (node (lf 1499191) (lf 6272523563778688778248) (lf 1499191) (lf 1499191)) (lf 15906709733) (lf 3162407)) (node (node (lf 87970662154376) (lf 9298113876334496874550) (lf 87970662154376) (lf 87970662154376)) (node (lf 1728707) (lf 409620) (lf 1728707) (lf 1728707)) (lf 13429788193594314408036) (lf 3391835)) (node (node (lf 10478164982626875818004) (lf 14966390792) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 1071978770998051014) (lf 127556503011396) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 13724936103172250566740) (lf 13087719478)) (node (node (lf 100617059377319) (lf 14966898758) (lf 100617059377319) (lf 100617059377319)) (lf 2039961) (lf 2105567) (lf 9150359763266782461976))))) (node (node (node (node (node (lf 286725) (lf 100065759117336) (lf 286725) (lf 286725)) (node (lf 100617059360903) (lf 778320) (lf 100617059360903) (lf 100617059360903)) (lf 104576584825608357357961242) (lf 2023663)) (node (node (lf 1138699) (lf 9150449844055423057960) (lf 1138699) (lf 1138699)) (node (lf 135801968320663) (lf 8117197971152999383048) (lf 135801968320663) (lf 135801968320663)) (lf 1892455) (lf 3391789)) (node (node (lf 5570453523) (lf 138550679928886) (lf 5570453523) (lf 5570453523)) (node (lf 11953940565910645915652) (lf 655380) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 16980484331) (lf 3318163)) (node (node (lf 121506572230797) (lf 891787499385962504) (lf 121506572230797) (lf 121506572230797)) (node (lf 62127843434513) (lf 120959567364166) (lf 62127843434513) (lf 62127843434513)) (lf 8121147447) (lf 13826023502))) (node (node (node (lf 872488965) (lf 117657945423896) (lf 872488965) (lf 872488965)) (node (lf 127554691580040) (lf 122608700391474) (lf 127554691580040) (lf 127554691580040)) (lf 68725718605853) (lf 17249018097)) (node (node (lf 15944059559941) (lf 102266124582956) (lf 15944059559941) (lf 15944059559941)) (node (lf 11511308765289750265880) (lf 9127755784) (lf 11511308765289750265880) (lf 11511308765289750265880)) (lf 1908841) (lf 3326265)) (node (node (lf 3691192343) (lf 117660629778496) (lf 3691192343) (lf 3691192343)) (node (lf 8486466157489704943750) (lf 11140726822) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 16175194319) (lf 3285391)) (node (node (lf 1319067) (lf 1044912086343999500) (lf 1319067) (lf 1319067)) (node (lf 133605361377491) (lf 129757136912476) (lf 133605361377491) (lf 133605361377491)) (lf 13872528070710259515448) (lf 9297843639466133225488))) (node (node (node (lf 4764852231) (lf 95667980976156) (lf 4764852231) (lf 4764852231)) (node (lf 164929764409356) (lf 945863680263340100) (lf 164929764409356) (lf 164929764409356)) (lf 1827035) (lf 3260681)) (node (node (lf 3154255887) (lf 7822239238048180518958) (lf 3154255887) (lf 3154255887)) (node (lf 2072769) (lf 93467883945996) (lf 2072769) (lf 2072769)) (lf 136904835899561) (lf 3195205)) (node (node (lf 31337759285257) (lf 119860995244116) (lf 31337759285257) (lf 31337759285257)) (node (lf 15772278987) (lf 93462246866986) (lf 15772278987) (lf 15772278987)) (lf 13577380161132188991568) (lf 3375485)) (node (node (lf 4362346525) (lf 1004396186532397094) (lf 4362346525) (lf 4362346525)) (node (lf 64327672045637) (lf 7785283640) (lf 64327672045637) (lf 64327672045637)) (lf 16846250203) (lf 9150449830861283524624))) (node (node (node (lf 9739988966106397196292) (lf 6715389554328785485864) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 11142328850567594819598) (lf 14966227024) (lf 11142328850567594819598) (lf 11142328850567594819598)) (lf 1990891) (lf 3490073)) (node (node (lf 9346855575561) (lf 8855274924974350483510) (lf 9346855575561) (lf 9346855575561)) (node (lf 11806492703664705568800) (lf 1062926485121597452) (lf 11806492703664705568800) (lf 11806492703664705568800)) (lf 16040943819) (lf 3178833)) (node (node (lf 12550627475) (lf 9298276037806919712880) (lf 12550627475) (lf 12550627475)) (node (lf 120959836651660) (lf 655416) (lf 120959836651660) (lf 120959836651660)) (lf 16846315731) (lf 13087473688)) (node (node (lf 1876137) (lf 1062954526829281322) (lf 1876137) (lf 1876137)) (lf 14430134471) (lf 1153060609606910172) (lf 7084306412609045069848)))) (node (node (node (node (lf 286727) (lf 102264782405656) (lf 286727) (lf 286727)) (node (lf 1035923583082487942) (lf 14967079004) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 138003542139091) (lf 1958079)) (node (node (lf 2885804043) (lf 9150539916047970631720) (lf 2885804043) (lf 2885804043)) (node (lf 1107989974220062870) (lf 990866690986377224) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 7047274535) (lf 3408175)) (node (node (lf 15944596496403) (lf 8043735281518988918842) (lf 15944596496403) (lf 15944596496403)) (node (lf 1613957) (lf 15838576660) (lf 1613957) (lf 1613957)) (lf 139104396091565) (lf 3260771)) (node (node (lf 14832345229) (lf 1044909887320743944) (lf 14832345229) (lf 14832345229)) (node (lf 184725470322704) (lf 13556645962) (lf 184725470322704) (lf 184725470322704)) (lf 16712130775) (lf 14228676692))) (node (node (node (lf 4630618117) (lf 136349643374616) (lf 4630618117) (lf 4630618117)) (node (lf 58827831894059) (lf 14966226994) (lf 58827831894059) (lf 58827831894059)) (lf 139103053766869) (lf 3162371)) (node (node (lf 9887652997285959254020) (lf 105564659515436) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 11585104751532957843482) (lf 891787500795248648) (lf 11585104751532957843482) (lf 11585104751532957843482)) (lf 13282196226605860044900) (lf 3473723)) (node (node (lf 10268893319) (lf 131954281152576) (lf 10268893319) (lf 10268893319)) (node (lf 1908933) (lf 11141021734) (lf 1908933) (lf 1908933)) (lf 16040911055) (lf 3539313)) (node (node (lf 1826977) (lf 1564692) (lf 1826977) (lf 1826977)) (node (lf 8929206034056162730178) (lf 15838642284) (lf 8929206034056162730178) (lf 8929206034056162730178)) (lf 16712130793) (lf 6715371526736136437776))) (node (node (node (lf 11208302727) (lf 102265050841116) (lf 11208302727) (lf 11208302727)) (node (lf 1417387) (lf 1062957271447494724) (lf 1417387) (lf 1417387)) (lf 942181) (lf 3244301)) (node (node (lf 5301985295) (lf 105564793733166) (lf 5301985295) (lf 5301985295)) (node (lf 1135012671697289372) (lf 108861046964236) (lf 1135012671697289372) (lf 1135012671697289372)) (lf 16175145129) (lf 3342661)) (node (node (lf 10330428900450345598984) (lf 138552693194836) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 8634058124478159274122) (lf 458802) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 1153054011731837160) (lf 3539325)) (node (node (lf 10805813401) (lf 122606687027238) (lf 10805813401) (lf 10805813401)) (node (lf 12544200348022960848916) (lf 127551134302264) (lf 12544200348022960848916) (lf 12544200348022960848916)) (lf 68727732084845) (lf 131951059927056))) (node (node (node (lf 9740061028098951421956) (lf 9297933724652820332584) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 855780147877691534) (lf 122609640308818) (lf 855780147877691534) (lf 855780147877691534)) (lf 1876069) (lf 3490077)) (node (node (lf 79724190736521) (lf 9150449851752004452406) (lf 79724190736521) (lf 79724190736521)) (node (lf 565315) (lf 76973599227916) (lf 565315) (lf 565315)) (lf 15772246187) (lf 3162451)) (node (node (lf 14698373275) (lf 122609103093823) (lf 14698373275) (lf 14698373275)) (node (lf 1695823) (lf 15838576696) (lf 1695823) (lf 1695823)) (lf 68727597867093) (lf 1116999921246863400)) (node (node (lf 125355869667460) (lf 1564728) (lf 125355869667460) (lf 125355869667460)) (lf 14430036119) (lf 1007735) (lf 92369177608216)))) (node (node (node (node (lf 1138821) (lf 105563317338136) (lf 1138821) (lf 1138821)) (node (lf 31338833174537) (lf 15838576703) (lf 31338833174537) (lf 31338833174537)) (lf 9224371956933029675210) (lf 8658067569)) (node (node (lf 11476770955) (lf 136350717116456) (lf 11476770955) (lf 11476770955)) (node (lf 66524816023607) (lf 9127264264) (lf 66524816023607) (lf 66524816023607)) (lf 16577798375) (lf 3522863)) (node (node (lf 10182728842672787832836) (lf 136351925076026) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 12027664488512300269574) (lf 120952453529620) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 9298240007368016167084) (lf 3211625)) (node (node (lf 270351) (lf 12818939916) (lf 270351) (lf 270351)) (node (lf 63228026216531) (lf 14093533264) (lf 63228026216531) (lf 63228026216531)) (lf 16577781975) (lf 16644595832))) (node (node (node (lf 1155205) (lf 6420223628153316507676) (lf 1155205) (lf 1155205)) (node (lf 129204361715851) (lf 6375997496) (lf 129204361715851) (lf 129204361715851)) (lf 16980353237) (lf 3260675)) (node (node (lf 86321394720901) (lf 116559775957036) (lf 86321394720901) (lf 86321394720901)) (node (lf 1581243) (lf 8117513223126915891208) (lf 1581243) (lf 1581243)) (lf 13282196226605860028456) (lf 3375425)) (node (node (lf 14429642899) (lf 7896161339924160348238) (lf 14429642899) (lf 14429642899)) (node (lf 1663051) (lf 11408916522) (lf 1663051) (lf 1663051)) (lf 1974385) (lf 3252619)) (node (node (lf 1237135) (lf 108858027065364) (lf 1237135) (lf 1237135)) (node (lf 8929206034056095482002) (lf 990899676335603768) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 8389615707) (lf 94567664025616))) (node (node (node (lf 11208417415) (lf 113260167282716) (lf 11208417415) (lf 11208417415)) (node (lf 15906218155) (lf 1062958376529264710) (lf 15906218155) (lf 15906218155)) (lf 106994141370981130044981282) (lf 3490065)) (node (node (lf 13892722831) (lf 119858445107246) (lf 13892722831) (lf 13892722831)) (node (lf 516143) (lf 127552744914956) (lf 516143) (lf 516143)) (lf 7449976939) (lf 3293511)) (node (node (lf 87971199107208) (lf 138552827412566) (lf 87971199107208) (lf 87971199107208)) (node (lf 15906611403) (lf 14093533234) (lf 15906611403) (lf 15906611403)) (lf 140753663525096) (lf 3441023)) (node (node (lf 12953329817) (lf 122606687223846) (lf 12953329817) (lf 12953329817)) (node (lf 120960574963908) (lf 107759924805700) (lf 120960574963908) (lf 120960574963908)) (lf 14020102025499227619420) (lf 6715317487938654404632))) (node (node (node (lf 9731907717) (lf 100066832859176) (lf 9731907717) (lf 9731907717)) (node (lf 8781505959233624260750) (lf 1062977062656868447) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 7852630117) (lf 3440927)) (node (node (lf 79724123619464) (lf 116560447045686) (lf 79724123619464) (lf 79724123619464)) (node (lf 1614019) (lf 1044912087149379596) (lf 1614019) (lf 1614019)) (lf 62129722712109) (lf 3424599)) (node (node (lf 51129237069845) (lf 1004393985495842824) (lf 51129237069845) (lf 51129237069845)) (node (lf 100949364644900102929432590) (lf 13153992772) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 13724936103172250681428) (lf 11677319203)) (node (node (lf 56628540203047) (lf 14966882372) (lf 56628540203047) (lf 56628540203047)) (lf 1761433) (lf 2105595) (lf 6715389545532692463640)))) (node (node (node (node (lf 1204359) (lf 113259898847256) (lf 1204359) (lf 1204359)) (node (lf 1333122668064743462) (lf 1564788) (lf 1333122668064743462) (lf 1333122668064743462)) (lf 9224371956382669815962) (lf 8657969217)) (node (node (lf 13624500363) (lf 7084369473998944649260) (lf 13624500363) (lf 13624500363)) (node (lf 35737953443865) (lf 9127460872) (lf 35737953443865) (lf 35737953443865)) (lf 16577781959) (lf 3309875)) (node (node (lf 10182981046451145187332) (lf 116561118134336) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 15503843527) (lf 11140481062) (lf 15503843527) (lf 15503843527)) (lf 7449731119) (lf 3178861)) (node (node (lf 778267) (lf 891789698409218060) (lf 778267) (lf 778267)) (node (lf 120410953392339) (lf 950352) (lf 120410953392339) (lf 120410953392339)) (lf 2039929) (lf 7084234350616960499728))) (node (node (node (lf 1543577607) (lf 9150341751067296202780) (lf 1543577607) (lf 1543577607)) (node (lf 1053944578930204810) (lf 891820484734795844) (lf 1053944578930204810) (lf 1053944578930204810)) (lf 1826911) (lf 3350935)) (node (node (lf 10537246853) (lf 131952938975276) (lf 10537246853) (lf 10537246853)) (node (lf 1532061) (lf 9395404812) (lf 1532061) (lf 1532061)) (lf 136904835915945) (lf 3506497)) (node (node (lf 7896026202252887867526) (lf 119860592590926) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12175328513094792527882) (lf 11409162282) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 13577380161132323242088) (lf 3506553)) (node (node (lf 1826959) (lf 120952655151124) (lf 1826959) (lf 1826959)) (node (lf 51132995624981) (lf 108859436351544) (lf 51132995624981) (lf 51132995624981)) (lf 16980599019) (lf 100065222246416))) (node (node (node (lf 1122313) (lf 119857237147676) (lf 1122313) (lf 1122313)) (node (lf 15906218125) (lf 1062960575552520266) (lf 15906218125) (lf 15906218125)) (lf 1876163) (lf 3293461)) (node (node (lf 13892706439) (lf 7084387493895012302902) (lf 13892706439) (lf 13892706439)) (node (lf 1564847) (lf 882782497342423052) (lf 1564847) (lf 1564847)) (lf 16040960235) (lf 3244363)) (node (node (lf 6107389979) (lf 138553095848026) (lf 6107389979) (lf 6107389979)) (node (lf 14832672909) (lf 950322) (lf 14832672909) (lf 14832672909)) (lf 7986896947) (lf 1597475)) (node (node (lf 352291) (lf 122606687518758) (lf 352291) (lf 352291)) (node (lf 12618104422856248672326) (lf 1062964968028782672) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 16980599005) (lf 6346436649659320827928))) (node (node (node (lf 10268844169) (lf 102265856147496) (lf 10268844169) (lf 10268844169)) (node (lf 31339772796967) (lf 76974940848136) (lf 31339772796967) (lf 31339772796967)) (lf 1908965) (lf 3309863)) (node (node (lf 1204243) (lf 117659958689846) (lf 1204243) (lf 1204243)) (node (lf 1613893) (lf 458772) (lf 1613893) (lf 1613893)) (lf 13429734148749317144620) (lf 3440987)) (node (node (lf 10478164982626875817996) (lf 122604673712136) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 999912930287337614) (lf 129755526299716) (lf 999912930287337614) (lf 999912930287337614)) (lf 2023543) (lf 13087752250)) (node (node (lf 96218610196615) (lf 13557555274) (lf 96218610196615) (lf 96218610196615)) (lf 136353804877976) (lf 2105535) (lf 95667712540696))))))
set_option maxRecDepth 524288 in
private def p21288 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x19da360c6c30d811ace36186b28d2f1b0c34b46698d8619a232cc6c30cb1069638481a48cdf1c2433746e58e121b9235ac7090e01195e38486568ccf1c2433340138d6a004a328c6b50ca1192e35a864a8d431ad4350472b8e5a1caa349c72d0d251a2e396868a8def1cf437b47338e961d2237ec74b0df91aae3a586aa8d0f1d2c343470f8ea61c3a31ec7530c791b8e3a986e28d531d4c35447278e4e1cca382c7270e091bae39b86ea8dbf1cdc36f464f8e6e193a290c7450a411ba63a286e88e171d0c385462f8e8618ba377c7430ddd17d63ac85f48ea31d742fa47258eaa17d2389c75b0be91c463ab85f48e1f1d442fa45218e4a148222bc70f08ad1c3638684568e171c2c22b467b8e26115a33cc71108ad069633c81a48cef19ec0d246738cee069231ec6730349004e31e80128c6f18dc00946338c66004a317c62f00250ab616982ac855f0b4c157440b8882102a203c441080d0f7e22183de87c7110c1f143e188860f821f2c44307c90de6222837886ef11141bb433d85e60cf21a0c2f306810cee179833a873b0bd41ce4c8984423222643c223190d21ee110887a98a707646294c1185de3042612c2f118491ce616f873884e30b7c138427785be09da1c2c44b0709105e2238416869f0bec1a7437f88960dfa1bec44b06f90e0e225838285170b74145429185ba0a421d7c2fd075d0ad616d82b4876f0bf41db43b185fa0ec21f8c44907e10a2616e8288851b0b74146432785f20c9a1dac2fd0769107e223841e8837111c20d4419888e106220ec4470839324e17c8c9298fb120c63e4c7385fa31ca609c2dd182532ae2948554995303ec029820e8ccb1cf433242738416084424e82728ceb19d40d24ca780620c1a652c11d1947315c18346838e7a1a0a37cc7090df11a9639e86a49943018c54b4c9f83aa03ea64ec579060e326e36687349933040c40d4c978cbe1cd264ac4a1093216ca649c05b09460c9a648c0dd01b20092183c2ef060d323e00d845f03dd323616e859102620a32645c2df01aa1ce2644c03518ea11640f74c878932311400a8210990b071c641c15b02f919c6361867090e7057c2dd8393080d200603f81d502ad1f9e292852308d91db616e813105111cee39e873a8ecb1d943b687e7052e1f8a3b6c2a3053a21ca3b2c2a505360a8440047638eca1d8c151876c8ecb0a941508764990312642694ab9890a2ae24e2c5f90c02179a40dc2ef0062046c62b83068fe7206c3f94783938a29bc1e18a508edf2e0458883c317451da63b78783053e1da263fc2fb09de11b263ec03704be07ba477c82f112e018c3e84887834e06c40ab487b806a013c042481b90360a7c14a887a9037221c14c88ee901306bc0dd81568fe720243f98293103531ee6388c7498f3007c0424c7788920ffa63ac04f042131ce2238449075d31c6250849d0c2109e60f0827898df073c0ab43b385fa0eca577c48d008612cc03587078e361926383864895db2bac576837115dd18fe24c820c8923031c13342818922157c140845703f618fc3894c6d89de027c11f427585be09d2635c475096531a61388c678a6214b4236430385de0c0a632c7d10152218a631c28d0425318654b80e91595317e30b85d698bb00bc184c47906111b3638386cc8cbf1c1c32f4c5b854a15e262cc2ef02f630446138c578d9e198635a8660957300e40f74ab7956e0f2c1df8ab8956f2adc1e28abc97df128c5f74c558a3a0b5c063826498a7035407c4c518c320b9a627c2ef08f20c12626cc370c42184234cc2f90896112419340fd8e861a6207bc0fd035603da625c0d701e92f5e5eb8bd508f62f8a5ebc47708f22f5a141c2d505053126015830500ce311e32186c6988b11fc0f74c4380560c1202ac2f900aa03841934b4983be07845a44c4197ea0a3261fc251187b00dc0f74c3b8d6e1a363a9868c987306b40de80f48cdb1d2c3364c378b7e16f42364c3583b230ce06a80fa9863139c29a42eb85b218a41754c2f85b20baa616c2f903b203ec02a80d7064d30ae0ae84088703112c070838098530b6c2e485230c21309e1e681030239309624980490635190e3a28642984714a42a94c218c46179a60fc53b183b136427f4c1b82e6047260cc4db048a13fa60bc6c90e431cdc3904c15831603c406146398c721ccc2bd4c138b3604f414646db8db61d0c3624c1188f600c41e68308981f152c2a48610981b0f14082811c8cbb1c9c32e4c0b8db61d0c3264c098cce1c2439f4c078a4e154a147c1ab035209d4303828e8e7314a413a46a38d461d4c39c4c05812e030a2abc5af0b6218422a8c5510bf6155a003c007000a3012601c6990e861cc233ecc030cf90e0629983808dc30b7c139405980b20092004c00900061b82602c55d04f11a0622583808c7f18fc340467f8cfe1b5e38386d68da31d0c36d46318c621b42601c7430e29300636986dc97ff04cc0e046a78c7e1a9a378c6390de12ff6004800117f7123418c4717896618d631a87168d3b18e434e46d38c6a1b4a370c4d9067d09be16f826e8c7718ec3704bf98e8619f25fbc48f096504ee09b813b00492fd609c813500492fce097812d00492fc62a9847d0aa92fbe02d82108347068c0ce85b9055e17645f6c6a90ea61d1a174c2d105d12fae1e383bb17952fa65ae853b16b52f9e02980570381) (ReplayFast.packedGroup 6 0x37146df8dbb142227cc1a989c91b6608546e48997139236744bc8da100d2190431889f9140a27fc1b887089b9327246d98d9d12f2010c4fc4dc798020cfa6e2c9c91b0e36ec0d681b90bfe0b7430582d902ae16cc6e1c74513dd37066dd8a109b7f27246d989c905fe36f66dd8d9d066936ee16e89c905be088c31f46d780560c1c62380688cf31b5c33c463b8aba18ea6dcc29d0546227a6dbc01503dd36d616d82dd05be366611d8d99047136ce1108d86981330240a54db1852623ea6d7c7270af136b620683ae9b570f3464c4da9808601aa6d3c043028e01aa120c4ef013e09026d2c4db0e15368e26e833e9b4303a4502479d8f3a0a5c3cf4d9f8c621c226cec2dd05be366e251805b04253666230801d04250c5624683149b2f051c5774d9591660a544514d1585b60b7c68a4d938aba040c6c982790d3e03f432f873102360a8c2bc4d93852e0a546c84c5b8aba040c6c982790d3e03f432f873118b6046a6c9c2990536364608d8c970af102be04580ae9b1f025c11c431b891a010c18d4d8d891a31aa6c5c563020e0e6a6c4c55d0af1361e16e82df1b0b013c1054d8385a616e438746578c3e073432b4d8187560fc26bfc62b188535f62dc85d89a7b00946488d3c9af706ac3404d798bf2181c2a74d77808200ac0358d75988e0c0a02cc1c1021201626b9c0d101a600926b8c15b0b720ab26b5c30b07ad340e2c4812b050930d60ec80d5186a35aa629c1290b0a0f8a61ac1d918a6025c61a8c2f0bf20adc161823f08d202e43ab4c359a06314c04b80d5056e0b0c685823f08c231d461a4d6f884e10944a74d6d853a049c2c38284821704f41f84109821604240e04d6b8dc217ec6174d5582ca0d2c20e4bf18bee17142e48bf108d9343621c8d0d1aaa0092694c23d0a5634a26b4c0bb01ed359e4b087d1070e250266cc53301c20e0a2b9c47b060a326c2b9416382c6036c66c4d63855e358c1744d65855e358e35586b89ac3025c6744d339a660c12674c4e50479337628e822b04961a14345868d0d7a09940cb8cce99930c2c21b85c1068a3374664841706ca06cc1d0850719d20dfa6afc0dd040e09d26aec04103f535362998d4c9ab713b411f4d598b6e17626a1cd4302f9355e09a82889aab05840c84d53876e0f5a0d1c22b034535461148cb09a9f324413a441985fa0bec20c4d4d81c209d26a0c22b18aa35041574cdb84563152439c439036204bc0968cdb1a1a21ca6a5c38118da32c26a4c12b0b1231026a3c5f70bf610740d986809a7330bc2fc85fb1a7135163a7817e9a8719bc3584d418d561a3a69fc475060934f611886e09a770b4c31e8121051934de0d9841c8c7718d4386437783fa09c413786071a6d0dd61bb8375091a18ec1a04d3983fa09d469bc1b7052132c60708cb09a6b02b4328c6510d9d34ce2598d318c6a1b1a697c1f1094e089a628cc51010934b60d980fa9a57199435d82e69a5313bc3404cdd8b823372693c32106fd3496336817e9a470ba40bf8d218cde1afa287c6230a1e308a31bc4a700be0cd2091c125024609e434e86369a3f05840b180249a3b1404391c6510e45346e2c986108c7718ec33c4d198c320ba268bc15b0b720aba68ac4e504752ffe2248bfe9a2718ac2aa4d1184560aba687c16519b9343605f819099eb187c67a4d0b84de09d4296823e9a1306dc0ab4d0785ce3416333814e8b97172c20f4d03810230d2680c58902560f9267fc5110aa133f6098828c9987146c661465785d2195c0754cfb8b8a33da67cc0d301f533de0b382b499eb3344397854299e719b433a4cf1899e15423a7c6710e9d33be04080f68fe7133c3f94ced81ae03ea675c131052133a618f846c99cf013c1074ce58932083a671c129029d33860b2841c99bf06cc07a440982ba109c2db840899bb0d1420e4cdb839e064266cc3490141335e1a28380996b1ca434686a9196a099266ac0bb01f1068e2dc85d903461d1c346826499a705bc2e5841c8cd304540be45eb8cd21c0a2a3c2290dc115062a385eb0a8133460e38ccf8c3e0ba232bc6570d7d333606a86e099970ba4126868b0d79332628985e6998f05740bf4cc581aa32ca661c0c906e933063958544997f056c0bf4cbd993615f265dc5c108391cbe360872e9973012465bc62f0d89199e33386be996b06741574cb38a521b82658c5330dc132be37886ca995b1bdc1f14c698d9a19e262cc3270669074e0e98c2e98a3012c02681c0989311f42694c4383ae30ba620c1a50e25196607585430cb21cba615c5270705309e00e8084982b11ec64e4bfb8e4e115a439c0b500491cb62db872c8fe7149c2aa476987822c023b1ca7f154a0914549475d806232723adc52904e1176e39985da8eb3175c23b85d88eaf0b74620428183ba0a023aac2df18d11d4e1778c488e97110443947498ec61da2248c2d709211d163b287f28e870b44628430985de0c2239ec2ef18851cde0188c588e5b1104615428f835a0a3a384c2f117f51c060198c148d8700c4613426585ae09921a1c2f306850c56178831486370bc418d428585aa0a120fdc1dd03f5099e16b8266867f0bcc19f427b83c209ea173c2d105cd0b9616882e485c70b44171430585de0c12180c2ef06010e6e17a839a862f0bc418b431985e20c621ccc2f507311026220840886eb11141ba46778d86)) (q (ReplayFast.packedGroup 6 0x37ce2478d189be3010c6dd4ced99da14d26f7c0210185378621b85e69bbf07f46754dbb805636ea6dfcc69182136ee0348da7988e1cf26d2c0d504dd365e01883cd0aba30526c0c55d020609ea6b0c4b1060935562b5870a9a67040c19c416182c2043268cc4751a652fc63018bf09a1f11ac3ab4a1988e6286252bc21714ad27fe23889fe993b00bc1824873835221ca63dcd8718f524e624a893898e711d46534a0588e2281260fc471183d31763158c2e9457164c6c049e9886635524efc1c71a3127762198d0e93b70bbc62e4225806a08924ecc2591ac1275e0d381b301f1275623a873c93a711ec18349d19a1608e24e6c495092e1842141c5870505271e04b80930dc108961128c44932b181c30185690fcd25a62e1896892ef06c40d4819092d305941d384330835139e273834e9273137c23e846c926f074406981c09013072c0a547d1888625523d4c8db018e1f423c2c52b08d91c3604b823e8e1318a462146d9852e0a54417440394c6374c4f4439788e6168c62d8d968673157413c4177820a040c515401386e224fa007c9b113be003c3c1801313a231d423a83070d961c9c0bb89d91b4e156c40d85790282274a007c00f13ba1e0c4e5801313a231d423a83070d8a0ce44ed817713b2277c2ad839713aa1b4407e860d037e0d8c4ca89d7011a0dc419f84d509ba271c12b840304ea08ea201cda7055209ec4e6400f82ee27643c189cb0026274463a8475060e1b1419c89db13be156c1cb89d50c620bc434c84d90e16003c4048708872f272c17886991ba60d5c4e38da513b90ce6009817708420f5a009c30b02ee27646d387831396111c225833112ee275c014833913aa0dc4009893908e2100c4ee835d13b50ce64eb8977037e06bc0da835106aa276c0c8899501ea05ec3d4401380860bc434c8449088e112c1b88785126e24e46d083970db21b4c00983390e1905de253817713a20cc41e9867282ef11246d3878313960bc423a8c7502ee31cc4ef8559193a206c2cf8dba82ef0c1c36587270d9e198436280fd139a07841c88da712d210fc1e889db13be15740bb4da78206273263ac031136120261b889d68f0720242538da7077206ec304878313a231d45244783877206ec30483cd0f06277c63acc730ce60a342318c749b4f20241e183c514a1202619888089adb00a46d348098772129c339c5fd0892182440485b307fd05e6010834e82ef1b0c64e881b04f205dc0bc80450ce5158622484470ac1274e2cf8c76939727f422584491926272a4e7c0fd03c21c2c13d84d51b7d26b601883070d8a03f408182791ada206a4c4c6c90e4213f234cc48f091a273c24381bb0c120a344d6869913a6377c0148c751311377e247848d139e26b434c89d30376182414684871bbe31d61108c749bbf26b4246848f139e1a6451481031bde37840a3848d091e113422a83b90236197c39a8a191bbd37866f885fd0c12129c2d98c768d33123c22684870892111c2258c930d320cb44e689770652007c08181471bc2206c1e183b9076227626f8c1bb0c120a34246848f090e202419689d3010631d26f7c449089626246498976939f11242258a331926273a6f6c097047937ae32586d89bd3111c225893e9b4b077c2388da49bcf0dc437f4c5398a61b1a6f2c6d11b3d378e272823e935b1124225848f091a26b464989b89bc31124225848f091a27446498a409bbf112422589df1926296a6e0c4e50a2d314e31a84ae8e230c0c6e086ce8e07169439d87108dff012424983188ac30ec4639801f08c61a62022c55d0cc211ec17786c3020615ec2bc81c302ba158413d8279084e101c09386ff0e061a9435986771ada011468b4673889210fc223844b12a624fc0958c5301961bdc3394ddd8aba15ea6edc45b047d376602886989baf11e418046398c721b2a6eac1030235373e6e7811a9ba7111c2258dd1813e13bc1a74dcf8cba1b2c18147a981d21ea2066c01d0185032e06580cd0c5d325e08d8c970af537363ed882b084e20c26e4c47b1035371666082e685cb187c1724cc199821af26e0c661023934c628b84e306cd15862b085b904f512c669884b099bf069c66f4dbf855208fa6dec5c1082d36ee0a083fe9b6702340564d9f811a367a6d0c48d00860c626cfc4d9067d272624689c89b3b1234259410b8b36042a691c1c71a45140626d85008d431b043a0467b8d4219ea600c61d0b4e1d0436082e697fb1874173404583ba023c022801294eb051c3f14a6588aa09e252fc4db09fd295e020814700c928662d185788bd717ac0a749c980862722502c48d13ff14ec25849f980d2279e38384b093930dc418c499786c20cd2004c9c91b6628644cb8a571b7627246ce8dc100120d5419a4009939236744ff89f913ce28645028371001230045fe4a579b6627224f3ca1913ce27246d9899792f2009c4cb49e7800636ec4e48d9d1b3e0d541b08a6514be29d452b837117fa1b5436f833f09ba279c1288db49b3f27246d98dbc943336fc6d08d9f13e60d8450c4d9f9b42371410a8dbf1b7627246ce8db3142227e44f9897906aa010c6e68a0513fe1c541b88d9e9b4337146dd8dc9142228644e48db3042a373c38d86491ba225e44cb80431b4201a26e8c9c91b3a27e26e7c9c9042a36744fc8dcd891a11c4258853b1409372e24684b09b93) (q (ReplayFast.packedGroup 6 0x11e45a78aff0aba30441e6863898f7015440086030bf6183463d86070596323c74e828c9d47145402a8e9f10013a861998e229d3f00d474d4e9d9c32391a65ecc6d06cd2cf60bd811d002202aa3b7c47b00620f3465e4769967a1da43b74e9b890607ba74cce9916220f1c5804e9987960f245c04e97854220ba74ac29710e9390672082930542241224ec49d0419150e2a18e849d172a5c5b6821b1641384e08a8e129cfb21a4436829710cd39d643487df054621b2730c543199d3906498829b11d938be4418877052e225a2a1c72f0a85368e0488da29c2b2c345ad87371749200640080f6997b32f41824dff8996391258acb1316320f0458a4d3985420a6c44f4801817a200268ec1050786206a660c35f0bcd311e24e820e97af2ebc1e68b0e9003200402a8c3c97972f5c1e683c317952f5e5dd83c5176920061868800978b14ec55248018c0e17ec23f85130b660b1c02a833501ca390c400828d17de1d145908a9716da2dbc5b08041043639ba59ec76f078a0f345bc4b318ab615ea2d4c4ad0b512aa65e28b3104362aa2401c2971005015616580549273136459e41d58e7a00ac6234055810203dc040893901aa14b40ea8bd706be079c02a4cb980620f3460a49398c0e07545eb8e4306be347411182911c720d64059821501ca133c19588011c8239f474087d701fe24e469c8cb91be233047378477170132e65538a9515162a4c54e8a9915362a440f08c1100620bcc0488cb8998337c46dd8b7516e62c045a88b6119822c8a6f8c04300822c9269ccb7f17162a945d7847b1be1347605c80b303aa181c11385511c821d5c7178e64815b136c122808b1a3a02b2660c14704fe0dc440147db8fb639d25ebc6030bf6179a593cd390ff124e65bb8a9f17ae382459348e98c3e3304668484d82b6348a3ebc1e500491bee14e88e88db334e46ff87fc8d671acc42645a98c3a16a417346b385461f5a298c6d91d160a8c403437b8d661bea0eac1d501aa144c28a84df010203dc1b080558166015416082231a15015629985310c06181c19a82f918ce0b042b4870d07ce01520eac50d09be0dec03e8e6103a90dee289850d09be020472080f706c20d8c05c8e951c9a24e4711837b1c293a5604080f706b6181c721828d01ae0dfc1908e650656089a738c5851ce13a4e56b85a315b5238e0ae815b11c5150e30f85428ed31da4584449b92060a54416437b9c820c2c19a849b1ad614d423683a506f60c8401280b306cd3a4630f853e9d1f187c29f872f199d385619a8e1507fd38660598e189d1b04f414647db8396071c3ed474f8b72056c3a785d8909b213414a87dc9d171b644824e1589363852744c083044d16a635085a8809301240fd4669885219a2702c4430b0a31025f6cbed1a2d1f060c581da8f7b161c14b8e048f3b1f043ce82a3053a1ef23e0c7c70f4a0a543e0405d86420172743cc2f03520a42715c6030c0e38aa3ebc7d9052e1f5a742c61f05cd390617c8e409d070f9c19a4e4185f63904740c0d706fd39fe30e892e9c0b18747024e7d81a6017273dc4791c11381e30e8e069cf311e46f840f3835203ca73bc01d002a080c5fa805c9c8706a47214e75902e070c4294e73817a03da738c58711fd39be23c8dba9c8311947204e658c1e180c30685fb1cc939b604a8093038139ae274823c9cd30cd41fb83269ccf02740e04e6598e2084a731cbf302ad398624a849d044d397e2c285d69a5b069c6964e478352391a72ec3330aa11d0e151874297db2fb46be4e5b80be053a72cc4e90475395e37c86be81bb007406e8d0a981330242d54e55806e3012729c4cd0a4e02041fa8551044e03dc64989969ca30d842a84e4f86c61542726c46308ce14d2709c1c31c260b9a3a1c115039610a43a18e138d761afc332866f1c25392e61e81ef006a03da724c28d051604e41074e47836e03e2722c50d0aa1390e0db80fa9c8311a429a4e3f80d21a7e324869e9c7b137c28b4e3b8102089a71cc4e91bd9384e709814a8baf360c2dc87470bad38de6b8815b1a85321635f866f19091e1629787849b7318542b785a69b2b07f41454d399b7236523bacd390bd307f414745ad8eea11b2203c5bb02be101a2d4c5ad0bd216a271ac165032138ce2dc8e318ade175a717c05b066938b604d823c9c57107c0d883f08e9f1d3c0be45db8c2a072c2ed82a30e8532a66738ca89c530594219841c886b10d46704e278a1615421f1c12b07c53896460829d1141388e2fd86070b6538860e487b299ab010c18d8deb00d1190e0e88cd48507049c141463380d2190c3194e1f883a105c0b483b287cb16141f24bfb97f615ea70ec33507ea324a70dc0431bee372a70cc0b917e9385e2c3829d0b55385618e85348bb7176c35c4d45827a0a420cac1c70e85060e37e86b8830305746a28d5882a306040c98182829b05440ca814c9c27066c0be4055992601541374d078c3a341a40cc2a51031384602b821090f31fc4442829510f1341e0e58d069c0302547004e0f8862179a706c5cd0af5382e02d820e988f311c0374e09808236ea6fcc0d91bf1381e0e58e0585ce1a842d54ced8c8201a20eac1d519d9380e2c381271881033600a80cc9c0306140614dff852e1fda6fec2b1047d37ee14e82a510cd37e604b826e81e706dc0794df78e0e01a26fac1d9185d) (ReplayFast.packedGroup 6 0x1074270846c867b0c54510832b065a0c5c52689a7131d0c961be868107ce0c940d9841f0677170c2e3846c8637149c340419f888a110c19d8345127a067c19d8345088a06861fa8940833f0cec1a2819f062a28840d08a71088a0fcc19e893a83430cec1a2834b033e0bec18a80031442111418d83f307ee0cbc49d881f0342066414e8e8d11e506861e683cb149506662f98199034217b4604433b833e0c5419d8a710882298451083f3128e0cf61e589c086771104530833d08820cec4ae819f14c20bec18a8a210ade257c1fb882b0732143431181970bcd0e66220895b07120e2e163892c871317cc0cc85ed054616ac3508e8486770fd4530419f8882110c0cf8a5c862f0ca4196832b131e2934534802b08f632ba0cfc19f062a1114221835106b229344ce832b066628fc4c180e900860e2c76d8316833f0cec1c483d10842288422081990342251c1e683f707ea20ac4ae856f12be10ec42f819f02960a746098900833f067c0cc86630cda05f21c4ca2108f60d641c483c107321bc43658c11060e00bc4c943898676288422089bd079a0cf61f989468677288419d840d088a0d14216893b079a0f044de433b881a28842228351068a10b4523893b078a26ca18dc4970b2611b218ac31514420c6c19d89f4862b0ca418d853b067a288422283890dce1bb43188705062a295476583cb136d0cf6510831b067614ec764833d063614ec763433d947e0d44529433b8a7611cc5398ec90dce1ba431886c7062a3044627873d005e3b4c4dd8301078e30441ac89be8637288418d833b149e0cf41e689c2867b11cc527844306021b1431886ef062a0e6452c8a6b07ce298419e89a886770c6c369833b13e90d0e01b80c286770d6c1b18a01088a288423986dd06021b1c37483890a6e1b2c38286c50da2000c2208ed706760d0c26a8edd0a2e27942e6842a8dbb0f1c1e689be8da70c6c4bd86dd0da6288423983cd14023b544c946dd863625ec4c386d3933a290c53b86dd0da61ba476c8983065a3b124c3c97b144211cc18086c50c620c544c3899906021b1c37486c50da20cb47704987933e3b54529497b86362884239898713160c043628631062a27ec510899908e63b34074832d12f5262e18d89f4930f0d5c4fa8473078e269401783050d8a1b1c31886e9062a26341968a5492e3021c0b980c28637286c1b0835312e21b9c31886d1130e29dc18d49878662110c76f898a92e30cc477186dd0da60c6c76c8329062a261a18dc331088625c418d8329133d3b8e1988ee2931b269476c898c9dc72664770ced914ee262a76fc31b0652294a76cc4451db13b7622284410e1a37b46698381127d3b6e37586d49db303a41c54ed784be11cc4cc8ed5805e29dc36d83049da7267c196897086871114220809109ba0d0a768c4450882110c4a9831d127d3b262228ec907123b3e37486dc9d8f0c5436a86eb088a0e22001c30d000627d2762c315147d000e510846f1d9e000c2418ec7006226fc1e383010d8a3b1437783989d8f120c2378caf060a3b1636286c70c621ba418a8a7314d629641f38a6113530d941a289a894e711147624a618882110c4a94a5d93520d144a949a9888a110c49e40039d9e288422e846f088a000c0178caf060a1b1436386310da21ba418a8a77071214ec2418a6b14b2298420683e707a20eba001ca2108de000c1e083990de21b2c180400394423b3c4d4836314423b3c4d48421088a110c001831514ba0f3460886c70dd20e2429d8a6b14b20f9c19ec3d11289000e237844508821b5431886eb0dbe1b141c483050a76000c19e8a7294bb111452e83890a76270a52ec46f088a110437386e90da21b1c1828003067a29724d4c445090626a429d83890dd21b1c608899294ef11142208ec694bb0d644dd49a7888a11042068a5d0e7a1b143688ec9067a29dc0468363134d3b3e23f8a129d9711047654caf87820c1c657839894e729cc4d4835914c10e6622084430ab60e62766c44507163ad41804ecb8ba610aa049c09301321a02764c4450882136419d4315888a110c18a4ec7811a0cf2762c53b07113b0e2b182789d83009c03442419cb209043404ebf85ba16443084d5b8a5204622c7c58f0b652f9e5f3821285670acc6ad4d4382b6350c68b4ebd8ace15943084ebb8b2618442b383f09d7312641084eb7871e3ad637586c89d670714054817e8b1716342c5846c9d63133c6894eaf8c52074a756c5850b55302e6d98c0b1b3d0f9609483e49d5718a46fa46678cce3a12754c4bd098a30da753c6210bcd151618e8cd880df17c42a2406d80de00040364ea589c60d3a751c0e915b53a865b58e9d96de174c5b84e99839a0ba273fc13102ad382e74c8b7b17520f345854d6388b2118428b4657870e195a347c1c5015206022a7c4e10a2d099630185f70a9d065e25c84c3186d064e30185f70aa5047e115861f0a3a047c1328197033a358a08fc68f0d1a1aac35b82af0326333a08cc4cd0c4e1552002c11f000a046252bc02914ad365630d8e7e9a8b16541464c8f8b2a3652141c29d050531ee2ca8cfc886b170421a4a2b8b3635124f4c4a31c1504de09b8a2a9003171c4f4405985f20162091c12702451d2614f82a11049015663d88011d460cc4750807f058e01543038c8f0e8a1d2474e8290991f17345b78b6116e2)))) (q (q (ReplayFast.packedGroup 6 0xa2c14485f9064918de115851d196a14fa312c15f0b760abc125868b0d5d16de018847b18b516a622989888b1b1634252451f884a10a44af4465838e07143e2445f8c3e37120b7c1cb0cce202200dc01b07f205bc3c7441984aa0aca075c58901d5105e2c883938c4216ca1c2c4d1044d0bf6054822b158d0bee2c8829085f3031c6798eb285ef00ac23242ed8ada15ac6df41d38b0e0a5c2d3419d854216a20bfc0550aa5006e0b7801b0f1d05be17b82fd0ed105662218e5e82270a8c087c1cb1d09042e30e82a31c2503ae1c983e2819f1894621401b80360bdc17e898a80370fec00d40238c56074a00dc01b0ed610e417b82fd07ad006e3cc87670f2e03ac3b0801b0ef6117c3c380cf0a3e042a00dc0eb0ec218540e189a90ebe0bb417c82fb05fa0e1400d8787054605642228d070d761afc35b86b900be199433786b50d521ccc404810f0226008c3ca899d02160674065864d02fe1e4c0b7842d082e1dfc20c86011b0606c41f885850f2105fe213872d1ab205fc27d8db2804705cc17d82fd198a08a407b8d1701461dfc0b78023198e1e4a075c9a905ee0be43c0810b0be226743ca80eb0f0e147c3bd801b0546381c31b8d0682b30a8c0ca410b8c2a070c4d489a705f20bec17e810b0f2610b420c841702b206c430085b507e238143c8410b8c2a070c4d489a705f20bf422085b702ba069470187130efa161408547818192031c3c046dd8a361b724d3c2d105ae006c3bd499d8a3614743c0c787070a1dea0bec1c702ba05f236dc0a91a4516b61b88c9d0db6367a189c4d9012200c408383030d8a1b44377862f067e0c4c6c544ff80aa3332235c223042111a623c824509fe305c39e44659b4e01aa024c4930091117e17c82fb1d0103ae17c82fb133d006e00d8c350f01008e4d387988037006c3c082c50ed5006e3c0899d0586006c235845f08d211942d6401b82e6008c00d80c30ec20714210838505f20bec054878701922b44567837101d60adc32a877f0cda32fa4d4c2f905fa049c094877d0217042c3c8499d8f020b143c080230036267416180c2934f1dac2138792934b18bc320806a870b14cc17c82fb01c20e124cfc52706f9267617b82fb06cd26662c8828d03520baa4c9cbef1a99263e0e78e34931b0a94150881c931710dc1eb49879d6a0e32270c4df09c218424c1c43d0b2525ee633846d09ca1b824bac5f70ad1255e68f81d1038203e40588bf492ab103421e495389be139466644b1868e0c9a180c301091e12c204dc4e50135250623d8daa927b00c41824935844207ba47fc47b08ea2f3a479c55d04f520ae017882788ea123c6b0481984a237b211dc5f90c0e155204dcde30476026c13a47e793d22fbc6588c1319251f463158caa8e0b035413a425989ca096438646fd8c4e132c65546f5826238420fdc55d03f51bc665180048ddb2ebc56d8245168917b60eb8e7e86732f442f68ae88483172415a4181884e060211cc23901b609020fcc0fd03ba1574081870b0c5e07e419c43b588ce0ed2374c4491a351b9e311850d1845190e06a86428dbb0e1c73046d98ab604146c8406f8c361aec35e873b0e5601bc2d5467785aa049c33b46d3929624ec1c387c88d4718640ae84271a45195e06486568d4333440ad8d648ca318ac6fa45f3810239ca2f6c2451699172e11c809b1ccd103e20783ae8b8f2f2c58a414d829a072c69544c7820e3b0a25fc4bf098e11b2055c6510155164e1b38ea506d910ae2158b268ae311e423a847b17c9126e1508818887720cc14f8934886b118422d84d2885f1644146442b85c21b621d0c1cb039a1e8213cc301193628620fdc48f04fe0864259871517f203f40fd800d04f10e7e1298e9a873b077c045862e87331b243908a5e871734d439e43898ab60e7219ec4230e950c960d48c2e862f1bf437a416d8fce15520b4c16d02d10c561a283648343126c497419985f606620b4c1690049067e0e88c4a83330d1c2364003862a288422284410886067c192800312a624fc0cc83e706fa149c4ad83f707ea20ac4ae856f07120e2c4af4199833e11142208003127e110c4a98ed106fa0dfc30381b707e1000e0cf831514420664001831706fa0dfc30181b3083d000e0cc819f067a0df40cf8199067a06842188002867b0c9418a8a2106560ca41968a4d131e11ec1e389a714e1000e17e8199064a067c18a80031442110c1cc89570f0a15bc2b887d1073e0cac1948a4d067a0f1c538439f88860e04740837f0f9606dc06f8a1308860ff441388d5066613446a28891188e23fc03181f312e90e6617e83a083430df41bf86031a6d06661928a21088a110c49e8199128615bc0d0416f82de172a0ccc325033e0c54222843510ae110c49e83f70886111449e881f022a0fd44a0819905460b1c48c4325833e1114221839908560c9449e893b12860e7c2178dbc864b10ac1cc819f08860c943c8894512ae10bc6a38cc8864b000c0cf83248857067c001844108860c944a94399833e000c19283988507385c3518282864b111422083f31276251c3c7831d064a38ac1d0c3a70f090e660cf831500062884222844108861e444a9893d128a0fe44aa856d0732180c3c283a1062e107c0d9837e8733110c4a28445127a11044a98791033e0c540018a210d020df40d98329063e0c5c19e89a90742) (q (ReplayFast.packedGroup 6 0xcbc2b0800f141e111c0df843d02e627dc3b48a23023a26c20dfc59f0b9a27dc511876f136100860078a0f0892111c1d8801913763114165843c802710e41ff400f801e0eec00989b113e2051c50a8021077211d46398031037e11ac1968604801f0eec009840500420f4c4d889f1028e28545288985144e11cc2d181fb001d0eee010830b13ee31d40098a1508ea00841dc8307077626c40df8013142a11d41dd846b065a181451e8dab1449181636386350d8a2fe434c82190966168c5178a5b04fe0122235c013142a26044c8897f0b4607ea0dfc9b105fe00842108d6b07f6003c32c8980801f06ec304802100260a341fd8a15001e322443d804f044202f40df43bb9362004c50a802107720c2c1dd8a31144a11d464c43bb80420c2c014805f002628541dc846b0c8e192c32e86cf1baa0eea235c21d005201ac6b689ca8027008418583330025011660886c501fa040c302401393ee06ec010842107ae11ac0d781570ac226c41c880210772111c225865912d628f4512847b1822157439b8dab0d8a1b3c3658309133603f43938a3b06b628e402280131469196601083b90892111c32c80ff02060edc4bf8a2f0ab2051c23d8c110de21b2c0b987271c1a373232cc7110cb200841dc865b0d8a046c608814713211c4601083b912fe28bc339c1471b91196607e802107721964302c55d0c0a34ca32cc021077226440a38dce8c0b11ec6088dc90d960a746d745618ac200c401589728ac326d4014898488d70cac5208a3300420ee452d847b1372304451486c50d96040c2ae80fd0e4e3724699829d0af110fe24c846a837f10840df81af088e112c2c9801701f20212205c0310e210e2e074838a880b00842108d6a87b7157418443bb92fe27545134373898211b20bbc2a11b6100861b984210c0a17f422484470896179c1ed8ea506a600841d88177080a29bc1dd8a50880b0ef450d417782ee17f4302842106e6179c286851507b6112c1ad8859037e06bc49d88b70816270c202440b837e06bc4d080a9080b03e43e4437382ee10141b9894e880b111c28f840508462192202c4470a3e217a1edc17707b6102c2028561087e10946f44405880a298a2b0c3710ac20ef41dd8a5b065229422b0c40514de158452d443f8896215a205ca67080b0f2c4d843db82ee0f6c42c8373129e143428a84f3088e251c4a588b7080a112c49d851b0c1a06fc16382c1123e244408f8cf50d42234c1b8822914250f6e0bb8373129e143428a860d037e112421f8447089625bc45b82c70582216449d8947128a252c48f891102ba146c668861f0b761a8435f86b7023e08a435a870f11a6102c1ed8a1286e705dc42c8447084e251a01fc03f134906d6064851b09f619620bbc9b106e600c40148177036a26121b9ca37144205cc08e89f702ef0cc41978672823b3044367866102ee04720dac96d14420afc16282cd084206d40d7819101761124223844b065a291452087c9123e244449d8947128a253c30c81cd1d3203241b8837302be0de435b4a37947e19743658a43144228dc1818a50948700c40148a510662264251fca3f144205cc08e8031146e294251fc449088e03fc08283b114dd28de5108421036a06bc0c8844b06aa0ca45318a6714b60dc449d4a21884206d40d781910892111c4d883cb077e0f245378a51075e15841aa8361066228bc2ac8a5b065e298c5338a79132207841788043142a13641b884710d3212d20bbc449088e03fc1d8817694370f1c52449cb8082272a509c27703e2272a503c2a1095a0b92500c1fd191e07940f38d57101226da1f1c58907c527ee282850b08d927d622380550c4217042f3861113cb141c289858a93870e1c4a549c180663142266c119099a388a36cc2d90c563af21e1c1470db10e6e08283c307350c2623d83c70ba618e418441a38a3a13ec0d1463d8ed618f24dfc5c11c1d053608a814c937b0c2c1b549bb859231124bdc47d0a2d12f626284bd08d91a3e213868e8ebb26cc0c8423d813e13bc11e467981be009225bc3870f650006000800d023512d633c8318889b11ec3ae4317896e113425a40eb862e03aa00dc01b12f5255e00d8956936f006c6a744bf803612fa19dc01b067505a600d816882db006c0b649b38036347a4d4c01b1d51162e00d858a832f006c0cb49a7803638623ebc01b0fad267600d8e76932b006c731478580361e124c5c01b1329262600d8d3c92bf006c6b9475780361d5a439c01b1a19202600d8c668f33006c5f84797803621ca3aac01b0ea91e5600d8c4c8f27006c61b479180362fd23c7c01b17e504ee00d813a804b006c012446d803611b2055c02f01560c1a3c3c2ef193a00bc65b406f895a01ba326c4390c99111622283688837106c2c947818c0615523bfc1cd05cd16b623c85ac8acf00bc181440f8ace103a3bec62b18451dee0e68e848833025c20c476b8006281a3b3c003146d110600d8c90808b1104022476185aa380a3afc02d1679048e0f081228d670b843594669838619a2371c6191c651b7e2ca8d0e80bb037c02e444586da10cc1a742ad81ae1a02140c2ad05020aba1eec6df1b450de622286e31b0618f41ee8378850308bc140472f84de1cb62fd81ab185d1b7618583688d5f186474c42e59d221cbc1724667839a1b7218bc3170e951936185836c864b) (ReplayFast.packedGroup 6 0x1d4a0d8c1b101421e42223cb2917322d045c88a6b170d03d6444829911e103ce05d81d1187203cc66f80f5088e1ba2313c627047616ca53cc7ef11060a5443b487591020a5443a49a7934e03ca263cae1098e2b7220fc41d083e0f441d94a779366059c1674a7396722d9c5908b6514d62d8a3cac0290f2929c675b8c9c94df32742468c528f2b086c3ca46998d320b3a1e1c02907850e361b8838d1d9e368a536c2a5053e21524b7cde706e225ba535c4dd01220dc46e38de694d31cdc0234a6797722b7c1228b4a945f270c72449bb9d2e205a3c9c4591b6d19f600a8ce48a1319f402445038a0614243c98a20823326ec72981189377020467789bb198a090c26780bb145d05fe311817e94c72cec566824516fd279e4f3806c94c311c45bf4a5d83ca265252dcb3916de091456549bb99e233bc4ec808101aa327c6778cf113b2322c040836103fe08042948097099e00dc24189bb00492966197836694ab07243d54a5389c61a02528c9c30519293e4e18cfc8e0300cc6138700813b02746fe4a398c52311461782b71332005c0d58c871a151c063808a38949b270c1484a4b879a3722524c1ad0372055a523c47d147d29160388cf8948721fc2dc88989483184464f487388fe30f22e4c61b0b55171615a85c50b911ba6068887285db166c3ab42db85b6070417686e89477171415a454d8c0228ea158c2b10a9928fe2708516947b32542d985910425240e14e8902947713c44e1434b86d20db41a5843c947300cc70085ca82d70ad40b581670fad28de2898507138528d622683b294670ad41674a3186921a02517c55101ee34b44ec850d0f020ad432882ce8f0317dc3c04a2d992628a619a8a2786160ffa50eca1d19ed28966cd833493c7177c4f144619b6a06ac2304a239c3e0eba230ce2d08c2112a510c9c303812876300828c9437014c10840b7816e260250cc52905be189c2c581c090fb0a5443e4a1587a60842509c20918f627ea507c10d00491ba62e2846c8b2f1ba42cb846c86f70dec1f14a0b8f7e0a5c3e24a09884624b24d1c8ed134624c2501c56907570e941d583fe93fb11341eb45c98b9211b24fccc6d06d527de2068dd08b1f18842c749f182120eca4f1c5e303810e5e0148396939b3a0c1ff49cb831e30124aac95506d10f264e583c907962eea4e5cbb7079a2f321e3c3c7162d270e2cc859508d90cee19d816982d210721f6c3ed192527061608d4a93770cd46668d2d1c8604341f38c9307fe0ab41d28c7e9373026c13849b589ca11b2158c2b1037526c622e8dc106ce0b0463649ab8bba17840e048199032116c61e49a3853a205a296c52d13430afc11f41bd835a06f407d499b8c4e265e2c585b283f7168c0fd4095812a030a4c8c4831b81261e1dd8516930b00dc04080b306b60d8419a8d9b0eae181c2cd82ad1925260610889b30f2206ea4bfc479130e1cf24bec6010bee16ca4b9c18d030e06ea4b7cedb071925b60e78bfe92d72fbc19a43bb8b160eea4abc48d126f11d46b048f59b36265a07cc1d901f11e56020848f13f11e260a9815503751e0e324806c8ef726cc0dd47539c9611fc7134711867613aa378c5f90c0e154a377c91b052a23d21a6c34d00490bd617882f5170913ae275834e8db303e44eb810d12bd1a660b581670049196609a810c8c2306ac684460d80c6072414f8d050ef517662148104873b015c02981ba808f11ec017855d05e2040c1e68c11128217ac36286cb038630540ba80fd0e4e34cc13d857b024e16e430a85d917da1ccc1ce80470ce90e2e015838a8c1308746b6460588e62fda0fdc47303f517f623d8ca68bd70f343618c5713a5003e00786d88b97003c4e044e1801e13822b0c00f12ad155e00785568a9b003c2e5446b801e3aea229c00f1cd911360078ebc8897003c5f34449801e3afa223c00f126d100e00789cc80b3003c02c4109801e04221e9c00f18e10eee00787948713003c60742ed801e30a20e0c00f0c2106ee00781c0820b1854718402188a60cfa007c9b100420ccc1dd83d30062003c5078a151a7e1b2439082ed066e0d5c0dd83890432100c1e6810488070f4c23a8a090806266c1cd8a7887130bb40dd800f141e0d5c19b8a0907a600c450a8d3f0d921c8423a838914f226ac201839b8a7630621c4ca150f06041450a85a30735041617681bb001e283c1ab8dd307a600c450a8d3f0d921c841dd810507360e240a0894114490e6e0078a0f05da0d5c50483d30062285469f86c70c6a11d434c84af089a14ec2ae8a2c87130f4c23a800f141e167c2568c7707a2268c4f18c1914d90416176833707a600c450a8d3f0d961c9c36786610d8a1bbc23a802100be04142ad8c0d07122cc468e839b0386102409485ea85db280c2238021006a18342fe8a090a9a0f4c0188a151a7e1b2439086c70c6a11d434c83bb042a0bbc2258a1d0a76307c26c84fd095e090c0f784591bb2288c4fe82ed06e21e22223c3bb042a0084202c25d1d3d0eee1e98031080a0eec69f8a14880b288c1dd86c70c6a0f4c50a869918d6168c4f843d393ee0cc401043bb866600820dfc0e90ea506ee0078359141d06be22e84d2804327c44be89b1144600841dc800f141e0f541e88a0b13ee0414339411d8aba09fc6998c03143100860dd81af0042055c63b40218c1217f42d984d10042))) (q (ReplayFast.packedGroup 6 0xec3e0804c80a327ec29284a4809b00ec0198085009e01340b28745007600cc042804f00a22c8457f8b6d16c62d840188475060a1b143188c2507b20ffa0b2ca2b07fd01361f983b9007600cc042804b009e013402881870e8a2d9c59089ef15fe2db45b18b61037631cc23a86c50d9218c43908de716ca0d6c5b7853b02ca090c128860b94be2ce20b2c86d00660d0c0f7845d02c9061e01d8033010a013c026828882cb26140c38164830b06140dd45ff8c1617fc2d9416582ca354a055cacb01562d821dace1517590d3e1da834e8cb310341d845cb941a00c40178abe89df0dfc396837c8893112450a42738c42265a07cc2dd144101de14f82931015011e4c98cd880770cc403b82c3006a0cb41998077080a07bc22e803b0b3e3aac1fc83f504e6261443d83b30ed21584446403b806a07bc22d8077058a0b1c202803b03b203e472386d901a2035c4fb403b80ee0adc03b803510da21ec1928405007607bc22d832d06660b1416385cb13a20db421083690ed6011c2778345087a0ee42b086590b5a2b4c4358245167d19665be8bad161a01145ad45ad8a76226c48187f08ac32b645be8bad161a16dc5ad44ef907627dc3b48823111a0a9414c88fa8233046407a449b935e27ac17dc3cd008908ce11989a2813f16443ab4077865a0cc4199807707f2167c202803504e6126c17d8e4706da027c1b442fb880a01dc2cf833306620cb417d849b880a01dc19983311c461584723836909de01dc1fa83f906621014199832d0b3e00d413981ef0ac2388c1b4845d06da36b47238459199a339c24d45998ff223c22b0c40500ee167c1998331065a00d40f7845d04e60fd41fc8985010a21ec1d9804d0935027e04f856085f709cc1b6803507f2021443d804d05f615860a582cb059225543b444ef847a1c142178c8889370bec3b4814a84e72dbc5658b6116ce2db45b184790a7629ba04fc1eb04e6027c27789c30ead09ce0f58273051a0a241cdc59919cd01de202833306620e6c072849b0e8a01dc1a6cc1307fd01de198840506d20db43a280711c8e275c03b83d10ac207ac528865906991586198840506da10dc3ef83690e8a391c03b81ef08b2158467382888ac301c41968cd901aa37442b0449b96de2b2c5b08b6716da11e429d8a7087371014436803b0e8a00d443d8791051100ee196833106662dbc5658b6116ce2db42d68b63005e313c246803510f61b143648085164218c4390803b184a0c641cd83d906de2ce46e887df07fd10ee21d87f11406221221dc49b08752b6610c8a17963e2c8c57c85b7165d011e50b8ad916fe2e2c5d78b0f008e2d72258c5990b3612c44e14ae196de2d9c29d8b6c8ff32b8444f82990ff12cc666982ce93a321b4042804b13a12ca61c186070c0615a43c249f786da20ec4aa429186d227dc1b641af88c606ba0a5c291029623ac14c8822962f2dc457f83cd16c115e66c485790ab62d5a563c3450761243622e851691170e1c48644b7912a12dc4454a698f0a0e0a506cacd005a2c02139cda5199a09cc6a2880894070a8c44d49cb9abe26223a7c1c3022a10a43a74561999a180c16e807713ae158451949bb96ee2d545cf85eb160d09ce6c3804f1b0a035413949a3841211b24c8cb8916562e6c5a18a6b1725261600c8c788b9739742e58e9e873711c41cd43c3878a0f0a462c2551395118613484608bd700c42f545b7879a16da03ec07d13dd223e1288e549033094440c425384a62642440c13118dd21f61c38cc280f701ec03a802487a707c41e942f9838a0be2221c4431a9109e623d827888d3136c234487595aa2dec5ac8ba9170e28345348b0a8e230e044f4441b86ae1c4420d45cb8a2239720c3c18d030e172a3e3c2a50f8d21b600b8c2690d32b1c73a434b92aa15a41a5846c90cf00c46e745ad95962d9c5b08b6316de16b45b2417782ee23ac14d892290770da41a787df885a0db23cac7df0f2920c6151883a8fd3223c44082a30fd1207624c8a2e900b0a8414f88208fbf26ec14f82a512611e56441889705461fba298c53113451d4e4188295120d1bf614a88f68ca3223c74a888080fb002410b8978803701f400d429190ea1fa20bfcdb30e4630720a5c29f0526201203ec33300f903d607a881c823321f43fa401b9ce6006a03eccff00371d4c00d807d1481006e14884cf162e04640a58867052205fc00d414b82322c5c3ef814b10da194443481cb0522129c3de42919c8a006a0a5cdff00372c5c08c886b099e046458b814b052221ac2a88c8b04020354713801b04761e040ff852919de271c50187d685231bf40a541d38dbe11b20a5c14b099e1d4a0a7c7fb11820a8c457414b8aa2052c3a98081130a03da0a5ce3b0b2e194458b811910d21f7c437886d118a04643288b1710d20a8c0e5823b0a6e039459082e716da1aec332873b029e0a440a58866829f048472d8e4282970a8c0e5812703a6053c0a5856d0f29165e26586268a07165c0e0417f85ba015431184b90a0605fa3c9c20d0f26082a593c3d10cb12c5e58b82150986392a58bc2150aa22c562418e4a95c30a7c14987f6838f071c17348c58c3a18644624add9a7222cc14988a295a30d642784ac7958e22cc14f87fc958f0a8415287f88d3326cc34c48f190d21f7c14a88668dd307c410683d380120f4a08cc2430232) (q (ReplayFast.packedGroup 6 0x17fe43087ab070e215a070ccd917de03821e4c2a10fb90f0e402891b054a1f920bbc85901521f2203ecddb03dd003e03e83fd001d026e20d8c6e80fb003c2ff8c6f039e01f4443841b032101f61e1807d0136003c1fd85ff18de04b452481cf110e18445ff8e7f08660ec4113876902ed01f61e4809b06c601f20bbc1770ca117fe2ff809b1c891896214883c8bff026c67f809b0aa2026c113800f1afe1e0474d8611002e1ce467488871465139e1138c7c852f247c47b829712990f2604d8550878735fc007434b900225a423641bf915e230414b88a08137133c04d41938bd62d3a04dc09b0a22003c2db809b059211fc16581930de20db425c83fb0695026e0df85b708fe003c6bf81ef002e006452483c30a92152c3b6809b07f60fdc3288a350ed10f0e0078d7f0c221ce452488870de2064c675836906da08f407a85ff079228cc0e7896d0786196427343c98de2188c1e489e2837f16dc007814116ce2d8454b8b21159601040df847b16e116de12d887289cf1da4328446b8f1e31ba234c0191bdd05c61b6817106d10ac671682b0883702fc05a878e87871e5c0ab42f58b4611cc1e1422b8456189216dc79f0e210a6e47d82951245041e14e82a311d5003e00781070c4d04ae3a9893282131fec45782951141041e265800e81371f0450b8217154e2a542db8a8a801f026c2888551099e041c3ca800e820f0b0c04d4045960e2d540228b9e8137026c0078107044e1d1411d828a820f026c3158227001e08ec74385610ff9026e267809a81572afc0748b06813702ac2a5847d0a92003c25c8107013621ac19281088137003c055854908fa152c25c8469020e0cac04d41078e8a0b6c17a409b9d36005c3b58107001e006c0118c2f056e069c0d481ab1372026c1928c2b13f61134235841b07fe0d9c210842d053604aa16dc4e505b6026a234cc7d01550bd63ad8505145d0b665878afb048a2afa0b2ca99028e2c02055c00f099e130c3788c3d03de005c14580ab0e89041e16c8164815718ac1638553180e262c29182f4801f11a4007822718fa01f674585370fd61c12007c76708d2142c28284f30036129c2a4854b099e12e44fd832b0f321d6c51787af0e02003c2738b6100fa2b2c5398b3916e211341ab808b08f61da457f887502f602aa007c7af13f615240078b61152e2c845658b391be22dc45a78b6903ba022c23d81070f0d1ebe1ad8a728f3311a42a4854b097227ec288832b0a16141429b809b1a2a1e64226850307fe1ebc38083d706ae2d945908b6712de2d8a3d7c3631ad511a6234855089cf1ec41d087b10f6a1ef43d744698fee14dc2738b6116de093c54b8acb08d22ce2273c25b0fed0f262188c0709cd0f1e1e48b13078e2c623fbc7ed00361c043db8a5b16c22a5c5908b6f15960bbc01784790082313c73786c5042a2bfc622801706562d3c5b88b630aba040c24989ce8fdb133c43947eb96c22c844158b6c85370a6c15287ec8fc702a4359c6b310921f6414e88548e0b1fdc57242f9937e37420d8c28b0512270c0db84e3036104ae38287eb0fc604ac17c47fd8e0a1fba3fcc1b703611fde5418adf00562b142478ae5126e2b7a3f8c16b059d16a618285a9126d1936060864c8fdb236c477891718ca08ac53e429b900e0a6c41747e9838a1e823e3c42712b91d263f4874910460a9449147a5889a0eba3cfc79f053e1f1a3cfc79f05421e923f2c80510251f8629489ca8f832a6410b8b2282e30d1421e4119803e05c207acadd1cf901de07a807702311e6e1c180df19c9042608487fd05361fda396c53b062d038629980e085b7270c16d40e181c209da388c79b0f6a0a8c3d8470590ee0a7444b470198c22d9a17cc7e30f361f843f287d50fda0b540af82f882e300740b8839c8db3270c145468f801a219a2ffc7630b5b085c50b457d9c9218fa033c02b00cd15de57f8b6116e225045a7444f8afa113c2bb459b8e22324a2c9c4fb0c2e1a3a189c30b0625158e3c282ac8a9b1e141be42e79d0a0b9c275cd9512c11176636838088270db41b4841309d5111666c85928733119c4864313886e0db217ac44513ed06664b187d3070e250a0c5c84302b6229a078c51d0a36211205ec31f0331027e1c08c92809b0e645b6403b8666062c026809f007603c4175409f8662062c01d80bd013d0a6629d8ba6813f01341fc818b007603bc078859f00660fd40f785ff08ba27c43b480b3013e052c5b08aff16d22dc45a785631971094629d8b0e831700ec12d8250830b062c0c24251809a00ec2ff8700809b0cc4026413b8c0e1532084cdfb0532228a038c0311949013601d804d04a230d41618df50bf20adc6c78c7d0066166c6c280b31bea17e416c803b01de03c40388033004a042409d83ff0ed200ec00d8d6b065a0d6453982f51322158436c85ad160e2ddc5c18b8f167e2d545cb8b4906251b665bf8b0f16ba01145d7459b81661d5a09dc13b065a0fc2128c04d007602f4026803b01ca09443a28aff16da2d845b3803118fa2dbc29d8eb7189d09460b2804d00e200ec019825101661d5c2cd8d570049166e2cd86010bf2013401d80b301de03c40388033050e00940dd8a771bc20ffa1ccc53b16dd094663e803a830f2e345978b4514d62e52026c04d0586013416c87010075059616e8dc2810b0c1429d8398809b) (ReplayFast.packedGroup 6 0x1e7e55b8a8f16220ef4546451584a61e7c28a80450d39096612c8cbc8f3f276434e41a38c2e068a3aecaa301d22e6a211c6d30332108c3cc893f070e256a005c00b1b751d56046802701d20084676473784f62d7a394c0e91c1103763cf80dd1b991c8e0d981ab03211b0e6bd875c80431b44318804306e2008418c468f836e0a3450d463799ca003a307cc930515139e5b084e716e104e609c82888bfb17f43fb8bcc8bfb17f45e483c1176d17f65f583bd1769175623c82f68b6320c441f44e7844a2a5c015847f08f60bfc1778aff079a17f436286cf0d9603f4330872709ce16c410a82231642077402086d701ca1c0401b8b4f02061b0c4b8862e8b63134c2cf8d89169d139e112800f190e09f46998b4e89bf183c2fd86070a92291a136c37d04da0dfa201c35d0aa10f4e2d885af148d074e34e81bd861617842ee81bd0102141c28980b301720d6c19a83f308060f4c04f81d31b35100e0de808109cd06f62f084370616141c0de85dd08fa100c236805513f912ee03f8530837b02040de4445886e0e621d2c4fb0c3614742dc83a50b4218da1d6c3ad053e0a9448543ad90220a8440643a58b72186c6c187290e8e14fc2d185d4846701040728e6e846307ac0f482310dbe08ca033c68f00cd0b7e5288211001d095e0f1874482cf179c0a585bf0b7a12fa0a5c97d0bcd02be05787230a01037614e87e881b3120c0b389b9116a202406e8d4d008a179412b826f01b20e940a5835305be2ae20a5c26f0c2217941638e0b094a09bc06c84831012181c301856909be1b641d6838507f2052a1d6c48310121d143eb8227075a1112252cb6b15fe2b2c5b08b4f0e6e2dc21d2c6070c0615a42f28e9f0fae0eb41988ea506cd095e24181671372202445a85e50a52137c022823f18da005c74d83a50662095a1d2c5e505bf296411341678906059c01a80390582003c12987c082cf120c0b382c11169059e24187af046a3a6c6a6804505be26dc13a8167036e0b0412982bf021a12944fd83ad089a0e942a589830662089a252c4830f5e3a6c16082530976089c2aa832d094901163aa8045058209623aac03718fa120c45a89c70eaa006c1a18d5b115a08840ff8201136600944fd82bf04b21b840db861107560432456c2bf13711d5624188b5138e31f428b83991b820d84271895307020d8c3aa83430442088c0b98e0b115a26ea45ac5291c79011627f836106c6143463e8cb106b60b347058343008a37e41108223115b1b4c455c3f3013d1a7603f8cef0d39229603f83fe8ea701fc34ec03b01ed1a6e2098369186207020d0c07f0036068227ece250ff5115e23b869b0d3a03f439084570e6213f425485748c4b189444640e39b361d4c109404b8096038a44fcbd716fd01a603487071b39226e2fc897491170d846604885812e34a2328c651116d140e2f085dd0a0521d62f78db88833180c20c8ccc86470cd41ff89cd0646283a436c07f0ff5218e5bd88631541219e0148aee8c670bc4021863290cb11dc2388bac90c71b5c02180411665215e26d8938896737dc259449b831e382a1cdc289073633f222ec9ef0936287a03fc07f1481038622e80e0882310441b2485580b60092328c8c30852210a28fc6511ade147c4a345718ae229845ed847717b1019e0158d7500cd212e144828d094232a231cc47b0c711fa6483884b084e24021d0cdeb1b4107261d0885503921f12132c1c30fd1065e0cb826490ab0e8440b4849959e2b5c4ab8acc8a07141c28148459be21b5a3b6c7c50eda24ba075c8ab113e22b407588a48ae732cc50d82708ab7156c2b9444382b6110a409ca9901d22b323dec015003e1ef2401c803102520ee0cc856f0da514d60db8a5089c3138429a46258c4a2262417c4a91aa912962fc84a4905b304c52783fe8fa71f4c5cc46fb866a27a400746ef8df61bba0dac6170369181610c860481bf037c6934163816a058a230c1b308c113a60408e7284db13a413641d1810223d205bc1d1016d0de61698378850317bc140425784ae26c225ac2f1096916462c885b28a5b14b473541b5870e06d2415c43113e9110e16a8442903f390471746518ca22162382c0a90e09202e46188bd084e210a3dac7bd0f691e7e3cf88628df70a8c37d47bd86421ef2403c8bf0f6e0e1c45a480586ce0ca41be47bb91ce222c3dd43c595862bd41e28af088172c445af81031622102c5c047fd89c625ea022cb67008a2dda3fbcbeb17751c465b08acb16722a5c5b8871116cd1fae3fc828c84db09b471646058b4618123f2c4630b2a39223eec44100eb2024370405d80ea080c09c805c8a5f0c7c297837c84d709ac6724797870227a43cb47858f0a1a023e9caa101d22b523e5cba116160f145d447c79d462e7a3e0c75504de06cc51d47bd8cf20e0a3dac0250cf228c23d8cb7d161a2eb44a08b5a8103020403f803a8f5f1d5467d87ae888b0cac22247af888209ba3ccc7990f911e7e3e389648f331f4c21187cc813f027c19a479786fe0df406f8c468f1f0f9c64947878ffe018c438476d870e24623b3c7a1103e0e1c416475b8a3a1c4a388c47b0e2114d629a81c08cf3036c33c475380a60e0a252c5fb09491ce62c38c008a6b0f4c29a471181160e2a1f2ce5707c91c163e187bf0f9a03ac3e5467f941224ca328c8650846217a024c67f0091))))) (q (q (q (ReplayFast.packedGroup 6 0x2de00480b688a700243c4445180122852226c00912d90eee00483ba889700244c3439d80120e721e7c00913010ea6004882a874b002422943a38012112a02cc00900b10e5e0048c62871300241c441c1801207020ddc00903750e364a4895112421a8c42d42ff8012393422642b18442036214dc4a10ead0a663eb8a8a84db2a940a38b0e847b00242ab42198012073c3bd42058ba6097a0a8c0ff066205420f6c0bd0f09054610a80ff007605042b0857681ff03fc745821d042e2caa07fca911546086474540ef99b208f413640d38a4e33643cd40d184463202042c009056101a616b875a800f02ec003803712be096c03481b3036e04341af80ff01a201fc42180d3010a27143ab886d08560c2c45b811515fd021612d835506be0e440a8808481a7096c55c80d301de03540db842f070a13442308a3d12fa18843f84151859e334c40540ff836606dc0868391058e37d416285f706aa1074405808590860bfc051886d061622dc08a83cf02a219c43794069836e096c00380ef035601fc072806910e6088c10a828901fe0bac27e808481ff06dc12d806910e6088c144800701de088c10a807f01ca02141c2842a810b2c8454b8b6f1cf62d82034c25b006e001c06980ef01ae035406881b7036601fc2b8806901fe089c40c81ef03da16645b38aff152e2dbc59c8b6d16c200a404241ed80fe3aac0f640ff80d203bc06a8a2480d300dc4af80d301de035c06a80d1036e06ac6ab884b040a0bb462c400781ca035406b80ef048600dc4af829b00d20344003803d85da324a003c0e501aa03bc121803712be0a6c03481b70356212c10a81b701ca03540778243006e257c14d8069064610bc13e800701fe00f4551848d153503fe5cd848d170500f6072803d175a2c345c48b5b005234cc0218e3e807b01fc00d848d17162d8c5c68b030a76051c2d18832800f0c8c01e84d501fe07842288b5316b62d540038a9481ff0e3407f8aa5153e2a6c5538a9510ca2814178863a81ff0a645ce8b8316ce2e7c583886501fd0e365d58bad0af62c345c48b5b10ca34cc178867a85330a644328473175d0a660038b8b16c62c0c29d814713cd001e0038b6f175e2c3c07fc1470b46219a003c53b13fe386c38a802901fa2c440038afc807b37b401e40918d0e091a01ec0ff007901a6004832301fe06ac0d9879308c2112c6cd8215090e00f601e8aa515462a7c54d8aa7152a2a4c43284db05e228140f0863a807b00f45cd8b9d17062d9c5aa8b9f16922cfc43284db05e218ec0a2403d8ed602442b8803d053201a45808b0f1cf22c0a14ccbaf171a39e45c04069805201a41e682990ce62d3a034cb6116e6168c0344299879a02243398b6e807b2eb45868b4316b600f45be409186aa0d7c14c8b93161a2e245a180910052077c3194299871a14ec5f4829916de2ebc5878b8b07960e5a1c6c3a507462ce45b1838d16c90e965d78b0f171611cc40443a390ca27fc4f38715028e18c458289c916050c8e1118872853700dc12180d301de035c06881b703660c8c0f78227065e090c01b81b3036e034406b80ef01a60c8c0f782270982139c1218037036606dc06880d701de034c4af8d57064607bc1c2807f021a0e9414d88a507460f4425d82c7058a03745bd8479174d0a6e0778243006e257c6ab81b3036e034406b80d3064607bc11383850656085403f80e5021a0e9445283b907460f4425d82c7058a037443141078536041c411429b853620921d2c1b3036e04341f983a908b2382c4a684591c161dac06a84bb00fe006c1638823056e0a7447088f9118e0e9447e4459831e10f416384ba864701fc22c848508fe0cd419383f503d90b762d18b10814b029431741b98dde200c410400993de0024508832f0645002600489ea835b0cc40ab4009801209fc0dc89af0012086425381ac83730cc419141ad83e206e40d682dd044e25e40ab8a74864711744f94285808200ac23a848f096507e60818116838f12642be41758c3e071a0a2c5a3043a3672047c67906fd00f61e682ef0aba00a408181e10bd625046088cb90c720514362861501fa00f46998d8102b619da044c4770aba00a431c8c11197217442e786c5011e1b1a038c3cd00620bbc2ae81030646276c52580710ba2173c36286cb038605d407e87271a6636046c481271a2e161c35686b10d561a940d28725050a022426b81f884c700c41e68638811f17ac4a081c301fa36040ad8d330aba040c0f083cd00620bbc13182af09b61c2c01e867709121d8201ec03d011e18ba131c58705aa049c08181e100620bbc35686b10d561a9439d81a50e4a26b470b80cb091214e426b82630a4105fe29d80e902fd2036016802900622a1233bc6770e82385a31cc63913a50c0623a83008af72eb42ae8b5a80d3010c034432388ee15ec64d89da83db0cd422c81ed064e0fcc19148098052386a3fbc9e919ca0cd214ac51d04cd05be755884f04862424167801b122a01fc40783f907ea24444898115025205bc14f829510fe23943f4c4d1082d118e2318c7b04211f5e10b8af88eab010c3aa425f8206157464b404584be01120b0c12d02c1145600d85148b5311c42d447c184b630f23d7c24f0479012602486fe8beb0d1415644c985aa18542c385f486e713241b943c5878a1ebc58883bf15e51ebe1de83cb1581) (ReplayFast.packedGroup 6 0x2a7c1c4814716cd0e261c48b9f16ee25045aa4389973e1144194832f16ce2e6c1df85a3071111461988b67160e2ddc1998b9b16aa2e7c224c5a31b2d10562d180b6850f020443d409f866a027c6cd426b88ca214a09ec0351269007e00f843e80af088c20a844904d6015c24c847f09a5015e02b8499099e084409e83fe84d711241358057093213442628ce5042204f409a828703d208c412d825d13121f743fc86030ad20cbc32c836c889309ac02b84990446084409a84990422339423f81e90fc20fe4269426b893209ac2678ab909cd09ae135847d04460c8c55c80d100121794252426b866611fc1118c4506462ae4068801704d6296c388426b80ae09ac159823c882b126411186f4882718742d587410d821dfa208c5d31615029630e861912cd00b6016811101490f7600380fa87ab2ac41b88aae84eb184413a43cf8c820e7e5fc80fd14ca357211fc041042e269210cc2d505a20b4c46f411982320842104c697043103fe4e4837107ba1b5203ec07d042a1c2401d80ff0c5230bc10481ab0b5e11fc51c8c45157221cc163801700320024195823f092a0fe41fa84bb16522b1c277423f842a1c2401d80ff0c5230bc0d5823d01fe0cac1c1841280fb08543c9821505d606ac15b8629047e1b841cf897d08a2005400e807c873f3ae411e801d056508fe10a86290c0e180c2288015188a16ca104c2151572003a0b1c163012e33fa103c3cd16f906365d785a31755058e0c68097047e081c15f81e503ce04e40b182390412088414586d90a0a35e211ccc13064e127c3074163940208e411d81630ead0e265838a9f173e2e6c5c18147005211cc577423f840e008c2984207812e189a0c6c0970c4e00ec208818d001e081c240823f0a0a293211fc411031a00ec007820714560ffc1ea836112ed06360c68097082227a401d8209982628a20c6c41104120b240c6820709ca0e7c00b89a0840f025c2a8418d8a52104404b86e1036e06346bc828c831b10440db8d4513f5025e16484cf0996104401d832f001e126404b85290a461f9423f846c812f133c01d832f001e126404b820f002a311204bc4cf099600ec197800f0932104404b85950bf227ec2a94097899e00ec197800f0932025c34786e0817f26343fa82a31111025e26784cb082200ec197800f040e1264134823f07120afc636836906ca02fc04b818d079d08fe26784ed057e08fc00b8c4488230b143a24203865e003a09cc2030271087e692821e87d7145466643bf9736087454f43bb8d1e32ca08dc14702350ec620a841087531424502439d868e1532039c07318dd0c866a5823880d31dac03442e38ed61322044c76b011101c63b5807085c31dac62042b58ed61c0a147c76b0ec109de3b585d684df1dac6c1424b8ed634ea10fc76b0ce906963b581a484331dac3a8419f8ed61c4a0cec76b0e1d064643e8657066e028c4de416f96c22dc41318afe82cf073c0c88977036601cc443410f8c42059a070c39d0421035e3b483eb07610356162884281a7061416740b788f6274c60a86c708aa1c5a058c9e5072501e64bb828c80e701e4039821881230cac19780d30666003a001c4e90122223445b83bf012201fc147800311a6208c4a7829f021e13ec35d86b90d7a199435286870e5602c449d851b1d22281c4a680b707ea251205bc4a700fe208c14f826f016e17ec2c888f71a06086c67140b781aa02dc0518752816f151c12540b180fe208c14f810f0d721a1c4a784fb01aa020466c83810a660c7c190833701ae21640cf80a3016202dc125822904ed035e03f8823053e043c35f86b5129e10242fa89468007000c0ce89a900aa08f2001c0d70006087c0ce83bf012222dc147861f05a201fc15a88d31046251414f810f0d6e105c47b85890752251c070893b0a361c3c2dd82c102dd038616080e0856b0fd40ce40d7833a0fd40ce805501ae26a411e40d7877e024406b807f05c2020455c833519262aa206bc28f056a0efc03f826f033a0b8474286bb0dee0b8c22f84a701ae0b9e29988d281af035c1c18311128a340420b88f685c7035c310859f0b9a020428c8539055a0e0c2fa8347063e11d41dd84c5061a2acc5f08bdd05ce2f4a15ac3bf01220a3c03f826f033a0b8474286bd0e5618842cf85cd0102150c2a082b50a32129c06b82ad07060c7c1718475068e0eec289830d156a2f7c5f18bd505cf00ac2ad42e38f7a188404085c108922aa2170c29f10450ad613785430a3624ea10fc0811ad1067603f83bf0122006c45b828f0b9a0b843a4826f05ce1aec39d86bd0e56253425686830c3e06742e485f10b02160c29f84f909ee1e345fd81dd043d0a3e00d894a84df072c41140918d3a0efc46985f301020242123c51f16d50246321809103fa34b405182e100fe1f6c45b84d705c609bc35c82cf0d0e091c27f426f81460b8c35c84190d0e0ad4123c229048d024661980a305c201fc3ed80d504de0a3c1148385020e0b8c35c8091116d135e37e8822877f247c61a88d282eb0a5461d8174877b1f2c1df8b09077a2c42260cbc717861d545df442b88561f8c3ce43bf8f960efc1e58ba287a72c442d18b0c801300241e944bb80121a6a259c0090a05128600484e088eb00243d24461801225ca08cc009023111760048a3e830b00240c244498012112222cc0091355)) (q (ReplayFast.packedGroup 6 0x253c6b88d1704521afc33785b90d721ccc372861f039a167c0bb8421087a21346be8c8318be1d6420080a709ea364c6c4808b0e620dbc1a286d10939022e4a5861f05a21f243c5878d011505de4a587c90312247c0da8911023e0b3c42c8177129d022e369893b0a36195c06488e9033a022c2af837482ef334435b86a91ae216e435c87330d7e19bc30f81cd02ee21346418c5f0eb22dac0538d9282ef09740f18e9d111a0a7c1498823191a23da08fc189123e252c0da89110f9221640ad861f059622dc0bb86db0cae108449d811f1d4e13cc0e08cdd05cd047e4a585b5023e1a846a888d2836b062415f81b50582253a0dac859123e252c4ef86b90d0e0af445b84fb02ee09320c4c1b511a60b0c0c488b6836b3abc42c894b058e253c16181b5056e24420dac15b0b72081a0c4ceaf02ee21643e48709104606244a582c7129e164c4a381b519ae24ea103c7c91a8222da0e9c24b0d6d074621181990ece1db46b3883b0bb5037e06f86c2837b109405487cc8313099452a40538b7e16f425f897c808f011c1058053070505b6315816c8303016c31585550fe632ac11c8e64800b00c43308005079a07e45af4135900e06646b3861519961db2079c7d907921f5204dc30b013503c60e583e517f903765e28aa2817702a411540b982b616e417040b3891e123459a403d89d203740408515007a0c2c1f9833501e21a741ad80bb017202cc07982cf0302215404f8135143906060408181134e0a220c0c0f101e600f41fc801b020f18b41f9818881e71a740de803c81e30374040803d06160cd41f9801b058e03ca01ec0dd010203c400d869d06c20cd405980b906b62c541cc84831c7a158c1f58227007a0742078c0f10a0e144c06e827281e7358c61640dd81ba0154079823d0c021162079c0dd03a603c602a807f09660ffa06ec4e909be006c6b1808108fa153c11e8c4907d61a7405980b906c202ec1b187fd055a0e6425384f3065603741678cd3020e03c407983f303661a644ce859c81e301fc051801b07fe304c1f48e0b01e20e3430f891e820f006c27487fd0d3a0d8c05d847d09be02e4059854f047a0fac19580dd0c5a1172078c0a300fe006c0788e0b071a041c0c081c3104506062fe80030a3a0b944928181123903c603f801b0d6617f41c6885101e20b9206ec01b1ac6145403f81d91bea29142fc833b0eae084c06e40f38036153c040851501e628ca0f6c1ed14d104de12e802509c6120c28b402584ba0df430385fb03760dfc06d825d004a1794166834306cd0096240835306fe0df42a680db0c0e17ec185830f01be009409b820707fe0cbc2d9420786fe06ac19889948377120c22e41899ac60e64241859d08b9060e55c800f0df619f462240c185860974326830b03060cdc1b28883107a10b40608892830709743268537061612dc441883d0136224c0b082cb113105864ef81830811030618586dd06ca028c21b86a31131026e216831480e72afc56d83cd1599013e5d68207161900ce019888301061844019888302c2106c0394033842a0ff40b081cf00fe026c40f813111020e94019840506660544027829b065a1d5c1078cd91af21db41c4409b818208540b0809b10e62db204dc21507fa24c40b084a7095a24bc04d8551080a2a5a04dc05f01350306060816187f6247c15f82cd121224cc0b0898f125a19fc0c486b50e9606e61fb8926831316e43a6810507fa24c20b0c3fd031210841668933057e24242dc82c9115e0fec48f8931020a1d343a386b50d5210cc496815f080e1d2c6888391124e233c0b08133089a110401a8c6e811f023c33c80990f2206ea011c30b065e111c2a8850d06ba2ae431384850372008c3158eb11afe05b41ff898b17520e9c28f41b9888e2c441978551090a0c2c3138ab906ba1414416804b042a0d4c198841d133e14340dc8029028e112457b8aeb15da0e846d441b986622af41ea81b902ce2cc428f4449842a14dc0748147071f01b432286eb071d107620e8ae8888f0cbc67f441d89822ab21d1c3a3044d102e1a48368879f2a145448a81089229ea1cfc21d112d0e5e30487071b95064e52b810304fe0f3a0c2c10304fe0e7a025c1850fda00dc00d85511a261e042aa80450c46276402580951465012e3f68551008a31f410a823b032600dc29b80b50eae012c0b18aff16c22db40188937104e12345908d9b16c5012e3f68551003600dc63e8045016a0d6c025411d96fa2c045c08b23023a2d42025c41b08d601cc025832d133d064e3f68e50830b1fb472885291c72149430185fb0c0e1fb401b801b1c0211cc1b1859718fa0d6c20e850d030a03345198d7f185e06a41468397044e0cb406eca7301ba111a0c2c47306c6382c0b981850816058c57f819316c1061605a85290a4e006c20d818500961842239c7ed0aa10a1601583068437086c142414588e60512052c61f0149034623f80d089db207431f40af848a02ba0a5c621029512ce28984b2873704c41cd44eb8a5215ca273ce93159513864ef8d210cd1136e3cb815084070ccc10144d785d2333c05244c985d2333c27544bb8852350a0e0c62113ca0702207ce0b081e1da224fc32d044d12765b28da31671117e23d824513c201c45a344518c3a186c458438393d212741c1413b82761faa1dfc5ff022a1d9a1c4cb0708a2) (q (ReplayFast.packedGroup 6 0x2df405f876e831b0204721807f0036225414b842f10d2225c0c684fb017d0a5e03f8a7880ef0204721807f003603941138151051201dc55c859910f21d9427d821a849302044398323065e085411d824908f609641198a8b04f70bec54a425995f20bec58f423381ca0104119889f0dad092604080e516a22a645918b01020623cc34f8a56847702045d78aa7165e08cc5c04235807a08d4197821881130f345b78b4f01122a5a11ac1d9007a020411a869d04b6001c57f8e4316de2dc45a78b6d01a60784081855d05520d5413d8b6505e613641af8ea108ad08d601e821995fe2dbc58b808116e22d3c54b808916c1076601e808103b20f7434e420b95ce14ec57241fd90d221bc20b859883a314ec41341bd96c22db45908b6f0a760c0206dc023007a036a061c1471495004600880871836030a0d8c0230096299a0d4c8c1054222ba0d3cb5d1592091459b419d8c4626fa0c0c02319e105ee0118cf1007505b61e6808882d305a467080cc82cf0be41b441638046308a079c0f314da16c209ec33301ff008c2a840f98046120c12e8d3081bf0974011837308fa082c26940a18b72176203dc03d0046036c1c440798362139436c405983ca1d5a028c4050669008e28885050a16008c26785490a96080c25c84ed099e31146438017138603e415983ba8047008c28885050a161e0402580511d3e060c0f7800f066a286400a8bef142605b406f40518a22012c011850d003601441fd83fd07ee35fc7448083066a324c02c809f06ae0d140b3851f0fa601e4705829680f30f1c3e440598a0a142c5274051847614442858059027a0a2c028405980461414285833501fe0162028c2150a22012c11d80230a1614dc19682b1027a014426681630c56344c61782b7034e06ac72c85cb131601e41d5807b01420d5c705811d02f62b5c4ab8ace82f70ed44ab88271649058e10a801b0a6e172c03c8163085621220b6c16d047101e65b18b6d12ae2d82011c32f0c4e01e4198802280f3144455c402380b20d841ae816706160d4c00d802280b3133c288804b00b20d741ab80df06690166288804b099e089c3c0823b0a1a006c02c8163057e01e4391817b066a09646598d9a82f71c041a9830b19c21e645b540598a1a05ec28882cf0036076c0f2804b099e089c3c0823b0a0a142c0c083290946016c06f846d0fe21a642b487af04d208d402c4181866a0d4c185802380460e220bdc4cf044e006c1c48181066a0d4c185802282db0d241ab816d035205ec62e8795094905ee282850b001e128c23681e50dbd05b6282850b14a103fe195899a81bf0cac282850b001e128c02d80df07e60c9c04f85350635037e282850b001e128c02d83ff07de0b7c1ff832b139a003c00d80df03fa1f4429887010b8e1f2206fc00f1826366a011c32901b60cbc12e86270902100c55c833101be008c15b8d7f1d6205b43e88e591452262c1d3851f174a2e445c38b4101fe2a82011c0db06520974011832f0c4e100c198836101be0b3c669851f02f62aec5438aab0b463194460417b81b60ca4240825d0a0a2ae41978627080620b410a836102f614c40a080db04ba2ae41978403042a0cc41b085370fa60e3a0bdcbbd17821d5457140df8a1a036e185832f01b6037c283835d04ba120414d81bd1ace201c28c84f3059a0b1c160882d0bfe1db46ca821908ca0ba466586b70d7202a43438a0b0f7e1f0c1248aff0b0e05ec0ce82ab176106f61a983290049036e18780df0a0e09741a9848106622ae40de83810a5e1a0406d846d036606ac36f83a2837b037c283825d05361204198835d06a60ca46b3825d100e1b4c28384f309660b3416382c1105a28a42ff876d1b2a11944438ccb197606f438240df81be0d841ae825d090238f41a9880506161b4c0cc85ff085209741b0835d09020e642a7835303a2359c41d8ba883a31b4c55c821506620fd41fe8a2306520efc1e2879f05ca2c6a06fc48104ba0e642a78e3d061e0c2c1b0835d06a613cc6708ab901be1b4c0b382c503a20ef41fa83ae85cb1d5458e41bd837a17fa170c2151a310abe15786310d8a1c546278b8b1b1a2eaa157c2af189e1b1c31a82e11656363459242e18dfe37cc5c442af97161bfc596429b8906162c1c9851681632d8419a83fd053600ec1578243099a2dcc5be803b042a0e2417080b116fd0b861d4827f16a102c60f38b73071202c412985171676138c5358b74855f2df419a83fd053607c4040803b071213340f381e3100e22fc711853b06fa16345bf84e308950a6e1fe8335050e2c8a138c15b034909962c3819e849728ac6ab83b284572c3c5458e6f1601084e1098b6e825701fc095810884372eac5528b2d04362dfa0d0c61f199504ae03f81a109f604aa109cbab043a2a92107c61f08a222ca105c497092a11646b1420790ea17620e0c32b01dd06d6397827082bf057c25b419b839a1eda0bbc0990685057e3b382a51acd025e24c84cf0dea025c02b411f823e0b34045411f811606d4488894b0312247c3e4894f0d5e1afc37283fd1046047c0cd815f128e20040bb8e2913ba0cdc43e893a82ef170c4be84bf0c1a223208fc1b51222253c0c4808b0b72247c3e486af0d6e1aa4157822912960b2445b820709f6234c3338cb11275022e42c81b51222062448f894b0f92334435b86a9023e) (ReplayFast.packedGroup 6 0xfcc0128009002a0fec0e48023003218b412e830b0732358c27980510712022409a848304a606ec051854f0b3a129409c84390fe101460288023125d0146012802300a20a6c1c44051804a00241fd8019004601441c4808984320a8c14b40518032008c052802500120fec0e4862d04ba0c2c1dc84f316c23a1417786bb0e76120c12981bb0a2e2ce42bf84d50712077c10c8199026a159c2d385ab0d8a15b44174025804a002400a83fb0392008c00c862d04ba0e646b184f3026e0c741888051090607940dd81ed017a1ed42bf859d018a06cc0db8d57021a07c41c88b27100a028c044824d118222e40a788af01e21fea044c6890d0a1a2c37b868d0d7a0f7c26b8929052a2332028c023003218b412e86070375009600a825d0012006401283770046041a012c02304a500661fc8008802b002400a802307f206bc21a80de802b097400483f9157231f41f9801902a20094252800904ba3a7c1fd8e9b002a31f455c802307121fdc07c89c102bd00961ab859b00a1006612e800907f2008c1fd8c7d1572120c44a889709ce0e24028823b063e006422285e506ae26d40f683810366171421c842110d606340548088803331f444b84e7157203e425285cd058e07f416682c701e602a413d40098712097401280231ac6006423e832b066600243fe8c491b8204dc10c8215055a2e345538b95168a1d545358adb06462cba00cc25d004a01ec04f805101620c74045802307321da41d980191d3502c603d809f00a2022c011823b021e054204fc48301160974012807b0046145c6e0809f09c6089c196813714e606640c3856f043202c41e68006813f01ec04f825104420cd2128c08b00f6043e3c78768813f097401180251c7a37046b18137063a0944658832d035606dc0718e7f085e0ffa045c25d004a01ec011839901160cb4195838904da0c742418251017a06ac0878227013e047c73f83fe821f09b426d888c811700941c48023026e09b2012c25d004613cc16682b300f6179416d8389021e07140548e0b1296022c136894d05a63364077802511a60d6c28e82fd09ce244425382bb1d1e247a169c02300f617941c482db0566043c0548e0b12960b34045894d0c3609b40e284f3063a0ffc0678ccb123d043e169810e85b70b3442c82d38bca01ec70542b38bca01ec12e8e0b116d094601185171c7a294a049c093049102ee01184f312b6218446c819301762452123c023032508462998e64841b0cb466c40e184a22c3202bccd90475007e16e8afe803b0cbc199800f099e12e41fb82b31826084400e8023041a1df450d801f00ae0fcc19584c301221bc427583f101c20d2c1a7836508c20a42070c1db01c20ec421e824685670cbc199800f07ee12e426783f51826008c106877d0a61024607f84cf01210946128838880db073407b4003800601b2008c003002105a600181688563000c1df419b8006066a0bbc00302ed057e001815e8313000c0c44135800604d208fc003023d022e001808a804b000c0124137800604da060c003018109ae001826a855b000c41d41c980060722155c0030f750a6e001876c852f000c3b34289800611a2066c003019909ee00182da8333000c0cc4271800617fa136c0030da5096600188c48493000c1a142418006223a11dc003096d025600180948473000c23242358006201a119c0031c41086e00187a88433000c6b341db8006076a109c0030f4507ee00187ac83b3000c3db41bd80061f0a0d1c0030f71065e00187a68327000c3e7418d80061eca095c0030f7d043e00187c881f7000c3d040f780061eaa072c0030f89034e15e887e817f07ac0688a4c816b0bb41084089908220dc0d1883881030b4c138407f8046065a00dc2cb003501de0ae890e80370b3400d807706be033403f84cf01021b9c31b4081866601fe72780778046065c610406d816a076c1d24055853e3282029cbab175a174c5d2403d96fa07ec591400795f22c340fd8afc800701dc01e808101ee001c12d85cd00fe000c57f8b4f16e215741318b6115720d7c0878a26800700f4036808101ee096c00382c7011201dc03f80e500062ae43a2876502960d6404f8151017e086a001c03d00da020407b825b000e0b1c02a8089058201fc0f3822700a6106429886211116000a044c08101ee21cc191832f042a034a03bc03d010203dc003825b00da0b0403b8c3d042a0224191832f01a7086411d80bf161e2d74136894116fd02fe11d808108ee02fc5808af904662a2a05fc08101ca02fc54c8b2303262d4205fc23b08ee020412c823304f5022604080f700ee30f410a83d901ca02fc57f8b6d16e22a5c044802919aa2d841948b62817f0b1c03f83f50a61014e03f8d9900a614c203bc08101ee0b1c1c4807f08b611fc0f384850e1a13fc3c980770b1e1d1203bc151162e06f2029c053021e2b44139406d800e00f4040807f01ee390c12d8055085e0a346098289138a0c8c1ac82ad1459001e04080f7007a076411a825b000e020472180d30552092407d8d2d00fe039403b80bf042a079c036812b0bd204e4528842f182609044428239145101b65878aa516ba2ebc136810311e61a7c036400381020cd41fc83f51b36027c13083591c16000a05fc0811c862ae40c68213017e10bc4b540bf871201fc00d843b10d214ec27d8b0d175a)))) (q (q (ReplayFast.packedGroup 6 0x3c05f40fb801e0ac207cc00f031103de007894a81e3003c08f40eb801e225206fc00f117d036e00784c881a3003c26b40c3801e0342057c00f053502b60078296813f003c1384097801e09b204ac00f04750246007823480ff003c21a407b801e3652029c00f0431012e00782128087003c4974039801e2362016c00f12c1008e29d8012803b00741c480db0026219429d833100462a9c5b8821d06522e341cb8b1080470c2c1c4801d01b6004c194833110ca008c57f83d315162c0c0a287150e3218c43938afd13921574582857506a21042011c00f01b6004c29d894b06520cc41e5802316c62e1c54d85a3043a051c1af8317159e1c6c074878280470cc406d80130a76123401180df1542168c1a8835f095e2a7453f871506e23792011c331090a00e406d80130052008c10a821d03de2dac121825b06a22b2c0bf8b64804700a406d80130a760e5c70d8c6106be2daa00ec3291712007403d833115460e24011805306be0d4456b87551725008e1c4833115462db41948b89008600740118ad70eba1d547608b930c8e19141a8865d0c9e2e945d68b0d07961d7a011c07b002621941988aa3175a0d7c5d28b0d0796051c014825f16b500761988aa30072121410a81ef04b62b5c013824300f6004c00e805306a20e243ae8b930652302c1b88b88803b01ec009886506622a8c5b68b0d028e00e4242821503de096c56b8027048605445d6824f16b61f9c5a181e104be2e2428080af015a0bc4021802c8037003c0f1843a8027003c587801b154a2dbc0a38013043a085c5d58b2d01a20fe41fe832f113e208a009cb6f002600740098b0f00362a940a3802906522e2c6d4864b0e3a05145d74013961e006c552814700522dfc00986cf0c9601ac00680c3175d00761978baa80370cc45bf8b0f06662eac5d78c110d8e18d400d803b04422dbc3028b2c803705044a08b5c80272dfc5878c11175d003e07f832f001e0ccc308802300360da425c84c30122004c0b18cb30522226c63f4013813e080c0c081c6801f006c011807f0dba024418587df1ba2060400e84cb0f2a0db4189800f0772004c199820307a22a5c57f804b101a0ce40d88c87059e0c0c13e82a90d8a03f42638d8108be2eca03fc01d0302132c25c80130406076c075834d058203dc08c401d8302003c04a83330305003e161802300360cbc1b48091003a003c3ef8dd1048605ec388400f89960604075862300fe143c01d8181001e0d34374401d899606043ca401381fe0cbc07f813d001e03c400d82cd00460db400e809718de004a07bc023033903c604884cb1c39038e09480b8803704f42cb801a8097210c43588c3115e23040ca86bb0d72076439d873300c6081c3fd83fb116d006e02583fb0035012e071804b03020b0c3ca40e380462dbc0718b6108f22a5c07f801b0772060429b84c3050a1b24390804b187e090c30540e38616006e00d80e301fe03ae00e83fe81c7060407180eb001e03fc04f81c681d70cbc72840e38c2232cc12a804a8067205c0198852805b00b438f40df86622a5a06cc52b09e1031653182d9079a1bb205ec389058e0ff416682cb05820fd41fc80090b2e031445f88b701be00ec05e842110d603643fd8055115d037e3108009058e0b2c2cb89bf117e0b3442182c10fd202f421080eb0c3e1fec0848e12818b0b0416682c707fa0fe400480c5023e02f4210819301b3039407b80fb037a334408a8c84818b0fe408f83fd058e072416082cd07ea002431080bd08420314427885d10a6218466786bf137e1ad43a5885e818b02a406284c5065e13443e08072818b02a4711800907f20fd405e82cd07fa03143b4832906a20df41af82b1157d03167118621137e11d205ec6210bce26a40a540bb8f0e068a058c08314b9029629b820e80f3116c03c409f80461bc204ac0230ef9023e004817080e311dc038408b80122552044c3b9081d01e6233839c80db0b541324059838a0762028c1dd047d006611c8018808b08741e7402589a209ca00cc06d04d5005646188a70ff6185c3a7400980120c2c12e8009002a009416685cd00460fec2f085e50bba0fcc1eb839100a2028c1ad804505120924066803702d202541638003076e07240ed8121027e15642b282ff0516023c1118287062200640b78009077201e402c40198032097401184f31182093434486f707c224ac0d0895880f300241fd81c9004a008c2f283d707220fcc12e84f31b2a0f4c0a387fb0f62093466585a10d1232b440a405995322a9c13c8aa280a3002400a8019004a008c1fd85e50bba17842418367058e07942528531140228dc03c805906921282012c0150012097401183990616009416283f300a2120c0f285170a9e138c1b3828902d2354a028c02304a6009400c8009002a0fec011825d056e10b41ab8363058a0e240288297046a09c40cc821906160224045832b190e29cc14e82ab11c616e406c812b01763504464408b802a002412e830b07f600941c482c500a20d8c1ab801900460224241851709aa09c414b8199043208d41dc84e70152091c0458b6116da2ce45b882ef0ace23fc25481df0ad631a2045c29d025502260f284830ff20a3403c83ed04460a1c19a405180460e646b181370656127c241825303ca38f40f680bd19621ed404980e303662c9c40240258012) (q (ReplayFast.packedGroup 6 0x8c5be400b871200ec1fd888d080a0cc419980eb002614ec0274007881a36b432c846702f1001607d80968007025c1c4400180b6000412189ed15fe2dc458b8b6108f60bbc0188c110d8a1b3c36580fd0da219843938003014600dc0088b4f03c225042ae81030bd636046ee812302e6070c0ad817704822d9459c849d09ba0d040658427043d000e000805b16c22b2c0008b7115fe27b45a780090026091403840018012090c009800300b600041128389000a05040aa815307f61ec41d2853b0492126c07b400580be00ec1438215000a003400383cd001600c4017400d962200c400b400b85f6001a002cb81007a2d42000c05b0002059400080030026090c0068147005600140c7835904920e245828087189e1b14005802106562c0a006c089151500160a3802b16222bf41ed8b0a8003000c02d800f002600145c08b51153211dc01480011c1608145bd40018006016c0078005153200a45a881030486063c1ac824916ea021c179805116460c8c3d8821d00010016001805b001e004c00287b1000208740444005848600c423c83050d9e00140b98249010e0bbc4398323042a00341e68111154e0144597400f806e004c1218a8b16022c4457e802b05de11e40f0855d06122c2c0c7835904b20334124838910ae2c140438c4f0d8a1b44010870b067e2c0c243836f065639a4056400d88f2206c006810305ee2a52001c025065e000c01280c3001e007c2e5808b0b5a000c0618013004e030c1958df1028e1752013c147159a2d4459181850082190432d8065015207e2012c00f003e000c00982430132007443280450b960ee4027876900e60314045821d004a089c0138b810b462bbc5b9878f06420b0415f808e804f012c1824025843a225c2d18b81009624f2007c00f003e090c112803500d6020c0f7400f803e090c22d847f090a009c035808302aa054c1968389004a0274042845300ee003a013c01f08fe0264242846f000601140278073004e2e04553893d043a012e367809303a9009e24283cd0b462a640f3839e803f014c025801300ce2c3400f8027016a2c42033ca8b0006030c033404b8006014c02580c31516019e14c8af900822a2c055832f0455012e009801d00960504432805316022c34545821d01560752029c00304860894196838905b20f4c0294045804e022404c802700260074406806715ae2b6c022841480cf276c36780050152019a013c01310ca007454c8b7d159a2e0401385a316a2362439a865f1602051c6ea40998282051c02d806b01172a64044ca9505f62a9a035c05b0b96004c01d8221009608541c4811d002e0bec017c41516b5005e5d681d1165d000e00b83fd0005005e1fe859f0026090c044801717022dc456d802f162201ac5538225065a00ec1438bad01660b82035c1470f8e01aa044c24306622ae400e82230709005e2cf8013002e2d845a88b010b96040c044804b0132047439a82870cbe046c54c408996022d8412182251532051c03588130711005e2cf80130486027c11280b507820f3470583b9048613441fa8c4501122c240128017047a14b404540b588ee026439a86cd13b60c1c0158a7e813311dc04c409f88ee167c0258dd70d961c9c04ccd89089e15e427d85d301ee0f445ac405381de014a03bc15104d20212025c09909e6090c3b480c500ee012c1e68a8b09e60a441c480e101560dbc4bf404b89e61da4062824300ee013c5808a990712204c5b0853b028e012a003ca8b050e001c57f409996e22b6c5c084f30dda2194001824316221da403b8aa7028e1cf403586cf012702a40024077865a03bc148406b832e13ec025400380b60024001806b0486009416089f880d7000c00482cd048605dc1b2405b865e0072012c2d9034e298c52d82fb0dd9000e012835f04860b3421b8289014610c41c484210012004c12482c70582000c06b885901ee247c29e884d00ee348a012c437084200242f1802507120b3412182c70582016c190809702ce027c057810b15720074268805280b7296c16c86ed034e051c17d87630662298a012c5df071200242e68243015a0b1c1608321034e296c16c86ed0aba098c5318351061a0c3c55c80d902760094298405783a6333a005c05b0712002c1af8359066a00040a889e90b361e5c45583e700ad002e02d8ab900b6002419a800b06c9016e10a8000801702640008151006e05dc02d84a313d202d415f8d4b064d0006004801d0026096c0058389066a016c07f800116c22a645808029028e2e042d182f50e5a2de438d871d0f1e197c32486a700d60a9c006827d022e08440b980928003004c06e80ff00022a5c5b88aff016f05b45a7400188e202dc4ea802b0d8a1b3c36389370b5203f4330863508aa122c24483170c2a168c00f814705ee0014000800d085209dc39b40b795162a9c01885a3079a02da07fcaa316fa2db45868479028e03fa06ec0130712013406e80e10a76051c5be847901ff0bdc0068a4b1759002e1c4822701d6002c55c80ff18fa004c02680dd01c214ec0a38b7d1656013c6bb40ff844e002c55c80eb07120024009853b16fa11e407f400b844e03ac1c4825b003a002c29d825d0025002e12180eb16fa097400540ff95462b5c3948b2a8017004c23c83890a76037456b875d00160e2a02bc769012d003e0078056817f) (ReplayFast.packedGroup 6 0x4437803d858600c201cc03100720b0c00081fa8073000443587ef046600c40758389012a03044468115007a009401f80c7007100fe0ad82b910fd00f615c8cb110fe08a425d403981d60e24060888d0fde08cc16b851d0cd219ac346863d04ce049c09481f110ee28ac4484035818e147416b8617006a03b432986550d1a1aa4137863d0e66099c0928038806b031c28e82d70c2e018401a86950d621d34034826700731d6414040358cde06940a18c8280631fbc0148001005603ac01a889910d620f401c88970e8600c4446403980561fbc01a8899005220f4000886b057a21fc0ad84e107f203c201ac001059221aa015c001059621aa00fc007003a0cd2005c007042a000400584d101861c040f180911a9a00d40a0832509f9002e0f18215000200240b980df012200e4015800b02820fec00b801f0576352a005c0df00121fec27e81e703ca002c45b811501c1002e02e830b0dba0cd4205800a8057002400080df007202440e2817307ea0fe41fe88b70ff6045405e81e51c46230c32887bd0f6a007c01280c7007a1a5400080df0c2e22e40e280250a3a315414a822903e2355c450827f005638dc2da816b114d00f645c812901020adc4534039952e03a4105403796e22d3c57f8007087e007454b816d16c100ce00b82c9006a00a400b8033031a03ac30f88971d321ae4399889907f6189444686e301a500ce1658017800221ac1fe83fb006a005c000808300660b344218025006e00940008017059a00e400c81d9115e2304063803d007e01042bf82c10316015c45340418002230445781d9002e02941668019004a14742d284a7001e07c4248868d0d6e036a01fc0190e821b0406d403d98f622dc2d1803b065e1da4111824a80770074027403987ee076445788c1116e22e42c28413094e007458b403783b2031c45788c1037e22840ba85871a5e104a019c035000200dc041803902e60ff40e78e7f07f600cc0df819b1186230445088b70ade1ce201cc001118600d400088af0002210c0128017006e0fec45b89df0d6e1a34041851d07fa076446084911a5e00e201ac2c3006a00de000886a806b008406782c3006900861618021006b00043fd40218e120b0c00b82b7004a0b0c28e808307ee00840988c6f07f6000432888b71186230445388b90ade185c0ac402187ee008400088a6804300d401b803b1142241473880208077031c2dc86170a3a0b5c00088c10ee21dcc45c8e7100da0b8c37c86b50dca1a4c1fd829518aa22dc0fb81f5045e15bc15a8d0107c608b419e84ab072a12d41c38374806f00040ec40358002230a012c0250076233a012c001113a00d401f88db006e211c000889d13be1ae4399802511a60284020402587f600943ff40398c3e277c2b786bb0d721cec39985a50bde1762012c001113a009401ac2cb11b9009601f81cb00720b4401a88db03461de43bb82a302261aec35f86b70cca19bc3728037108e1d0c469803d11ae109c0ae81610d4605f404680a707e6009467188d4807b068c0048039013610b401e403f834600fc01bc2c9006d00fe000889d007e237401c861f1d321afc33781cd07f2234c423842907fa1ffc08a8c8300830af4465403f80020b2c44e403d8322234201ac215006a00ee16180378002227201ac035006e0fe446940378002227416480290072187c4388847006e1ffc05d829f029900de1fe8035805200e430f88710346236c0e684ad05422ff435d873b1d5a23541fb803b00aa1ffa018c0c10711001601a82c909a20b0c01483fd07f20e2401b8005015a00c404a403787f200d416482cb065e096c047403587fa0004268832f06560fe41c48091116e01e466c8b17097a1f942cc807d10d500c614f8afe802300441c4402f800200c4003802e80630b24434402b85aa16240cf402981ca00ac441802900c60ff440b4029800222bc0158037006203c41fe8817059624cc01a8115085208e401486630cda320c15e8908806f000445782c910a500d61fa892680630fe4015402f8002220416480f480570e2402180af005600bc40f81311a8a00c418681ed035606b2018c81f000222bc05780090262096c0f58369068e2942017c02b028200cc4988883095a02bc0178545124e16142e480af07020cdc66b892d000222bc39f86b508120b2c499402f81ca00ac4988883095a233c28e802f03e212441fb8691124e1cec2c285c8805f233c28e80e50056220c49884ad005e1244348873b00f63ab40dc402f9106054403f88cf0056000445781f311da04c405f402b81ca220c3ca881700c60032014c129022a0522013c38707110096073863d0286040401f402381be002457040218a3a0b5c30b85b90412336a00fccd90652023a007c007044d00360038a96801712c43ab4007801a000e0058215080a0cc4001825b06d1000e007800b042a00ec1fd83f70662000c3b480071c15003e005821500760ccc0a8820d0736011a006c00b042a10141988333000200ec1c483fb003e013c45b400b865a0cc4199800b001e088400080df0012003407080310042167c1c4809106de0aba010c389001e002c00080df0012004c29e801f065a0ccc5c4822116562b84041809111820dbc02487fb04fe0a0a006c3890002003406f401f8002008c06f40178002037a008c0090045003e0f1800a801b))) (q (ReplayFast.packedGroup 5 0x430b804700b20b5c063851d0042006401e85b9051e006c60980110b0a038a002c003058e0014000802c800b000c00082eb03560adc162804700b20fe400280f91c46002c01c82290046045425d801880470004009400b80060004002899900a2002c015401f8002005a00ec00100ad005602b8617004e008c00f85b90885003e1528a968017000c05e821500420fe40f2800b00063abc02780f9000600b40188047022a016402b82b7162200f400c80150b9e00d2005c0031d5e011c01d800b1c4601043da4003809a0cbc0078029000201540038389002e00ec00185b70e220a8400e404d801e00a4000805b0012015c02a805f00ba3a14026806f002d0176000805d00bf003c000801c80ab0ff4003800f000200ac009800f000200a402a802e8007000c0e040158006005202cc00300b1017600181a880b7000c0cd40578006037a028c00300f9013e0018650808f000c4214045800613f2020c003051100f6001818a8077000c048403780062ae2019c00318d900c60018772805f000c0ec402d8006230a013c0031151008e00188ba803f000c451401d800621aa00dc0031141006600188a6802f000c460401380061fea008c0031171003e0018013000200440a082150656005c00783888027000c00883fd0282085400b804f1d1201040048013000600040df80368023004400c800315fe0cbc00080df042a2dc45b08b17000e088c1958a9708f62c845b18df1108a304424986c50c62009c18c4019800600040a780050023000c0088001004500460018001029e000c00080df07f203c4008803a801f011c048400d800e17b2001c2c30006078c006800500fe090c12d81eb0186093c36c8005065e207c388400d8586003400781e3049e1f9c00f400d87fa003400c81e30f2900660a0801b001a078c014802f00660a840a881f100320b2c016401b801a0074007825d04b6095c00d81eb03d201440f182bd05920114015802901e609ec3ed82cb053e0a841e183ad0c3e33440ad8c13027620d428d80c90d6e20a419b8378803b00340f1802f07f6001c00c861100520af416580d10d721ccc01e8293054207ac127805718f62412007c00f0061003612e8013001a2bfc5b8801d016e2d82016c26100590086130802080670984019401784c2005a012c1b50049015e03a802480a709d4012405184620092027ca010049012e3ba80248093377c012404799b20092022ccb10049010e11b8024808307fc012403f8402009201cc6e1004900b601280d10d6e086c01c802c807b225c312888d1132290c08240398d1a0a52018c151005700f4015803100020352015c02b0072) (q (ReplayFast.packedGroup 3 0x18440298157110e00e4099812d025e00cc120846306d6107c1fd843c801b000c00e8001000a0b140238059056e310c30981d70e120b5c063851d000e00340ab8121026600540008059003239c405c400b8006000400280cf005a000c0008005188617e40058049058a011c15b85fb03ae001c05881e70c22014c0ab8039007e04cc114804308da226c1c880010032006c008837b1a2d002e0018005019e050401040058002001c002800b0056005c0098063001d002e0018001058e00b40018005058a0b1c15b801f0016012c011800300120cbc0618025048200cc1b44023800a00740008009008a2b82005c003003a) (ReplayFast.packedGroup 1 0x200bc0008003000a033c01680030016001415b8c430bf617dc16281d7019e00240068007006e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21288 : (runProg 6 (evenMask 217) (s21288,get4 s21288 0) p21288).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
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
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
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
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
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
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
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
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2513 := (m.upC 48 0 [49, 16] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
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
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2982 := (m.upC 57 0 [61, 49, 41] (by decide))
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
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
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
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3958 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4299 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4353 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4355 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4637 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5906 := (m.poolC false [27] [30, 46] 0 1 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6301 := (m.poolC false [20, 27] [30] 0 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6353 := (m.poolC false [23, 27] [30] 0 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6385 := (m.poolC false [23, 45] [30] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6393 := (m.poolC false [23, 53] [30] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [18, 34, 45] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [23, 24, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h48 h82 h88 h90 h94 h100 h102 h104 h108 h112
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u26 := (R u90 Z1288 90)
  have u89 := (R u94 (R u90 (R u82 Z1319 82) 90) 94)
  have u92 := (R u94 (R u90 (R u82 Z1325 82) 90) 94)
  have u74 := (R u94 (R u90 (R u82 Z1331 82) 90) 94)
  have u122 := (R u94 (R u90 (R u82 Z1332 82) 90) 94)
  have u30 := (R u94 Z1500 94)
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s21288 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4980,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z950,(R (R Z6371 u24 24) u88 88),Z950,Z950⟩,Z2295,(R u127 Z3253 127)⟩,⟨⟨(R u100 Z186 100),Z5261,(R u100 Z186 100),(R u100 Z186 100)⟩,⟨Z1356,(R Z6718 u89 89),Z1356,Z1356⟩,(R u113 Z2573 113),Z3506⟩,⟨⟨(R u1 Z408 1),(R (R Z5643 u48 48) u112 112),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R (R Z1733 u36 36) u38 38),(R (R (R Z7085 u24 24) u74 74) u88 88),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,(R Z2778 u38 38),Z3739⟩,⟨⟨(R Z696 u30 30),(R Z5984 u92 92),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨(R Z2027 u104 104),(R (R (R Z7530 u24 24) u88 88) u122 122),(R Z2027 u104 104),(R Z2027 u104 104)⟩,(R u63 Z3019 63),(R (R Z4540 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z5034,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u82 Z999 82),(R (R (R Z6399 u24 24) u88 88) u122 122),(R u82 Z999 82),(R u82 Z999 82)⟩,Z2348,(R u127 Z3291 127)⟩,⟨⟨Z244,(R (R Z5348 u48 48) u112 112),Z244,Z244⟩,⟨Z1412,(R (R Z6802 u24 24) u88 88),Z1412,Z1412⟩,(R u113 Z2635 113),Z3561⟩,⟨⟨Z512,Z5735,Z512,Z512⟩,⟨(R u100 Z1798 100),(R (R (R Z7308 u24 24) u88 88) u92 92),(R u100 Z1798 100),(R u100 Z1798 100)⟩,Z2829,Z3813⟩,⟨⟨(R u15 Z737 15),(R Z6076 u104 104),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z2115,(R (R Z7553 u24 24) u88 88),Z2115,Z2115⟩,Z3080,(R (R Z4747 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z5072,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1075 u81 81),Z6536,(R Z1075 u81 81),(R Z1075 u81 81)⟩,(R u63 (R u15 Z2417 15) 63),Z3351⟩,⟨⟨(R u102 Z293 102),(R (R Z5413 u48 48) u112 112),(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R u94 (R u90 Z1533 90) 94),(R Z6895 u74 74),(R u94 (R u90 Z1533 90) 94),(R u94 (R u90 Z1533 90) 94)⟩,(R u100 Z2683 100),Z3619⟩,⟨⟨Z565,(R (R Z5833 u48 48) u112 112),Z565,Z565⟩,⟨(R Z1896 u38 38),(R (R Z7407 u24 24) u88 88),(R Z1896 u38 38),(R Z1896 u38 38)⟩,(R Z2882 u24 24),Z3864⟩,⟨⟨(R u79 Z757 79),(R Z6159 u74 74),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z2144,(R Z7663 u92 92),Z2144,Z2144⟩,(R u127 Z3153 127),Z4836⟩⟩,⟨⟨⟨Z146,(R (R Z5187 u48 48) u112 112),Z146,Z146⟩,⟨Z1129,Z6623,Z1129,Z1129⟩,(R u113 Z2530 113),Z3420⟩,⟨⟨(R u79 Z346 79),Z5591,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1606,(R Z6976 u92 92),Z1606,Z1606⟩,(R u113 Z2731 113),Z3668⟩,⟨⟨(R u79 Z645 79),(R (R Z5869 u48 48) u112 112),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u102 Z1969 102),(R (R (R Z7502 u24 24) u88 88) u92 92),(R u102 Z1969 102),(R u102 Z1969 102)⟩,(R u49 Z2930 49),(R (R Z4036 u48 48) u112 112)⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z6301 u92 92),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z2211 u44 44),(R (R Z7831 u104 104) u122 122),(R Z2211 u44 44),(R Z2211 u44 44)⟩,(R u94 Z3218 94),Z4922⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z4989,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z961,(R (R (R Z6376 u24 24) u88 88) u104 104),Z961,Z961⟩,Z2319,(R u127 Z3258 127)⟩,⟨⟨(R u1 Z195 1),Z5267,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R (R Z1388 u89 89) u92 92),(R Z6730 u122 122),(R (R Z1388 u89 89) u92 92),(R (R Z1388 u89 89) u92 92)⟩,(R u49 Z2595 49),Z3530⟩,⟨⟨(R u65 Z447 65),(R (R Z5659 u48 48) u112 112),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1737 u38 38),(R (R (R Z7089 u24 24) u74 74) u88 88),(R Z1737 u38 38),(R Z1737 u38 38)⟩,Z2790,Z3763⟩,⟨⟨(R u94 Z707 94),Z5996,(R u94 Z707 94),(R u94 Z707 94)⟩,⟨(R (R (R Z2051 u36 36) u38 38) u48 48),(R (R Z7536 u24 24) u88 88),(R (R (R Z2051 u36 36) u38 38) u48 48),(R (R (R Z2051 u36 36) u38 38) u48 48)⟩,(R u63 Z3037 63),Z4637⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5045,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1023,(R Z6416 u89 89),Z1023,Z1023⟩,Z2367,(R u127 Z3297 127)⟩,⟨⟨Z261,Z5361,Z261,Z261⟩,⟨Z1447,(R (R Z6822 u92 92) u104 104),Z1447,Z1447⟩,Z2652,Z3589⟩,⟨⟨(R u15 Z519 15),Z5740,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u108 (R u100 Z1846 100) 108),(R (R Z7316 u24 24) u88 88),(R u108 (R u100 Z1846 100) 108),(R u108 (R u100 Z1846 100) 108)⟩,(R u127 Z2841 127),Z3826⟩,⟨⟨(R u79 Z743 79),Z6095,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z2122,(R (R (R Z7563 u24 24) u88 88) u122 122),Z2122,Z2122⟩,(R Z3095 u44 44),Z4761⟩⟩,⟨⟨⟨(R u1 Z104 1),Z5116,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R (R Z1098 u18 18) u24 24) u30 30),Z6548,(R (R (R Z1098 u18 18) u24 24) u30 30),(R (R (R Z1098 u18 18) u24 24) u30 30)⟩,(R u127 (R u79 Z2446 79) 127),Z3357⟩,⟨⟨(R u15 Z309 15),(R (R Z5439 u48 48) u112 112),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u94 (R u90 Z1543 90) 94),(R (R (R Z6946 u24 24) u88 88) u89 89),(R u94 (R u90 Z1543 90) 94),(R u94 (R u90 Z1543 90) 94)⟩,(R u100 Z2689 100),Z3635⟩,⟨⟨(R Z587 u44 44),Z5844,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R u102 Z1901 102),(R (R Z7416 u89 89) u104 104),(R u102 Z1901 102),(R u102 Z1901 102)⟩,Z2886,Z3874⟩,⟨⟨(R u15 Z763 15),(R (R Z6238 u24 24) u88 88),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2154,(R Z7674 u92 92),Z2154,Z2154⟩,(R u127 Z3165 127),(R (R Z4885 u48 48) u112 112)⟩⟩,⟨⟨⟨(R Z164 u36 36),Z5197,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1167,Z6663,Z1167,Z1167⟩,(R u113 Z2535 113),Z3439⟩,⟨⟨Z366,Z5600,Z366,Z366⟩,⟨(R (R Z1630 u24 24) u30 30),(R (R Z6981 u92 92) u122 122),(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,(R u113 Z2739 113),Z3690⟩,⟨⟨(R u79 Z657 79),Z5890,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R (R u102 Z1973 102) u104 104),(R (R (R Z7506 u24 24) u88 88) u92 92),(R (R u102 Z1973 102) u104 104),(R (R u102 Z1973 102) u104 104)⟩,(R (R Z2961 u89 89) u122 122),Z4116⟩,⟨⟨(R u90 (R u82 Z907 82) 90),(R Z6348 u122 122),(R u90 (R u82 Z907 82) 90),(R u90 (R u82 Z907 82) 90)⟩,(R u108 Z2218 108),(R u63 Z3233 63),Z4930⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z5000,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z967 u81 81),(R (R Z6390 u24 24) u88 88),(R Z967 u81 81),(R Z967 u81 81)⟩,Z2328,(R u127 Z3263 127)⟩,⟨⟨(R u1 Z213 1),(R (R Z5299 u48 48) u112 112),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z1393 u89 89),(R (R Z6765 u24 24) u88 88),(R Z1393 u89 89),(R Z1393 u89 89)⟩,(R u49 Z2609 49),Z3539⟩,⟨⟨Z466,(R (R Z5689 u48 48) u112 112),Z466,Z466⟩,⟨Z1765,(R (R (R (R Z7094 u24 24) u74 74) u88 88) u122 122),Z1765,Z1765⟩,(R u102 Z2795 102),Z3773⟩,⟨⟨(R Z719 u74 74),(R Z6028 u122 122),(R Z719 u74 74),(R Z719 u74 74)⟩,⟨Z2083,(R (R Z7542 u24 24) u88 88),Z2083,Z2083⟩,(R u127 Z3051 127),(R (R Z4680 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5053 u48 48) u112 112),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1052,(R Z6456 u92 92),Z1052,Z1052⟩,(R u102 Z2382 102),Z3318⟩,⟨⟨Z275,Z5370,Z275,Z275⟩,⟨(R u94 Z1481 94),(R Z6862 u122 122),(R u94 Z1481 94),(R u94 Z1481 94)⟩,(R Z2670 u36 36),Z3595⟩,⟨⟨(R u79 Z544 79),(R (R Z5748 u48 48) u112 112),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u108 (R u100 Z1859 100) 108),(R (R Z7336 u92 92) u104 104),(R u108 (R u100 Z1859 100) 108),(R u108 (R u100 Z1859 100) 108)⟩,(R u127 Z2850 127),Z3842⟩,⟨⟨(R u79 Z747 79),(R (R (R Z6116 u24 24) u74 74) u88 88),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z2131,(R (R Z7574 u89 89) u92 92),Z2131,Z2131⟩,(R u108 Z3114 108),Z4773⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5141,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u82 Z1108 82),(R Z6568 u122 122),(R u82 Z1108 82),(R u82 Z1108 82)⟩,(R u49 Z2513 49),Z3380⟩,⟨⟨(R u79 Z328 79),(R (R Z5484 u48 48) u112 112),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z6951 u24 24) u88 88),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,(R u100 Z2693 100),Z3642⟩,⟨⟨(R Z591 u44 44),Z5851,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R u102 Z1955 102),(R (R (R Z7491 u24 24) u88 88) u89 89),(R u102 Z1955 102),(R u102 Z1955 102)⟩,(R (R Z2908 u88 88) u104 104),Z3880⟩,⟨⟨(R u79 Z786 79),Z6256,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u108 Z2163 108),(R (R Z7687 u92 92) u122 122),(R u108 Z2163 108),(R u108 Z2163 108)⟩,Z3188,(R (R Z4899 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u100 Z174 100),(R (R Z5218 u48 48) u112 112),(R u100 Z174 100),(R u100 Z174 100)⟩,⟨(R Z1177 u88 88),Z6691,(R Z1177 u88 88),(R Z1177 u88 88)⟩,(R u49 Z2542 49),Z3458⟩,⟨⟨Z390,Z5607,Z390,Z390⟩,⟨(R u49 (R u1 Z1675 1) 49),Z7023,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,Z2750,Z3703⟩,⟨⟨Z669,Z5955,Z669,Z669⟩,⟨Z1978,(R (R (R (R Z7511 u24 24) u88 88) u92 92) u122 122),Z1978,Z1978⟩,Z2982,(R (R Z4297 u48 48) u112 112)⟩,⟨⟨Z917,(R (R (R Z6356 u24 24) u88 88) u92 92),Z917,Z917⟩,Z2241,(R u63 Z3241 63),Z4934⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5009,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z979,(R (R Z6394 u24 24) u88 88),Z979,Z979⟩,Z2343,(R u63 Z3268 63)⟩,⟨⟨(R u65 Z227 65),(R (R Z5309 u48 48) u112 112),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1402,(R (R Z6796 u24 24) u88 88),Z1402,Z1402⟩,(R u113 Z2624 113),Z3553⟩,⟨⟨(R Z482 u26 26),(R (R Z5728 u48 48) u112 112),(R Z482 u26 26),(R Z482 u26 26)⟩,⟨(R Z1788 u36 36),(R (R (R Z7117 u74 74) u92 92) u122 122),(R Z1788 u36 36),(R Z1788 u36 36)⟩,Z2806,Z3797⟩,⟨⟨(R u15 Z730 15),(R (R Z6047 u24 24) u88 88),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z2104,(R (R (R Z7548 u24 24) u88 88) u104 104),Z2104,Z2104⟩,(R u127 Z3062 127),(R (R Z4720 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z5061,(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨(R Z1070 u81 81),(R (R Z6468 u92 92) u104 104),(R Z1070 u81 81),(R Z1070 u81 81)⟩,(R u102 Z2392 102),Z3324⟩,⟨⟨(R u102 Z286 102),(R (R Z5404 u48 48) u112 112),(R u102 Z286 102),(R u102 Z286 102)⟩,⟨(R u94 Z1528 94),(R Z6873 u122 122),(R u94 Z1528 94),(R u94 Z1528 94)⟩,(R u100 Z2679 100),Z3615⟩,⟨⟨(R u79 Z555 79),Z5818,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1891,(R (R (R Z7399 u24 24) u88 88) u92 92),Z1891,Z1891⟩,Z2860,Z3858⟩,⟨⟨(R u79 Z752 79),(R Z6136 u74 74),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z2136,(R Z7650 u92 92),Z2136,Z2136⟩,(R u63 Z3128 63),(R (R Z4809 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z5174 u48 48) u112 112),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1112,Z6595,Z1112,Z1112⟩,(R u113 Z2525 113),Z3399⟩,⟨⟨(R u79 Z340 79),(R (R Z5503 u48 48) u112 112),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z6957 u24 24) u88 88),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,(R u49 Z2706 49),Z3651⟩,⟨⟨Z618,Z5860,Z618,Z618⟩,⟨(R u102 Z1959 102),(R (R (R Z7497 u24 24) u88 88) u89 89),(R u102 Z1959 102),(R u102 Z1959 102)⟩,Z2912,Z3884⟩,⟨⟨(R u79 Z792 79),Z6272,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z2189,Z7766,Z2189,Z2189⟩,(R Z3201 u30 30),Z4910⟩⟩,⟨⟨⟨Z181,Z5244,Z181,Z181⟩,⟨(R Z1259 u26 26),(R Z6712 u122 122),(R Z1259 u26 26),(R Z1259 u26 26)⟩,(R u49 Z2547 49),Z3465⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z5635,(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R (R Z7054 u24 24) u74 74) u88 88),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,Z2766,Z3722⟩,⟨⟨Z684,(R (R Z5974 u24 24) u88 88),Z684,Z684⟩,⟨Z2003,(R (R Z7525 u24 24) u88 88),Z2003,Z2003⟩,(R Z2989 u26 26),(R (R Z4355 u48 48) u112 112)⟩,⟨⟨Z937,(R (R Z6366 u24 24) u88 88),Z937,Z937⟩,(R u108 (R u100 Z2282 100) 108),(R u127 Z3249 127),Z4941⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4983,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z951,(R (R Z6372 u24 24) u88 88),Z951,Z951⟩,Z2300,(R u127 Z3254 127)⟩,⟨⟨(R u100 Z187 100),(R (R Z5264 u48 48) u112 112),(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z1364,(R Z6719 u92 92),Z1364,Z1364⟩,(R u113 (R u82 Z2574 82) 113),Z3510⟩,⟨⟨(R u1 Z414 1),(R (R Z5647 u48 48) u112 112),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R (R Z1734 u36 36) u38 38),(R (R (R Z7086 u24 24) u74 74) u88 88),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,Z2781,Z3741⟩,⟨⟨(R Z697 u30 30),Z5991,(R Z697 u30 30),(R Z697 u30 30)⟩,⟨(R Z2028 u104 104),(R (R (R Z7532 u24 24) u88 88) u104 104),(R Z2028 u104 104),(R Z2028 u104 104)⟩,(R u63 Z3023 63),Z4548⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z5038 u48 48) u112 112),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u82 Z1000 82),(R (R (R Z6400 u24 24) u88 88) u122 122),(R u82 Z1000 82),(R u82 Z1000 82)⟩,Z2354,(R u127 Z3292 127)⟩,⟨⟨Z247,Z5350,Z247,Z247⟩,⟨Z1413,(R (R Z6803 u24 24) u88 88),Z1413,Z1413⟩,(R u113 Z2636 113),Z3572⟩,⟨⟨(R u15 Z513 15),Z5736,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R u100 Z1800 100),(R (R Z7310 u24 24) u88 88),(R u100 Z1800 100),(R u100 Z1800 100)⟩,(R u127 Z2834 127),Z3817⟩,⟨⟨(R u15 Z738 15),Z6080,(R u15 Z738 15),(R u15 Z738 15)⟩,⟨Z2116,(R (R (R Z7556 u24 24) u88 88) u122 122),Z2116,Z2116⟩,Z3086,Z4748⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z5084 u48 48) u112 112),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1076,Z6539,Z1076,Z1076⟩,(R u63 (R u15 Z2420 15) 63),Z3352⟩,⟨⟨Z294,(R (R Z5414 u48 48) u112 112),Z294,Z294⟩,⟨(R u94 (R u90 Z1537 90) 94),(R Z6897 u74 74),(R u94 (R u90 Z1537 90) 94),(R u94 (R u90 Z1537 90) 94)⟩,(R u100 Z2685 100),Z3620⟩,⟨⟨Z567,(R (R Z5834 u48 48) u112 112),Z567,Z567⟩,⟨Z1897,(R (R Z7408 u24 24) u88 88),Z1897,Z1897⟩,(R Z2883 u24 24),Z3866⟩,⟨⟨(R u15 Z759 15),(R Z6163 u74 74),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z2145,(R (R Z7666 u92 92) u122 122),Z2145,Z2145⟩,(R u127 Z3162 127),(R (R Z4845 u48 48) u112 112)⟩⟩,⟨⟨⟨Z158,(R (R Z5188 u48 48) u112 112),Z158,Z158⟩,⟨Z1148,(R Z6628 u122 122),Z1148,Z1148⟩,(R u113 Z2531 113),Z3433⟩,⟨⟨Z349,Z5593,Z349,Z349⟩,⟨(R (R Z1627 u24 24) u30 30),(R Z6978 u92 92),(R (R Z1627 u24 24) u30 30),(R (R Z1627 u24 24) u30 30)⟩,(R u113 Z2732 113),Z3680⟩,⟨⟨(R u79 Z646 79),(R (R Z5870 u48 48) u112 112),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u102 Z1970 102),(R (R (R Z7503 u24 24) u88 88) u92 92),(R u102 Z1970 102),(R u102 Z1970 102)⟩,(R u49 Z2932 49),Z4056⟩,⟨⟨(R u90 (R u82 Z901 82) 90),Z6328,(R u90 (R u82 Z901 82) 90),(R u90 (R u82 Z901 82) 90)⟩,⟨(R Z2212 u44 44),(R (R Z7832 u104 104) u122 122),(R Z2212 u44 44),(R Z2212 u44 44)⟩,(R u94 Z3219 94),Z4924⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z4990,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z964 u81 81),(R (R Z6380 u24 24) u88 88),(R Z964 u81 81),(R Z964 u81 81)⟩,Z2321,(R u127 Z3259 127)⟩,⟨⟨(R u1 Z200 1),(R (R Z5288 u48 48) u112 112),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R (R Z1389 u89 89) u92 92),(R (R (R Z6734 u24 24) u74 74) u88 88),(R (R Z1389 u89 89) u92 92),(R (R Z1389 u89 89) u92 92)⟩,(R u49 Z2596 49),Z3531⟩,⟨⟨(R u65 Z450 65),Z5661,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u102 (R u100 Z1749 100) 102),(R (R (R Z7091 u24 24) u74 74) u88 88),(R u102 (R u100 Z1749 100) 102),(R u102 (R u100 Z1749 100) 102)⟩,(R u102 Z2791 102),Z3765⟩,⟨⟨(R u94 Z711 94),Z5999,(R u94 Z711 94),(R u94 Z711 94)⟩,⟨(R (R (R Z2052 u36 36) u38 38) u48 48),(R (R Z7537 u24 24) u88 88),(R (R (R Z2052 u36 36) u38 38) u48 48),(R (R (R Z2052 u36 36) u38 38) u48 48)⟩,(R u127 Z3045 127),(R (R Z4657 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5047 u48 48) u112 112),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1025,(R Z6428 u89 89),Z1025,Z1025⟩,(R (R Z2369 u38 38) u48 48),(R u127 Z3299 127)⟩,⟨⟨(R Z269 u38 38),Z5367,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1465,(R Z6825 u92 92),Z1465,Z1465⟩,Z2658,Z3591⟩,⟨⟨(R u15 Z531 15),Z5741,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u108 (R u100 Z1852 100) 108),(R (R Z7317 u24 24) u88 88),(R u108 (R u100 Z1852 100) 108),(R u108 (R u100 Z1852 100) 108)⟩,(R u127 Z2846 127),Z3829⟩,⟨⟨(R u79 Z744 79),(R Z6100 u122 122),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z2125,(R (R Z7564 u24 24) u88 88),Z2125,Z2125⟩,(R Z3096 u44 44),(R (R Z4764 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z5123 u48 48) u112 112),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R Z1100 u24 24) u30 30),Z6555,(R (R Z1100 u24 24) u30 30),(R (R Z1100 u24 24) u30 30)⟩,(R u127 (R u79 Z2447 79) 127),Z3359⟩,⟨⟨(R u15 Z315 15),(R (R Z5450 u48 48) u112 112),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R u94 (R u90 Z1544 90) 94),(R (R (R Z6947 u24 24) u88 88) u92 92),(R u94 (R u90 Z1544 90) 94),(R u94 (R u90 Z1544 90) 94)⟩,(R u100 Z2690 100),Z3637⟩,⟨⟨(R Z588 u44 44),(R (R Z5847 u48 48) u112 112),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u102 Z1905 102),(R Z7424 u92 92),(R u102 Z1905 102),(R u102 Z1905 102)⟩,Z2896,Z3875⟩,⟨⟨(R u15 Z764 15),(R (R Z6240 u24 24) u88 88),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z2155,(R (R Z7677 u92 92) u122 122),Z2155,Z2155⟩,(R u127 Z3166 127),(R (R Z4890 u48 48) u112 112)⟩⟩,⟨⟨⟨(R Z165 u36 36),(R (R Z5204 u48 48) u112 112),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z1168,Z6667,Z1168,Z1168⟩,(R u113 Z2537 113),Z3451⟩,⟨⟨(R Z377 u24 24),Z5601,(R Z377 u24 24),(R Z377 u24 24)⟩,⟨(R (R Z1657 u88 88) u92 92),(R Z7008 u122 122),(R (R Z1657 u88 88) u92 92),(R (R Z1657 u88 88) u92 92)⟩,(R u113 Z2743 113),Z3691⟩,⟨⟨(R u79 Z658 79),(R Z5906 u92 92),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u102 Z1975 102),(R (R (R Z7508 u24 24) u88 88) u92 92),(R u102 Z1975 102),(R u102 Z1975 102)⟩,Z2966,(R (R Z4176 u48 48) u112 112)⟩,⟨⟨(R u90 (R u82 Z908 82) 90),(R (R (R Z6350 u24 24) u88 88) u89 89),(R u90 (R u82 Z908 82) 90),(R u90 (R u82 Z908 82) 90)⟩,(R u108 Z2219 108),(R u63 Z3234 63),Z4931⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z5004,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z969 u81 81),(R (R Z6391 u24 24) u88 88),(R Z969 u81 81),(R Z969 u81 81)⟩,Z2329,Z3264⟩,⟨⟨(R u65 Z221 65),(R (R Z5303 u48 48) u112 112),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1399,(R (R Z6779 u24 24) u88 88),Z1399,Z1399⟩,(R u49 Z2610 49),Z3540⟩,⟨⟨Z470,(R (R Z5694 u48 48) u112 112),Z470,Z470⟩,⟨Z1783,(R (R Z7108 u74 74) u92 92),Z1783,Z1783⟩,(R u102 Z2796 102),Z3774⟩,⟨⟨(R u15 Z726 15),(R Z6031 u74 74),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z2084,(R (R Z7543 u24 24) u88 88),Z2084,Z2084⟩,(R u127 Z3056 127),(R (R Z4696 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5054,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1053,(R Z6460 u92 92),Z1053,Z1053⟩,(R u102 Z2383 102),Z3319⟩,⟨⟨(R u102 Z277 102),Z5371,(R u102 Z277 102),(R u102 Z277 102)⟩,⟨(R u94 Z1482 94),(R Z6866 u104 104),(R u94 Z1482 94),(R u94 Z1482 94)⟩,(R Z2671 u36 36),Z3596⟩,⟨⟨(R u79 Z545 79),(R (R Z5749 u48 48) u112 112),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R u108 (R u100 Z1864 100) 108),Z7366,(R u108 (R u100 Z1864 100) 108),(R u108 (R u100 Z1864 100) 108)⟩,(R u127 Z2852 127),Z3847⟩,⟨⟨(R u79 Z748 79),(R Z6131 u74 74),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z2133,(R (R Z7576 u89 89) u92 92),Z2133,Z2133⟩,(R (R Z3119 u92 92) u122 122),(R (R Z4780 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5144 u48 48) u112 112),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u82 Z1109 82),Z6571,(R u82 Z1109 82),(R u82 Z1109 82)⟩,(R u49 Z2514 49),Z3392⟩,⟨⟨(R u79 Z331 79),(R (R Z5490 u48 48) u112 112),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R (R Z6952 u24 24) u88 88) u104 104),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,Z2695,Z3644⟩,⟨⟨(R u108 Z600 108),(R (R Z5853 u48 48) u112 112),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u102 Z1956 102),(R (R (R Z7492 u24 24) u88 88) u89 89),(R u102 Z1956 102),(R u102 Z1956 102)⟩,(R (R Z2909 u88 88) u104 104),Z3881⟩,⟨⟨(R u79 Z787 79),Z6260,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u108 Z2164 108),(R Z7751 u104 104),(R u108 Z2164 108),(R u108 Z2164 108)⟩,Z3194,(R (R Z4900 u48 48) u112 112)⟩⟩,⟨⟨⟨Z175,Z5236,Z175,Z175⟩,⟨(R Z1179 u88 88),Z6695,(R Z1179 u88 88),(R Z1179 u88 88)⟩,(R u49 Z2543 49),Z3460⟩,⟨⟨(R Z400 u88 88),(R (R Z5628 u48 48) u112 112),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z7026 u122 122),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,Z2753,Z3715⟩,⟨⟨Z671,(R Z5960 u74 74),Z671,Z671⟩,⟨Z1983,(R (R Z7522 u24 24) u88 88),Z1983,Z1983⟩,Z2986,(R (R Z4299 u48 48) u112 112)⟩,⟨⟨Z922,(R (R Z6362 u24 24) u88 88),Z922,Z922⟩,(R u108 (R u100 Z2270 100) 108),(R u63 Z3242 63),Z4935⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5010,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z980,(R (R Z6395 u24 24) u88 88),Z980,Z980⟩,Z2344,(R u63 Z3269 63)⟩,⟨⟨(R u65 Z232 65),Z5310,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1403,(R (R Z6797 u24 24) u88 88),Z1403,Z1403⟩,(R u113 Z2632 113),Z3557⟩,⟨⟨(R Z483 u26 26),Z5730,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R Z1789 u36 36),(R Z7141 u74 74),(R Z1789 u36 36),(R Z1789 u36 36)⟩,(R u63 Z2814 63),Z3799⟩,⟨⟨(R u15 Z731 15),(R Z6056 u92 92),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z2107,(R (R (R Z7549 u24 24) u88 88) u104 104),Z2107,Z2107⟩,(R u127 Z3063 127),Z4734⟩⟩,⟨⟨⟨Z88,Z5062,Z88,Z88⟩,⟨(R Z1071 u81 81),(R Z6488 u92 92),(R Z1071 u81 81),(R Z1071 u81 81)⟩,(R u102 Z2394 102),Z3326⟩,⟨⟨(R u102 Z288 102),Z5406,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R u94 Z1530 94),Z6878,(R u94 Z1530 94),(R u94 Z1530 94)⟩,Z2680,Z3616⟩,⟨⟨(R u79 Z556 79),(R (R Z5819 u48 48) u112 112),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R Z1892 u38 38),(R (R Z7401 u24 24) u88 88),(R Z1892 u38 38),(R Z1892 u38 38)⟩,Z2871,Z3860⟩,⟨⟨(R u79 Z753 79),(R Z6139 u74 74),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z2141,(R (R Z7651 u92 92) u122 122),Z2141,Z2141⟩,(R u63 Z3140 63),Z4826⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5175,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u94 (R u82 Z1119 82) 94),(R Z6600 u122 122),(R u94 (R u82 Z1119 82) 94),(R u94 (R u82 Z1119 82) 94)⟩,(R u113 Z2526 113),Z3412⟩,⟨⟨(R u79 Z341 79),(R (R Z5504 u48 48) u112 112),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R (R Z6958 u24 24) u88 88) u122 122),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,(R u49 Z2707 49),Z3661⟩,⟨⟨(R u15 Z621 15),(R (R Z5863 u48 48) u112 112),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u102 Z1960 102),(R (R (R Z7498 u24 24) u88 88) u89 89),(R u102 Z1960 102),(R u102 Z1960 102)⟩,(R u49 Z2920 49),Z3885⟩,⟨⟨(R Z810 u112 112),Z6280,(R Z810 u112 112),(R Z810 u112 112)⟩,⟨Z2203,(R Z7767 u122 122),Z2203,Z2203⟩,(R Z3203 u30 30),(R (R Z4917 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u100 Z183 100),Z5245,(R u100 Z183 100),(R u100 Z183 100)⟩,⟨(R Z1260 u26 26),(R Z6713 u74 74),(R Z1260 u26 26),(R Z1260 u26 26)⟩,(R u49 Z2549 49),Z3467⟩,⟨⟨(R (R Z404 u88 88) u104 104),Z5636,(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R (R Z7068 u24 24) u74 74) u88 88),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,Z2768,Z3724⟩,⟨⟨Z689,(R (R Z5975 u24 24) u88 88),Z689,Z689⟩,⟨Z2015,(R (R Z7527 u24 24) u88 88),Z2015,Z2015⟩,(R Z2990 u26 26),(R (R Z4356 u48 48) u112 112)⟩,⟨⟨Z941,(R (R Z6367 u24 24) u88 88),Z941,Z941⟩,(R u108 (R u100 Z2283 100) 108),(R u127 Z3250 127),(R (R Z4948 u48 48) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4984,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z952,(R (R (R Z6374 u24 24) u88 88) u104 104),Z952,Z952⟩,Z2303,(R u127 Z3255 127)⟩,⟨⟨Z188,Z5265,Z188,Z188⟩,⟨Z1366,Z6721,Z1366,Z1366⟩,(R u113 (R u82 Z2577 82) 113),Z3527⟩,⟨⟨(R u1 Z415 1),(R (R Z5648 u48 48) u112 112),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R (R Z7087 u24 24) u74 74) u88 88),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,(R u102 Z2782 102),Z3746⟩,⟨⟨(R u94 Z705 94),Z5992,(R u94 Z705 94),(R u94 Z705 94)⟩,⟨Z2029,(R (R Z7533 u24 24) u88 88),Z2029,Z2029⟩,(R u63 Z3024 63),Z4621⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),Z5040,(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨(R u82 Z1012 82),(R (R Z6404 u89 89) u92 92),(R u82 Z1012 82),(R u82 Z1012 82)⟩,Z2355,(R u127 Z3294 127)⟩,⟨⟨Z249,Z5352,Z249,Z249⟩,⟨Z1414,(R (R Z6804 u24 24) u88 88),Z1414,Z1414⟩,Z2645,Z3575⟩,⟨⟨(R u15 Z517 15),Z5737,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1808,(R (R Z7311 u24 24) u88 88),Z1808,Z1808⟩,(R u127 Z2837 127),Z3820⟩,⟨⟨(R u15 Z741 15),Z6087,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z2119,(R (R Z7561 u24 24) u88 88),Z2119,Z2119⟩,(R Z3092 u44 44),Z4749⟩⟩,⟨⟨⟨(R u1 Z100 1),Z5094,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1086,(R Z6544 u104 104),Z1086,Z1086⟩,(R u63 (R u15 Z2421 15) 63),Z3353⟩,⟨⟨Z300,Z5417,Z300,Z300⟩,⟨(R u94 (R u90 Z1538 90) 94),(R Z6920 u92 92),(R u94 (R u90 Z1538 90) 94),(R u94 (R u90 Z1538 90) 94)⟩,(R u100 Z2687 100),Z3632⟩,⟨⟨Z576,(R (R Z5839 u48 48) u112 112),Z576,Z576⟩,⟨(R u102 Z1899 102),(R (R (R Z7410 u24 24) u88 88) u122 122),(R u102 Z1899 102),(R u102 Z1899 102)⟩,(R Z2884 u24 24),Z3868⟩,⟨⟨(R u15 Z760 15),(R (R Z6168 u74 74) u122 122),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2146,(R (R Z7670 u92 92) u104 104),Z2146,Z2146⟩,(R u127 Z3163 127),(R (R Z4855 u48 48) u112 112)⟩⟩,⟨⟨⟨Z162,(R (R Z5189 u48 48) u112 112),Z162,Z162⟩,⟨(R Z1153 u24 24),(R Z6646 u104 104),(R Z1153 u24 24),(R Z1153 u24 24)⟩,(R u113 Z2532 113),Z3434⟩,⟨⟨Z353,(R (R Z5594 u48 48) u112 112),Z353,Z353⟩,⟨(R (R Z1628 u24 24) u30 30),(R Z6979 u92 92),(R (R Z1628 u24 24) u30 30),(R (R Z1628 u24 24) u30 30)⟩,(R u113 Z2733 113),Z3686⟩,⟨⟨(R u79 Z648 79),(R (R Z5871 u48 48) u112 112),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R (R u102 Z1971 102) u104 104),(R (R (R Z7504 u24 24) u88 88) u92 92),(R (R u102 Z1971 102) u104 104),(R (R u102 Z1971 102) u104 104)⟩,(R u113 Z2952 113),Z4080⟩,⟨⟨(R u90 (R u82 Z904 82) 90),Z6335,(R u90 (R u82 Z904 82) 90),(R u90 (R u82 Z904 82) 90)⟩,⟨(R Z2214 u44 44),(R Z7852 u122 122),(R Z2214 u44 44),(R Z2214 u44 44)⟩,(R u94 Z3223 94),Z4925⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4991,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z965 u81 81),(R (R Z6385 u24 24) u88 88),(R Z965 u81 81),(R Z965 u81 81)⟩,Z2326,(R u127 Z3260 127)⟩,⟨⟨(R u1 Z201 1),(R (R Z5294 u48 48) u112 112),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R (R Z1390 u89 89) u92 92),(R Z6742 u74 74),(R (R Z1390 u89 89) u92 92),(R (R Z1390 u89 89) u92 92)⟩,(R u49 Z2597 49),Z3536⟩,⟨⟨(R (R Z455 u74 74) u89 89),(R (R Z5683 u48 48) u112 112),(R (R Z455 u74 74) u89 89),(R (R Z455 u74 74) u89 89)⟩,⟨(R u102 (R u100 Z1750 100) 102),(R (R (R Z7092 u24 24) u74 74) u88 88),(R u102 (R u100 Z1750 100) 102),(R u102 (R u100 Z1750 100) 102)⟩,(R u102 Z2793 102),Z3767⟩,⟨⟨Z712,Z6015,Z712,Z712⟩,⟨(R (R Z2053 u36 36) u38 38),(R (R (R Z7538 u24 24) u88 88) u122 122),(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,(R u127 Z3049 127),(R (R Z4659 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5051 u48 48) u112 112),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1037,(R Z6444 u89 89),Z1037,Z1037⟩,(R u102 Z2379 102),(R Z3316 u112 112)⟩,⟨⟨(R Z270 u38 38),Z5368,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R Z1470 u30 30),(R (R Z6828 u92 92) u122 122),(R Z1470 u30 30),(R Z1470 u30 30)⟩,Z2665,Z3593⟩,⟨⟨(R u79 Z539 79),(R (R Z5743 u48 48) u112 112),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u108 (R u100 Z1853 100) 108),(R (R Z7318 u24 24) u88 88),(R u108 (R u100 Z1853 100) 108),(R u108 (R u100 Z1853 100) 108)⟩,(R u127 Z2847 127),Z3830⟩,⟨⟨(R u79 Z745 79),(R Z6108 u74 74),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z2128,(R (R (R Z7565 u24 24) u88 88) u122 122),Z2128,Z2128⟩,(R Z3097 u44 44),Z4768⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5125,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R (R Z1102 u18 18) u24 24) u30 30),Z6559,(R (R (R Z1102 u18 18) u24 24) u30 30),(R (R (R Z1102 u18 18) u24 24) u30 30)⟩,(R u49 Z2509 49),Z3372⟩,⟨⟨(R u15 Z318 15),Z5458,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R u94 (R u90 Z1545 90) 94),(R (R Z6949 u24 24) u88 88),(R u94 (R u90 Z1545 90) 94),(R u94 (R u90 Z1545 90) 94)⟩,Z2691,Z3639⟩,⟨⟨(R Z589 u44 44),(R (R Z5848 u48 48) u112 112),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u102 Z1907 102),(R (R Z7433 u92 92) u122 122),(R u102 Z1907 102),(R u102 Z1907 102)⟩,(R Z2906 u104 104),Z3878⟩,⟨⟨(R u15 Z766 15),(R Z6244 u89 89),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z2156,(R (R Z7684 u92 92) u122 122),Z2156,Z2156⟩,Z3177,(R (R Z4894 u48 48) u112 112)⟩⟩,⟨⟨⟨(R Z166 u36 36),Z5206,(R Z166 u36 36),(R Z166 u36 36)⟩,⟨Z1171,Z6668,Z1171,Z1171⟩,(R u113 (R Z2540 u81 81) 113),Z3452⟩,⟨⟨(R Z378 u24 24),(R (R Z5604 u48 48) u112 112),(R Z378 u24 24),(R Z378 u24 24)⟩,⟨Z1659,(R Z7015 u122 122),Z1659,Z1659⟩,(R u113 Z2744 113),Z3692⟩,⟨⟨(R u79 Z659 79),Z5914,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R (R u102 Z1976 102) u104 104),(R (R (R Z7509 u24 24) u88 88) u92 92),(R (R u102 Z1976 102) u104 104),(R (R u102 Z1976 102) u104 104)⟩,Z2976,Z4212⟩,⟨⟨(R u90 (R u82 Z910 82) 90),(R (R (R Z6353 u24 24) u88 88) u92 92),(R u90 (R u82 Z910 82) 90),(R u90 (R u82 Z910 82) 90)⟩,(R u108 Z2223 108),(R u63 Z3235 63),Z4932⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z5006,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z970,(R (R Z6392 u24 24) u88 88),Z970,Z970⟩,Z2339,(R u63 Z3265 63)⟩,⟨⟨(R u65 Z225 65),(R (R Z5307 u48 48) u112 112),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1400,(R (R (R Z6793 u24 24) u88 88) u89 89),Z1400,Z1400⟩,(R u113 Z2621 113),Z3542⟩,⟨⟨Z472,(R (R Z5702 u48 48) u112 112),Z472,Z472⟩,⟨(R Z1786 u36 36),(R (R Z7112 u74 74) u92 92),(R Z1786 u36 36),(R Z1786 u36 36)⟩,(R u102 Z2799 102),Z3793⟩,⟨⟨(R u15 Z727 15),Z6040,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z2086,(R (R (R Z7545 u24 24) u88 88) u122 122),Z2086,Z2086⟩,(R u127 Z3057 127),(R (R Z4712 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z5056,(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨Z1063,(R Z6464 u92 92),Z1063,Z1063⟩,Z2384,Z3320⟩,⟨⟨(R u102 Z282 102),(R (R Z5393 u48 48) u112 112),(R u102 Z282 102),(R u102 Z282 102)⟩,⟨(R Z1499 u89 89),(R Z6867 u104 104),(R Z1499 u89 89),(R Z1499 u89 89)⟩,(R Z2672 u36 36),Z3613⟩,⟨⟨(R u79 Z550 79),Z5750,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R (R u100 Z1867 100) u104 104),(R Z7369 u122 122),(R (R u100 Z1867 100) u104 104),(R (R u100 Z1867 100) u104 104)⟩,Z2855,Z3848⟩,⟨⟨(R u79 Z750 79),(R Z6132 u74 74),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z2134,(R Z7646 u92 92),Z2134,Z2134⟩,Z3124,Z4782⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5146,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u94 Z1110 94),Z6587,(R u94 Z1110 94),(R u94 Z1110 94)⟩,(R u49 Z2515 49),Z3393⟩,⟨⟨(R u79 Z334 79),(R (R Z5495 u48 48) u112 112),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z6955 u24 24) u88 88),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,Z2700,Z3645⟩,⟨⟨(R u108 Z609 108),(R (R Z5858 u48 48) u112 112),(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R u102 Z1957 102),(R (R (R (R Z7494 u24 24) u88 88) u89 89) u104 104),(R u102 Z1957 102),(R u102 Z1957 102)⟩,(R (R Z2910 u88 88) u104 104),Z3882⟩,⟨⟨(R u79 Z789 79),Z6264,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R u108 Z2173 108),(R Z7752 u104 104),(R u108 Z2173 108),(R u108 Z2173 108)⟩,(R Z3199 u30 30),Z4904⟩⟩,⟨⟨⟨(R u100 Z177 100),Z5240,(R u100 Z177 100),(R u100 Z177 100)⟩,⟨(R Z1180 u88 88),Z6702,(R Z1180 u88 88),(R Z1180 u88 88)⟩,(R u49 Z2544 49),Z3462⟩,⟨⟨(R Z401 u104 104),Z5630,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z7033 u122 122),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,Z2755,Z3718⟩,⟨⟨Z676,Z5967,Z676,Z676⟩,⟨Z2001,(R (R Z7523 u24 24) u88 88),Z2001,Z2001⟩,(R Z2987 u26 26),(R (R Z4300 u48 48) u112 112)⟩,⟨⟨Z934,(R (R Z6363 u24 24) u88 88),Z934,Z934⟩,(R u108 (R u100 Z2276 100) 108),(R u63 Z3247 63),Z4936⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z5011,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z990,(R (R Z6396 u24 24) u88 88),Z990,Z990⟩,Z2345,(R u63 Z3271 63)⟩,⟨⟨(R u65 Z237 65),(R (R Z5323 u48 48) u112 112),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1404,(R (R Z6798 u24 24) u88 88),Z1404,Z1404⟩,(R u113 Z2633 113),Z3559⟩,⟨⟨(R Z484 u26 26),Z5733,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R u100 Z1796 100),(R Z7148 u74 74),(R u100 Z1796 100),(R u100 Z1796 100)⟩,(R u63 Z2815 63),Z3800⟩,⟨⟨(R u15 Z732 15),Z6063,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z2108,(R (R (R Z7550 u24 24) u88 88) u104 104),Z2108,Z2108⟩,Z3068,Z4738⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z5069 u48 48) u112 112),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1072 u81 81),(R (R Z6492 u92 92) u122 122),(R Z1072 u81 81),(R Z1072 u81 81)⟩,(R Z2397 u112 112),Z3327⟩,⟨⟨(R u102 Z289 102),(R (R Z5408 u48 48) u112 112),(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R u94 (R u90 Z1531 90) 94),(R Z6880 u122 122),(R u94 (R u90 Z1531 90) 94),(R u94 (R u90 Z1531 90) 94)⟩,(R u100 Z2681 100),Z3617⟩,⟨⟨(R u79 Z557 79),(R (R Z5824 u48 48) u112 112),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R Z1893 u38 38),(R (R Z7403 u24 24) u88 88),(R Z1893 u38 38),(R Z1893 u38 38)⟩,Z2873,Z3861⟩,⟨⟨(R u79 Z754 79),(R Z6147 u74 74),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z2142,(R Z7656 u92 92),Z2142,Z2142⟩,(R u127 Z3151 127),Z4827⟩⟩,⟨⟨⟨Z139,(R (R Z5179 u48 48) u112 112),Z139,Z139⟩,⟨(R u94 (R u82 Z1120 82) 94),Z6619,(R u94 (R u82 Z1120 82) 94),(R u94 (R u82 Z1120 82) 94)⟩,(R u113 Z2527 113),Z3417⟩,⟨⟨(R u79 Z343 79),(R (R Z5505 u48 48) u112 112),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z6959 u89 89) u92 92),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,(R u49 Z2719 49),Z3663⟩,⟨⟨(R u15 Z622 15),(R (R Z5864 u48 48) u112 112),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u102 Z1967 102),(R (R (R Z7499 u24 24) u88 88) u89 89),(R u102 Z1967 102),(R u102 Z1967 102)⟩,(R u49 Z2921 49),Z3886⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z6288,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2209,(R Z7820 u104 104),Z2209,Z2209⟩,(R u94 Z3212 94),Z4919⟩⟩,⟨⟨⟨Z184,Z5246,Z184,Z184⟩,⟨Z1341,Z6716,Z1341,Z1341⟩,(R u113 Z2568 113),Z3498⟩,⟨⟨(R (R Z405 u88 88) u104 104),Z5637,(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R (R (R Z7082 u24 24) u74 74) u88 88) u89 89),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R Z2774 u38 38),Z3735⟩,⟨⟨(R Z694 u30 30),(R (R Z5976 u24 24) u88 88),(R Z694 u30 30),(R Z694 u30 30)⟩,⟨(R Z2024 u104 104),(R (R Z7528 u24 24) u88 88),(R Z2024 u104 104),(R Z2024 u104 104)⟩,(R Z2991 u26 26),(R (R Z4456 u48 48) u112 112)⟩,⟨⟨Z948,(R (R Z6368 u24 24) u88 88),Z948,Z948⟩,(R u108 (R u100 Z2288 100) 108),(R u127 Z3251 127),Z4950⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4987 u48 48) u112 112),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z960,(R (R (R Z6375 u24 24) u88 88) u104 104),Z960,Z960⟩,Z2318,(R u127 Z3257 127)⟩,⟨⟨Z194,Z5266,Z194,Z194⟩,⟨Z1387,Z6727,Z1387,Z1387⟩,Z2594,Z3528⟩,⟨⟨(R u1 Z426 1),(R (R Z5649 u48 48) u112 112),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R Z1736 u36 36),(R (R (R (R Z7088 u24 24) u74 74) u88 88) u104 104),(R Z1736 u36 36),(R Z1736 u36 36)⟩,(R u102 Z2787 102),Z3756⟩,⟨⟨Z706,Z5995,Z706,Z706⟩,⟨Z2040,(R (R Z7535 u24 24) u88 88),Z2040,Z2040⟩,(R u63 Z3025 63),(R (R Z4636 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z5043 u48 48) u112 112),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z1021 u88 88) u92 92),(R Z6412 u89 89),(R (R Z1021 u88 88) u92 92),(R (R Z1021 u88 88) u92 92)⟩,Z2358,(R u127 Z3295 127)⟩,⟨⟨Z258,(R (R Z5359 u48 48) u112 112),Z258,Z258⟩,⟨(R Z1418 u26 26),(R (R (R Z6805 u24 24) u88 88) u122 122),(R Z1418 u26 26),(R Z1418 u26 26)⟩,Z2647,Z3587⟩,⟨⟨(R u15 Z518 15),(R (R Z5739 u48 48) u112 112),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1817,(R (R (R Z7313 u24 24) u88 88) u104 104),Z1817,Z1817⟩,(R u127 Z2840 127),Z3823⟩,⟨⟨(R u79 Z742 79),Z6091,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z2121,(R (R Z7562 u24 24) u88 88),Z2121,Z2121⟩,(R Z3094 u44 44),Z4750⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z5098 u48 48) u112 112),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R (R (R Z1097 u18 18) u24 24) u30 30),Z6547,(R (R (R Z1097 u18 18) u24 24) u30 30),(R (R (R Z1097 u18 18) u24 24) u30 30)⟩,(R u127 (R u79 Z2443 79) 127),Z3355⟩,⟨⟨(R u15 Z308 15),Z5436,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u94 (R u90 Z1539 90) 94),(R (R Z6932 u24 24) u88 88),(R u94 (R u90 Z1539 90) 94),(R u94 (R u90 Z1539 90) 94)⟩,Z2688,Z3633⟩,⟨⟨Z579,(R (R Z5843 u48 48) u112 112),Z579,Z579⟩,⟨(R u102 Z1900 102),(R (R Z7411 u89 89) u92 92),(R u102 Z1900 102),(R u102 Z1900 102)⟩,(R Z2885 u24 24),Z3873⟩,⟨⟨(R u15 Z761 15),Z6236,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z2153,(R (R (R Z7672 u92 92) u104 104) u122 122),Z2153,Z2153⟩,(R u127 Z3164 127),Z4857⟩⟩,⟨⟨⟨(R Z163 u36 36),Z5195,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R Z1154 u24 24),(R (R Z6652 u104 104) u122 122),(R Z1154 u24 24),(R Z1154 u24 24)⟩,(R u113 Z2534 113),Z3437⟩,⟨⟨Z354,Z5595,Z354,Z354⟩,⟨(R Z1629 u30 30),(R Z6980 u92 92),(R Z1629 u30 30),(R Z1629 u30 30)⟩,(R u113 Z2738 113),Z3689⟩,⟨⟨(R u79 Z656 79),Z5872,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R (R u102 Z1972 102) u104 104),(R (R (R (R Z7505 u24 24) u88 88) u92 92) u104 104),(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,(R u113 Z2955 113),(R (R Z4108 u48 48) u112 112)⟩,⟨⟨(R u90 (R u82 Z905 82) 90),Z6342,(R u90 (R u82 Z905 82) 90),(R u90 (R u82 Z905 82) 90)⟩,(R u108 Z2217 108),(R Z3224 u122 122),Z4926⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R (R Z4998 u48 48) u112 112),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R Z966 u81 81),(R (R Z6388 u24 24) u88 88),(R Z966 u81 81),(R Z966 u81 81)⟩,Z2327,(R u127 Z3261 127)⟩,⟨⟨(R u1 Z206 1),Z5296,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R Z1392 u92 92),(R Z6744 u74 74),(R Z1392 u92 92),(R Z1392 u92 92)⟩,(R u49 Z2598 49),Z3538⟩,⟨⟨Z460,Z5688,Z460,Z460⟩,⟨(R u102 (R u100 Z1751 100) 102),(R (R (R Z7093 u24 24) u74 74) u88 88),(R u102 (R u100 Z1751 100) 102),(R u102 (R u100 Z1751 100) 102)⟩,Z2794,Z3771⟩,⟨⟨(R u94 Z717 94),Z6019,(R u94 Z717 94),(R u94 Z717 94)⟩,⟨(R (R (R Z2056 u36 36) u38 38) u48 48),(R (R (R Z7539 u24 24) u88 88) u104 104),(R (R (R Z2056 u36 36) u38 38) u48 48),(R (R (R Z2056 u36 36) u38 38) u48 48)⟩,(R u127 Z3050 127),(R (R Z4660 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5052 u48 48) u112 112),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1038,(R (R Z6448 u89 89) u122 122),Z1038,Z1038⟩,Z2380,Z3317⟩,⟨⟨(R Z272 u38 38),(R (R Z5369 u48 48) u112 112),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R Z1471 u30 30),(R Z6855 u122 122),(R Z1471 u30 30),(R Z1471 u30 30)⟩,(R Z2668 u36 36),Z3594⟩,⟨⟨(R u79 Z543 79),(R (R Z5747 u48 48) u112 112),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R u108 (R u100 Z1858 100) 108),(R (R (R Z7319 u24 24) u88 88) u122 122),(R u108 (R u100 Z1858 100) 108),(R u108 (R u100 Z1858 100) 108)⟩,(R u127 Z2849 127),Z3832⟩,⟨⟨(R u79 Z746 79),(R (R (R Z6114 u24 24) u74 74) u88 88),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z2130,(R (R (R Z7566 u24 24) u88 88) u122 122),Z2130,Z2130⟩,(R u108 Z3105 108),Z4771⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z5134 u48 48) u112 112),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u94 (R u82 Z1107 82) 94),Z6563,(R u94 (R u82 Z1107 82) 94),(R u94 (R u82 Z1107 82) 94)⟩,(R u49 Z2511 49),Z3375⟩,⟨⟨(R u15 Z320 15),(R (R Z5460 u48 48) u112 112),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u94 Z1550 94),(R (R Z6950 u24 24) u88 88),(R u94 Z1550 94),(R u94 Z1550 94)⟩,(R u100 Z2692 100),Z3641⟩,⟨⟨(R Z590 u44 44),(R (R Z5849 u48 48) u112 112),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1923,(R (R (R (R Z7489 u24 24) u88 88) u89 89) u92 92),Z1923,Z1923⟩,(R Z2907 u88 88),Z3879⟩,⟨⟨(R u79 Z785 79),(R Z6248 u92 92),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R Z2158 u44 44),(R (R Z7686 u92 92) u122 122),(R Z2158 u44 44),(R Z2158 u44 44)⟩,Z3182,(R (R Z4898 u48 48) u112 112)⟩⟩,⟨⟨⟨(R Z167 u36 36),Z5207,(R Z167 u36 36),(R Z167 u36 36)⟩,⟨(R Z1176 u88 88),(R Z6672 u122 122),(R Z1176 u88 88),(R Z1176 u88 88)⟩,Z2541,Z3456⟩,⟨⟨Z380,Z5606,Z380,Z380⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z7021 u104 104) u122 122),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u113 Z2745 113),Z3697⟩,⟨⟨(R u79 Z660 79),Z5922,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1977,(R (R (R Z7510 u24 24) u88 88) u92 92),Z1977,Z1977⟩,Z2977,Z4248⟩,⟨⟨(R u82 (R Z913 u81 81) 82),(R (R (R Z6354 u24 24) u88 88) u92 92),(R u82 (R Z913 u81 81) 82),(R u82 (R Z913 u81 81) 82)⟩,(R u108 Z2224 108),(R u63 Z3237 63),(R (R Z4933 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5008 u48 48) u112 112),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z978,(R (R Z6393 u24 24) u88 88),Z978,Z978⟩,Z2342,(R u63 Z3266 63)⟩,⟨⟨(R u65 Z226 65),(R (R Z5308 u48 48) u112 112),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1401,(R (R (R Z6794 u24 24) u88 88) u92 92),Z1401,Z1401⟩,(R u113 Z2622 113),Z3543⟩,⟨⟨(R Z480 u26 26),(R (R Z5703 u48 48) u112 112),(R Z480 u26 26),(R Z480 u26 26)⟩,⟨(R Z1787 u36 36),(R (R Z7114 u74 74) u92 92),(R Z1787 u36 36),(R Z1787 u36 36)⟩,Z2801,Z3794⟩,⟨⟨(R u15 Z728 15),(R (R Z6046 u24 24) u88 88),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z2095,(R (R (R Z7546 u24 24) u88 88) u104 104),Z2095,Z2095⟩,(R u127 Z3061 127),(R (R Z4716 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z5058,(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨Z1065,(R (R Z6467 u92 92) u104 104),Z1065,Z1065⟩,(R u102 Z2391 102),Z3323⟩,⟨⟨Z284,(R (R Z5399 u48 48) u112 112),Z284,Z284⟩,⟨(R u94 (R u90 Z1527 90) 94),Z6870,(R u94 (R u90 Z1527 90) 94),(R u94 (R u90 Z1527 90) 94)⟩,(R Z2673 u36 36),Z3614⟩,⟨⟨(R u79 Z551 79),Z5817,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1871,(R (R (R Z7398 u24 24) u88 88) u89 89),Z1871,Z1871⟩,Z2859,Z3854⟩,⟨⟨(R u79 Z751 79),(R Z6135 u74 74),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z2135,(R Z7648 u92 92),Z2135,Z2135⟩,(R u63 Z3127 63),(R (R Z4795 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5168 u48 48) u112 112),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u94 Z1111 94),Z6594,(R u94 Z1111 94),(R u94 Z1111 94)⟩,(R u49 Z2524 49),Z3397⟩,⟨⟨(R u79 Z335 79),(R (R Z5499 u48 48) u112 112),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z6956 u24 24) u88 88),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,(R u49 Z2701 49),Z3649⟩,⟨⟨(R (R Z612 u74 74) u92 92),(R (R Z5859 u48 48) u112 112),(R (R Z612 u74 74) u92 92),(R (R Z612 u74 74) u92 92)⟩,⟨(R u102 Z1958 102),(R (R (R Z7495 u24 24) u88 88) u89 89),(R u102 Z1958 102),(R u102 Z1958 102)⟩,(R (R Z2911 u88 88) u104 104),Z3883⟩,⟨⟨(R u79 Z790 79),(R Z6268 u104 104),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R (R Z2187 u74 74) u122 122),(R (R Z7753 u104 104) u122 122),(R (R Z2187 u74 74) u122 122),(R (R Z2187 u74 74) u122 122)⟩,(R Z3200 u30 30),Z4908⟩⟩,⟨⟨⟨(R u100 Z180 100),(R (R Z5243 u48 48) u112 112),(R u100 Z180 100),(R u100 Z180 100)⟩,⟨Z1181,Z6703,Z1181,Z1181⟩,(R u49 Z2546 49),Z3463⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R (R Z5634 u48 48) u112 112),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z7035 u122 122),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,Z2757,Z3719⟩,⟨⟨Z678,Z5968,Z678,Z678⟩,⟨Z2002,(R (R (R Z7524 u24 24) u88 88) u104 104),Z2002,Z2002⟩,(R Z2988 u26 26),(R (R Z4353 u48 48) u112 112)⟩,⟨⟨Z935,(R (R Z6364 u24 24) u88 88),Z935,Z935⟩,(R u108 (R u100 Z2277 100) 108),(R u127 Z3248 127),Z4939⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5032 u48 48) u112 112),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z992 u18 18) u24 24),(R (R (R Z6398 u24 24) u88 88) u122 122),(R (R Z992 u18 18) u24 24),(R (R Z992 u18 18) u24 24)⟩,Z2347,(R u63 Z3273 63)⟩,⟨⟨(R u65 Z239 65),Z5341,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1411,(R (R (R Z6799 u24 24) u88 88) u104 104),Z1411,Z1411⟩,(R u113 Z2634 113),Z3560⟩,⟨⟨(R Z485 u26 26),(R (R Z5734 u48 48) u112 112),(R Z485 u26 26),(R Z485 u26 26)⟩,⟨(R u100 Z1797 100),(R (R (R Z7307 u24 24) u88 88) u89 89),(R u100 Z1797 100),(R u100 Z1797 100)⟩,(R u63 Z2826 63),Z3810⟩,⟨⟨(R u15 Z734 15),Z6067,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z2110,(R (R (R (R Z7551 u24 24) u88 88) u104 104) u122 122),Z2110,Z2110⟩,Z3071,Z4740⟩⟩,⟨⟨⟨(R u1 Z90 1),Z5071,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z1074 u81 81),Z6535,(R Z1074 u81 81),(R Z1074 u81 81)⟩,Z2401,Z3328⟩,⟨⟨(R u102 Z291 102),(R (R Z5412 u48 48) u112 112),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R u94 (R u90 Z1532 90) 94),(R (R (R Z6887 u24 24) u74 74) u88 88),(R u94 (R u90 Z1532 90) 94),(R u94 (R u90 Z1532 90) 94)⟩,Z2682,Z3618⟩,⟨⟨Z562,(R (R Z5828 u48 48) u112 112),Z562,Z562⟩,⟨(R Z1894 u38 38),(R (R (R Z7404 u24 24) u88 88) u104 104),(R Z1894 u38 38),(R Z1894 u38 38)⟩,(R Z2881 u24 24),Z3863⟩,⟨⟨(R u79 Z755 79),(R Z6155 u74 74),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z2143,(R (R Z7659 u92 92) u122 122),Z2143,Z2143⟩,(R u127 Z3152 127),(R (R Z4834 u48 48) u112 112)⟩⟩,⟨⟨⟨Z141,(R (R Z5183 u48 48) u112 112),Z141,Z141⟩,⟨(R u82 Z1121 82),Z6622,(R u82 Z1121 82),(R u82 Z1121 82)⟩,(R u113 Z2528 113),Z3418⟩,⟨⟨(R u79 Z344 79),Z5587,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z6972 u92 92),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,(R u113 Z2727 113),Z3665⟩,⟨⟨(R u15 Z634 15),(R (R Z5865 u48 48) u112 112),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u102 Z1968 102),(R (R (R (R Z7500 u24 24) u88 88) u89 89) u122 122),(R u102 Z1968 102),(R u102 Z1968 102)⟩,(R u49 Z2927 49),(R (R Z3958 u48 48) u112 112)⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z6292 u122 122),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z2210 u44 44),(R Z7821 u104 104),(R Z2210 u44 44),(R Z2210 u44 44)⟩,(R u94 Z3213 94),Z4921⟩⟩,⟨⟨⟨(R u100 Z185 100),(R (R Z5254 u48 48) u112 112),(R u100 Z185 100),(R u100 Z185 100)⟩,⟨Z1343,(R (R Z6717 u24 24) u88 88),Z1343,Z1343⟩,(R u113 (R u82 Z2571 82) 113),Z3505⟩,⟨⟨Z406,(R (R Z5639 u48 48) u112 112),Z406,Z406⟩,⟨Z1712,(R (R (R (R Z7083 u24 24) u74 74) u88 88) u92 92),Z1712,Z1712⟩,(R Z2776 u38 38),Z3737⟩,⟨⟨(R Z695 u30 30),(R Z5980 u89 89),(R Z695 u30 30),(R Z695 u30 30)⟩,⟨(R Z2025 u104 104),(R (R Z7529 u24 24) u88 88),(R Z2025 u104 104),(R Z2025 u104 104)⟩,Z3018,(R (R Z4500 u48 48) u112 112)⟩,⟨⟨Z949,(R (R Z6370 u24 24) u88 88),Z949,Z949⟩,(R (R u108 Z2291 108) u112 112),(R u127 Z3252 127),(R (R Z4962 u48 48) u112 112)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21288 ok21288)
