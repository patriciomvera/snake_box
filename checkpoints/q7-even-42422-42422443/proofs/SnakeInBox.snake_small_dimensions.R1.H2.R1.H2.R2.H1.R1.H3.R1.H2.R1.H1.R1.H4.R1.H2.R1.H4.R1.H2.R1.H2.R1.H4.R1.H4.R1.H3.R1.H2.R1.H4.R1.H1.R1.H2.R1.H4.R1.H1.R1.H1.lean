import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H1_R1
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
private def s36273 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1007735) (lf 7453313349478921994260) (lf 57349)) (node (lf 51129237069837) (lf 927848736091652124) (lf 51129237069837) (lf 51129237069837)) (node (lf 11658900734477227950124) (lf 123159664394326) (lf 11658900734477227950124) (lf 11658900734477227950124)) (node (lf 12987084341976450695248) (lf 1098976173398679602) (lf 12987084341976450695248) (lf 12987084341976450695248))) (node (node (lf 1188963496839159814) (lf 3522841) (lf 103359462211620) (lf 1188963496839159814)) (node (lf 10805813401) (lf 83572547584016) (lf 10805813401) (lf 10805813401)) (node (lf 13490512069) (lf 9298167918430513791028) (lf 13490512069) (lf 13490512069)) (node (lf 9076870068535266164902) (lf 115455096930384) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 9731956871) (lf 3260747) (lf 7305739413381651562546) (lf 9731956871)) (node (lf 1071952929991475342) (lf 810731499300421656) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 53331750395921) (lf 1004413776705437704) (lf 53331750395921) (lf 53331750395921)) (node (lf 13577380161132323209296) (lf 828737103596027912) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 6641530511650192507012) (lf 3309941) (lf 990900775847329862) (lf 6641530511650192507012)) (node (lf 93694038668630720082395158) (lf 11677319212) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 2039961) (lf 1044957719029415956) (lf 2039961) (lf 2039961)) (node (lf 66528440393785) (lf 828739302619283468) (lf 66528440393785) (lf 66528440393785)))) (node (node (node (lf 1204359) (lf 8658067577) (lf 8117450179329202356244) (lf 1204359)) (node (lf 86322065875085) (lf 14362001475) (lf 86322065875085) (lf 86322065875085)) (node (lf 516143) (lf 1135002771930857516) (lf 516143) (lf 516143)) (node (lf 942187) (lf 1004410481660166204) (lf 942187) (lf 942187))) (node (node (lf 5033271307) (lf 3309861) (lf 127550328799268) (lf 5033271307)) (node (lf 29140078338053) (lf 131951059927056) (lf 29140078338053) (lf 29140078338053)) (node (lf 99740291233317385855918146) (lf 1008926176720978010) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 1117024664621465800) (lf 1098999263142862940) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 10035389073414974177288) (lf 3195219) (lf 9003001997752602951730) (lf 10035389073414974177288)) (node (lf 133603213631667) (lf 1008889885857775640) (lf 133603213631667) (lf 133603213631667)) (node (lf 14698602707) (lf 1004393985764278284) (lf 14698602707) (lf 14698602707)) (node (lf 16443662547) (lf 990866690986868744) (lf 16443662547) (lf 16443662547))) (node (node (lf 14429905047) (lf 3383707) (lf 14429905047) (lf 14429905047)) (node (lf 1107986675685179542) (lf 11677564974) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 121510733373595) (lf 14965932068) (lf 121510733373595) (lf 121510733373595)) (node (lf 16712114409) (lf 9002893890470824935436) (lf 16712114409) (lf 16712114409)))) (node (node (node (lf 2483200005) (lf 3187075) (lf 9003056024455457079316) (lf 2483200005)) (node (lf 8117414157133615939732) (lf 878300895061114926) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1728707) (lf 131948912148524) (lf 1728707) (lf 1728707)) (node (lf 1990851) (lf 909834883244310596) (lf 1990851) (lf 1990851))) (node (node (lf 1155085) (lf 3227955) (lf 7305739406784581795878) (lf 1155085)) (node (lf 1035927981531652258) (lf 109960827076624) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 42336231399437) (lf 9298167932724164952142) (lf 42336231399437) (lf 42336231399437)) (node (lf 16846250155) (lf 6789068426640514777096) (lf 16846250155) (lf 16846250155))) (node (node (lf 5570256915) (lf 3244381) (lf 9002902921859335503928) (lf 5570256915)) (node (lf 64324987412501) (lf 10469605404) (lf 64324987412501) (lf 64324987412501)) (node (lf 2007237) (lf 990868890009985036) (lf 2007237) (lf 2007237)) (node (lf 13724936101522781798452) (lf 765688905285795852) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 10268893333) (lf 837759150552727568) (lf 10268893333) (lf 10268893333)) (node (lf 1531963) (lf 13423263798) (lf 1531963) (lf 1531963)) (node (lf 68725987057741) (lf 1004413778718703654) (lf 68725987057741) (lf 68725987057741)) (node (lf 16980598971) (lf 765693303332306964) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 4764852231) (lf 3244301) (lf 828760191729549348) (lf 4764852231)) (node (lf 1319063) (lf 119860190797914) (lf 1319063) (lf 1319063)) (node (lf 12027664488512300269574) (lf 8043618184630142189620) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1892455) (lf 1004418178912763974) (lf 1892455) (lf 1892455))) (node (node (lf 702640716170477700) (lf 3547567) (lf 7231952432688632627242) (lf 702640716170477700)) (node (lf 24741897609229) (lf 7895909108658213191704) (lf 24741897609229) (lf 24741897609229)) (node (lf 100949364644899552838074382) (lf 127558314950719) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 7449731119) (lf 945830694041714696) (lf 7449731119) (lf 7449731119))) (node (node (lf 29139004497941) (lf 3342691) (lf 945859281344397372) (lf 29139004497941)) (node (lf 134702591025331) (lf 8264952078723155656732) (lf 134702591025331) (lf 134702591025331)) (node (lf 14430036119) (lf 846758100181942292) (lf 14430036119) (lf 14430036119)) (node (lf 8121147479) (lf 8117315066942334484492) (lf 8121147479) (lf 8121147479))) (node (node (lf 6107389979) (lf 89620398833688) (lf 6107389979) (lf 6107389979)) (node (lf 846779546229620890) (lf 14362935382) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 15101304989) (lf 1004423674591936554) (lf 15101304989) (lf 15101304989)) (node (lf 14020102025498824769596) (lf 6936741465019331723284) (lf 14020102025498824769596) (lf 14020102025498824769596))))) (node (node (node (node (lf 548869) (lf 115457138689183988937637950) (lf 8560117993903508357140) (lf 548869)) (node (lf 33537319477261) (lf 548908) (lf 33537319477261) (lf 33537319477261)) (node (lf 12685107357) (lf 136354072559706) (lf 12685107357) (lf 12685107357)) (node (lf 12987084341976450596896) (lf 1004410481391730744) (lf 12987084341976450596896) (lf 12987084341976450596896))) (node (node (lf 84122371432581) (lf 3490077) (lf 107757508788260) (lf 84122371432581)) (node (lf 10805780625) (lf 6641530507245635469328) (lf 10805780625) (lf 10805780625)) (node (lf 13490512009) (lf 8265105217603160948794) (lf 13490512009) (lf 13490512009)) (node (lf 13282196226605860044900) (lf 127550328922192) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 13892706443) (lf 3359055) (lf 8560118010396182773810) (lf 13892706443)) (node (lf 1974417) (lf 1008889885857513496) (lf 1974417) (lf 1974417)) (node (lf 12396644407632502292496) (lf 1004418174752014344) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 17248952553) (lf 7453331357280361742344) (lf 17248952553) (lf 17248952553))) (node (node (lf 3691175955) (lf 3424633) (lf 1044946171204337738) (lf 3691175955)) (node (lf 101717107957927) (lf 1638444) (lf 101717107957927) (lf 101717107957927)) (node (lf 1794139) (lf 122606686879780) (lf 1794139) (lf 1794139)) (node (lf 66528306077753) (lf 9002839847275296391180) (lf 66528306077753) (lf 66528306077753)))) (node (node (node (lf 1335435) (lf 8658034785) (lf 9002902902068126203924) (lf 1335435)) (node (lf 121508719730843) (lf 15033720928) (lf 121508719730843) (lf 121508719730843)) (node (lf 2105533) (lf 927840484519739436) (lf 2105533) (lf 2105533)) (node (lf 1892581) (lf 1004413780195098684) (lf 1892581) (lf 1892581))) (node (node (lf 5033385995) (lf 3309863) (lf 1044956066809085988) (lf 5033385995)) (node (lf 10773348923200854310916) (lf 109960826814480) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 99740291233317385788735498) (lf 1008919572671742028) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7449960491) (lf 5460866824533992112136) (lf 7449960491) (lf 7449960491))) (node (node (lf 9731956877) (lf 3342675) (lf 846777890384609336) (lf 9731956877)) (node (lf 8929061900174174208146) (lf 8265123213309972791320) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 1810643) (lf 1004403881369075724) (lf 1810643) (lf 1810643)) (node (lf 16846315731) (lf 9003001974662858768392) (lf 16846315731) (lf 16846315731))) (node (node (lf 31337759301641) (lf 3506559) (lf 31337759301641) (lf 31337759301641)) (node (lf 66524279136309) (lf 136351119769646) (lf 66524279136309) (lf 66524279136309)) (node (lf 9224371956933029675210) (lf 122610311200804) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 141303956185273) (lf 8117477196528920117260) (lf 141303956185273) (lf 141303956185273)))) (node (node (node (lf 10000343173) (lf 3285391) (lf 882796790993436708) (lf 10000343173)) (node (lf 270363) (lf 107214061273134) (lf 270363) (lf 270363)) (node (lf 11953940561512599404548) (lf 1008926169741606956) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1876069) (lf 122608700489796) (lf 1876069) (lf 1876069))) (node (node (lf 24740957921293) (lf 3359031) (lf 9002839861568947552294) (lf 24740957921293)) (node (lf 1400875) (lf 1080973871396290576) (lf 1400875) (lf 1400875)) (node (lf 51132727140365) (lf 9298167937122211463254) (lf 51132727140365) (lf 51132727140365)) (node (lf 138554573144292) (lf 666607517010395144) (lf 138554573144292) (lf 138554573144292))) (node (node (lf 12013707411) (lf 3318163) (lf 8560199078488010473528) (lf 12013707411)) (node (lf 31339638464533) (lf 123155772080156) (lf 31339638464533) (lf 31339638464533)) (node (lf 16443285653) (lf 1044957718492545036) (lf 16443285653) (lf 16443285653)) (node (lf 16980549875) (lf 882782497342259212) (lf 16980549875) (lf 16980549875))) (node (node (lf 101715631349909) (lf 107212048007184) (lf 101715631349909) (lf 101715631349909)) (node (lf 67623924949035) (lf 123157516910646) (lf 67623924949035) (lf 67623924949035)) (node (lf 12839492374438441861196) (lf 1004423674323501094) (lf 12839492374438441861196) (lf 12839492374438441861196)) (node (lf 16846250171) (lf 882786895388770324) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 10134560903) (lf 3440913) (lf 990889780730806308) (lf 10134560903)) (node (lf 1269903) (lf 113262784528460) (lf 1269903) (lf 1269903)) (node (lf 118211393167559) (lf 981894682009878580) (lf 118211393167559) (lf 118211393167559)) (node (lf 7047274535) (lf 1098987168514957382) (lf 7047274535) (lf 7047274535))) (node (node (lf 85771370446980) (lf 3260741) (lf 8560118005998136262698) (lf 85771370446980)) (node (lf 1351104630041640972) (lf 10200907800) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 1071978770998051014) (lf 1004384089891045384) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16175194287) (lf 6789149491433807593480) (lf 16175194287) (lf 16175194287))) (node (node (lf 10182836931262867980292) (lf 3342697) (lf 8560280145480326545468) (lf 10182836931262867980292)) (node (lf 103916265447573) (lf 927827290380402716) (lf 103916265447573) (lf 103916265447573)) (node (lf 1843415) (lf 891794096455729172) (lf 1843415) (lf 1843415)) (node (lf 16712130803) (lf 7231889365801174908940) (lf 16712130803) (lf 16712130803))) (node (node (lf 14698127515) (lf 963877532842246168) (lf 14698127515) (lf 14698127515)) (node (lf 1126002723126591642) (lf 16644636792) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1826911) (lf 1099000916034355242) (lf 1826911) (lf 1826911)) (node (lf 17249050869) (lf 8117333085738890510356) (lf 17249050869) (lf 17249050869))))) (node (node (node (node (lf 286739) (lf 2105567) (lf 7453331363877431509012) (lf 286739)) (node (lf 51131384569877) (lf 12215148598) (lf 51131384569877) (lf 51131384569877)) (node (lf 139100906021021) (lf 138553498501216) (lf 139100906021021) (lf 139100906021021)) (node (lf 843877) (lf 101161445752888) (lf 843877) (lf 843877))) (node (node (lf 7379382255801213173892) (lf 3440927) (lf 1098986069003108388) (lf 7379382255801213173892)) (node (lf 1843361) (lf 95667175669776) (lf 1843361) (lf 1843361)) (node (lf 128106595131529) (lf 123158724870220) (lf 128106595131529) (lf 128106595131529)) (node (lf 1621361844068098148) (lf 990907373118521426) (lf 1621361844068098148) (lf 1621361844068098148))) (node (node (lf 7600842263877932630150) (lf 3539279) (lf 8117414167024857743410) (lf 7600842263877932630150)) (node (lf 30240126951443) (lf 7600869289869380583448) (lf 30240126951443) (lf 30240126951443)) (node (lf 1728595) (lf 1044957718224109576) (lf 1728595) (lf 1728595)) (node (lf 7852679251) (lf 8560136001704948105224) (lf 7852679251) (lf 7852679251))) (node (node (lf 10268893331) (lf 3219847) (lf 1044956066809086032) (lf 10268893331)) (node (lf 135802102669479) (lf 14630469676) (lf 135802102669479) (lf 135802102669479)) (node (lf 51133398212635) (lf 122608163455012) (lf 51133398212635) (lf 51133398212635)) (node (lf 13872528070710125199416) (lf 7748479264659274694668) (lf 13872528070710125199416) (lf 13872528070710125199416)))) (node (node (node (lf 1089541) (lf 17249050849) (lf 945837291111841812) (lf 1089541)) (node (lf 121506840682637) (lf 16644333688) (lf 121506840682637) (lf 121506840682637)) (node (lf 1597507) (lf 963870381587218476) (lf 1597507) (lf 1597507)) (node (lf 1876131) (lf 1004418178241675324) (lf 1876131) (lf 1876131))) (node (node (lf 11476770955) (lf 3309867) (lf 6936741474914936373286) (lf 11476770955)) (node (lf 10846928735012479320070) (lf 1080943082922672144) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 981897982089117834) (lf 1117012562409111628) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 13355992209000575352874) (lf 6936606350433440595976) (lf 13355992209000575352874) (lf 13355992209000575352874))) (node (node (lf 10805715085) (lf 3473751) (lf 7305793459875714990136) (lf 10805715085)) (node (lf 31339638579237) (lf 9298167903037351002136) (lf 31339638579237) (lf 31339638579237)) (node (lf 14832787653) (lf 1004410478438940684) (lf 14832787653) (lf 14832787653)) (node (lf 2007157) (lf 6789068428839538032652) (lf 2007157) (lf 2007157))) (node (node (lf 84626873552489231146975240) (lf 117660831105059) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 12416639157) (lf 13423247412) (lf 12416639157) (lf 12416639157)) (node (lf 9224371956382669815962) (lf 134155384815652) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 8389615707) (lf 1098955282677628940) (lf 8389615707) (lf 8389615707)))) (node (node (node (lf 13221666949) (lf 3350935) (lf 990883183660941348) (lf 13221666949)) (node (lf 221207) (lf 927848737702264884) (lf 221207) (lf 221207)) (node (lf 13490495621) (lf 927837185985052718) (lf 13490495621) (lf 13490495621)) (node (lf 7852564549) (lf 1004423676336767044) (lf 7852564549) (lf 7852564549))) (node (node (lf 80999653353768227677749252) (lf 3277113) (lf 9002857875967457067046) (lf 80999653353768227677749252)) (node (lf 90068884532266470469812234) (lf 8265069165716397735952) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1695823) (lf 122605479125012) (lf 1695823) (lf 1695823)) (node (lf 16913350884) (lf 747672307484622856) (lf 16913350884) (lf 16913350884))) (node (node (lf 12013756563) (lf 3473761) (lf 1098979471933440056) (lf 12013756563)) (node (lf 64325524299813) (lf 783712100156801052) (lf 64325524299813) (lf 64325524299813)) (node (lf 47834326425623) (lf 122605478903828) (lf 47834326425623) (lf 47834326425623)) (node (lf 139104933028021) (lf 990868890009763852) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 12416393365) (lf 878287699444989976) (lf 12416393365) (lf 12416393365)) (node (lf 103916399648939) (lf 13423296570) (lf 103916399648939) (lf 103916399648939)) (node (lf 12839492372788972978204) (lf 1004403883382341674) (lf 12839492372788972978204) (lf 12839492372788972978204)) (node (lf 68727732084829) (lf 1044916484390027284) (lf 68727732084829) (lf 68727732084829)))) (node (node (node (lf 13355835527) (lf 3178773) (lf 882806686598234148) (lf 13355835527)) (node (lf 1826959) (lf 131952334995532) (lf 1826959) (lf 1826959)) (node (lf 118210990497927) (lf 981883680853688372) (lf 118210990497927) (lf 118210990497927)) (node (lf 16577798375) (lf 945866978798223434) (lf 16577798375) (lf 16577798375))) (node (node (lf 1140973575) (lf 3211591) (lf 8117414162626811232298) (lf 1140973575)) (node (lf 11142328850567594852366) (lf 102264782405656) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 8781650092016033906830) (lf 1004400582565707784) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16040911023) (lf 7231889363602151653384) (lf 16040911023) (lf 16040911023))) (node (node (lf 10537312403) (lf 3441009) (lf 909834882237677636) (lf 10537312403)) (node (lf 846777897163571348) (lf 1116978477548535836) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 15101255881) (lf 81370236452884) (lf 15101255881) (lf 15101255881)) (node (lf 16577880279) (lf 6789203536828359393292) (lf 16577880279) (lf 16577880279))) (node (node (lf 14698111115) (lf 13087506460) (lf 14698111115) (lf 14698111115)) (node (lf 68723570860085) (lf 14630469708) (lf 68723570860085) (lf 68723570860085)) (node (lf 778319) (lf 1004411580500721714) (lf 778319) (lf 778319)) (node (lf 16980549821) (lf 7231925398996240449556) (lf 16980549821) (lf 16980549821))))) (node (node (node (node (lf 1204357) (lf 2023663) (lf 8560136008302017871892) (lf 1204357)) (node (lf 85837127663781805736280084) (lf 1638563) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 139100905971869) (lf 810743593928343596) (lf 139100905971869) (lf 139100905971869)) (node (lf 876647) (lf 1044957721445335096) (lf 876647) (lf 876647))) (node (node (lf 900803498022609028) (lf 3178789) (lf 111056043720740) (lf 900803498022609028)) (node (lf 417827) (lf 13422952464) (lf 417827) (lf 417827)) (node (lf 50033081294923) (lf 1008919579651211342) (lf 50033081294923) (lf 50033081294923)) (node (lf 9150666052579048063176) (lf 1098993765584724050) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 44531361898505) (lf 3260753) (lf 9002902918560800620594) (lf 44531361898505)) (node (lf 92487031319406406267060242) (lf 900819991233216536) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 12470512453668972421186) (lf 666609717040283660) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 8255332403) (lf 8117459179931387346952) (lf 8255332403) (lf 8255332403))) (node (node (lf 12282159251) (lf 3441021) (lf 9003002015344788996178) (lf 12282159251)) (node (lf 135801968320663) (lf 16912449580) (lf 135801968320663) (lf 135801968320663)) (node (lf 104576584825608357357895706) (lf 122608834625572) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 136905775456441) (lf 7453367388276404027404) (lf 136905775456441) (lf 136905775456441)))) (node (node (node (lf 4630585349) (lf 17248952545) (lf 8117513229723985657876) (lf 4630585349)) (node (lf 121508719730837) (lf 13086851116) (lf 121508719730837) (lf 121508719730837)) (node (lf 680003) (lf 123158724870188) (lf 680003) (lf 680003)) (node (lf 1892515) (lf 1098981670956818492) (lf 1892515) (lf 1892515))) (node (node (lf 11476885643) (lf 3359023) (lf 8117369124431514189862) (lf 11476885643)) (node (lf 100617059360903) (lf 810727102864588816) (lf 100617059360903) (lf 100617059360903)) (node (lf 44535388921925) (lf 8265105228598277226574) (lf 44535388921925) (lf 44535388921925)) (node (lf 1925291) (lf 8117197971152999383048) (lf 1925291) (lf 1925291))) (node (node (lf 1812111379) (lf 3391835) (lf 8560172056890246201400) (lf 1812111379)) (node (lf 33538661834773) (lf 98966515908636) (lf 33538661834773) (lf 33538661834773)) (node (lf 16443400341) (lf 76972189941772) (lf 16443400341) (lf 16443400341)) (node (lf 13724936103172250681444) (lf 7748299120674179547148) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 10330428900450345598984) (lf 89619861700624) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 12416622745) (lf 123157382692916) (lf 12416622745) (lf 12416622745)) (node (lf 53332555816989) (lf 1004406082137194534) (lf 53332555816989) (lf 53332555816989)) (node (lf 8255135803) (lf 8560280119092047478796) (lf 8255135803) (lf 8255135803)))) (node (node (node (lf 1543577607) (lf 3227913) (lf 882798990016725028) (lf 1543577607)) (node (lf 516111) (lf 109964250529850) (lf 516111) (lf 516111)) (node (lf 56630687948871) (lf 8265105211006091182126) (lf 56630687948871) (lf 56630687948871)) (node (lf 16443580645) (lf 1099000917779185732) (lf 16443580645) (lf 16443580645))) (node (node (lf 81000834017453136196747268) (lf 3522875) (lf 6789203553321033809962) (lf 81000834017453136196747268)) (node (lf 1053937981793255562) (lf 702645107706527768) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 61028197556295) (lf 122608834625599) (lf 61028197556295) (lf 61028197556295)) (node (lf 7584211047) (lf 846751500763168776) (lf 7584211047) (lf 7584211047))) (node (node (lf 15944596496403) (lf 3162467) (lf 882808886426894396) (lf 15944596496403)) (node (lf 93091568007182266614972436) (lf 1008892084880769052) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 12618104422856248573974) (lf 1004400583371014164) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 139104664461493) (lf 6789149493632830849036) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 6789122479188201341064) (lf 107212584615960) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 138001394393259) (lf 131953878499386) (lf 138001394393259) (lf 138001394393259)) (node (lf 16980353243) (lf 1004413778987139114) (lf 16980353243) (lf 16980353243)) (node (lf 14020102025499227619420) (lf 8117315071340380995604) (lf 14020102025499227619420) (lf 14020102025499227619420)))) (node (node (node (lf 1122313) (lf 3375385) (lf 990893079265738788) (lf 1122313)) (node (lf 6509830173) (lf 1008923977362178134) (lf 6509830173) (lf 6509830173)) (node (lf 7896134315035445444742) (lf 8265069185507607035956) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16040911015) (lf 1044946171204460618) (lf 16040911015) (lf 16040911015))) (node (node (lf 3154239495) (lf 3342663) (lf 1044928579018293290) (lf 3154239495)) (node (lf 16040452267) (lf 123155503644696) (lf 16040452267) (lf 16040452267)) (node (lf 62128917192783) (lf 1004410478170505224) (lf 62128917192783) (lf 62128917192783)) (node (lf 70926084153425) (lf 9002776794681489833992) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 12147957909) (lf 3539313) (lf 1044942872669454404) (lf 12147957909)) (node (lf 1098981675319574676) (lf 9150566931048665137180) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 2040033) (lf 990873288056496148) (lf 2040033) (lf 2040033)) (node (lf 16577650871) (lf 6936804511016068513804) (lf 16577650871) (lf 16577650871))) (node (node (lf 15944730714125) (lf 878301993364799516) (lf 15944730714125) (lf 15944730714125)) (node (lf 33538661785629) (lf 16912449612) (lf 33538661785629) (lf 33538661785629)) (node (lf 1827023) (lf 1004423675128807474) (lf 1827023) (lf 1827023)) (node (lf 1056887) (lf 9002812830075578630164) (lf 1056887) (lf 1056887)))))) (node (node (node (node (node (lf 90117) (lf 1007727) (lf 828743700665794580) (lf 90117)) (node (lf 18143888187405) (lf 963877533110681628) (lf 18143888187405) (lf 18143888187405)) (node (lf 95509714816837451367415836) (lf 131955757547606) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 12986944728738600452128) (lf 1099000916571226162) (lf 12986944728738600452128) (lf 12986944728738600452128))) (node (node (lf 1188963496839159812) (lf 3391773) (lf 990895278289027108) (lf 1188963496839159812)) (node (lf 10805813393) (lf 6715299469142098378768) (lf 10805813393) (lf 10805813393)) (node (lf 128106595147973) (lf 8265105215404137693238) (lf 128106595147973) (lf 128106595147973)) (node (lf 1908841) (lf 122609640030288) (lf 1908841) (lf 1908841))) (node (node (lf 11745239183) (lf 3293515) (lf 7453313365971596410930) (lf 11745239183)) (node (lf 1433745) (lf 837753097467297816) (lf 1433745) (lf 1433745)) (node (lf 62127843418129) (lf 74773166686216) (lf 62127843418129) (lf 62127843418129)) (node (lf 1657395039200673872) (lf 8560117987306438590472) (lf 1657395039200673872) (lf 1657395039200673872))) (node (node (lf 1237015) (lf 3342709) (lf 1098987168514834502) (lf 1237015)) (node (lf 93696104730989123407855638) (lf 12080021548) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 15101141145) (lf 1098959680724262932) (lf 15101141145) (lf 15101141145)) (node (lf 66528440295481) (lf 7748461250260765179916) (lf 66528440295481) (lf 66528440295481)))) (node (node (node (lf 1335431) (lf 8658067569) (lf 9002893894868871446548) (lf 1335431)) (node (lf 103914386186389) (lf 14362894422) (lf 103914386186389) (lf 103914386186389)) (node (lf 1548473) (lf 837768490630152236) (lf 1548473) (lf 1548473)) (node (lf 876579) (lf 891816086688284732) (lf 876579) (lf 876579))) (node (node (lf 2885804043) (lf 3326245) (lf 134148203872292) (lf 2885804043)) (node (lf 55528894341157) (lf 136349106503696) (lf 55528894341157) (lf 55528894341157)) (node (lf 99739700883462732043010058) (lf 1080987069293920352) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1117024664621449416) (lf 1099000919389798492) (lf 1117024664621449416) (lf 1117024664621449416))) (node (node (lf 10035389081661512728588) (lf 3227987) (lf 9003056040948131495986) (lf 10035389081661512728588)) (node (lf 6863008549520194945170) (lf 1134990677303197720) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 16309248211) (lf 765688908842614796) (lf 16309248211) (lf 16309248211)) (node (lf 16443662515) (lf 1044909887320621064) (lf 16443662515) (lf 16443662515))) (node (node (lf 7896026202252887867526) (lf 3408255) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1107986125593821334) (lf 113261375242286) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 138003542139035) (lf 115455096930340) (lf 138003542139035) (lf 138003542139035)) (node (lf 136905641238713) (lf 891789697402585100) (lf 136905641238713) (lf 136905641238713)))) (node (node (node (lf 4630683653) (lf 3195139) (lf 765703198936973348) (lf 4630683653)) (node (lf 8117414157133615939724) (lf 878301994572759086) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1613893) (lf 136347495530540) (lf 1613893) (lf 1613893)) (node (lf 1990819) (lf 1004413780731969604) (lf 1990819) (lf 1990819))) (node (node (lf 24740152582155) (lf 3309875) (lf 7453313359374526644262) (lf 24740152582155)) (node (lf 1035923583015338118) (lf 927851484065415184) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 51132458688525) (lf 8265123247394833252438) (lf 51132458688525) (lf 51132458688525)) (node (lf 15772246187) (lf 6936642379230459625480) (lf 15772246187) (lf 15772246187))) (node (node (lf 5570453523) (lf 3277149) (lf 909828285167910968) (lf 5570453523)) (node (lf 33538930286629) (lf 113260167282716) (lf 33538930286629) (lf 33538930286629)) (node (lf 1613973) (lf 990868890211549196) (lf 1613973) (lf 1613973)) (node (lf 13724936103172250566708) (lf 801717702841630732) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 10268893321) (lf 878304191582781456) (lf 10268893321) (lf 10268893321)) (node (lf 33539064487979) (lf 12214435894) (lf 33539064487979) (lf 33539064487979)) (node (lf 53332555702301) (lf 91265841102886) (lf 53332555702301) (lf 53332555702301)) (node (lf 16846315739) (lf 801722100888141844) (lf 16846315739) (lf 16846315739)))) (node (node (node (lf 4764917767) (lf 3293453) (lf 846774590507466788) (lf 4764917767)) (node (lf 1319055) (lf 123158725419104) (lf 1319055) (lf 1319055)) (node (lf 12027736546106338197510) (lf 8264979113515059462196) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7449944167) (lf 990900776048754758) (lf 7449944167) (lf 7449944167))) (node (node (lf 702640716170477700) (lf 3178821) (lf 7305739408983605051434) (lf 702640716170477700)) (node (lf 33538124898317) (lf 8043483061248158040088) (lf 33538124898317) (lf 33538124898317)) (node (lf 131405532717255) (lf 630578720997998600) (lf 131405532717255) (lf 131405532717255)) (node (lf 16175194347) (lf 990866690986508296) (lf 16175194347) (lf 16175194347))) (node (node (lf 10182728842672787832836) (lf 3178857) (lf 990895278289190972) (lf 10182728842672787832836)) (node (lf 103915996995733) (lf 7896026204447548293148) (lf 103915996995733) (lf 103915996995733)) (node (lf 16577650839) (lf 1004406080929234964) (lf 16577650839) (lf 16577650839)) (node (lf 8121147447) (lf 6567806579146423091212) (lf 8121147447) (lf 8121147447))) (node (node (lf 10537361555) (lf 107212584878104) (lf 10537361555) (lf 10537361555)) (node (lf 1126003273486450858) (lf 14631370842) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 139103322218653) (lf 1044928579018416170) (lf 139103322218653) (lf 139103322218653)) (node (lf 16980599029) (lf 7231889370199221420052) (lf 16980599029) (lf 16980599029))))) (node (node (node (node (lf 90119) (lf 2105595) (lf 9002839851673342902292) (lf 90119)) (node (lf 51129505521677) (lf 11678277678) (lf 51129505521677) (lf 51129505521677)) (node (lf 16980091067) (lf 138553095848026) (lf 16980091067) (lf 16980091067)) (node (lf 17248821469) (lf 891813887665029176) (lf 17248821469) (lf 17248821469))) (node (node (lf 110510650499205) (lf 3522845) (lf 945863679390810148) (lf 110510650499205)) (node (lf 1319065) (lf 900805697044971536) (lf 1319065) (lf 1319065)) (node (lf 128106595147913) (lf 113263120072780) (lf 128106595147913) (lf 128106595147913)) (node (lf 1621357445551800420) (lf 127558314950736) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 11745222791) (lf 3408207) (lf 9002839868166017318962) (lf 11745222791)) (node (lf 16107552912) (lf 1134990677302935576) (lf 16107552912) (lf 16107552912)) (node (lf 12396716465226540220432) (lf 990866691188293640) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 1974505) (lf 846751502105542664) (lf 1974505) (lf 1974505))) (node (node (lf 5838659603) (lf 3449251) (lf 990907372917112912) (lf 5838659603)) (node (lf 101717107957911) (lf 622636) (lf 101717107957911) (lf 101717107957911)) (node (lf 51133398278219) (lf 122606955348004) (lf 51133398278219) (lf 51133398278219)) (node (lf 13872528070710259515448) (lf 7231970430594467725324) (lf 13872528070710259515448) (lf 13872528070710259515448)))) (node (node (node (lf 1597579) (lf 8657969249) (lf 909808493958610964) (lf 1597579)) (node (lf 88521223348365) (lf 15033983072) (lf 88521223348365) (lf 88521223348365)) (node (lf 1515681) (lf 1008905279020367916) (lf 1515681) (lf 1515681)) (node (lf 1925349) (lf 103360469008444) (lf 1925349) (lf 1925349))) (node (node (lf 5033517067) (lf 3326247) (lf 1098999263142838308) (lf 5033517067)) (node (lf 10773348927598900822020) (lf 79169937834000) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 129207314800843) (lf 981902372551442508) (lf 129207314800843) (lf 129207314800843)) (node (lf 8255266891) (lf 630578717038575624) (lf 8255266891) (lf 8255266891))) (node (node (lf 9731956873) (lf 3359063) (lf 7748479288848530505784) (lf 9731956873)) (node (lf 8929061901273685835922) (lf 9150566928849641881624) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1728709) (lf 846753702135431180) (lf 1728709) (lf 1728709)) (node (lf 16846315699) (lf 9003056017858387312648) (lf 16846315699) (lf 16846315699))) (node (node (lf 18143619751945) (lf 3539327) (lf 18143619751945) (lf 18143619751945)) (node (lf 66524279136281) (lf 138550143057966) (lf 66524279136281) (lf 66524279136281)) (node (lf 8191345281055680184474) (lf 127550328922148) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16712016057) (lf 945832893065330700) (lf 16712016057) (lf 16712016057)))) (node (node (node (lf 13221568645) (lf 3293443) (lf 909818389160312868) (lf 13221568645)) (node (lf 270359) (lf 963877534318641198) (lf 270359) (lf 270359)) (node (lf 1459221259480481796) (lf 1135026961187029036) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 7852597349) (lf 945863680263340100) (lf 7852597349) (lf 7852597349))) (node (node (lf 42333143965709) (lf 3424567) (lf 7231970444888118886438) (lf 42333143965709)) (node (lf 32438747504683) (lf 927820693310636048) (lf 32438747504683) (lf 32438747504683)) (node (lf 51132458639373) (lf 8855446081551400173658) (lf 51132458639373) (lf 51132458639373)) (node (lf 138554573144292) (lf 8117233999950018412552) (lf 138554573144292) (lf 138554573144292))) (node (node (lf 14161191059) (lf 3375457) (lf 945857082321141816) (lf 14161191059)) (node (lf 64325255864357) (lf 131951865233436) (lf 64325255864357) (lf 64325255864357)) (node (lf 1098999269451923604) (lf 1098955282677751820) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 139104664576181) (lf 909804095509135372) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 10805780629) (lf 927820693310300176) (lf 10805780629) (lf 10805780629)) (node (lf 94902964506261946789871642) (lf 131953610063926) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 12839366271999406604316) (lf 1044957720237375526) (lf 12839366271999406604316) (lf 12839366271999406604316)) (node (lf 16846119099) (lf 909808493555646484) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 11208302727) (lf 3457297) (lf 1044932977064558628) (lf 11208302727)) (node (lf 1826971) (lf 117660831105100) (lf 1826971) (lf 1826971)) (node (lf 127007486189767) (lf 1008916279774150708) (lf 127007486189767) (lf 127007486189767)) (node (lf 7449927719) (lf 1099000917913403462) (lf 7449927719) (lf 7449927719))) (node (node (lf 85771571798148) (lf 3293509) (lf 9002839863767970807850) (lf 85771571798148)) (node (lf 1351112876580225036) (lf 95667712540696) (lf 1351112876580225036) (lf 1351112876580225036)) (node (lf 999912930287337614) (lf 74773166325768) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16040943823) (lf 6936723444023752441864) (lf 16040943823) (lf 16040943823))) (node (node (lf 10182836931263069331460) (lf 3391851) (lf 9003002003250161090620) (lf 10182836931263069331460)) (node (lf 134702859493557) (lf 963856087936237596) (lf 134702859493557) (lf 134702859493557)) (node (lf 1761481) (lf 1004411578487455764) (lf 1761481) (lf 1761481)) (node (lf 16712130791) (lf 7453250294686092181516) (lf 16712130791) (lf 16712130791))) (node (node (lf 12550627475) (lf 981891931351760920) (lf 12550627475) (lf 12550627475)) (node (lf 1548349) (lf 16913072252) (lf 1548349) (lf 1548349)) (node (lf 794719) (lf 1004406082942500914) (lf 794719) (lf 794719)) (node (lf 17249050845) (lf 9002776801278559600660) (lf 17249050845) (lf 17249050845))))) (node (node (node (node (lf 77978150488493595035746308) (lf 2056439) (lf 846758099175309332) (lf 77978150488493595035746308)) (node (lf 51131384569869) (lf 13087719478) (lf 51131384569869) (lf 51131384569869)) (node (lf 12685058205) (lf 136355548954736) (lf 12685058205) (lf 12685058205)) (node (lf 876645) (lf 945857083193573432) (lf 876645) (lf 876645))) (node (node (lf 900799099506311300) (lf 3473695) (lf 108857020432420) (lf 900799099506311300)) (node (lf 303139) (lf 98965710602256) (lf 303139) (lf 303139)) (node (lf 15638012041) (lf 136352864600140) (lf 15638012041) (lf 15638012041)) (node (lf 136905372803303) (lf 1004423677276291154) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 1187857) (lf 3178833) (lf 9002857882564526833714) (lf 1187857)) (node (lf 32439150206995) (lf 8043591147639215128600) (lf 32439150206995) (lf 32439150206995)) (node (lf 63228026216531) (lf 1098953083654234120) (lf 63228026216531) (lf 63228026216531)) (node (lf 7852679219) (lf 9002857859474782650376) (lf 7852679219) (lf 7852679219))) (node (node (lf 10268893319) (lf 3375485) (lf 1098999263142838352) (lf 10268893319)) (node (lf 135802102669463) (lf 15033172012) (lf 135802102669463) (lf 135802102669463)) (node (lf 50033349713947) (lf 107758515421220) (lf 50033349713947) (lf 50033349713947)) (node (lf 16712130805) (lf 8117414146134136815628) (lf 16712130805) (lf 16712130805)))) (node (node (node (lf 872488965) (lf 2105597) (lf 990873288056635412) (lf 872488965)) (node (lf 121508719763613) (lf 16644595832) (lf 121508719763613) (lf 121508719763613)) (node (lf 565315) (lf 13422395436) (lf 565315) (lf 565315)) (node (lf 1925351) (lf 1004423675799896124) (lf 1925351) (lf 1925351))) (node (node (lf 13624254603) (lf 3391789) (lf 7231889380094826070054) (lf 13624254603)) (node (lf 10847144912193109418018) (lf 783705505100316688) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 1053955576127045770) (lf 1135026961187029068) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1958123) (lf 7231754255613330292744) (lf 1958123) (lf 1958123))) (node (node (lf 10805715081) (lf 3490135) (lf 7453367412465659838520) (lf 10805715081)) (node (lf 31339638579221) (lf 9298275989428408090648) (lf 31339638579221) (lf 31339638579221)) (node (lf 14832787605) (lf 1004411577950584844) (lf 14832787605) (lf 14832787605)) (node (lf 68727597867123) (lf 6936642381429482881036) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 10330320810210796666888) (lf 878285499884830736) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 101717107974297) (lf 12080218164) (lf 101717107974297) (lf 101717107974297)) (node (lf 1810525) (lf 1004396186532397094) (lf 1810525) (lf 1810525)) (node (lf 8389615675) (lf 8117513225325939146764) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 882786900221427845) (lf 3482023) (lf 1098969576328445988) (lf 882786900221427845)) (node (lf 221199) (lf 981891933230809140) (lf 221199) (lf 221199)) (node (lf 15369543813) (lf 1008901980485681198) (lf 15369543813) (lf 15369543813)) (node (lf 7852564517) (lf 1044942872669577284) (lf 7852564517) (lf 7852564517))) (node (node (lf 81000833945388945089052676) (lf 3359035) (lf 7453367402570055188518) (lf 81000833945388945089052676)) (node (lf 129204361715851) (lf 8265105194513416765456) (lf 129204361715851) (lf 129204361715851)) (node (lf 44535523139655) (lf 14965792804) (lf 44535523139655) (lf 44535523139655)) (node (lf 16913400036) (lf 765686706262540296) (lf 16913400036) (lf 16913400036))) (node (node (lf 14161240211) (lf 3490145) (lf 8117513249515194957880) (lf 14161240211)) (node (lf 64325524299797) (lf 810733698323677212) (lf 64325524299797) (lf 64325524299797)) (node (lf 12618104422856248672326) (lf 747678908379611156) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 16712114405) (lf 1044912086343516172) (lf 16712114405) (lf 16712114405))) (node (node (lf 10805780617) (lf 10939990040) (lf 10805780617) (lf 10805780617)) (node (lf 103916399648923) (lf 12482871354) (lf 103916399648923) (lf 103916399648923)) (node (lf 15101305051) (lf 882798991828877354) (lf 15101305051) (lf 15101305051)) (node (lf 68727732084797) (lf 1098959680723779604) (lf 68727732084797) (lf 68727732084797)))) (node (node (node (lf 11208417415) (lf 3277077) (lf 891813885987192868) (lf 11208417415)) (node (lf 999887088542466190) (lf 963883583041880142) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 127008023109831) (lf 1008905279020564532) (lf 127008023109831) (lf 127008023109831)) (node (lf 15638257863) (lf 1004418179181199434) (lf 15638257863) (lf 15638257863))) (node (node (lf 3154255887) (lf 3227975) (lf 9002857878166480322602) (lf 3154255887)) (node (lf 11142328850567594819598) (lf 13423018008) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 53331750412365) (lf 1004403881100640264) (lf 53331750412365) (lf 53331750412365)) (node (lf 16040714415) (lf 765686708812726280) (lf 16040714415) (lf 16040714415))) (node (node (lf 12147925139) (lf 3457393) (lf 8117477227315245695044) (lf 12147925139)) (node (lf 1098981675520925874) (lf 1134992876326453276) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 16711950551) (lf 122605479264276) (lf 16711950551) (lf 16711950551)) (node (lf 16577880247) (lf 6936777489418304241676) (lf 16577880247) (lf 16577880247))) (node (node (lf 14698373275) (lf 107212853051420) (lf 14698373275) (lf 14698373275)) (node (lf 33539064438813) (lf 15033172044) (lf 33539064438813) (lf 33539064438813)) (node (lf 1843423) (lf 1004413779524010034) (lf 1843423) (lf 1843423)) (node (lf 16980353213) (lf 801722102901522452) (lf 16980353213) (lf 16980353213))))) (node (node (node (node (lf 1335429) (lf 2023647) (lf 9002857866071852417044) (lf 1335429)) (node (lf 85837127663781805736280076) (lf 1638595) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1135011022429913244) (lf 819750793317302316) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 942183) (lf 1098979471933562936) (lf 942183) (lf 942183))) (node (node (lf 1138699) (lf 3195173) (lf 990902974870536228) (lf 1138699)) (node (lf 1368227) (lf 9664299024) (lf 1368227) (lf 1368227)) (node (lf 58829979623499) (lf 1080977173689270350) (lf 58829979623499) (lf 58829979623499)) (node (lf 1117024664621465828) (lf 1099000918718709842) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 18143082815497) (lf 3293521) (lf 9002920932959310135346) (lf 18143082815497)) (node (lf 102816619602099) (lf 109961363947544) (lf 102816619602099) (lf 102816619602099)) (node (lf 12470404365078690807826) (lf 1004384090159480844) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 7718199347) (lf 9002902895471056437256) (lf 7718199347) (lf 7718199347))) (node (node (lf 14429642899) (lf 3506557) (lf 9003056064037875679324) (lf 14429642899)) (node (lf 828762948696850582) (lf 98967723868206) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 121510733439179) (lf 111057050353700) (lf 121510733439179) (lf 121510733439179)) (node (lf 16712130745) (lf 882782498147827724) (lf 16712130745) (lf 16712130745)))) (node (node (node (lf 1409392645) (lf 2105585) (lf 9002956945263654748180) (lf 1409392645)) (node (lf 121508719730829) (lf 119859854393388) (lf 121508719730829) (lf 121508719730829)) (node (lf 1614019) (lf 113254932774956) (lf 1614019) (lf 1614019)) (node (lf 1990891) (lf 1099000917242314812) (lf 1990891) (lf 1990891))) (node (node (lf 13624369291) (lf 3408175) (lf 9002812839971183280166) (lf 13624369291)) (node (lf 127005875364007) (lf 8264952072126085890064) (lf 127005875364007) (lf 127005875364007)) (node (lf 51132727140427) (lf 8265123242996786741326) (lf 51132727140427) (lf 51132727140427)) (node (lf 16040943819) (lf 666607514057605128) (lf 16040943819) (lf 16040943819))) (node (node (lf 3422724115) (lf 3440987) (lf 891813886658396216) (lf 3422724115)) (node (lf 64325524299827) (lf 100066027552796) (lf 64325524299827) (lf 64325524299827)) (node (lf 1810629) (lf 122604942393356) (lf 1810629) (lf 1810629)) (node (lf 112434676557187077582389300) (lf 8117234002149041668108) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 10330428900450345582600) (lf 107212047745040) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 16711622837) (lf 131953475846196) (lf 16711622837) (lf 16711622837)) (node (lf 68725718605901) (lf 882796792805621798) (lf 68725718605901) (lf 68725718605901)) (node (lf 16980599027) (lf 9003001976861882023948) (lf 16980599027) (lf 16980599027)))) (node (node (node (lf 2617319431) (lf 3260681) (lf 93463857414180) (lf 2617319431)) (node (lf 778255) (lf 13423370316) (lf 778255) (lf 778255)) (node (lf 47834057990151) (lf 9150593962542034059310) (lf 47834057990151) (lf 47834057990151)) (node (lf 15638241477) (lf 1004413780866187334) (lf 15638241477) (lf 15638241477))) (node (node (lf 81000834017453136398098436) (lf 3277117) (lf 801734197529428010) (lf 81000834017453136398098436)) (node (lf 1053944578863022218) (lf 6641530511643681980440) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 43435743043599) (lf 122609103093823) (lf 43435743043599) (lf 43435743043599)) (node (lf 7584211023) (lf 882780298319003656) (lf 7584211023) (lf 7584211023))) (node (node (lf 29138736029715) (lf 3195235) (lf 8117450201319434911804) (lf 29138736029715)) (node (lf 93091568025198314593222676) (lf 900818891990007836) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 14430134471) (lf 828743699524943892) (lf 14430134471) (lf 14430134471)) (node (lf 16980549813) (lf 6936723446222775697420) (lf 16980549813) (lf 16980549813))) (node (node (lf 1269787) (lf 878297595049787416) (lf 1269787) (lf 1269787)) (node (lf 102816351084699) (lf 136351925076026) (lf 102816351084699) (lf 102816351084699)) (node (lf 14832853149) (lf 93464864358442) (lf 14832853149) (lf 14832853149)) (node (lf 14020102025499227619388) (lf 9002758786880050085908) (lf 14020102025499227619388) (lf 14020102025499227619388)))) (node (node (node (lf 13745036271621) (lf 3408153) (lf 1044936275599491108) (lf 13745036271621)) (node (lf 2214797329) (lf 1080981571400237142) (lf 2214797329) (lf 2214797329)) (node (lf 8486430125394151096454) (lf 9298086853637220974644) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16577781959) (lf 1044957722653294666) (lf 16577781959) (lf 16577781959))) (node (node (lf 5301723143) (lf 3162443) (lf 1098971775352045610) (lf 5301723143)) (node (lf 11745419407) (lf 131951596797976) (lf 11745419407) (lf 11745419407)) (node (lf 53331750412305) (lf 891787499385962504) (lf 53331750412305) (lf 53331750412305)) (node (lf 1657395039200723048) (lf 8117369107938839773192) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 10537312389) (lf 3178869) (lf 1098986069003206724) (lf 10537312389)) (node (lf 1098981675520925844) (lf 9298140883638609985564) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 1843353) (lf 990873288258060308) (lf 1843353) (lf 1843353)) (node (lf 9150697582724241866934) (lf 7231952416195958210572) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 33537051025429) (lf 878304192388087836) (lf 33537051025429) (lf 33537051025429)) (node (lf 68723570810925) (lf 123159127523406) (lf 68723570810925) (lf 68723570810925)) (node (lf 1843297) (lf 1044932977064927282) (lf 1843297) (lf 1843297)) (node (lf 1056879) (lf 6936804515414115024916) (lf 1056879) (lf 1056879)))))) (node (node (node (node (node (lf 155653) (lf 974959) (lf 7748461254658811691028) (lf 155653)) (node (lf 33537319477269) (lf 1008913529384468508) (lf 33537319477269) (lf 33537319477269)) (node (lf 11658900734476825231388) (lf 123159932829786) (lf 11658900734476825231388) (lf 11658900734476825231388)) (node (lf 12987084341976450695200) (lf 1004406083345154104) (lf 12987084341976450695200) (lf 12987084341976450695200))) (node (node (lf 84122371432583) (lf 3440925) (lf 1098981670956531748) (lf 84122371432583)) (node (lf 1319069) (lf 7895891089861657165840) (lf 1319069) (lf 1319069)) (node (lf 110514274869385) (lf 981894682412531770) (lf 110514274869385) (lf 110514274869385)) (node (lf 66528037642341) (lf 120952655151184) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 13892722831) (lf 3342667) (lf 828760193340211250) (lf 13892722831)) (node (lf 1974447) (lf 83567984345112) (lf 1974447) (lf 1974447)) (node (lf 62128917192721) (lf 122604673957896) (lf 62128917192721) (lf 62128917192721)) (node (lf 16175194345) (lf 9002839845076273135624) (lf 16175194345) (lf 16175194345))) (node (node (lf 3691192343) (lf 3252619) (lf 9002956972751445442630) (lf 3691192343)) (node (lf 93696104730989123407757334) (lf 12214255660) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 16711753881) (lf 1099000914557960212) (lf 16711753881) (lf 16711753881)) (node (lf 70926621122665) (lf 8117396131735627300876) (lf 70926621122665) (lf 70926621122665)))) (node (node (node (lf 1597575) (lf 8658067553) (lf 891794095449096212) (lf 1597575)) (node (lf 103914386186381) (lf 14631067738) (lf 103914386186381) (lf 103914386186381)) (node (lf 12685090977) (lf 109963242799148) (lf 12685090977) (lf 12685090977)) (node (lf 942147) (lf 1004411581171810364) (lf 942147) (lf 942147))) (node (node (lf 5033287691) (lf 3162407) (lf 990907372917112868) (lf 5033287691)) (node (lf 10773132750418740527108) (lf 138548129792016) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 99740291179273090748661770) (lf 963883575726948428) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1925227) (lf 1099005860212703327) (lf 1925227) (lf 1925227))) (node (node (lf 10035389081661512728584) (lf 3277139) (lf 7231970454783723536440) (lf 10035389081661512728584)) (node (lf 8929061901273753084066) (lf 8043708241229526974488) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 14698569875) (lf 801717705861644300) (lf 14698569875) (lf 14698569875)) (node (lf 16577880275) (lf 1098953083654373384) (lf 16577880275) (lf 16577880275))) (node (node (lf 1253401) (lf 3441023) (lf 1253401) (lf 1253401)) (node (lf 1515577) (lf 123156980039726) (lf 1515577) (lf 1515577)) (node (lf 138003407855819) (lf 122609640030244) (lf 138003407855819) (lf 138003407855819)) (node (lf 16712114361) (lf 7748524300655548481548) (lf 16712114361) (lf 16712114361)))) (node (node (node (lf 4630814725) (lf 3219847) (lf 828753594659684388) (lf 4630814725)) (node (lf 8117414155484147122316) (lf 878304193596047406) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1459221259950268482) (lf 1008919572671741996) (lf 1459221259950268482) (lf 1459221259950268482)) (node (lf 1597603) (lf 107757508788287) (lf 1597603) (lf 1597603))) (node (node (lf 24740957888523) (lf 3326259) (lf 828753596270444582) (lf 24740957888523)) (node (lf 1035927981061849222) (lf 981894679593959440) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 51132727140421) (lf 9298140915524447191126) (lf 51132727140421) (lf 51132727140421)) (node (lf 16980517099) (lf 7305577260705321746440) (lf 16980517099) (lf 16980517099))) (node (node (lf 10134659219) (lf 3293533) (lf 7748542339243313807416) (lf 10134659219)) (node (lf 33538930286613) (lf 117658213859356) (lf 33538930286613) (lf 33538930286613)) (node (lf 2007189) (lf 1004423672578670604) (lf 2007189) (lf 2007189)) (node (lf 139104933028083) (lf 828739301008506892) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 12416393367) (lf 109964250185744) (lf 12416393367) (lf 12416393367)) (node (lf 33539064487963) (lf 117659958689846) (lf 33539064487963) (lf 33539064487963)) (node (lf 68725987057693) (lf 122606687223846) (lf 68725987057693) (lf 68725987057693)) (node (lf 16846315707) (lf 828743699055018004) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 4765048839) (lf 3326221) (lf 882803388063301668) (lf 4765048839)) (node (lf 1826977) (lf 123158725681248) (lf 1826977) (lf 1826977)) (node (lf 12027736550504384708614) (lf 109963242995764) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7986815079) (lf 1004423676470984774) (lf 7986815079) (lf 7986815079))) (node (node (lf 79174300680324) (lf 3195205) (lf 828755795293700138) (lf 79174300680324)) (node (lf 33538124849165) (lf 8264843990133075312664) (lf 33538124849165) (lf 33538124849165)) (node (lf 113813078204559) (lf 1004379691844468744) (lf 113813078204559) (lf 113813078204559)) (node (lf 16175194343) (lf 1044909887320260616) (lf 16175194343) (lf 16175194343))) (node (node (lf 10182836931263069331474) (lf 3211625) (lf 1098981670956695612) (lf 10182836931263069331474)) (node (lf 134702859460787) (lf 109961632383004) (lf 134702859460787) (lf 134702859460787)) (node (lf 135804116066455) (lf 882786897200971796) (lf 135804116066455) (lf 135804116066455)) (node (lf 7986798647) (lf 6789167508031340363788) (lf 7986798647) (lf 7986798647))) (node (node (lf 10537361547) (lf 927848735823216664) (lf 10537361547) (lf 10537361547)) (node (lf 1126003273486450842) (lf 15034024032) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 16980353181) (lf 1044957720505810986) (lf 16980353181) (lf 16980353181)) (node (lf 16980599005) (lf 7453250299084138692628) (lf 16980599005) (lf 16980599005))))) (node (node (node (node (lf 155655) (lf 2105591) (lf 7231970434992514236436) (lf 155655)) (node (lf 33537050976269) (lf 12080930868) (lf 33537050976269) (lf 33537050976269)) (node (lf 103916399665309) (lf 131956428636256) (lf 103916399665309) (lf 103916399665309)) (node (lf 15101304993) (lf 1004411580903374904) (lf 15101304993) (lf 15101304993))) (node (node (lf 110511187435657) (lf 3359007) (lf 990899676335603748) (lf 110511187435657)) (node (lf 1319057) (lf 702640711807500304) (lf 1319057) (lf 1319057)) (node (lf 15638012101) (lf 117661166649420) (lf 15638012101) (lf 15638012101)) (node (lf 1621361843598311524) (lf 134148203995216) (lf 1621361843598311524) (lf 1621361843598311524))) (node (node (lf 13892706439) (lf 3457359) (lf 7231970451485188653106) (lf 13892706439)) (node (lf 1466419) (lf 8043564126041450856472) (lf 1466419) (lf 1466419)) (node (lf 12396716473473078771728) (lf 1004423672310235144) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 2105585) (lf 7748479262460251439112) (lf 2105585) (lf 2105585))) (node (node (lf 5838659591) (lf 3506553) (lf 1044950569250865232) (lf 5838659591)) (node (lf 135802102669491) (lf 13825065004) (lf 135802102669491) (lf 135802102669491)) (node (lf 51133398278171) (lf 122607492284452) (lf 51133398278171) (lf 51133398278171)) (node (lf 13872496543863466164280) (lf 7453331359479384997900) (lf 13872496543863466164280) (lf 13872496543863466164280)))) (node (node (node (lf 1597587) (lf 17249050873) (lf 8117477200926966628372) (lf 1597587)) (node (lf 103914654638229) (lf 16107462768) (lf 103914654638229) (lf 103914654638229)) (node (lf 2105529) (lf 1080962874132037676) (lf 2105529) (lf 2105529)) (node (lf 1990885) (lf 122608163618876) (lf 1990885) (lf 1990885))) (node (node (lf 9597722763) (lf 3162411) (lf 1099005860212703268) (lf 9597722763)) (node (lf 88255274414894044026257412) (lf 927820693310373904) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 120410416439435) (lf 1008923970718318668) (lf 120410416439435) (lf 120410416439435)) (node (lf 8255266859) (lf 6272523563778688778248) (lf 8255266859) (lf 8255266859))) (node (node (lf 88520417976457) (lf 3408215) (lf 8560136028093227171896) (lf 88520417976457)) (node (lf 1482805) (lf 9298140881439586730008) (lf 1482805) (lf 1482805)) (node (lf 2007251) (lf 1004406080392364044) (lf 2007251) (lf 2007251)) (node (lf 16309182643) (lf 666609713080860684) (lf 16309182643) (lf 16309182643))) (node (node (lf 31337759285257) (lf 107212047671312) (lf 31337759285257) (lf 31337759285257)) (node (lf 66524279119897) (lf 100067638165556) (lf 66524279119897) (lf 66524279119897)) (node (lf 9224371956933029675162) (lf 127558314950692) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 9445854497302812360888) (lf 990868890010124300) (lf 9445854497302812360888) (lf 9445854497302812360888)))) (node (node (node (lf 10000375941) (lf 3318163) (lf 91264834125860) (lf 10000375941)) (node (lf 270351) (lf 109964250480692) (lf 270351) (lf 270351)) (node (lf 11953940561512599404548) (lf 1080987063388209196) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 7047258181) (lf 1004418178778546244) (lf 7047258181) (lf 7047258181))) (node (node (lf 42334217707533) (lf 3506487) (lf 846767994779959334) (lf 42334217707533)) (node (lf 90067113590792198824411146) (lf 1008885487811264528) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 12249052440094493458444) (lf 9150593986731289870426) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 16108044516) (lf 8559955857719852957704) (lf 16108044516) (lf 16108044516))) (node (node (lf 12013723795) (lf 3408225) (lf 990893079265935416) (lf 12013723795)) (node (lf 64325255864341) (lf 136349911810076) (lf 64325255864341) (lf 64325255864341)) (node (lf 1761367) (lf 1099000914021089292) (lf 1761367) (lf 1761367)) (node (lf 139104933028069) (lf 76971182948364) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 101715094446217) (lf 927848735286345744) (lf 101715094446217) (lf 101715094446217)) (node (lf 94905178124558541550665754) (lf 136351656640566) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 12839492374438441861148) (lf 1098969576328912934) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 9298289549712696230074) (lf 81369229459476) (lf 9298289549712696230074) (lf 9298289549712696230074)))) (node (node (node (lf 13355786375) (lf 3490065) (lf 1098976173398310948) (lf 13355786375)) (node (lf 1237135) (lf 123156241842252) (lf 1237135) (lf 1237135)) (node (lf 113812943986823) (lf 1080973873812209716) (lf 113812943986823) (lf 113812943986823)) (node (lf 6912794663) (lf 111057050402890) (lf 6912794663) (lf 6912794663))) (node (node (lf 1171471) (lf 3342661) (lf 7231970447087142141994) (lf 1171471)) (node (lf 1433647) (lf 98966247473176) (lf 1433647) (lf 1433647)) (node (lf 1071978770998050958) (lf 122604673597448) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16040943791) (lf 9002758780282980319240) (lf 16040943791) (lf 16040943791))) (node (node (lf 86321931657363) (lf 3285391) (lf 9003056046445689634876) (lf 86321931657363)) (node (lf 134702591025301) (lf 981870486714155036) (lf 134702591025301) (lf 134702591025301)) (node (lf 2040023) (lf 909808494965243924) (lf 2040023) (lf 2040023)) (node (lf 16712130775) (lf 765688907835981836) (lf 16712130775) (lf 16712130775))) (node (node (lf 14698111123) (lf 1008913529116033048) (lf 14698111123) (lf 14698111123)) (node (lf 33539064504365) (lf 13825065036) (lf 33539064504365) (lf 33539064504365)) (node (lf 778331) (lf 882803389875388466) (lf 778331) (lf 778331)) (node (lf 17249050813) (lf 6789203541226405904404) (lf 17249050813) (lf 17249050813))))) (node (node (node (node (lf 1106053) (lf 2056431) (lf 7748479269057321205780) (lf 1106053)) (node (lf 85835946946058649289785356) (lf 12483584058) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 16980091061) (lf 138554572243056) (lf 16980091061) (lf 16980091061)) (node (lf 942181) (lf 1004418177973239864) (lf 942181) (lf 942181))) (node (node (lf 900803497552822404) (lf 3490079) (lf 945864778902454308) (lf 900803497552822404)) (node (lf 319523) (lf 100065222246416) (lf 319523) (lf 319523)) (node (lf 1044945627757707400) (lf 138551887888460) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 132506789404873) (lf 1044950569250971730) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 9346855575561) (lf 3211601) (lf 882803388868755506) (lf 9346855575561)) (node (lf 92487031301390908245950482) (lf 8264952076524132401176) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 50033618214931) (lf 1098953083654496264) (lf 50033618214931) (lf 50033618214931)) (node (lf 7986896979) (lf 882780299124572168) (lf 7986896979) (lf 7986896979))) (node (node (lf 12282175639) (lf 3391869) (lf 1099005860212703312) (lf 12282175639)) (node (lf 135801968418983) (lf 16107044908) (lf 135801968418983) (lf 135801968418983)) (node (lf 67626072629275) (lf 122608700391460) (lf 67626072629275) (lf 67626072629275)) (node (lf 136905775554745) (lf 8560136003903971360780) (lf 136905775554745) (lf 136905775554745)))) (node (node (node (lf 1409359877) (lf 17249018097) (lf 1044916484390387732) (lf 1409359877)) (node (lf 103914386137229) (lf 16912769148) (lf 103914386137229) (lf 103914386137229)) (node (lf 581699) (lf 113263120072748) (lf 581699) (lf 581699)) (node (lf 1990887) (lf 1044938474623066172) (lf 1990887) (lf 1990887))) (node (node (lf 11476787339) (lf 3457325) (lf 765703201487142950) (lf 11476787339)) (node (lf 10847144907794593103878) (lf 6862999522521609830416) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1053962173196812426) (lf 1117015860944044108) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 2056427) (lf 630578719991365640) (lf 2056427) (lf 2056427))) (node (node (lf 720655664502898824) (lf 3539287) (lf 882806687403638840) (lf 720655664502898824)) (node (lf 64325255864371) (lf 10469343260) (lf 64325255864371) (lf 64325255864371)) (node (lf 16443400389) (lf 909804096918732812) (lf 16443400389) (lf 16443400389)) (node (lf 68727597867109) (lf 7231790286609372577804) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 10330428900450345598996) (lf 878287698908119056) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 12416639129) (lf 113261777895476) (lf 12416639129) (lf 12416639129)) (node (lf 53332555817037) (lf 1004400584578973734) (lf 53332555817037) (lf 53332555817037)) (node (lf 8255332443) (lf 8560235083095773691916) (lf 8255332443) (lf 8255332443)))) (node (node (node (lf 1105927) (lf 3178761) (lf 801734195516096548) (lf 1105927)) (node (lf 188431) (lf 1008913530995081268) (lf 188431) (lf 188431)) (node (lf 1026930679425286276) (lf 1116988373153185838) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 6778560549) (lf 1044957722250641476) (lf 6778560549) (lf 6778560549))) (node (node (lf 81000834017446539126980612) (lf 3391803) (lf 882796791798988838) (lf 81000834017446539126980612)) (node (lf 837765199679471754) (lf 8265123208911926280208) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 61028331806795) (lf 122606687084582) (lf 61028331806795) (lf 61028331806795)) (node (lf 1957999) (lf 801715503818375176) (lf 1957999) (lf 1957999))) (node (node (lf 14161436819) (lf 3514795) (lf 9003002001051137835064) (lf 14161436819)) (node (lf 64324987297813) (lf 109961632120860) (lf 64324987297813) (lf 64324987297813)) (node (lf 12617996332616565440534) (lf 1004393986301149204) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 16712114357) (lf 1098955282677268492) (lf 16712114357) (lf 16712114357))) (node (node (lf 12416458905) (lf 13087473688) (lf 12416458905) (lf 12416458905)) (node (lf 138001394393267) (lf 113262180548666) (lf 138001394393267) (lf 138001394393267)) (node (lf 139103322218715) (lf 1004410480452206634) (lf 139103322218715) (lf 139103322218715)) (node (lf 70926889558109) (lf 6789149498030877360148) (lf 70926889558109) (lf 70926889558109)))) (node (node (node (lf 13355901063) (lf 3293461) (lf 909828284765110308) (lf 13355901063)) (node (lf 2214830105) (lf 981902379597906006) (lf 2214830105) (lf 2214830105)) (node (lf 118211393151111) (lf 1135006070465986612) (lf 118211393151111) (lf 118211393151111)) (node (lf 15638257831) (lf 990902975072010314) (lf 15638257831) (lf 15638257831))) (node (node (lf 5301739535) (lf 3260743) (lf 882798990822244394) (lf 5301739535)) (node (lf 11745452199) (lf 10201169944) (lf 11745452199) (lf 11745452199)) (node (lf 62127843434573) (lf 1004406080123928584) (lf 62127843434573) (lf 62127843434573)) (node (lf 8855513644349823500462) (lf 8117333079141820743688) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 10537345173) (lf 3482023) (lf 945863679390908484) (lf 10537345173)) (node (lf 9002857885867424759956) (lf 7896134290838605381660) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 15101255833) (lf 945837291984273428) (lf 15101255833) (lf 15101255833)) (node (lf 16577781975) (lf 7748434228663000907788) (lf 16577781975) (lf 16577781975))) (node (node (lf 8043618171440365453450) (lf 878297595318222876) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 68723570860077) (lf 16107044940) (lf 68723570860077) (lf 68723570860077)) (node (lf 1827035) (lf 122607492530226) (lf 1827035) (lf 1827035)) (node (lf 9445872513900345000124) (lf 8117369114535909539860) (lf 9445872513900345000124) (lf 9445872513900345000124))))) (node (node (node (node (lf 1597573) (lf 1958111) (lf 7453367392674450538516) (lf 1597573)) (node (lf 85837127663780156267462668) (lf 1335372) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 516155) (lf 837765192095219756) (lf 516155) (lf 516155)) (node (lf 843843) (lf 1099000916973879352) (lf 843843) (lf 843843))) (node (node (lf 1812045835) (lf 3227941) (lf 115454224498724) (lf 1812045835)) (node (lf 1400995) (lf 113259361976336) (lf 1400995) (lf 1400995)) (node (lf 50032947060747) (lf 981902379933450326) (lf 50032947060747) (lf 50032947060747)) (node (lf 1080992019110461640) (lf 1044956066809110620) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 44531361882121) (lf 3342673) (lf 990889780731052082) (lf 44531361882121)) (node (lf 100617462112403) (lf 927825091357147160) (lf 100617462112403) (lf 100617462112403)) (node (lf 12470512451469747699730) (lf 76972189581324) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 16577896691) (lf 9002920909869565952008) (lf 16577896691) (lf 16577896691))) (node (node (lf 12282159239) (lf 3539325) (lf 12282159239) (lf 12282159239)) (node (lf 1107986675685277862) (lf 100067235512366) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 138003542139091) (lf 122609103093796) (lf 138003542139091) (lf 138003542139091)) (node (lf 17249018101) (lf 8117450174931155845132) (lf 17249018101) (lf 17249018101)))) (node (node (node (lf 2483134469) (lf 2105569) (lf 8560280123490093989908) (lf 2483134469)) (node (lf 6936696433977169445004) (lf 123156241842220) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1630403) (lf 117653516156972) (lf 1630403) (lf 1630403)) (node (lf 1925315) (lf 891820484734795844) (lf 1925315) (lf 1925315))) (node (node (lf 13624500363) (lf 3506479) (lf 6936804525309719674918) (lf 13624500363)) (node (lf 127005338427527) (lf 9297969740255699828752) (lf 127005338427527) (lf 127005338427527)) (node (lf 44535388921869) (lf 9150566958536455831630) (lf 44535388921869) (lf 44535388921869)) (node (lf 16040943787) (lf 6272559592575707807752) (lf 16040943787) (lf 16040943787))) (node (node (lf 5570207763) (lf 3490139) (lf 7748524324844804292664) (lf 5570207763)) (node (lf 29140480991253) (lf 102265050841116) (lf 29140480991253) (lf 29140480991253)) (node (lf 2007261) (lf 945832893937762316) (lf 2007261) (lf 2007261)) (node (lf 13724936103172250681396) (lf 9002677717688710758412) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 84122774184073) (lf 878300893047848976) (lf 84122774184073) (lf 84122774184073)) (node (lf 16711622809) (lf 136351522422836) (lf 16711622809) (lf 16711622809)) (node (lf 51133398229021) (lf 1004410480183771174) (lf 51133398229021) (lf 51133398229021)) (node (lf 16980599019) (lf 9003056020057410568204) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 4764803079) (lf 3293449) (lf 990885382684229668) (lf 4764803079)) (node (lf 86441664369572614215221262) (lf 113263121031246) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 56630687883271) (lf 837768491838160948) (lf 56630687883271) (lf 56630687883271)) (node (lf 2007269) (lf 108858027147334) (lf 2007269) (lf 2007269))) (node (node (lf 86321394720907) (lf 3309885) (lf 9002812842170206535722) (lf 86321394720907)) (node (lf 8633913991695749628042) (lf 6715317487938654404632) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 100949364644900102929465358) (lf 122609640030271) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7584210991) (lf 909801896485879816) (lf 7584210991) (lf 7584210991))) (node (node (lf 29139004465171) (lf 3228003) (lf 9002893916859104002108) (lf 29139004465171)) (node (lf 103916265447603) (lf 810733699934355484) (lf 103916265447603) (lf 103916265447603)) (node (lf 16577650899) (lf 1004403881905946644) (lf 16577650899) (lf 16577650899)) (node (lf 9298276040563618513076) (lf 7231871351402665394188) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 3959660571) (lf 878300893584719896) (lf 3959660571) (lf 3959660571)) (node (lf 138001260109995) (lf 1638476) (lf 138001260109995) (lf 138001260109995)) (node (lf 139103053766813) (lf 122606955659306) (lf 139103053766813) (lf 139103053766813)) (node (lf 114852675792889672658288700) (lf 6567806583544469602324) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 1188959098322862084) (lf 3424537) (lf 1098979471933243428) (lf 1188959098322862084)) (node (lf 6509830169) (lf 1135030262339436640) (lf 6509830169) (lf 6509830169)) (node (lf 8486466154191170060422) (lf 8265123228703135580212) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16577781927) (lf 1098989367538212938) (lf 16577781927) (lf 16577781927))) (node (node (lf 5301985295) (lf 3195211) (lf 6936804531906789441586) (lf 5301985295)) (node (lf 16040452263) (lf 136349643374616) (lf 16040452263) (lf 16040452263)) (node (lf 62127843434513) (lf 1004411577682149384) (lf 62127843434513) (lf 62127843434513)) (node (lf 1657386792662138960) (lf 9002812823478508863496) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 12147990677) (lf 3195253) (lf 9003056050843736145988) (lf 12147990677)) (node (lf 1499191) (lf 9150593952646429409308) (lf 1499191) (lf 1499191)) (node (lf 2040009) (lf 1004423673115541524) (lf 2040009) (lf 2040009)) (node (lf 2039929) (lf 7305739392490930634764) (lf 2039929) (lf 2039929))) (node (node (lf 51129237069845) (lf 109964250284060) (lf 51129237069845) (lf 51129237069845)) (node (lf 68723570810909) (lf 131955220676686) (lf 68723570810909) (lf 68723570810909)) (node (lf 70925010313297) (lf 1044957721042681906) (lf 70925010313297) (lf 70925010313297)) (node (lf 1056863) (lf 7231952420594004721684) (lf 1056863) (lf 1056863)))))) (node (node (node (node (node (lf 286725) (lf 909407) (lf 8117396136133673811988) (lf 286725)) (node (lf 51129505521685) (lf 1335340) (lf 51129505521685) (lf 51129505521685)) (node (lf 12685107381) (lf 131956025983066) (lf 12685107381) (lf 12685107381)) (node (lf 106390194929471084095471648) (lf 882806688410271800) (lf 106390194929471084095471648) (lf 106390194929471084095471648))) (node (node (lf 110510650499207) (lf 3473693) (lf 909834881834975268) (lf 110510650499207)) (node (lf 15100813469) (lf 85771570872336) (lf 15100813469) (lf 15100813469)) (node (lf 15638012103) (lf 8265069188806141919290) (lf 15638012103) (lf 15638012103)) (node (lf 13282196226605860044900) (lf 122610311200848) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 11745222795) (lf 3391821) (lf 8117396152626348228658) (lf 11745222795)) (node (lf 16174669969) (lf 981868287690637336) (lf 16174669969) (lf 16174669969)) (node (lf 12396716473473078771788) (lf 945830694914506760) (lf 12396716473473078771788) (lf 12396716473473078771788)) (node (lf 1974511) (lf 7231970428395444469768) (lf 1974511) (lf 1974511))) (node (node (lf 5838675991) (lf 3375481) (lf 990902974870585418) (lf 5838675991)) (node (lf 93696104730988573316399126) (lf 12482723884) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1117015867253129368) (lf 91263693275172) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 70926621122617) (lf 8560117989505461846028) (lf 70926621122617) (lf 70926621122617)))) (node (node (node (lf 1204363) (lf 8658034801) (lf 7748524305053594992660) (lf 1204363)) (node (lf 121506572230797) (lf 14631329882) (lf 121506572230797) (lf 121506572230797)) (node (lf 1548449) (lf 98961147199532) (lf 1548449) (lf 1548449)) (node (lf 106994141370981130044981282) (lf 909830485197799484) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 2885902347) (lf 3211559) (lf 1044950569250865188) (lf 2885902347)) (node (lf 10773348927599370608674) (lf 810727101253910544) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 99740291233316286277107722) (lf 981897974504865868) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 7449960523) (lf 1099005867393450088) (lf 7449960523) (lf 7449960523))) (node (node (lf 10035389081661512712200) (lf 3293523) (lf 7453331383668640809016) (lf 10035389081661512712200)) (node (lf 8929043885775664726162) (lf 9298086838244058185752) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 8929206034056095482002) (lf 1004400582834143244) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16577880243) (lf 8117513223126915891208) (lf 16577880243) (lf 16577880243))) (node (node (lf 13745439023113) (lf 3473791) (lf 13745439023113) (lf 13745439023113)) (node (lf 31339772813337) (lf 131953073193006) (lf 31339772813337) (lf 31339772813337)) (node (lf 120410684874907) (lf 120952655151140) (lf 120410684874907) (lf 120410684874907)) (node (lf 17249018089) (lf 909804095912099852) (lf 17249018089) (lf 17249018089)))) (node (node (node (lf 9463472261) (lf 3227907) (lf 846767993437601828) (lf 9463472261)) (node (lf 8117414157133615890572) (lf 109964250431534) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1459208065340948484) (lf 1008923970718318636) (lf 1459208065340948484) (lf 1459208065340948484)) (node (lf 8929278100447367282850) (lf 107758515519556) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 42333143932939) (lf 3391797) (lf 8560118003799113007142) (lf 42333143932939)) (node (lf 8486322024707295297670) (lf 1008916277358231568) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 44535388872717) (lf 9150593984532266614870) (lf 44535388872717) (lf 44535388872717)) (node (lf 16980517093) (lf 7453151213295266594824) (lf 16980517093) (lf 16980517093))) (node (node (lf 10403094675) (lf 3342685) (lf 8117477220718175928376) (lf 10403094675)) (node (lf 64325524332597) (lf 119857237147676) (lf 64325524332597) (lf 64325524332597)) (node (lf 14832672917) (lf 1044912086343999500) (lf 14832672917) (lf 14832672917)) (node (lf 16712114419) (lf 846753699786424332) (lf 16712114419) (lf 16712114419))) (node (node (lf 88520954912905) (lf 89619861962768) (lf 88520954912905) (lf 88520954912905)) (node (lf 67624059232299) (lf 119858981978166) (lf 67624059232299) (lf 67624059232299)) (node (lf 68725718491165) (lf 1004418176765280294) (lf 68725718491165) (lf 68725718491165)) (node (lf 16846250203) (lf 846758097832935444) (lf 16846250203) (lf 16846250203)))) (node (node (node (lf 9597689991) (lf 3375377) (lf 97861903990820) (lf 9597689991)) (node (lf 1269911) (lf 131954818703472) (lf 1269911) (lf 1269911)) (node (lf 98531217821735768159698950) (lf 927851486481334324) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7047274567) (lf 1044957722384859206) (lf 7047274567) (lf 7047274567))) (node (node (lf 85771571798154) (lf 3227973) (lf 8117396148228301717546) (lf 85771571798154)) (node (lf 1351112876580225060) (lf 9297861658262689251352) (lf 1351112876580225060) (lf 1351112876580225060)) (node (lf 131405532717199) (lf 666607518017028104) (lf 131405532717199) (lf 131405532717199)) (node (lf 16175194319) (lf 1098953083654012936) (lf 16175194319) (lf 16175194319))) (node (node (lf 10182836929063844724740) (lf 3309929) (lf 8117513251714218213436) (lf 10182836929063844724740)) (node (lf 134702322573461) (lf 981894680399265820) (lf 134702322573461) (lf 134702322573461)) (node (lf 9076798001593970114710) (lf 1004410478975811604) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 7986667575) (lf 6936741460621285212172) (lf 7986667575) (lf 7986667575))) (node (node (lf 12550643867) (lf 963859940656201752) (lf 12550643867) (lf 12550643867)) (node (lf 1126003273486385306) (lf 16107765872) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 1135030266232520860) (lf 1098971775352168490) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 16980598973) (lf 765693305882492948) (lf 16980598973) (lf 16980598973))))) (node (node (node (node (lf 155659) (lf 2105583) (lf 7305757411287486660628) (lf 155659)) (node (lf 51129237020685) (lf 13087703092) (lf 51129237020685) (lf 51129237020685)) (node (lf 139100906021045) (lf 136354475212896) (lf 139100906021045) (lf 139100906021045)) (node (lf 1153045214564941984) (lf 1004413779926663224) (lf 1153045214564941984) (lf 1153045214564941984))) (node (node (lf 684626317392527492) (lf 3408159) (lf 1044942872669356068) (lf 684626317392527492)) (node (lf 15100813457) (lf 9664036880) (lf 15100813457) (lf 15100813457)) (node (lf 13490495625) (lf 119860189937740) (lf 13490495625) (lf 13490495625)) (node (lf 1621361844068098150) (lf 134155384815696) (lf 1621361844068098150) (lf 1621361844068098150))) (node (node (lf 13892968591) (lf 3490127) (lf 846774591849726002) (lf 13892968591)) (node (lf 32439284441139) (lf 810731500911099928) (lf 32439284441139) (lf 32439284441139)) (node (lf 12396716473473078755344) (lf 1044909887320743944) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 1990771) (lf 8117414143935113560072) (lf 1990771) (lf 1990771))) (node (node (lf 5838921751) (lf 3187075) (lf 1098993765584617552) (lf 5838921751)) (node (lf 101717107859607) (lf 14362001452) (lf 101717107859607) (lf 101717107859607)) (node (lf 67626206978123) (lf 122607894986788) (lf 67626206978123) (lf 67626206978123)) (node (lf 13872528070710259417144) (lf 846753701128798220) (lf 13872528070710259417144) (lf 13872528070710259417144)))) (node (node (node (lf 7158066364012550996100) (lf 17249050865) (lf 9002920916466635718676) (lf 7158066364012550996100)) (node (lf 103914654638221) (lf 16643981347) (lf 103914654638221) (lf 103914654638221)) (node (lf 140750106329248) (lf 1135006070465789996) (lf 140750106329248) (lf 140750106329248)) (node (lf 1876163) (lf 945859282216828988) (lf 1876163) (lf 1876163))) (node (node (lf 10403029131) (lf 3244331) (lf 6789167522324991524902) (lf 10403029131)) (node (lf 1368103) (lf 1008885487811002384) (lf 1368103) (lf 1368103)) (node (lf 1053962173398212802) (lf 1008926169741606988) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 7181262891) (lf 6789032397843495747592) (lf 7181262891) (lf 7181262891))) (node (node (lf 9731940489) (lf 3424599) (lf 9002857885863061717048) (lf 9731940489)) (node (lf 33538930286643) (lf 9150593950447406153752) (lf 33538930286643) (lf 33538930286643)) (node (lf 1728661) (lf 882782499154460684) (lf 1728661) (lf 1728661)) (node (lf 9224480056519836713138) (lf 6272559594774731063308) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 31338296188937) (lf 107214463729699) (lf 31338296188937) (lf 31338296188937)) (node (lf 11511308765289750364184) (lf 102266661453876) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 9224371956933029609626) (lf 134148203995172) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2056315) (lf 1044912086343876620) (lf 2056315) (lf 2056315)))) (node (node (node (lf 13221601413) (lf 3326211) (lf 945847186716147748) (lf 13221601413)) (node (lf 778273) (lf 107214463926324) (lf 778273) (lf 778273)) (node (lf 15369576645) (lf 1135043453861691436) (lf 15369576645) (lf 15369576645)) (node (lf 7047258149) (lf 990899676537126980) (lf 7047258149) (lf 7047258149))) (node (node (lf 42334217805837) (lf 3522871) (lf 8117414160427787976742) (lf 42334217805837)) (node (lf 90068884478223274941366282) (lf 8043708236831480463376) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 12249052440094493409292) (lf 9298167939321234718810) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 16913400042) (lf 9002677715489687502856) (lf 16913400042) (lf 16913400042))) (node (node (lf 14161207443) (lf 3440993) (lf 1044936275599687736) (lf 14161207443)) (node (lf 33538661720085) (lf 138548935098396) (lf 33538661720085) (lf 33538661720085)) (node (lf 65426781003847) (lf 81370236092436) (lf 65426781003847) (lf 65426781003847)) (node (lf 16980582645) (lf 945832893064970252) (lf 16980582645) (lf 16980582645))) (node (node (lf 10268876937) (lf 963877532305375248) (lf 10268876937) (lf 10268876937)) (node (lf 94905178124558541550600218) (lf 138550679928886) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 105181121531399715726917660) (lf 1099000915765919782) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (node (lf 2072701) (lf 990873288056274964) (lf 2072701) (lf 2072701)))) (node (node (node (lf 11208351879) (lf 3522833) (lf 846777889042399268) (lf 11208351879)) (node (lf 1826967) (lf 123158389325900) (lf 1826967) (lf 1826967)) (node (lf 127008023060679) (lf 1135017069340753972) (lf 127008023060679) (lf 127008023060679)) (node (lf 16040927463) (lf 122609103142986) (lf 16040927463) (lf 16040927463))) (node (node (lf 1140973579) (lf 3162439) (lf 846770193803214890) (lf 1140973579)) (node (lf 25841409253391) (lf 100065759117336) (lf 25841409253391) (lf 25841409253391)) (node (lf 1071978770998018190) (lf 1004393985495842824) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16040911055) (lf 6936741458422261956616) (lf 16040911055) (lf 16040911055))) (node (node (lf 10268876947) (lf 3375473) (lf 891820483728162884) (lf 10268876947)) (node (lf 134702859460757) (lf 1008892084881031196) (lf 134702859460757) (lf 134702859460757)) (node (lf 1761433) (lf 1004413777510744084) (lf 1761433) (lf 1761433)) (node (lf 16712130743) (lf 8117333081340843999244) (lf 16712130743) (lf 16712130743))) (node (node (lf 12550627467) (lf 10940022812) (lf 12550627467) (lf 12550627467)) (node (lf 33539064504349) (lf 14362001484) (lf 33539064504349) (lf 33539064504349)) (node (lf 778327) (lf 1004410480989077554) (lf 778327) (lf 778327)) (node (lf 16980549853) (lf 6936777493816350752788) (lf 16980549853) (lf 16980549853))))) (node (node (node (node (lf 1138821) (lf 2056415) (lf 8117414150532183326740) (lf 1138821)) (node (lf 85837127537679366701088780) (lf 13087752250) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 16980091037) (lf 138555109113976) (lf 16980091037) (lf 16980091037)) (node (lf 827459) (lf 1004423675531460664) (lf 827459) (lf 827459))) (node (node (lf 900803498022609030) (lf 3522847) (lf 1098987168514752548) (lf 900803498022609030)) (node (lf 352291) (lf 102264245534736) (lf 352291) (lf 352291)) (node (lf 1663051) (lf 981897981886939214) (lf 1663051) (lf 1663051)) (node (lf 136905372803301) (lf 1044957723190165586) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 44531361898509) (lf 3244369) (lf 9002893911361545863218) (lf 44531361898509)) (node (lf 92487031319405306755432466) (lf 9297969744653746339864) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 63228026183699) (lf 1099000913752653832) (lf 63228026183699) (lf 63228026183699)) (node (lf 8255332435) (lf 7453376393276635529224) (lf 8255332435) (lf 8255332435))) (node (node (lf 14429659287) (lf 3416479) (lf 8560280157574954451026) (lf 14429659287)) (node (lf 135801968418967) (lf 16643981356) (lf 135801968418967) (lf 135801968418967)) (node (lf 104576584825608357357961242) (lf 108858027065380) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16712130793) (lf 9002857861673805905932) (lf 16712130793) (lf 16712130793)))) (node (node (node (lf 2483101701) (lf 2105593) (lf 1098959680724140052) (lf 2483101701)) (node (lf 121506572181645) (lf 13423370284) (lf 121506572181645) (lf 121506572181645)) (node (lf 614467) (lf 119860189937708) (lf 614467) (lf 614467)) (node (lf 1892547) (lf 1044957721713770556) (lf 1892547) (lf 1892547))) (node (node (lf 13624270987) (lf 3506477) (lf 6789203551122010554406) (lf 13624270987)) (node (lf 10847144912192639614982) (lf 900818891184701456) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 8634058124478159274122) (lf 1135030259721961548) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1925323) (lf 7748263089678137262088) (lf 1925323) (lf 1925323))) (node (node (lf 1204243) (lf 3359067) (lf 8117450199120411656248) (lf 1204243)) (node (lf 33538661834789) (lf 95667980976156) (lf 33538661834789) (lf 33538661834789)) (node (lf 14161584277) (lf 1004413776973873164) (lf 14161584277) (lf 14161584277)) (node (lf 68727597867061) (lf 666609716033650700) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 10330428896601853558792) (lf 10939924496) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 16711622839) (lf 119858847760436) (lf 16711622839) (lf 16711622839)) (node (lf 68725987057755) (lf 1004403883113906214) (lf 68725987057755) (lf 68725987057755)) (node (lf 8255266907) (lf 9002956940865608237068) (lf 8255266907) (lf 8255266907)))) (node (node (node (lf 1006706695) (lf 3211529) (lf 828755793682972708) (lf 1006706695)) (node (lf 778263) (lf 109964250497078) (lf 778263) (lf 778263)) (node (lf 1630279) (lf 8265069182209072152622) (lf 1630279) (lf 1630279)) (node (lf 1908965) (lf 1098986069003329604) (lf 1908965) (lf 1908965))) (node (node (lf 81000834017453136398098442) (lf 3506491) (lf 909818389563260966) (lf 81000834017453136398098442)) (node (lf 1053944579064422562) (lf 85772107743256) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 44535523106831) (lf 122608700391487) (lf 44535523106831) (lf 44535523106831)) (node (lf 7584211051) (lf 828737101985251336) (lf 7584211051) (lf 7584211051))) (node (node (lf 1220629) (lf 3539297) (lf 7453367414664683094076) (lf 1220629)) (node (lf 93091568025198314593337364) (lf 981870486713892892) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 12618104422856248672278) (lf 1004396185324437524) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16980549861) (lf 6272640659568023879692) (lf 16980549861) (lf 16980549861))) (node (node (lf 12416393353) (lf 89620398571544) (lf 12416393353) (lf 12416393353)) (node (lf 103916399583387) (lf 123157785346106) (lf 103916399583387) (lf 103916399583387)) (node (lf 123709890977949) (lf 1004411579963850794) (lf 123709890977949) (lf 123709890977949)) (node (lf 68727329235005) (lf 6936723450620822208532) (lf 68727329235005) (lf 68727329235005)))) (node (node (node (lf 13356032135) (lf 3326229) (lf 101160438923300) (lf 13356032135)) (node (lf 2214830097) (lf 1008923975214694486) (lf 2214830097) (lf 2214830097)) (node (lf 8486466157489772093634) (lf 7896134304032744914996) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16040911047) (lf 1004423676739420234) (lf 16040911047) (lf 16040911047))) (node (node (lf 5301723147) (lf 3293511) (lf 990885382684540970) (lf 5301723147)) (node (lf 11745452175) (lf 113259898847256) (lf 11745452175) (lf 11745452175)) (node (lf 44535523155985) (lf 882780300131205128) (lf 44535523155985) (lf 44535523155985)) (node (lf 1974385) (lf 8560054936911655288840) (lf 1974385) (lf 1974385))) (node (node (lf 10268876933) (lf 3506545) (lf 990899676335702084) (lf 10268876933)) (node (lf 1098979476296319124) (lf 8265123215508996046876) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1843401) (lf 1004418175557320724) (lf 1843401) (lf 1843401)) (node (lf 16577781943) (lf 9002812825677532119052) (lf 16577781943) (lf 16577781943))) (node (node (lf 1286173) (lf 878300893853155356) (lf 1286173) (lf 1286173)) (node (lf 68723570860061) (lf 16643981388) (lf 68723570860061) (lf 68723570860061)) (node (lf 1827031) (lf 1004418177570586674) (lf 1827031) (lf 1827031)) (node (lf 1056891) (lf 8560090972305744085012) (lf 1056891) (lf 1056891))))) (node (node (node (node (lf 1138823) (lf 1153058960071049438) (lf 882786896194338836) (lf 1138823)) (node (lf 85837127663781805736230924) (lf 14362632278) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 516151) (lf 1008901980485435436) (lf 516151) (lf 516151)) (node (lf 843811) (lf 882808887433527356) (lf 843811) (lf 843811))) (node (node (lf 2885787659) (lf 3260709) (lf 120952453726244) (lf 2885787659)) (node (lf 1466531) (lf 123154966773776) (lf 1466531) (lf 1466531)) (node (lf 58829979639883) (lf 1008923977697722454) (lf 58829979639883) (lf 58829979639883)) (node (lf 1117020816129425608) (lf 1044957723861254236) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 10035172900632860393480) (lf 3162451) (lf 1098976173398556722) (lf 10035172900632860393480)) (node (lf 133602945179827) (lf 981868287690899480) (lf 133602945179827) (lf 133602945179827)) (node (lf 12470512453668770955282) (lf 122604942032908) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 16846332147) (lf 945830694042075144) (lf 16846332147) (lf 16846332147))) (node (node (lf 14429642887) (lf 3359103) (lf 14429642887) (lf 14429642887)) (node (lf 1107986675685277846) (lf 13423198254) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 138003542139083) (lf 6375997476) (lf 138003542139083) (lf 138003542139083)) (node (lf 141303956283577) (lf 8560172032700990390284) (lf 141303956283577) (lf 141303956283577)))) (node (node (node (lf 4630618117) (lf 3162371) (lf 9003001981259928535060) (lf 4630618117)) (node (lf 8117288054694580748428) (lf 123158389325868) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1663171) (lf 123151745384492) (lf 1663171) (lf 1663171)) (node (lf 1925283) (lf 1004411581708681284) (lf 1925283) (lf 1925283))) (node (node (lf 7453250302387237781643) (lf 3162419) (lf 7231952430489609371686) (lf 7453250302387237781643)) (node (lf 819750800901554310) (lf 7896026197850478526480) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 51132458688581) (lf 8855446074954330406990) (lf 51132458688581) (lf 51132458688581)) (node (lf 16846250187) (lf 6567707497755597504520) (lf 16846250187) (lf 16846250187))) (node (node (lf 5570224147) (lf 3539291) (lf 8560181064089500958776) (lf 5570224147)) (node (lf 64324987412517) (lf 13423050780) (lf 64324987412517) (lf 64324987412517)) (node (lf 1810581) (lf 1004418175020449804) (lf 1810581) (lf 1810581)) (node (lf 13724918087124272316468) (lf 747674506507878412) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 101715094462613) (lf 878301992559493136) (lf 101715094462613) (lf 101715094462613)) (node (lf 1116994424628740248) (lf 138550545711156) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 68725718605853) (lf 1004411579695415334) (lf 68725718605853) (lf 68725718605853)) (node (lf 16980599003) (lf 747678904554389524) (lf 16980599003) (lf 16980599003)))) (node (node (node (lf 2617368583) (lf 3326217) (lf 1098971775351734308) (lf 2617368583)) (node (lf 1319067) (lf 117661167542358) (lf 1319067) (lf 1319067)) (node (lf 12027736550504854511682) (lf 7600896326860307644468) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 1876165) (lf 122608834707526) (lf 1876165) (lf 1876165))) (node (node (lf 86321394720901) (lf 3350935) (lf 6936804527508742930474) (lf 86321394720901)) (node (lf 33538124898341) (lf 702645109854011416) (lf 33538124898341) (lf 33538124898341)) (node (lf 100949364644900102929432590) (lf 122610311200831) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7449960527) (lf 74772159692808) (lf 7449960527) (lf 7449960527))) (node (node (lf 15944596496389) (lf 3309923) (lf 8117477222917199183932) (lf 15944596496389)) (node (lf 101716973740181) (lf 8043591149838238384156) (lf 101716973740181) (lf 101716973740181)) (node (lf 16577650887) (lf 846758098034458644) (lf 16577650887) (lf 16577650887)) (node (lf 2023543) (lf 747674509326467084) (lf 2023543) (lf 2023543))) (node (node (lf 6107144219) (lf 109964250251288) (lf 6107144219) (lf 6107144219)) (node (lf 138001260109979) (lf 13826064462) (lf 138001260109979) (lf 138001260109979)) (node (lf 16980386013) (lf 945849386612178986) (lf 16980386013) (lf 16980386013)) (node (lf 14020102025499227422780) (lf 6789167512429386874900) (lf 14020102025499227422780) (lf 14020102025499227422780)))) (node (node (node (lf 1188963496369373188) (lf 3490073) (lf 882808885621522468) (lf 1188963496369373188)) (node (lf 6509830161) (lf 5756068777307456864272) (lf 6509830161) (lf 6509830161)) (node (lf 8486466157489704943750) (lf 9298140896832749518900) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15503777959) (lf 1099000918181838922) (lf 15503777959) (lf 15503777959))) (node (node (lf 9731956875) (lf 3244363) (lf 7231952437086679138354) (lf 9731956875)) (node (lf 16040452239) (lf 138548666662936) (lf 16040452239) (lf 16040452239)) (node (lf 62128917192781) (lf 909801897895477256) (lf 62128917192781) (lf 62128917192781)) (node (lf 1657395039200723024) (lf 7231952413996934955016) (lf 1657395039200723024) (lf 1657395039200723024))) (node (node (lf 12147925125) (lf 3277173) (lf 909835981749305414) (lf 12147925125)) (node (lf 31339772796967) (lf 9298167905236374257692) (lf 31339772796967) (lf 31339772796967)) (node (lf 1646745) (lf 1044916484390510612) (lf 1646745) (lf 1646745)) (node (lf 66528440393833) (lf 7453313345080875483148) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 33537051025421) (lf 107212853313564) (lf 33537051025421) (lf 33537051025421)) (node (lf 68723570745373) (lf 138552290541646) (lf 68723570745373) (lf 68723570745373)) (node (lf 53332555735073) (lf 1098976173398417458) (lf 53332555735073) (lf 53332555735073)) (node (lf 1056831) (lf 7305739396888977145876) (lf 1056831) (lf 1056831)))))))
set_option maxRecDepth 524288 in
private def p36273 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xcaa192c29f06490ca614f832885bb0a7416e447f887a11fa23dc43d08f511de21e847688f310f423c44b3887e12ca25ac43f096916c62fa85b08b5b17d42d645ab8bea16aa2d7c5f50b5d469e21f91a68c1f17cc3075283887a4a8a932c29d24c919163229282848f0a7c12352bf809249f40c052bd836a4aee4a7887d931621f2161c67f0585223e447825ca573010c22552b7827a4a1a45fc8bf131e25ec39f52b5919a24ce4aa89329197262c46552b383ce08f2958c73f255f112c4758980a55b0bdc05a82d8a55721d44c052a98cfa19d43d652a78d8a1b1c32352a583e2475a951c0770cfe11fa950c29f0f821eec195410b8216041c017444b8866112a94fc637004a488a94ec195073d2b2e27f8acaa5371efc2ee87f4a53309e44ab82191117238444552978512076294ac7c107c518262f58608a52719d434f46e38dca1b8c3235291832a0e6a787c94f1313262c4c44ea99e1e4a4410882131d514a46765820d1d714a3e33a869a9e1f3b0c758820f1e1d4a360358049011d4a2e17a82d6a51348e447152878866010c0b3924f08954a1621f86c30c8d433e02680989ec33f647b0820d219d4a0e31b802505894a0693b828104ce090293fd27924f549f6010808ea4f701ac16252798cfa19e440f431585320c5293bc28103b149d63e083e4a42f20bc90b5273906610ba938c66700ba1a3403f926f92ce21764a4885ca4db01240e78094a39b0a2c20a842e9173473445c526b81e60bca934c7c107cd499e0f38242a4cb1b0c05e82daa4c7208439b87dca4c3193434642cd852e027c16646f18de21bb4323525f852e027c168525d95822d940648c32a4b7193422551738992131c25e9172a4b31c7c39183e8a4af0a5c05582d091d725244755255827a01041aa91e924a747840b34875929221d2928c65d0fe21d72927c8ed10ef237c43b524d8c6618d43e651b58cfe46d2925c6570cea03aa924c83d052210ba923c83d0c1d491636e91b0a4871b7437f52418bd620ac2828606959b131c08e8acca47f03ac416881e8f5310f42fc85f708fd1e663cc87a9103d48f618080b7021e12ca91dc0ab059d48e64c788bea46f041409a523582aa149a1c1c41f070548ce42b88e4889300e42245231887a01c4087847e85870a6c03b82fd058548be1c491b4a45b02cc258522b83d20794258419b8bee066c01781e304e52b2e28284f9159548a64d088b8a44f17ac3038217244b2534441c997110503ae3de87bb0c8d039e073801701d5488e14d82c2a44302cc25951b5853646d23d1c6590f461a6a90fc1df0b3113b62fc810f09d9487605984b4a4371f0c29185aca433195c35b86cc92a725544a947c98f92485e371881ea42b17d43e5881ea4271d3c3fa42478e5a05541934245848a097c1235211868204ec0b4520f8c9e0aaa906c66d00ca1192905d1a1241301f4903c89b10af264442b520591c6112a901c2ed02260c2a900c7c1103d47fe42088e2a3fb1fcc3674445886611128fdc047025e03928fcc29306a20b7c156444d886611328fbc0e1044208ac13951f5845e04b609680e0909321244bf8740a3e71de40d0839e91f723ec4c788e2a3e323ec4c78898855300fc14b82e10caa0aa20e3c1c7037a09ca8f7c65100861132384c7090e0a207a8f6c72b0f960ca28f5c13d02d147a632983550559479e13c825d0c0a22344d0894aa3cb10e4388813d0a3d478e0b491e1913e21ce4b68872a3bf013c22a51dd90fe25544c651db8926025a8ecc8c91342261a8ebc7bf0b59026605880e0812f026400a8096a3ab1e5c3d3881e909b10fc42651d1a3a207240c051d1961a09cc0df8180909b1b0c05e84b2908b192c42b885d108a21344be896723971cfc30d868ca38f1f241f14007800e00148e851bd81620bd416c4b258302009c586813101c12c360a3814504e50466076811301ea01ec08c80f3237a471c01b803500623f3407280b3015e03ac11b853702ea368484c909f213a16ac2c58b2509da2c328e4c66923961a34452d1c9114913b637984eca3a717e437984f0a3a31c4c18a48ab8bf213b2428c851115523de454894911ed473e17a830a8e032024380899f239b26844b748ef931e23ea420c84111dd472e00380010cd20ad28e4c98f12c522b64c788aca38f00e401b9088a38b23c447e4197832e09ca492c8491249002600480012387199c23151c18d1a2596422896491e3211447851bf91fe261449148a79322229a8dec03700663d32481c84d120546ee0e881809183263c45248af9182261445751b9824e21ae4a886d392ea21aa0cdc19b033e00ba367c6d30c561b3a0c9c19d033200ba0c8c193032200ba8dbc7bf03d216b28dac0770589096612c82530f660f3c3ef91b391a626844c951b192a2214e42989730dfd46be1af8149064d46b6064811ea35709841338242a35346a489b84c1228d46a626184cb2265469e0f281e90969469632587890e71468e13182690485468614982a8a33f468c8d291a0865f467c8d3832f0686419a8d3d10f066242028d2d1a5210a0cc488951a3a3460d1c197834320d9469619a834b20c546868d091a3a3460cec1a89060a34741f419b910aa34341bc87e833f225d467e8829077066e44a2223c433088d46768ce919f006600dc796519fa33a3aec01e8ea8a33b00d401d80411d55) (ReplayFast.packedGroup 6 0x4dae4b986faa6d30a3c971c83125c54d9e076884ea6cb24bc4a752cf8db603d496784dca6c711b4277536190d64cca49cc93912994bfe143883925fd4d7e07a8122a6bb4c74225535b8db603d443753599256252c304419b81be066a1e7c1dd079d4d5e0f181e5005d0f3e1fb83cea6ab07a412148938da6224a485c93912154d4e0f39268a6a3078c0b88240a69f25bc37f534da53614e4120534b8af6025a9a4c771103d4d1e24c93458dc213729a1c7c507ca4d06393881ea67f1b84178533d850a499a99dc68d2673259444d5337907e2264156533581e61b7443752cfa59e048a999c0f302454cc62e288250c0d4cbe40a83e6a65b07741e7c7b3079d4cae41c860ea6531ae416b41978bee065a993c2cb079d4c964af892f0ab1178e41885e2a6471824990d2bb037121a60dc887d10d14c7e155931d914623b298dc26d03b11ee63dc84990b314c660c983a089bf03f426f53178f9616c2979c2790a0a032492092f312a2094c3698122a62b1d9c0c78558a62701340715311910a21f40da530f9106223a4cec7df1117222c4ce52c984364b24091530d832a0e82985c675260d4c262358646a60f01ac9115305904a170492a53038cea488a980c1d7012d4bfe2f0860ea5fb07a42d752fb8cfe11f297cc26902694bce13c92f2a5ef0a040ba823ea5bb4b7437f51bd8f6646f436e82cb25b325bc91488d325b20bc212cc7b30fbe09644c9922905e14bd60f987cb0b5d1c0e4cd89530c091bf638187fb0df94b6e4a986088bc7178c96d52f3a4824bc6912821aa5df196434f52ed83ba086a975c0b301d14ba610d92250c0d4b9e41f88e2a5cb0a3c30752e38bbe183a970c88310f54b7e36989510c114b769688608a5b70a1c3075255a4aa181a96cc253079d4b5e9358092a5ab1ecc3ef52d38c0e4b464a98976a59f242443352cd8ad211f2965c67524f54b263698886a58f249447452c589824222961c97f12994b063d887dea55b23ac44a528f92ba252a945c47f092949fe05a80bd115549ae033806904e5496e412860524ab2534925c97f0fbd491e4258894a487195c34d51b98a0a46e4920497984ba2582437c1230dfe21bc4bc523d8dce13ba91dc04701c2489e00f808ea43f194495852178cae4a3a909c82524231714302520f91b2255a905c1550e5a0ca2902c65124092c960268b24a3ef01348fb51e78bd6479a8fcc29b24fd47d613c9226a3d310fc91e51c3806e482a8dec823248546b613b91ac935700e492d49a98f7a485a4d3c29b25152696210926a934717cc92349a18536492a4cbc29324a911262198448932b1abc91d49918bda487a4c7c4352385262e02091e8930b194c8fc49758526483a4aac04723e925260219210927b20b490948e1853a46f2152c29305490bc621082f085a30a5c16842cf852e0b3a254c4370951181e2f5860688bf10d422f4465886a11921c2c41f07090ade14a82b685670a5415942b5852a0ad2158c29505610bce21082f2894b10dc2524387883e0e1a1c0c41f07010aae14982aa854f0a4c15342ad85260ab218cc29906310c5e14c83168a3b10e428e4461886a1182231c43508c5119e21a84668a3310e428c451b8872146a2ccc5ed0b3113762f884dc9123238444848d991c22362467c8e1119d2206470888090df2384437425d92aa0972444c9551111243e4aa890e91bf255449e486d92aa21b243fc95510fd004e46f80129147237c451486591be219242fc8df10bd231646f88c49097252442549459292251248dc9491235218e4a48862924f2524493497392ea25ca486c975121922d64ba88b4925f262c49746b1932e1ac24bfc997132924e64cb8938920f265c48348d5932e2352463c997118d22ce4cb88b292bb26844ae484f9342213a49bc9a1126d24ae4d0892a9213268448448d39342234a464c9a1119125b64b6897e928725b44a148db92da236a468c96d11a125064c28940922f261448b48ff930a23fa430c98510c124564c8891492b3263c4ac483f931e20fa48fc98f123d20264d38808933f26ac404496b934620224b0c9a91011257e4d2880892bb267c40446b192d61ac2313c95d0c4d256e4ad862692b32564313489792c2189a44ac95f0c4d097644a825c9127224c12e4891912e0972446c89104b9213e446825c8027213c009484b9096004a423c8470025210e4218012907f20fc00943cb883a0f2a1e6c41d07990f3e20e83ce8b2f17b42cb45538bde154a2abc5ef0aad15562f785548ab317bc2ac44e18be2138226fc5f109bd128e21b84a2894f10dc25344a1886e128228fc4390a3d18162f586048c0317ac30046038bd6180a952c29d25594a8e2fa92a4a3af17d48eb527b853649ea942c29d250947361dc91cca45f19fc917524184fe490292bc6af24ad48ae21f922aa45b10fc91652358e5a48d290ec43f243947be21991eea3db0a7c8f65221887e4882906c4352419477e21d91dea43717d490d51b78bba46da278c5f909e10b5614e82d485b30a7416c42d7853a0b5a22ac43b08a916a62fa85a8896f10fc25b44b1887e12c2257c43f095d46be14f91ae89d717e427544e98bf213a2277c5f909dd0b1614d82c485830a6c16042c785360b1a16dc29d05b50c8e14f8322864f0a7c19345278882149a15fc29b057d11f621e847c8acf17dc2b3432b853e)) (q (ReplayFast.packedGroup 6 0x3be4a77c6b929b553b6339847aa9930b94a6454eb8c760b6aa74c13d1dbe3b7477180a1041e162c28f89291246219447f894101a6128c27d85caa9cf11f476254e58e221a943578ebd05b60f041e88ebf067e050c18b94a7124e230aa71c51d001a1192a70c6d11d921fcc2648ecaa9bf0d4417282aca9bb1ae4a6c93db05b5536e1e882daa9b31fcca6954d786a608348f554d58f7e16a2a69c6b90da1534635c86cca99f0bd49d754cd8eea191aa65c64f234153261a7820d23c60ab2a63c6b70965531636184b4a9874ce48d0409d8872050404e883e83ab07540e28272a983104419454bf8cce0174231547f8cce51faa5ec389058952ee334939e914f199c3464843914e210aa5cc929296f21dc0b354b5817602f41f353c38ef24f0aa59c04505593ace01e80371d6552be0a18337062e52bc15654b18ca61c4c1558315295f48e444c54ad825e122404854ab8e164862a54c7f12949529e0a1871b0a3d529632e94a38d6e1b42a50c7ab0d31231618b88c5112d017e14a80a300be004aa4fc493039e025aa4ec85111d9526e46082b4a93306b494354978032009c0725495803e0392a16c0472859524e00c9491804e038aa47c019004e03a2a46c62d0c761b42a45c827266952263c4873ea90f162c25354858cce0174345807d09fa118aa3fc05d28fd520e03e926f0d15520626984a4a8ff134c231547d8cce1a2a8e2d1c5094951ee1559479a63a1132a3bc34b055551d601c844b246601f2a39c84911e951c601c88ed11ca217c4b2807f07564982a37c6330da151b642e945e926318cc364490d921a24c2a35c6290c661b32a34c1490655519e0c393bf23bb47740da54658dee1a2aa31c6b7244151863aa87aca8af0114a2b82aaa8bf017403f545d808206b49f1545b8c761d72a2cd3390d11515e44d896527fd51560229450a8a74ab42255451a6ba0aaaa27c05d035a01faa26c09f01a9512e4b2868aa89323ac22554478d8602f416e544592662582a21c037067e25d2a20d3390d1550fe00a8454a87b1abc25252dba5b62332a1dc61b0a3950e649288f4a86f193c99d8974a40f481c8d05435879a495aa19c5f101fa0972063c899114220fc43a80c702d14eb642588a0958f4eb464c84f7158d50c633f8077058d50260208349035a5022a17c6b7243950b6048801f01c550ae9ae82aca853199c22f54278b364872a12c55b284701b423e542181561abc253541f8e1e147aa0ec48d0d41494e92982aca837227c4b6873a82ab0554396832aa8331adc36444918922505e0258454a82b196c24691dea8270a94a08c89d01a9503e001800505a222bc18b540d82ce4aac39f489d90c2227295ad2b50709502e05882d4a813059c8f08974a80f199c02e8464a80b0104a01c1672803478415553ff8cce49829e5c04527954ff658a8b130b6e2c5a9fdd3f705554fe615693f78e7e4fd64b6889ea7e71c4c39f53f1a56a1562651c06b057d326e20e87b312b92b265648ac39586326427e8ac69587141427c8ac295932b2464d84fb19454fbe0228445263a46829a0c72b26814fb6801915106aa41da9f5c04105494fa6065827704354d1607e9344a7cf1d840c38558a72f09fc07a93970c114f9601b865306964f8e03f920705554f8602d803900fe48cc22353df8ec2061c414827d036a21e443f892b131a15643c7845727bb1a0c24a53db83e61f2c2d647dd904a1f72044c0ff020200ba042c1e503c60224042802ea7b307743d983cc93470a444d153d78b6a12642799186a6bf09fc27d935e870b1d9c0c78384a7ab0ffc165932ca7a7171410d53d1830e1d842ab53cf9146225a9e6c30d0e620de29e5c655089526761fb899c919f233c4ab53c984f2077c2dc92f1a5e218129dec3ab2779495613c85c524a94f1e1d581850ec60e129e2c5b70b8a2d5a9e1c1a10acd2b9e2db8ae6a78309f40dc53bf8ec21e2a618c185030e30c29dec1852775054e0f1823c829f054c0a7827296f717042e185b516f54eee414932384fa4c8a9dcc1e7081a08f29dbc1e704e54ed62eb860ea6c7043437393629667079c1f34b2b966616dc595536f85b21bac9b753b38de6043c277538b831e4e2a9d8c0b1275f1ae416c535388224d4a9d6c4f30a022b0a9d5c269254a0f9a429c5c7104609e427f933110a649529a7c95d269d1a8635086290d454ea606582770a024e929d3c0f504ee13ec9d2d33110d6048a9adc82b04fe4d6a96fc18f0ece0974466838282df05bc0bb802e9127224c091412584fe4b7c09253a3808e03820d8c88d10fa06c29d0c65d0eb94e7e02d82b6a73b1b0416d539b82c209d410c5399837221fc4665311a622087a5bec88904312dc65b88b7d0b8e32d25b8c5c50b822dc28f6c32923da1cb42d6539789ba24344a852c382920c8a3eec60525861f729cac5270a954e4e13d935a84b30b2c12c5255904a49529c8c521102616b29c7c72324a14e360f38240a7171d9c1c1538980420602970d2e1042924464488910a70f09a445553859116086a444c88911ad26760ee87b3133a086a9c1c87d1119214e4a8880310a54e0602d8669248d4dfe06a937d90ca23b29bdc96511c94de612291a304864de409a532b850e4caa9bcc049010e4d5a9bbc04924d600ba9bac46909d14dce0e6804926e349ac047536f8d8622aa9b6c5a104e5) (q (ReplayFast.packedGroup 6 0x1fd2771cebf1cf53b5607e933e9d9b0d2c6d64ae789122b9a765d24f02c53b1e25c8e8a9d8b218442c4d2d91da217c765945e9a4f052c29348df9a92193446f8d2d1d8a346c021844b11da21dc4518d271d8e353429e8d45042205a41a78d1e9d8f34b41a98ed49a4f17dc2fa8137027a04ec69f8d270e5a149a762cd4911be34b4326853f0a8a14bc6a28d4d1a7e1f5c3888ec7089623a44b6874106a2347a4cbc4412469237e763864d1d9a3b1475f88e311da239446f891f114625946a289970a7e1df47714ecd9d8e193422688e311da239448f88a312ca265c3be8ecd1dc73b8c68d8ef51a9a347c77bc35505553bd6132826b0bea17e43f892510a7a18ec39087231a8a08fc69f8d27294e162c69b84b7017a496420d4ee3865a3b561558d1e9d9b3b1c326844d11da15146a688a31a3e0aac1a584231a513b2e472896511da217c47188410cce5214a5f805d0d164e4c03e4d339a664a0c6904ec7808a347a762cebf11be351429f844b0086346a75fc5f50bf23aa635b84ae95cf01b423c49978c9a17dc2fc93ff1a664a0c69086690d19237e25f84cb1a6d1f7e41287e08e331f2c0f983e6800f19444bd8981247223ac003844a8d471c643d983168cd717043c58f0f0c09117603b92fa88b33c3c3c5440f881e49d2229cae315ce2b92212c82f2401080e9bd868a81f3097c97c40c78096014400c80170a22114407c8711018e080c75d813d084a0cb40c683531db214ec771820f08a60ca439584591dba12d42d691a71dbe13245b244598096014475d853b1dc61c440188497098653a2229cee30a220f449ed8ed3096a3b742c586af0a3e46fc68944258096014475d813d0e22114c0188017084a3b7425a85890a3e24a443b91eb041e3b8c2ec86d0884b012c0288ebb00623c94212420381f21c4401882930ca63afc35183552992080c186845905c2262c44c88a1113e22b448f887512da147c8f587410e7e07e410788210f621f7c4cd899311be234ca1a859888b3080c0188ebf01f21a8c1aa80c70e22114c027804b00a2005c4cb845d10ea47ac22c82db07a214ec754445d8ca61172101c0311d7e03e432986a306aa031c38884530096005c10182e10cd6265e1aa86530e22083c0b486d110ea1f3c4c0874088bb260422e48d787820b6a335c8d708b20b6c1e08317247225ec22e42038062194ca64835505261c44025898b132e2264450889f118248e448f887512da147c28e91eb0e821cfc2f68187040607e410787b110421d8446b8317062a10741d581b910f22324469892b109e25741c2932d0ab20bbc3358ebd80ca0ad246bc53b1df51a8e75f80f90ca6031c388845300960144018801711ae063435182e505c23b0c75e94e10da20b6c2078bb28d471a8c15648d7802e014402580c711ae3afc07c86530e2200c48d086a39132247c28f8589096a3b1c2c586a29d7f03e432980c7009601440188017028604f475f88d71d8a22648d04ec5827a014402580f9018e3b541a58ec106a23b0c19688ef1082005c0a18ebf19d2003422884530032144477a87f30fda3b2c77b8ec7096612d49ed83290c6a4d0476286e729423b3277bc58b29ca344a762c4b309a2138c4c78ec49deb114c3684ed58e22194c018801700a2012c09e81431d7e235c156889f12da114c329845c91af0b941708ec329b63af222ec7410f9e1b42063c0f90096014401880190d4a1adc0638143027a3afc75d8ec708ba22644778d130d4714ec765445d8ca618ec351832d11ad031e07c86b70c761c44228804b00a200c400c8015018e3aec76382930ca6028422e88990d460cb40c688d786a20ca476183d11d7a0b848d0445d8c661a9421c891f12b220fc28e854d08ba539a351c2ad05c21ae475e40c7818e03e222cc53b1de9031e78c88d70ca60d5402586a30d6e18cc352871108a2114c0188015087224a44c188970a3a1cfc2a6877d08fa3b54333845d08b2031c4c582e10d3e1ae477b40c7818e322c37584e89dab114400a86330a9a11f41aa86b7009600c478b8f251da93c6601888d70ca60d5477cc8a305553bb617a92229dab14ec78c48d780961adc35287111dba235c49188ff084a344e05084c3290d235e025851f0b161092351c293052e1ae476944258a763b8a0c6c18d067e0d0475d418d9d7e0d5476a40f98096109478e8ee705260144767813d1a26345422980310036006400b843b0872144435b84b50b121a8c456891f0a3e529c28d86210c2a1c3c77e94c90c8e3c4ca6e94f11df2027c92f82cf107e0f0407c8eed031a0ca4795832d2996228443a8169040607e412e88d71e351a8e00b804b1dce0144767813d08a2114c018801911323ca419e834f1dfa3c4ca7886a29e5321c40b4820f1e51109602580511d9e00c42128f251e5314ec7944f25814204f410784c30b1605a443888ef123e129c310851e9e371c5c38d83cc884b012c21284bd1e49109600a80190062012c229845100a23b3c7738017067a3bf41a78f1329e20a4c19683491e0a1a8c0508d171132228445688ef10c6036406a81f7041e044c79494d91df21abc92f8995094a129c1e082ed09a2162419181f502220e2c21282728d470d24782834f1e260cf477e832d1a2e532c795870b0d453bb633a86731dda019478d46a38d3a1a8c31a866f06520f543cc54f185c2) (ReplayFast.packedGroup 6 0x360411f820f151a39ec2c58b66951b123c2fa85f9095e18aca0b493f91b23954688853b1d3e3524138826504d6150c6c0823f041e3a2c09a811d1519236675388d9008636042978e970e2200fc6a480050ca217d42fc853f1d3e1114471891f0a3e162c9168e7a91b33a9c328844d11d225b446c8711127e2de478d873e96f3114c75388d90e22194422688e3123e24fc09e851d02ae144422185f30ec2152c2d98b79069a1cdc0b08ccd04fa20a43028dfd9e1e1e3a666ccb70bca2dba5bcc5f30e22194422688e912da23b443b8b298bea47ac3a08b2783ee1f3c2f3493b92763a7a49fc8d916522de449dc58b1dc523665948ea70ca21134474896d11c648e4476845319c217dc2f485f51d2e110491a8dfd164e1a8e38988770ca210cc1a0894902761d0439f827503be1a8c18b83150b7e165c1fb8185127624fc46588d911224f1c02f932c96533a9c328844d11d225b4476887711c648e4219845319c217dc2fa8b291d2e110491a8dfd05321c4c2948e9f0a5e36041a0894902761cfc13a81fd062a32f42e28740997b17cc2fb85e90bea17e46618cbb031e4f4407d8c85925e2232594cea70ca21134471891f0e22147c09e8d81165214fc74f4b799d3e14fc6c04b2988a63a9c328844d11d21c44471891f0a32147c09e8d81028204dc0078187128623b44518865034a33842f48b2900f201245bc832d1d9a06040db81f710f217442e587d50fae09f49918e37109e08d46a4811701a52ca6328844d11da228c5948b79855636b2594c651089a238c48f87110a3e04f46c08141001e114c28c8187294e23a4476886519c217cc2f485f50bf23b3459487d10fae1cdc71b8c850afa333465e827d0b8a06d45bc8879046a213c6a480f501a5321671b84530be617d4650827d0b8a06d443c88d3079a32142048b669653250c4b68651088606942f985f70b921ce49ef877d0b0d2b7e03687a895b717dc2fc8b2888a72b6c22985411ca9114e56d8ebf1cf6151429e8d811d3e010c25f8453089a19546d6445395b614b474b8ebf1cf614f474f858b0a8a3604021813d08a6160447188ed123e21dc28f816702c61c3c196821124a238da56dcadf1d3e14fc56d4f1d909223a256dcadf1d3e14a46c08adf1d3e14ec72a8ebf1cf63a5c09e8ec715b53866314946e95b72b7c74f853b1caa010c75385f30bea2b6c8f781f711da179c43b87f302ce0d4c71b4adf95be35242298e191caa3b2e32f857f23bd38662d98ebf1cf6114c2f985f5088612fc765817902ea386478ccc7316ba16e46384e199d4e3b3470c4ecb9caa3a9c2fb85f51b02152c02191ef088248d44768dfd10ee04ec1a0816695bf2b7c765852d1d2d3b2e29e85451d3e3afc73d858b08a6030413592f70bea3604107857f16cd2ca6036848508f12b3e08e84d3159d2b7e5948adf1d3d2c8e260844c95bf14fc75385f70bea360401d8ecb1e32110491a853115be37f472a813b164647ba78ccea71b023b2c01d8e97027a14ec72a91ef11da21dc78d81669d973afc73d84bd1d152ca65948eca9c33074470c4b29807600fc5948d809d973a9c76585431e3214bc74b4f199d4e39543288ae511da217c471891f1d7e39ec22987110b16147ca5381371bfa05e40e881cf0afe344478c945f1ccd3c6613785f7103617e49418477074218d41934ecb9b02083c6d6865306aa50040b54b31889a4c74a594b278a5e3602591d4b711d92c562fa942e961f17d42fc80bd0d8612da583c7230651136e2a8854f09b613644bc4adf8bee17d491a85331bfa0d046c04adb8a7e14ec294853d1b02395474b8ea7008647bc09e8eca88a717d422985f315b61f3c2f381f70a7e14ec294853d1b02395474b8ea70086194409e816310e623a422540fb81ee03ec41f4adb95b614fc2294adb8bea17e475f8e7b15b62cb4593849916452b6e6c084530fde1fcc7538e3706a63a9c229853b0a52395474b80430ca204f43888b1488a717cc2fa8e9f15be114c5968b310b6a2c8a229ce9f160e3c7474f85f30bea2b7c2298b0f04ca09ac78c8e3704820fec1b68ada9e333a7c2f985f515be114c132826b1e3208fc2a28f1c9e333a7c2f985f515be114c5878f1d06d636b432e8f19046a360419e8dfd1e4b1c8c3d2875c9e3b2c3c2118f1c960f17cc58385b716112c1e2fa8b069e3b3a7c56f8f1d1e323a9c71b83511b593c7678e8d811d3e17cc2fa8adf02fa114a78ece9f0be617d456f845304ca09ac0ab824108263a7c56f8ea71e323c6e1aa8dac9e3317cc2fa93fc965f17dc2fa8996965717dc2fa85f908ee11e4319801f096d2b7e587842315bd2ca62a18e5495cb132c2264adf95be205c40885450fe92b8e1d183be95bf38dc74f85f304ca09ac2fa8d81048208445728ae30b6a2b7a58bc75b0fe92c560b38b13a5561d02587c81710222ca458b87f5082a2ca47538e191d3e17cc7668b150bea2c4c2da8b0e962f204440d8b290f5a3a9c74f85f30bea2c5c5978b2b15fe16dc39b8b12965f2cc458a8737165d2c5e74f85f30bea2c5c2294f1788260902594ce9f0be617d478b8adb1e321d6c229c4531e362ca42e28b2c9e3716e42df8b309e333c5c56d8b1784ca09ac209817d04812b6e74f85f304ca09ac2fa8b15162616dc2dc8b1715b615143f882409e2f38646d683491df715146c04ef5882e)))) (q (q (ReplayFast.packedGroup 6 0x3702270c6df19b617cc2f48c910afa32d43bf87850d6225aa07bc6df0b1a1edc265803f0c9a1134474896d11da2194471891f108218842db87390efe1e144ae89611296243c07b84e10fa2154469340f7849a03dc48186088fa3243c12e85ff09b9153e38a88091cfe336c2c98011099600fc02f864d089a23a44b688e3123e210431186210c3210cc2f48079039e1f443db858d12e6396c66686df1a4e14542a7855101f62c842db87390f0a258412e85ff1cdd2c862f985e919222c842be8cb50f121e140db8d499102267a693c6210c32538a679c51508b620fa481c4cb007e16e44814ccd92e6396c0e7807919b617cc2f485f908be118c2a880611cde32a458e85ff15cf4e0c0d949738bee17e457347d1899600fc326844d11d2250c4b688ed10ca238c48f85f50bf2529c28f8df3001e04dc65381cf009201e42f985f50fa21e24707835f1cde060465781f7120713ec06948098b261c5400884cb007e017c326844d11c6247c47788c10c42186406088110be617dc132826b10360284357858b11b2128c28c851f001a04dc4048de91c0636c44818d170092073c4b985870f5a0d7c66681811b9e090c15b83d106fa0c8a4b9c4891cd6134c747490391ca259447688a310be132c01f864d24c225d4345897d00fe209c1d694669013188438a85930022132c01f805f0c9a1134471891f0b16147c28c818b026e003447780a1094623944b288e9128625b447688650c321f54930864d089a23b442f8789101206940e8807f19e520263c4877d0be617dc2c385f30bea32bc9ef8b1e8fab02842f985f500f201240e787d10efe1e246578b1f277606dc2698879125615623e8c7390e7e1f54196818103ee034c2e5812589f603d409240118a5e017c2f985f71c86396472684c30c961c442c587d10efa1e2470481d10b0e25cc66b801110123652008c58b086e344c4808903124a2254008851e99af17dc2fc86690cce2c4e6de92831c7d25ce72185f50bf2122471f8e4909a6329a404c5e919ae1a9c02f877f0f0a1aac40489730c3200f42c587110c96130c0508b131252248449188a312ca23fc4a089750d16128c39b85c909f21bfa589c6a70bd21aac4b089330b16146428f818b0ab2115c24a497d8416046c58980d28fa339642978e4d0e22017c3258cd70bd2365414987d10c32349c8e0897c9a4f1ce439f87d7069638842118e088fa3162c388864b086e344c480890312da249444a87390a32147c33186650cce1f443ea818b264934462c8858f12f1333602481cd194b01ac04a4acd8bee17e46e792831cd52b2e2fb85f51a4d1a1e0a483288b27164c2978e928b2739dc38a805f1d4633342a18e510982192c22688e512ca164c3be857d1cee39442608c491d0e17cc2fc8687191613e464845938e2a39dc02f8ea3199a150c72884c10c961134472896511c621046248cdf0be617dc2f485f50bf234443c48e1703a2161c56584891d0e39942698b1d194a329c6548463030e09f40da859300c24e0a565c5f30e2a39dc02f8ea3199a150c0608e510982192c22688e512ca312413882650bf234343458e87026a2b2c5664d1180be3124325868c99c3343456d8e64999b00fc2a18e50989317dc2fc86690cce2de66e492831cc92d9e3f88e3296af1ae4365493b90564b7238ac0c100be099413585451afa35bc11f84c3014224ec5b38b570a6a359c326803f15ca238c476886501b2084c38a8d6296af35f4060826504d608fc6bb858b0be617d45ab8c4904264f146b187f118952d9e05084c3065a2d9c48f8d510c9e00f459588a110c623ac06c844d0426359c6b1853506ca35dc46c8d5896cf0cb444c8d511657193c01e82ac9277151449d8d6305ca354249dc65d0fe2354417094d31aad23662c594a68e2b1fc448f88ef083614b46bb858b1a26529c3578d5907a2355a26ac72302920d9c19440a7839a4a3202fc8d900be35240538dad05ca0b8471b8de50fe21974a6940a791b214f426a8715014e017c132826b0bea08fc5ab47158a8a236226ac8d91df6017c6a488d9041e13522fec6552965135629e8e9e88a7006493e40a791b214b429e893b1d2d017e7458b671caa23642a28d81008614f474f8b79088e238c48f88ef0a5a3a5c09e805f162a39ec2c584d30a3e1884250405f9d4e17e42fb8e672506372c14a88e91286238c48f88ef11da114c666818716ce395446c85451b02010c29e8e9f16f214b474b813d086633842f4851f0c421c5c38a8559126a24cc02f8e7b0942129c07d84d50152258444885fd04ea172a02fc5f90bee4a0c6e5829508a633340c38b671caa23642a28d81008614b474b813d086633842f48b0f16563794244805f1a2206ac02d8891014e004a753c8d90a7a3a7c2968e970bea3a9a666c5f5199a2d9c72a88d90a8a3604021853d1d3e2de42968e97027a162c28d892511d2111a762c5f30bea1fbc2f34ea78b163336a178e7a96f32d9c72a84bf1dc52d9e2a088d896273b1403e4a8d80ca19b4231493f8e222c4c8f548d9927e395446c8ebf1d8e39ea49fce8b11b224fc6a484bd1dc524fe46c85f50bf248b473d84bb0a763a7a46cc8d91caa24fc29d8e9f0a563a5c74585f50bf248b473d858b0bea17e465384d31cce1204647493f91b2395449f8d4904ca09ac2fa848f0a7614ac2a18e9f1d2e) (ReplayFast.packedGroup 6 0x2cb421b8c4b1c6638c42c585431c42011490288c1123e0ad4006851e98970d443eb854328aa3942596ce770fae38a224fc49f1c52150c1a88e43116f1d0402292ae893f0a4c2f985f70bea127c1a88e331c62162c6258cc5199e2cb445b82ea893f10dc2fa85f90e8231fc63d897b093e2562174c62706be052459783a5196a004402f8817102217cc2fb85f51a3e36c46d2804d285e367428b8d1b05921ae405882db07a236440e88181046e36a43fa858b0fae312c6628ccf165a0ba445bc18704fa06d443f88b68a2f17dc2fc85169a3717d4a178d9d1b161abc14b864b165e36943888439009a0d7c0a4889710a2346c693c2352375346e1af8149102e09ac1f392c306520df41c486351b120adc02a80650f523662689c0b105b1342635c88e099e70bb41594ce9825e023a66ec85f11f1336e02d93e2996b1514313495b839a04bc94646278022017c68d8d5112b6189a64bc06b008e2c860978b1d83ae023a4adc64f0a82359c022844b11ca259447688a30cba15444ad870f196a355c93091a105561df416f832d24a2358a4b0c65f23bd256e2fa942f1ade10dc32782930aa2238c472895912ca1abc65a8d568c4f361458e85f50022346ca178d6f086e017c6a8864f052615446b98b211ace197c0278455192e256c313896511fe32d46ab80ab12c1334637b8ccd8f9e1b3a4b0cd6f0a7612044b094811ad532d632785510d7251943664c978bea004468d942f1ade1a943578d5701620b643668b75860e0392590cb1d0bea50bc6b784370c9e0a4c2a880450972113447188ed12b2228c35286af1aae02c416d82ab067e0d445908d58896f17d42fc80b3096d2c861e88d62963b17dc2fa87110e2635dc4cb8d58959f1c447474ac5908248324bec27f237125ae46f85471a6125866be84bb1add23160a1871b11892446326844511d223944b689652395240e9bd92609013375c9418db28fab1c44a4447d18e221cfa39cc02703011c5602d91c28dbf23b4432944c8d63090c0c040119d7e0042353c86311424682311c2e506a22caa2ffc4d315190366226937d01b1164e334805b05691646326844c831307340474011802214fc0c4458f8d720b6a2a9c6af12b1145e3348667063336249418d988313004402f85f91ade154405081890a76359c326803f098211344718841247223bc6b984d308c62a34252800d00aa355431086a50d5e355c17a89a7057e0f041be83191aa235641e88d6305ca2e320c4cd6b0312359c32f84810bee17e4a1f8478831720fc28b89588313017c6b5864d0bf217dc9418d5512e633a402d9475023a35ca07bc883129a1812008c0c100be17dc132826b0bd217e438a80111afa35bc668823f1b0a10dc05084c30c9603dc6b3803f15ca238c47688e5118223bc42f886512ca15440c584a70c461a9c35585531ad64a0c4b98d5519d2016c39c883f24c201fc15b81890efe1e243c28d490369154e6c28d7d1ace192c01f8ae511c623bc26180a101820994135823f0316128c2698d7283171544325803f15ca23a44b688e3108210dc66885f70bd217d42c5858f1aee110491a8d5905321c4c0c5877f0f0a2564353849f12c224cc2c885530aae018c23145918be617dc2fc8cb90b722dd22a8c5f70bf219a43338d55250635aa0c5c7130e7e0cfc6a840f78a5635dc2c580c104e209942fa8d73031613846b58adb19d204d407b44e18bea17e42698c96831735cc060827104ca17d42fc8481091e35ac6748135159d00462a1801081ef047456240118b261c5402f852f002210cc326803f099603dc0c58e731cfe1c4422688e309b225641498d9c89b317dc2fc86690cce37049418e5a8317132c01f805f0c9a10cc29785f70bd217e4050859119ba3a6c0c589ab09c2238c47688e510822304477885f10ca259425384a50e72163c26c8e612506371c334805b29760ad49f0868d0d161d8c36e81850f0a344226cc66700ba13642a884648b23132c01f8d130a9f23ec226418b80be19342978d0912e6113473088e311de12942698e8281ef164c38a8011099600fc02f864d086614bc2f985e90bea17e430c862101ee33747398e9b01421a9c355844d11c623b4474886512da250c2a78d09039e25cc730818b00c2018c74184d3194e32a458e85910b6e17fc42791a510f206e20c5c52f12e639844208e7301423a6c31186210c3220fc232898f026e062c24f87d48a9f14bc2a7811d1d051546346807f0efe1e14a2293d08a9f132c270803f0c9a113447688650e7223944b28cdd0bd2034c100926128ea1dfc3c2805912f113863268057120503de31086190b261c5400884cb007e017c32685f70bd217e422688e311da247c432880919b639fc2a78d0101ee529c28c851f001e003409f814109c21b7c2a88dc125061ac439c87d112070454a3a47d19222137239cc4cb007e082c08d80d28d6303041388265023a04d424a8ac08aa3238c46084cb007e52ec15a897d28e203f496f44e18bea17e465340f799b6132c01f864d089a23944b288e31182210430c85f70bd217e43db858d01ee52fc72d92831b82016ca5d82b527c21a34a3a868b0ec61b740c28785022a046c4bc40f78f6e336c265803f0c9a113447188ed0c4610cc2f480f70d62154404f84e08d6317cc2fb8cac8aa317dc2fc851519e6004c72d805b2506)) (q (ReplayFast.packedGroup 6 0x127c19686670cd219843418d6f01462b342a880110c4e073428b81d1009a0cfc1a884d90292060411a82e91c49154633386690146345c56644d98bee17e442240a38cce19a46998cd70072336433286110c36187430f85f70bd217e42a285510a7a14b42258c491896238c09e891f0a3a147c2c5858d09b22c3c64281ab034e156449a889100ae20fc0518808990b19a4333852d189614f4624861b0a8a154409e8d3319ae00e4308844b11c6247c28f858d0a3a23b442f887719b219942f48163010601fc13b805900ae32142ac4d6f8cce19a434182b31ab22b3465a86670cd20acc24f83490a2d356624f834b0a2d34ce3418d570cce19a468b85411599345e24f83550a2d127e33386690cc21a0c24f8d1719ae35346df8d55112e34cc6abc5430c4d35560eb848f00963292699c6670cd234cc5668d1719ae336433286630c22186c2f480350a2e0aac44c88a1113e247c43a896d1aaa14ac6254d55827a14740b3851f0e7e1d040c387850f624c926a6c5f70bf2120423b4d4984221f5c49f4d339a2e150466b4d1b86fa0e246f8813b062933662fb85f919b24a0c66a4d178c22515428b4cfda7ea0aaa677cdbf198b01aca5e4b2d8082059a46fce25250636e2422cdf1250636d224fc6690cce0acc46f8b2f093e225c4228035189604f45964c4b8bee17e46e392831cc1211642288958d0632d2422c683108a225431348458cd2199c1598acd0f12127c44b8035035a2cb4006884500fd127e33486670566184430d88110be617dc40d8683112a1544625849f198a2b343d687890b0e123c9588cd6998b237c597866712e6398444a8551189604f4308861b0a82335c66288991142247c43a88eb0a3e05a422685bd0a7a3122662cc4b0c220aac28b4c7b808e025224fc8df165e199c4b98e61112a1544625813d0cd20acc30881a502ce21cc43a88e9130231ec5668541093d31ee308861b2911312e020851691bf19a433382b30cc209bc40d839f112a154446f8dbf189600d493d8cfc989719a433382b3112a154446f8dbf04de206c1cf866124f622542a886670cd20acc46f8df10276225c596c1ad0cce19a4308861b2932059c66b88750a8226044cfd4891599237e33486110cc217dc2fc928308ee25cc6da8cef090204ec0d6928719ad225e2fb85f919fa4a0c67748958a8a145c33486670566184430d8acd0f12150c66b80452561154e313814900220734196834b05660ba42118e2485d301342fb85f9250611dc6dc82350afe0602159c5f70bf238349418db6814f17d4a1782b3028232d440b826b014e1ae405882db08460f92053c05f159a192c31385f70bf20ba494180a71b32396c6f88dd7052610dc38986af112e228ca21812f19f90ba602f8acd0c9636246e08dbf1b6a36cc14984370e261abc44b88a3288625cc67740a78c9617dc2fc92831b32396c6f88dd7052610dc38986af112e228ca2180a719f90ace0a08cb50c4e004402f85f50cc2187c30e86110cd2199c28b8acd039a50bc26c82b31b7e36d43d48055003e01b4677803728862264450885d11d601f408982e91b6602ac41f81431b8e14dc24fc44b19ad0ba6026881704d61ae416d8099046a0f92159c05f0bee17e49418d090cce37c419f85f5285e136430d86191bae02ac2118e2507860b7c168940f115a22644c241cd8bee17e469941418022017c2fb85f9039a19a43338d3300be07343348cb50cce2b3433286630c361874330861905d2189c1af81490bea0134a1784d90566349c327829306be2cbc40b826b0bd20f9c961838919aa371c6df8db31b721ea405582df06a201540368cef054e00dc44c88a1113e212c456885d12da04fc0a09257059e01fc03e83c701e609ec448899f0f0a1cfa159c04d00be19a43338acd0cc2193c35c88df016236fc16d87a907a201540368db919de0d4401b82ab1142217403e811301c9073602f82e90c9e189c1af8149165e32d40088817102217d424f8d4d1d360134a178e7f165a373c0e68181046a08dc75187f50b16154c35c93b105da22548d7837d056623044b1868b0dee1b3a44ac62d060a1b2a2a9ce3b165e3a6c21c8293102e09ac6f483e70d5e0b7c194870f12b2225444c89272342001428f41cd8bea50bc73f8b2f1d3610e43278293034a073468b803700b601fc42a88c1056a52ec176837d235e4ec438785531bd12cb62fa942f1cfe2cbc74d8439009a017c327829306be052440b826b055e0e2446f8acd235e4b0c6f483e70c6a1c3c357823524f625640c08d1710aa069401b945e893f189c24f81d1071246bc31d863506be4b0c0a4881704ca09ac16280150302102429f83e711c2090a4b5c7f30bcd237e1c491af0c76238224fc62703a2127a358c2b50c4b230442a449f8c4e0d7c24f86270c4a32d435888de8c4b189c008862491bf052440b881104d601340c08237046a0f9c3fa948d06511ac631381490022099413586b927620b5c16c896b07a2005c358449f85d2189c1af8149165e32d4008881d102e09c440885f506020b24587849f1a42371c6e0804d030208dc11a8dc90fea36e42c583510fae31fa24fc2ed05d2189c65a801100be127c312c8df0a8634c224fc35f02922cbc1d28817102201340c08237046a1fd424f86250e1e1c448d7837d0a860acc72688c1008a481224fc64f093e) (q (ReplayFast.packedGroup 6 0x37040a088d91b6907f62a98dcf0d0602a431380111a4236240fe864f094e029a2a9c683015232d2253cdb70f12515c2a18dbc83fb013419685451b9e0cfc1a8834b1b6a36e46db81491a4d02a630f8dbd0aa2193422588e912da23b443b81fd1b8e02a46e4853d1b9e129c1aa8d88894f1c442f98b288153029c30f8dbd0aa2193422588e3123e23bc0fe8dc70aa6335432285f30bd217d42fc858b097e146c657851f194e323c31087170afe15f42538b1f196202a413e882909b5187e0fe8dc70a7637240538dc50c3e191675f8dc08c3f17d42fc84d30b1612ec65341fd83fa14ac6de41fd814e10d43268551089623a44b688ed10ee238c91c85f70bea110491a8db5053214442a98cd50bd214a42968dc91b9e0d0438981fc8aa717dc2fa813d0276371c4cb8db48aa301146c4436f902e09ac0358389297a0afc31a832508460dba26cc3550692136472c8dcf1aaa387226cc33d06920cb42a08dbd1c1237bc1c487a50823075c1df4385857e0dbe17a83e6863313d45fd42b3806a513a053c0a70399081e1a98d4883fb252495892870e820c540fe82070d46171465e41cd8bee17e418c40a78d060e1431380a70a5e312a053c683070a00440e6862706de225c01b864f0526028c21c8645159a1c440538dbf0566256444c82ab28860d442a884d90c6a154a159c6a5096e211472d40a78c8a2b343888439070a1a0c3138011039a0134327829306de225c0518817102217dc2fa85f9250650bc6e080a712b21a943578db301620b6c15988a111d626ac2aa85470cbe1b4407484110fe90ace1b78897006e193c155944306a213641e8861e814f1a0c00881cd06de225c01b864f11320aac1a580a7056519161c288948aab17dc2fc8b12870b267c1b78897006e193c2fb85f911be0aac44c88a1113e48e448f887511d625b4a04940302d22b7c15981a72506191426c8385189620242aa94b10a5a2b32404c5f7144226ac2958e3e8aab4ad42aa43858e360c5428e83850ece4fc2322c5f90bee4a0c1b78897165e0e246258645087226ac71f8541159a20243a0851f0b7e14ec732499f827a04ec4cf8c4b0e5a136256fcdbf06de225c01b864f0556226c4b288a111d6500c0d280a30be617dc225868d1b7a1df4240858691bf0cb41aa834f06920cf456682b309b21c8c3d292510c3f17dc2fc88de893f193c1a49409001a51721b7c9730c3e028c3418adf164238946cc864f093e0cb41b786270082312224fcc85039a011c4b98dbf00d604bc04780931642389430f849f0c6a16149284c85990a1a0c00889730c3e36fc5908e251b322b7c035849f0c6a18cc137881b24a21df466b8cc505c2375c17a89a7057e0f441db839e99af0d2421182b2998b193c0519459165532163418011007625cc6cc864f15be028c1968c49a8820aaa590c973189207346cc849f0c6a1a0c3278b20989325cc6df806b0c3e127c31a86330d06011c0978d99011e193c0d28dbf196a2384020899f069e375c16f925295bf25cc30f849f0c6a18cc31486830dee3664327895b1c4a2c840e6804715bd2c86008899f15952b7e314863312b638946df8d9900d618d44088265196a267c56581cd025e023c0eb842e95970104a64499f8bee17d409b813d0a4e312a4adc7f10d95235e11a93128c3f127c31b8acd101225cc30f48098bee17d43888713189648d426c461f9b320a4c6df8acd0c96127c31a863301461a0c30f88090022189c0e68acb096e312c72d843912b2211635788e11bad20266cc8acd0c9601041aa880905661e249fd48099b7e01ac5668d990c3e48e41aa8d1b057e192c24f863301460bd46eb88091aaa38fa404c2930bea17e421989590d5e12bc72d461f8c96226430f87d580823bda30fc97b113236fc325849f0c6a1a0c31385510556011471f8d5529120aca2a8c33f069613641598389235d127e56f8d99093e136430f82b315be36fc34187d50aa20d2c40486268fab127c26c861f0566193c1498b2f189610e456f80a31022206c34188d71bae256c71f87d5039a2c5472d86af108a189c2a48acd0f5a1e243888bbd12b20d8c44c8e2505be0a9a3eacadf12b638fc24f84d90c3e0acc3278b2f189600f4155889f12da15043ea8acc92b7193c56f804505562284475895b039a2c8c75f8e5a92b701143278adf0bea17e4226922d12b5235e24f84d90c9e2b7c6df806b05361a0c46b80110c4e07340248149016200bc21d8e3f008a0aac45088eb089a2c3c4adce5b0972397a46bcadf0c9e010415588a111d621142258e3e908b127c26c8b2f1896187c1598adf108a15043888acc908b10ec32780410556227c4b6889905262cbc62584391b7e0a6c05189590d4a197c3238723133d127e56f8dbf00d609bc40d830d093e0e7c162461da4720a644ac83170d4a235a24fcadf1b7e49ec983849f1b31145e023812f0125127e24f8041067a193c1768dbf0a2e073417a8dd705c2027c1568899115a48e416786211a35145e0238dbf00d62c8224fcdbf0d060044313895b0399028e34186610cd2199c24f80a3112e2b7c30e86270a2e211426c833f1011211634186610cd2199c051889715be1874313861f05663564404c5451599187e56f8cee8c3b19a433380a3112e127c3308dbf0a2e154619e834909b2331415942e987120c9c01094bc8147) (ReplayFast.packedGroup 6 0x161a233c66d08cd4ac609e851ca55f00dc6c0805d24114aae0d083a0a4fb526c44c52598042024275ec66d1d793fde0a88ff68d4f13e45c9424b807a1a9ca264003807a1a9c001424983be4e14960421f89e62fd210ec7ab0d4106360c68ecf067a3bf20ddc21d0492087a0dbc1bb049606da929c251043148d62c385290acd48ce5508a9d240b13e454f52018d420ef404b51e386823f0277bc0af1ded47365798161167d472e0f983e8a37f01dc91151bda466020a776c0731dd946ee02d8e60a37319a42c988a5914a1a2a8dbc18d1dcd116639b84590c11469603a856108f93fde1e983289e5709f43b18185105218244a7887d119626247954e03806a380a795ccd7036a0d043c54f2990aa01f2358c66d0d6201f2792c017003e025278dc82904fa182277dc3ad17053bde11280e09d1701347454eed871e0b12771c0af044a03a270ac0171c2903ee07d897a9d9b0f5c16d4ec7a57a1822762c149064d3ace5c28b9707562ba2753c23b01cd3a7e58681809d3717940734e97a4de01f2745c2352922060273dc05b28e939ae13a93109bfb053c29340db9bfa182206bc7630f1d000e06d800301ad398601c8e609ccf122c03694ec9cc301f472ad233089138de78786089c6326244b84e25816203924c3c8c9130d385600f80909c1f05341934e0d87ce2ccc0f780e89c07016c2c986258c4a01f26fbc04701c937ce0c393229be301b423d4def8e2604ec18b4deb84061132310c13b0c41261e4c3878a9bd3007c16c4de581720b626ebc4332409231621c88c49ba31c6ca574dcf8bde4b7a6e5c64b2911371e19f94b09b8b13ec9cb4dc18c9a515a6dfc34928b936f627e935a9b7309e49e94db787ea46f265ac66f196931260a88c4893d309e44f4461f8082187a4adc65d12b52c8e01f8b229b6b193495c4db38076535a572c03f15c936b621094329b1303f49a347b983c21ee269fc6551a7d360601b94ca9aef01147594d7387ee4f62143c287276935be13c9330935710cc4d54995852e26524c5c29313153566082923c9aab20cc8e64d498bea46da054c0a91b9534fe022844c9a6719342244d29809e4baa4cfc655133d349e5f684fb17e534862cd84b49a370a0c9bc4d1780da12249364cf5808a0aaa678c6590f42124c9494cef8cde19c440f4ce98cea3bb2248c65b0921336632d91de99ab176c66a4cd78ec60e0a2ebc5d7265533562908cc583d216b265ec349069a3b9a65ac6b30cae191a658c07104e53216141810104e5312e625912306aa3fda625c33f067a4102624c26b16634d041944b298bf204141394b21853610f433f80ea93d316e430249e793ce27a43234b1f897e162c46c85d11282248a589c6c3017a177425a4adf8dd6191a566c8230dfd288605d85a10969267e0228b30922302c416d48df850a10ba44bc2790435225641493be908b01041aa893e8e2f1e241a589108c431c4c18a44d9905209f49ac93d086df0d8419341638d0632d42a081630cba3654327852d1c9a04f402084d91a62532471087f106de13841968349067a38247928dee8aa71c8c3ae44e18082478c15544d982c615046ca80410a5a393409e864f0152029c2fa942f1c86138467c84d90c42500a270ce490a5a393422b868300f2125429e84e10b1639422a8c34917050e1611a90ce86df083c29e8e5082c71a0c65a836f0aa60e1432680a3008604f422588ed11ca21dc45189650c3e1a342a88163075a05a22a8c53d1a3e083c6d4436f8aa60e1432680a30d061c5c022836f1a52004409e844b299223b44728e0511462594154868b1ba21bdc232c65d0d72256a1b7c717008a193405486830f4a1514313844b11da228c155832d069e0cf4232836f19ea4e3c678436f865a0dbc211855088cb1c5c022864d014e1a0c2a28627089623b445182ab065a23944b2885f11c621041c284648e2f0e1468f80a30c9a1a0c008803b089623944b2868b070a055c2f9826504d617e429e8da11b5208fc1078b4309f22d22232c0a30d1a1a2c41381570e6217cc132826b00ba517ca42846503564efc4c6853d12a608fc3048b4902c22ee22a9c3850c9a14b43418d3f002200ec22588ed1146154c38b8e1490134efc49589868e2f1a0c008864d0a5a36942118e31069e0b94a5945538d06004401d864d089623b4451803b0e2d0e16326852d0aa62254021844b11da228c1c287179b4a187e1a482aa870b154c44a80430c9a112c47688a3015214b470a8da505560cb419e83851bed154e3418cb50c3e154a310c1a5094d154e02180a70c9a112c472896511d2250c47688a310ee238c48f80c10152028c2fa868d0d161df437b8827285e197431086a30aa21c8c3ae87cf0fde154c1a4834f1a5a38141b78cf48aa736746d485530b1612fc2e846a38cba49443f886458c761b2a310c5f5285e04f40b482ab03ee36747628da90aa6162ca0f92508c3f1a0c65a832d014e193422180a908ae1a0c09e9287034a187c25384948c3f17cc2fb87550b0d129e02384a68aa736a41088d908aa315446c6834f1bd5154619e83391b210e1640b826b0e460e241938325084600841c244b7884633d2253c06b19d107f617a82d481531a0c0548627002234846c4852f1b8e193c14980a7086a028c2a98dcf0e2207f42a18dbd0aa2112c471853f123e25646e486a5096e))))) (q (q (q (ReplayFast.packedGroup 6 0x4a1a6e7c6512159106638384189b0f19e49114b178cf20bf491144198832380a56ec415162d216e33494368eb31c4c3a044198cae1d649cb81310252544c42d82f90de62b7420c951895bb197c32b8495288a15aca58485b8cae544c32f849508ae18a4098951102521d64316862b0c921f3c1968113102a203c36a93b125be524420a8d5524e6138c3fa9519074a0ec4a73853f0a520de418692bd07ce38340ed803115ba3bac570885b172a24fe27f8b8a90b7216c7788ee11da23b4c7728edd1db63b9c21c8711052a19a4357945290b742cc42d805b00ae412c8248fbf1b0e413c82984b9127e08145e18dcf17dd216e03e947510b64244845896d1e131c443a04ae1981e2be45e48ae118012b7678590b5172a2e5c56e8ae891f723ec2524eeba19a3c4c7888ed91e1a3c247758eef12ea19a414984390e221abc9e750cda19a411c73d907ea19b0aac90488a100b623ac22590ca9de30aac16f88a128923bc2859c2ab24120b7c450805b289242ca785cf0b2102543c86650b5a16a3b7c16f8ef2a16b42d48448e7b209942d690482df00b642d2a8dcbdf09e62f9244bc279112d546640a880f0eb21fd4318862f0c5a20749a980df01ba08dc113837904e605340c9832aaa2f2f745f384f517bd5456375921d294d544e38386b30d9a195c3ad86d5082a35549cb94e72a132f745f48be717ca5424579551185fa0b0420a83b124e5543e02d9209806e482415551bd889200e48de54e5853e5392a86c043243d1cee388873aa827027c1709412a99309e4a6455079056541a96ec82b04fa4b72a85c01b005203a2a84c82904fa541e27f92dcaa0b193c12555038caa4fbaa80c75b0fea14fc1bd53f1873a068a968d2d10df92b863b0818727e12b7641386ff12e225dc49788cb15ba254c57082750c114fc69f893589c6338c437d47518ea21eb2125c2e1049550d694a943524e92d8e130826d02692b869ac93e719052b764658b6315ba2b840c78cd696c7232c497935927ce2d8a95ed2bd065553fe32e8552a28713048a152df8cee4b7a22cc82908b153f62e086069c6f20a471b8894879b099c13680bf0321094666b825107994ba613f80cb0b864ba2a7dc4991f4d53e603282b6a9ef05f4122521190424842a7ac157036953ce1d69252a36746cc1e754f18bbe1fd23a5c74b06f153b643b896884330ff410c5399a7324d62a74c34f206d539e40a880f0bbe2c5a87ecffb21fa0cf483747d992fe1f62a72d2bd005d538e0a4941e81b720a43b080da95832b1c560544f8636513c1f2446780ca119aa70c0470121481e903807ea9bb006c01480e2a9b7090c29f823ca9132994a448a5ca9af4ce415354c983ba225a381c5c50e054af640e814d2579231621e88c4a97b447c19b90a2a96f4204887833f22c952ce40a880f0bb22c5a1c0c185070152c633b847ea95f1c8c19348c5887e2314a53c10509d5528601b92090549526633b8476a92318a4a484b7d84ea05845be54918c561bd2a44c4f314b5521e2e385bf195d231631b88c4a9031aec259546f815e02b413953c5a78a2a742798a9aa8cb01c423d545d8d7a0b62a2bc0b904e5513e133839ea88b005400f80e8a3cf20842e08604a36746cc96a42198f6216fc0ef821898e317042db8c7090031cdc41488009b7316e40ef91e681ef171407b8db8a5b71af416b4e6b830e39aa06bc27d27c6253c4c48829030a4b6c06b93bca4c7170c8fa49d98bb627624dfc9bf075626ca445c6350c761bd210cc2191116498aa1fc39f073a06749114de587c637941f2543583de0b62929c82502c217149295403904209e4a0148c58c7a1bd214cc299118950ce95d8604a83f01340c0540f8d661b2aa04c29b053e0e72a01c3fd2805494e13a8605129e253443e888324a606d2a01c5c50e6e2006400860496fb35cc1fb81dd16f9500633786989c071acc3664adf806e48246c04a3f8dde2b7a2cac59509b928f600e802b01d127662918cc481af380c06b472d853e1104396864693af275c4ec86468ff328f451f86468f23089c074478d8f221fe43c653ff9296180a9fec1e9047d4fee08882729003253c4a6898912fe1e2c4009262912f225c30153c9819e4f22485c0b505b11ee63dc890b1b114f569ea81dd263b235444747038e064b5297ec0cf26392d6609e84e08fbb09d45ac466b9042170413e87dd100219aa8eec5dd25f9315e8ee878a98a70f4416b4c5198a2314c27b8c5698a313ec2808c50a7c720a43044b5581962d529f0c027004204429ecc1a107454f4e29485b0a78b17ec2808d26a5db09d441085c50fbf1c0c3ef5225a44a4bb29ddc18f0aad4ed63f989a2a72f203c40c83bb0f59380e7018ec6a5334a643034bc5830a061c5e25393876e1eb2991c27d04f62a7a835c8291825312e625932320d642b244bd225112d46de02e940719bb337403e418d831a46da9c7cfaf0f123ec29c2c16103694e0e03684eaa0d70d041aa906aa6f7102c20a8328a6f3055c2a5535b8636103a9acc18519ad4bb613c83f325d94d1e414933ea5c30584970533f84fa4b6a998c82b0c114cb60c281b4a64b20ac300532398963f42970c27525c206d296dd2db278d4c760b081baa623199ca1b52fb80ba3a5ca3e52f9961a068a97bc76307561e3a96fc4690de94b0e9c181b4a57b054413952b58a42) (ReplayFast.packedGroup 6 0x1ef62988e1b026e360c0d684611cae244c48e884110be020466a953e8a63118472b81371b06373475287bd122624644208cd50a62352a949c5f10bde2f745f6846917dd3356a9d89608f7b182c68a84611cae17c42f685ef0bd6141c28486f7022604746a5865f12c2039c36786cd0aee1ef46578cd51959433624089609b9b118472b85f10bd6373447989170f56141c37b941c9b9b182c68a84611cae17c42f790cd08c2395c32d85ef0f564a4c34f8dcd0ce64834734445f88be1a743398e689c7317c42f794288c17118472b859d8096123caa044619c72118470d859d0be217bc47188ed1082228c3058ea5090e124ca9b460b8be217bc6d7860b1a2a1224a9e460b826e360c305939688c304dc6c1804308c23a94326844d11da228c30f8dae88c316742f885ef090e124c7348d1500ba118442088e31c7334fc6d7459d826e360c021859d0c92113447688a31b5e187c70d90430c170d3c2118e388b3b04dc6c180430be217b42f5859d1d42111c47488e5128624542e5850903ee083c08980e71a95167609b8d832a963a642f885eb2a9a239448a85070dee167222fc5f10bde117c330869c8b3b17b42f485ef0bd6323c6488c8d0b3a1754305855d281e207aaa7c0a10945553609b8d832a963a64021844d0c9a3a942f685e90bde17ac6478c91191a167430585730aba1c24a5a554b8086111caa4d2c72a85551e02595408a6317b42f589251286550c74c85311d42551610785caaa8717b42f7813d0a35550632f8454aa7f04746a550cd89064332a9ed4291cd154ee2f7848f09023454a038e68aa732104a0355379a2a433673485cf80ba118209bd5370be217bc6d78655219a345409b8e6900ba118442088e30b9e1122a95c23525d5379e2f885eb2a5504de09b85cf8972379c73e41379b5e433468a85cf1b9a01dc21e829b0be217b42f58d3f11c62394477891f122a142408e8d4b009a04dc017809b0166128c73e41378bda17bc09b814b0a363a626f3c4c7098a352c750804d1bcd4336a9c84c7219a352aa9cc0491b5e17c42f58d3f11c6239442089150a12044c0e7808f0be217bc02a806d08c239a2a95cd3f11ce1422866c4c509723a8473e823721994fbe2f885eb2a55379e11b92ea8b9f016c32a8e7b022604746a585cf1bce4fba2e7cde720860cb42e74de7898a54e407345cf8caa00e42f685eb089a23b4474885f128601fc0d28e8b1c720fe416f83fb1bce173c8679539846e3a8273dc6551cf554de2a18e56862b1c6c18a5471806601f29b2c66900b6238ca3888c1273d4cc699893650ab149fe4158606958f1b9c93f93ae95832b045638c9109f6322aa23d2db288e22aaa9ac5d513451d363a2874d147d54ce3b7881ea98b02f4a62552d80ee54b2a98c76d0f5954be41c86e70c1e098c27753f9803600a40724ff1a7f20d5419f8ff096ab03345aa552d8cfe11ea9cec3d927394fe67e4834120c94fa6319862b0d3d22269a08324879f07741e7888927d11ca632993f881071ca4041552b9a7e239c283450f8a1e239e48b88e6aa531c7c38e881eaa4f09dc1ff80c9043554963b587690c8d548e22b93b292231ae44885521906e0eeca89551f906a4a9c3b487450f59547636d84fd0dfd546613684eea9db53b40b455138826237aa88c83307761d428f1c82b04fe14143045055a3c64152a84c82f1352207c3df921c81071c9440f40818106000404054e7881a2ccaa72c67b103d52d6677869891734994180407180e211e2179c6dd0dfe22e417954b3832a0762a3dc175048124c63148930a8a7024c033806d09dd50f60368092a85709dc1ff80c90491504e35a86ca8d2f104c1dc88de8d271a5c34980ea82c7058c02f416b8caa059609e9404800b05ac0028164a79f1c2c10e448b8ce6122c34e47998cae18cc35a87990d350a969d682a4908b194c422535987564d6226fc6e109bd4e5e01b897493b31f0c4ec51dd8f7e4772955c779255546fe33f91be9a2317b4688418b8872062a26dc5f109b54c963ad837a958b238c8718ac5215d4b7e4148604a5a700f4a0952979f02439417090768833106476e5287899613147c051b18032008404a44198e0e1062866c04725d542d661d8c3f09f23102462cbe717ca13fc5ee40238036008c04a441988321054a7344198832105418181d7118a3c9435986cd0c525244a5984b50832075c36a94a7284615b4a8450b380d6361a856c5c91282239a7d3c4bf1f4d23163ad841902560c0c1d88415051a2312827c4ff209d3c4617090ee918b205440787f50832022c4628489010e1acc77884eb0d9a18b4788881529ca52d495e50438caa0114a3d46a78d4e2e527b4cf4d09723d2a79fcf3f05c6410a773cee705be0b947b4508b96822f4c1f98b8aa0b30114a154f118a7e0de2003c713000e1d0210fc21f06333c4427f831888331c1c20c504f905646c49924c83830a061c641504b90564b4c37f50498a761fd27dfc64f00ba482210fcbfd043e3032353c6a717193c465f984f917d93c365ef8be509f22f9a785c28902693bc6a488e029dd702aca1e4ee7a0b20b8c7a44ee585ca0b7c7ab4ee187863742756c2df1d593b76146841524e5189602d86249da70b8c7694edb8cbe380a20cc4190d660c0c146923729221b320c8c191252d3b462fe8655008a4d72706c13d0ca2)) (q (ReplayFast.packedGroup 6 0x146e6c983510a3633dc09785f10bda039c8fd8237013602cc0588d651c82374c02086af130a47c4254451b9b26195c729862b0c9217c42f693971132226c477891f12ca1734720851b0a061a2c30c8669095236ec05588e11ba5146e32b8e531b264e5c44c88ef0c5619242f885ed2a1e48246dd800b11c2146c254460d81c6030c09b862b0c92364c6558e1f06a218346978cd1187a35d416f80e71ba6044c09788e119ee543c6dd460d9956387c6c986571ca618a42f885ed0bd217ac311889911422104477891b1c72182c2848e3d1c82047467b84891916324464791a509ca18349b64cd19b26195c729862b0c9230f416f86cf1ba61bdc05893b111c247ec1768dbb237233da61ec5ef0bd630f46198571187d32ae3f986571ca617c42f586cf0dee141c48988411c724a4c71e45cd8c5617324a2c03d28ee32aa2e6d42708c2392a071c0c301c6195c729451983ee044c07340e38186393c09b86490a32132425d8d2f1c8202cc6c980e31c7a38e447c884110be258c8fd8cf7006e017403e850328f9038e6c9864901c633dc01b85cd1c0e1e241a5943712ea186c9fb45cd8c5a364c315922109ca50bc2f685eb19a22264450891f10ea251468a8d6d1c3e1f5c23085cd1c9607dc2d38d4e9adb364c68a862b24421394a1786490bd2352c6b295431c96169c2ad8d4f03ee08bc2708005029e09cc09d81a500ea068c1c58dec9a9f156c32486290bd25114073948f08fa044c098857f2a1e09cc6dd838f0345352e026952a9a2b0cb41a88355067e387c6b28ded19ff08d40e894e299a317a49cb9443065a0d441aa8ded1c3e35940a4832907a6013411a91d081c712240714cab8846381a28cce4f0be217b42f785eb19a2392c38885191242248c48a89411955334672785f10bda17ac0a2855b1c7a38e447a88f31286245c655c5c919a2141a38bc0b3009a0392096c0b301c9030e09b80c3025a1c5c2628da70c9201144738e910a5e35ec1aa9450994f01147318e391082375a38bc649088a238c4208e390e2d095e2f685ef0bd6095a38bc5ed0bd6329c6cb8e631a7e1c5c4748e0b128617243eb84231c45329e3248cab194e345402288e719fe34f268acda308c24b1c2224cff8bda17ac0228d3f1bce239c47481131d22250c6a54ceb86aa4e5a655c649007e239c22688ed1146329c6d186230e2e38bc2118e12994f156c0a24257993a15dc66141458bde17ac6468577195904b609b864904ae04b401f88e7194d04b612b80c3026e192468e8cab11ce118401880390086248449288f111d238e422284b90c6218bc31585e919d6353c6cb8d9b00da08dc0599221005e05140964cab84ae329e2948da290d314c42834257818604dc6538cab0972192402288e70c5633fc36786f71b0636ac07381f7046e35b41aa80450be2093c12b825b0bd6112c47688e510ee228c48a8d150c3e4e5c2868869023d36ae324804511ce14a469e4d838dee192402285f10bd6044c286891511ca112a67fccab09721fcc6c18649008a239c67f8dab1a7a34ac2cd8351298a348c16f8ed09b57192402288e70c56509c717812f06a236ac6834cff808a34d4713812f06a233fc6d5d35d272d360e6c18e9b1a69360e324804511ce18ac6c18d3d1a56166c1a894c51a460b7c82c4d83a84e48746a480e69957379c9f781130dee1b3c3f98d7501ce32aa6bac5ed0bd617742f18cae995734ac1a89042994f192402288e7098e11349f788e311da1bdc42088ef114638e4311860b194e47f47134ca7a3fa17c42f685ef1c5e388c2cd8c8f194e11a4655460b8be217b4aa740c3826e030c32b860a9adb35b4a138d749a2b0d54002460b8c9217b42f58d0f1a2a3a7426284490c1623a4089811d1286351c6a5c5cb03ee039a68ac6490072239c2948e94931717c42f685eb0b3639e425c844911c6239447789150946142428380a102261bdc6a380e70bba1b3a061c0c3026d21b647184448f7b0bb418540c38c92345402288e70f7a379c9f786571a2a34fc47188ed114621dc4778079018635fc324804511ce14bc74a40c3900e17c42f6824f04b61ff44c586fb12ee21b408f91ad05c2030c17289491bc6128c71a8dfb07a2499473c47bd898a1ef268ac6571b551ef626384b90f79239e22592c708c11ef631586571a8e3a7473c94271d29182e2f885eb0a1214c6473844483370d544ba40e38c52508c2b78df100da18c431780e329c2041406e82830335038e31491a50bd2038a28dc6af1ba5038e097804701c650b40e9946e825b011c90e84e501661684096827288c31c442f685ef0a31117e0358ce885671c442f685ef123e146209bc2b3026e360c2f685ef08be395c02184c7098a12e46a58ea11cfa1adca138e99027a146c49288e9089619546d7445f8566117ca0a846088bf117c32f82b323be118629d8d4b09923a8222fcea5026e360c2958e992a7650e4aa142b38566182c68a42b38a62386c2308e57026e360c2f885ed0bd61ef475294290a0e142437b811d1a9636bc6e688f9120a0acc42b889b0c3e184c25092191cf90ace32d82b31cd2120c22f5429923a217c3de8ea50a62386c09b8d83035a118472b82b3010239a408e848319b2352a6e6c85f056639a4241896099ab02b405988aa8f7b118472b85f10bd61ef4284811d1a96258448cc57717e5) (q (ReplayFast.packedGroup 6 0x1cca384c5eb17e621b412b80c3026e17a447384c50992246ca0a86b7285e1c247258461123e25ec2a58d93123a352c70f491d8ca61f5c1a88f08923710fc2f4891b1a5d239e436843f018617a4473891b891a115400b801b0d6e531c39984b491cf095c09b8e4f0ca2131c6a1891b1b4e0114473491b84ae21b40618e910d6e50bc2f487098aba169438486cc9227511407c486d90da23f62f785eb180121b612b89a28e4f1944572450d820a13ba12bc50d0bde17ac12b85d318011a662408489090e343c7298e950072183632888e684af143412b45318bda17bc64e450d8a6214322cdc5ed0bd630122a7c81909c6159a298c5690a62030c35b88fd0b3e10fc2f485eb0a7e176c2ec859b10da153c34c8a6d0c1a1c9a34cc5e9098e3464384855f0c1a3564a6e454f91fa04dc2a786510d3121b609b854f0a7e051447e86511afe1a6602188e68b37030c364454f8ad615b42b785310b3e166c35b843f028a030c74a891310da1a64a0086730a9d21b621f886c922717ac531860c8a63030c0a286b711fa167c21f85e9096648842988029098e351c30687090bb21b2247ec5f10bd615a42b58c990bb21adc06186c9018610fc35b81450b3e15a429d8e530ad621b62f58a630c1a17a4393c6e71076207a306c6710ee2191a2a7d519246914c62f885eb0ad232a2286c5ed0bd615a42b58ca083370bd48df4145828a066a250c6b50d6e16a2228c6b70c8d0ace48b88f2828b030c09b814508a20144025853b0a5635ec6858da71d220acc675445188aa120429d852b1cc630dc7484145826e030c2f885ed0bde17ac2d9814508aa120424785770a8614ac2b58cb9195a330c9d984c927b6322422884611252248445188f11c7214c46b48ceb1b2d11462f785eb18b234f49d88ddf0596311a0a2c137009e12842308145099214ac69e41458bd605142288569192112860258051009e030c09b85f10bd6248447889151c7214c428684a11a3114c6306848119f5143649089151252228c2f885eb19d63474250c4c9023a14220cdc4a10335141e01f854f0c15128609b864b0186128426384c50972141c2868e750c9614c42948e708a63239c0228d9a8a1b192c2f4843f0d6e50bc91086cd0da21b9c41788fd003600c447395090a1a509c0418da70c8e19ec653450d8bb23a42283c5e91a6a350c35b86cd0da220bc3e787f30fca34ac28685070a621c96383881e8a631c3c39287271a7a349419d84610e82249c4c0450d905e17a4372881f0cf61dd428684ef016e176425a450d8be217bc2f584af0baa32e2283c43f250a191c6918029053e348468e8d251a7a011416f8ee08943030c09b85f10bde17ac61e850d0a62142428381130dee1b3470186a50d6e21b407384a1019249745b4937516d521b62f685eb0bc6477465744a18c9617c42f68d35094223bc43645318c9614c247ec0b310d30c24072462389125092286c1370c9617c42f586cf0dee21a20cdc19b0a1a34bc6c988fd123a228c31148fd9b26188c8f880c30c4623f470f82e5187a12f472086b712361b3247ec8fd1ba612a41708e41187a1adc26486d10fe6393a47ec5f10bd623f2311c623026d23f6a6894d90dee393c26485068c47188c70f864b1289143634180c3026e17a42bb88fd0d9a1b44417850d12261b9c18493f9128e10fca1780b31a9247ec04193090929251e8ee898309d1244e2f885ed0bd648848ee8cba8a1b1bdc2f885eb01ce044c2868913123a23bc45183072762374c2548e4125d6011c0268cf71b2633ac6b244a98be217b405586af095123f62f885ed0bd217ac35286330d6a1acc35b86b91c82374c05584a911fa23c448a8e391c7a251c07394450226143428486f709761b3c72781290fd622ac40f855f08fd251e4c18e4123ba251a4c1c5f10bda17bc2f58cc308d232ea4a3c5f10bd61b3c37b85070a1a12ec0898e4f1d4e387c599894708d2311466083f5190d251e2f785eb1912311c1fa8cc88e671b3436886e7105e1efc40f87712999066e09b864b018617a46c9819b19ee00dc3998d81272e510ca3b832d06a20d546f68e071c3e359414f8149128e34bc1708dd329a20f44383870d1661251e02682351dc628f48e8808901cd1cce6c98037026e192c2f788991142226c420885d12ca38e471e82b31c96156c646845d1b7619a402d868b0a0601f20cdcd93018604dc4c18e4b0a5e35940cd8899108238e471e806d284a14a472789470e66381a4c1c1371306359468b8e3d186f38e447a892508c1260e325804106aa118477c89288e670d343c4864b113e226c4b68965186e1ccc3a14947818604dc2f685eb03ae364c020835512ea228c4a38969130630e439985c9099231ec69747338cc218cc32587cf0e661b2437b86889873192c3a087cf1c3130de1a68dca8c1b11548ef941719c6031c30640c38cbe030a306c52b1a0d066e020819a8a3701b4242809481c71394a3240c3826e030c071860d0cae394c6c9851b1a5e12f47208c371c3e188c44c88411c7238f461c8c8b1c9532ae02481cf0121322e6c986571ca6387c31182b38566226261cc59b0ab6095a61bc6571ca6364c28d8d2f0c921fcc367894512371bdc2f885ed0bd622644508841123638e42868e3d023a033467b848916aa30e42eb8c368a37146c70f88e18fe63a9c2e6c3090d9d) (ReplayFast.packedGroup 6 0x223c12e894b11aa233490893c71b8e37e46b98b2f24ae3a4c6f0851d07a2116c64345359a8a00f40088655234222844758b2308ef3afc73b415ba6fe11220a0c15b1d46194c0a08d4485631c2c34e4141856200f400891a1114221740a0807c82b7056c158c5f70bf2016c02e8b7882b735140ad8ebf1cee12f4743415b9a8a11dc73b8b0f1bc2027c1588e510a6a3a4c21c815a88ef351421b80a1056239440adc15b11a618720adc03d00220a4c423886102b50ac601e80110caa1124476886502b703540a0c11d1d0d0046149814108ee394421980450caa164468688fb1cee056c1588d451186004405084c111a61124973805500b6058c6748dc88563056c9d882ed11f639dc2c88d0d08ee394432a804502820bd46e48e8700b612e40fe844911c623b4460885f0b260ad4158807f00be19841d3870b0f46385a0adc8fb1cee164468684771ca219540228433052617dc2fc8de105be0b8405586af1c66351474384b91092112426988e311da399442f92831b92016c0fe8e6100fe20fc1968113034a056c7458d7c91f705045878de111fa52922c8c59112e639922c8c4771ca201140a088fb00be058c03289811bc223f4a5285909303050447d816300ca017c23b8e51008a2c3c2c8ce771d0e12e4269859123fe263a47dc4771ca217d44618d451d0e50bc73b84b909a634fc471884111de2a346e4867500d6488c77582f51bc1230e0a082e105ca378471986b90fe2251230ec5491af911de2a081419d4605046f082df05c238cc6a28477065a0d5419f834b1afa37e467f8e1688ef37842fa942f1cee1abc0558e871d4617dc2fc84771b924a0c73284d30c3a011c097806b012621242478e50909312e447d8d3e8c3b343402e85f5285e39dc21b8653006e0a4c15592091132044c41f80e711a608d46be44779bc217d4a178e770d5e10dc7438ea311ce194c14981fd1ca225842478d0d006e0aac44c89590cc211da0fec4b9208505067518653161e39dc0a0884900820d540fe8d4501421874728931f1645187635c83550082234c4738653052626045878e77086e48e441f861d134e3724032805b19c118761e083d1062e37e20fecea310920d544698141161e39dc21b88e70ca602c446189831bf2262c91c861d062e198423b83c103fa37224c5c3550082194c4c0498381620d540208b0f1cee10dc473865305260f4416d82d50d4a18cc17a8dc908ee25644c0c899055511de2fb85f9014619b402f8e65090611da461c0b11092055c72888c31bf22cbc2a548c390923a8c46988e706aa0104329858f07820c5ca2488c29093050435c884900be195c38586cc92f7194c67e8f08909335f434180111a8a02c4026823501d105067518653102e20441358e330fea0b941a88d4501624ec435c94cf05b60bb46e483e5128a017c05188490282385c3c491c9286d21261a888e70ca6234c02082ab09c2227c1ff8848928b195c38586ca91fb0b7c5b348d3827a04ec46948e78e261c44469cdf9165e3a4a436c4ff24fd1f7e41287de8ea71c4428f47478c9e360499c88a68ddf49f48d0430f95f62d2c0b08bba84a30ea418787b310421cdc12889930fb5094646488d304a11a6607988928b63102c93a459b8ea61d1c323454f84f24bc2255c67308ed030e47380c283e307c434c40c38bd6030c2f884ab193111ce2f785eb0be211ca255c5eb018617c42f784738ad632e20a2c7f10da1030e06181450b36203c405852d08e612ac2a7459b828a20f42cd454f8fd220ec493447389d216c4455414590da239c0a285ed0bd632842b588fc828b23f42398521028911ce47e88e70a9e09a4273939108e5153e25588fd01861bbc2a7871f0f7e25144a3c6310da1251622880c28a9f23f42f485210b5a099c2a7881f0abe13ba493c65d0d9124761db88de92371ccc32384ab0b5d23f647e88e7934621b629e80c28e431c7c3908cc48f8f07cc3e583e48f870ef4145842e88e709b42f4881f0f8610f42398469018617ac531865d0e651f0e2b385a509d11cd654f850318191bbe377847309dd114621f865d08a11a660f6802e8b6309a427285b08a631adc25a425789d213ac40c826d0acd05162d485ab102a4e1a09bc1f3262d030e29882570be217bc2f581370d32030c65c8cc10a421764a6a40c38a6223f42b7856d0186095c298856b0d3204dc2f592b5028a22ac2748269087a16ac3e185d914f9051634c8531256a04dc12b8145018617a42f5880f102a1b9c2d494b50a7617644368cb68d3314c42cd41378a6217b42f58c050a6217c42f58bfb0186095c29881370ad617ac34c84e9087a298c3e1469981861f3c373940e826f14c412b8145018604dc2f885ed0bde17ac53c8cc3197229dc473857d198e1cd43e38815147e148c34c85b104d213aa3e3c5ef0bd614c44738a770be232e42f68cc314f2095c0a280c3026e22ac2748269090211ac34c87c70a4616bc35a864691cf17bc2f58c9f0a6315dc298486d9cf212e472947c7828a04dc24384890d32394c4c58d0e8a6315a44d185d30a611f0e27488ab0ab611cc13485b10e671f0c3e386468e131b9c455425790da15a412b81450bd61c2474e87331ca613145f947338e1221b40a280c30e66351c2b591de8e6717c42f58257028a1c2474e84c9195217b465784ab14da21b421f80c30bd2)))) (q (q (ReplayFast.packedGroup 6 0xeb419687611b9200b400e818113e2315c15082751c262812150c761075a061c196801d005a060462b8d45005618f416c87cf087611040da887910f621fc4958883118e26349e893e70ff2152c6a7873128ce1e344138a6f054227cc51d85bd14710a8621d843f06b20a8c15083571fc63f9425f844b0b1642b21acc43b087e0d641ad8fcb1f920fe458f435785460a8416f8357087610fca3e896312ce247c47588d908964072537c667087640847e7864d008a080c22547f98c8218bc31e86370b66177c3fc8a0514de0fe497e4c5788761104414827d18ae06d4398887d0a96253c2d992de9c2715dc4fe49f182c227c2705c27504f626d2703cfc11fba0cfc7f54dcf8812373a5bcc4232035283e5bc8a0e9bf709f48f3440d881a4e326d7c4211b5d0dd620383749bf316cc302894f13124f743c7437586360ec41ba4a13887a110451193c3142537c6405842e9bdb35144fa4de98c0a1f663ec894c93b735144ed4de7a6f649ca38dc43d087e13e4a538a5c862f1c6c18b4de3820a13c2524c0f501e629226f0c17907720dc26efd07d21d60b847c44a41884235145204dd784d6207a67ac65519e922fe3288713117e0c526e9c76f073922be4608da6862f050c1e18317115e495a6e7c1e707c12c8e32a8b229b9b0a4c01e80a1266d36ee07a8dbb14a234d45204dc98c5e18f43684dc78fde1b426ddc0f301fa26f46c98a5081ef209407b4daf9a8a291a49cc31b073a0e6c40989389b5b0d2c6454dab8caa4682524ca491a6a29a203fce5500fd36a62c594209b4f19b4a7c4da3883e10845214d9b8dba541a3dcc5b50f71365e015863d05b24d4a6c9c43d087e529a6c1c5d91a9d35fe13f812284b30fd412c4d7d84fe14148254d7b887a10fc6954b79875a28ca5b5cb7916d535d6317863d0d9935ce1c882c49adb097c217480184fa20026b4d0ab067a44826b2c285082e49ca66fc3f719bd35667588ead1d55353e21f844129a9351e36d893a9a8b18bc31e83050d99086e065821a9a872544369935e9a7b05f42a54d358de610f421f810f09e134be1338261048134ae37384e886cf103c3e083670fe92c5e08791d284df0edc3b7839f073a09bc0ce8b17103d34961428f169a4713fc82548cf84fa484446793589a430a049fe4d1da2a2428c1a191649a3319743664d159a2a0d445b54d159a2a3f4c19d8fc29a2b0ce41a9906c9a1f1fac3f2881e9a1b19ec3bc94229a171f9c4984d0783ba170c1f980cf0a9d33fe0e3823e99fb13e45ef4cfb84f216e494c4cf78b6a2eda3b6c67b0eda508a2d2c5a50a9530f67f88c3c99d31acc35a881e99c751bc9fd4ce187fa53ca54ec50309ea2a7266fc8250b8a46ca668c62b28b52ff65fe84fb1819332660983ad1775331e08380bb04e5330e3b68779077d330616c82d50d820f9265dc96503f132be3348202995b19ec3b6847e9953131c01f844c994f08d4a0f40d581420352650c4f717f532768a784c71f0d32667a284c720ed324601f8c8d8c9a19a46f541fb85da46fa09cc1fb027205a2645c65528a9322637394b0990f126406784cc98f736b445e4c5989fe170c825490d84fe4f8a26ec761030e13f436d80f509ba24342ab4c478ef24f62481c9031a6530f6423909098730a2ca594aa996aa2aa2361c0bd0d860b6261bd46d11412de619f835106aa3fba5b5cb6b067a0d3c8894b6ba0360cdc7fc47e187fa1cdc3f0421b83ba0fdc10d42498b7e09223e1c8370f852da616a8109288d2d9e0b1952895cb17dc9a44adba6820caa53ec711027a503253cc2fb244515962b2847e87a70f4c195424d8ca6537a093c28304810486090824d024d29de20f8185112124e613383e48b33181c49c859894db14049744a639262490a4a3c2d505ae009c4a34a3d8c9a51d24f1c2c1057e18cc6f449e1818236f21f8c50525a24902128c3f104a1247641b891c931707a48ee85dd04821c5c121498385aa02d4a2b49819056478c2829244928f18cc31d8329287d23f65d983ad17ed23ee2f089a291cf278c4f0802e862b050c18a48d38c9e0a9a466c8cd258a4262466c4bd098e421a461d2f904e5227631f8946911f223c7bd8f8109723dfa447c88f226a12f4899488f898e450a425c4c7007e11349be80d2908f3fc488b833d2045210e32a864f22711a6e3268dce8c7300f4156889d01a11876319862b0d3517a631c86310d350c7618e839a8b234d5c11e447790860ad20fcc6690d15018e3d092ee800300046d44011852e027c41f40019d0e11dc02f801103f239440318e6515b63434053864f0be617e4000871508b7141427e85031951018e23b805f0c9e116c0318b151cee00442f985f900023a1c26990b509fe311229ac5f70bf2120c255447783f23944a0a806288b711dc327845a88ef1bdc000845b8e16017a000c06303f2394458a8e770022028c345896312d2210445191a11b0200046868adb1cca263c2698e8683f319540228063002217d42fc91a1114223ac226922d1d0e12e473b406380c611da0a0c50517f5018e29a8e5100c6194c2a08ea280c735140a08d0d0a6a394456d8e6503f215040318ea283f3150c6be406391ce004401e91a1113e25b445088751132247c45680a1086a0a4c66f85f30bd217e4469835510962b2ca0281690e821ca4032806300c238cc13a81f9109e) (q (ReplayFast.packedGroup 6 0x47fc226460192c6259c42088eb151a13cc22645958cd2193c346458d8a0a13fc55545698096024a28acf8f22c6083c80945138ca2112a278c27f0a0a4cd226fc82b081d135e14194da803b007450d4441905a1d4221fc335117d10f640a87f4803b15f400e443b8ede0e82218c8250c090d9e079930f2a4d0d6620488de85bb0a2c1da82a19066102c217407f807201fa12bd1a91f0903d640987f481af3e2c25f8f8c80c33b9479f402d8a0209fc48680cd26c1009627987b8803b28cc030801d0ade288a00ec3590ad60a8421e8359087e110412b8dc9003a522437b93c3145620a40308d83004a10c44a7894b13be298452b8a5d14b6262448483ab0ec64cfc97b93bd1b121e2c015c64b2371009608989df01ae3c6a00ec43d08820d649e182a1145601846e48d83087e0d9c12b80f505ba044c4148d83005a0094015801d01ae3c6c30089eb0b6a239a06bc94b1212253c4c4882913be295c52e818507564bdc9de840f006a035c8db84de81eb20a42f58ac9086227144a5827f13be299c5308daf14ae297448481850ec61b6c07a884f0b2a2572218cf1b121a26ca207c27d1d8d0d9e2b5835980c20d6453d82a1145618f431b862f0c82279c13e836714e60dd627c8d4686cf10f421f8d35294e292c4c089ce86b30a84515863d0c6e0184317864113ce09f46e48d8314ea26c44148431087610f421f83591af629ac53985b527ae13cc24c86050bca45fc8b8894b1406161c249853f126e26448c4902b0f6e1ed43268db50cce4ab21acc2a1145618f431b80610c5e19044f3827d1b9220a42c383590b6618144a78989105210ec21e84950d064bdc50943599b0629d421f8d7b14d64f5c53942a180c215a42bb8a5e80c301842bd82a10afe2992150c2a100c237241ac8367138a24344a886d304fe360c530802b003a10fc52d8a3701ca03349998a471a6a53ec52e43678afe01821acc57f138a13ec2828a5d1af6299a150c0610af610f421f857f0542529ca4442dd8e36299a150c2a100c215ec51542a180c237246aa88290afe360c5268a61054227f451b835714b50a862bf8d55149a00ac31e8d451b2e291c20b8a5905ba28dc16583ed21dd01866e48d83005a0094015801d087a10fc15087f900c227744f589d106ce27b42dc815f129a241c1ac841906ea239c2078de313c9103e320862f0c7a18dc64389d686eb00b4012802b003a1e34473435993a200b4012802b003a26cc1ac83750a02239a1acc6410c5e18f431b835886eb26cc6c189eb13a2057c4a886d304f24ccc4ed436780c215dc4ef421790624b920afc82913d101866e480611b06289a030c06110d21fe46e4821710f2057c705875b030e17bc2a68d83005a0094015843b088235144198415145617cc2ef82912492152c3fa83b10f82368c0fa8a17118607849b3421780c23724434875b030e1fe421d844102be382c20a8a2b0bbe49242a583a529e9057e317863d01f70c2436640619b9221a43ad81870ff21d842a6843b087a11042fd882904fa01842c38d9301f6085c0af81b502ae37e42a5421780f24f040afc3a51db903ee13e8829030e17bc43c887d1256253c9e893e725be3c6c4f4858d02be280426b888c818b4aec96f406190d21fe41508dc904fa20a43ad81870bde10f421f806102ae031478d84d91d8e253c4a58375074a21f4497893703be16e48fa92991a8a06cc9f383eb106649cc12f82630a7e1fd41b387af102a264427880fb1b72136c08a89cc81f710742108a44818b03144da850113fd031613e8829030e10c40ef89e90b72253c4a6887d125e220c0d993d127ce085c02e8515023a00cca3889ad10aa20fc06289ba80c309f4414875b030e17bc21d84410a9616cc96f894f12ae24bc9f3837503be018407d843d087e03b426b84eb14d214044e64375929e232c4a589b502be0dd442780f501e6280469a89f486eb076c0f089fb081e4d6c186935913f1057e2108dec80c309f421d875b0882152c2d992df129e24bc9e885150a26255c41481870bde077c03080fb9b7229dc20e84211a8a29141ba8a4280c309f421d875b0882152c2d992df129e24bc9f388290f9e231c4d689c900c226fc1ba89bb1a0e270a030c06104fa061c3b0843118ae38dc06d815f0c9621ec07d8740918f09f496f894f125e4f9c03089510da620a43e78a4901ea032c8fa88c71c6e21ec06d48c7835a048243dc64b28e6263a434c1870ff20a846e48d83148227dc4348a53137a231c52a88291b7636e2434c2a10ff20074016818113ee1d840c3827510f6231c52a84d9105226bc5208dc90f9e10c46c98a51141e315c4348e3701b6057c0ac85d90e22192c529874101f636e2463c577149921ee6e4887b14aa21fe2ef89a290f710f421f88d910fe26f23fcc2a11b921fe44ee835b10f6178c52a88c7137a23662808a4e918f178c52a843d087e21fea538a5109e6293a43dcdc90ff2179443485e314a921a60c3843b088220a413e8e371d8e1cc49bc47f98bca10ec220875b1a791e3628084f31366364c4f2435b874a3592150c2a113a90d6606489d686af0fe49e442a3a77e476466b42a19b920a842f2841705460914015801d06ad0a8e015801d05460d5e4348d748547372419682a10bca15146a28833082e1fd43e08641005a0ca44098d6523564a7c57142a1830e) (ReplayFast.packedGroup 6 0x197c36640a98e16017c05181630bf217d405484af0dee39bc26484c51a6e390c3d48113025e34046ce80370c9e1c3a3d4c5f90bea12bc027865f14363764368896101ce36743d4848f1a011ea602f864f01461a2c4b488a31b020b7c71487f1046a39fc67586268e1f1a2c4b3885d00fa029e02d805d014d058e0b184bf098612ec183ce4912c234ea0b1c4bf098612ec21b80a90dee1c2c7248d3b0cbe013c50d8ddd0d5e3684027865f1436377414b86d100be028c2fb85f50c9e1a2c4b1896912b2228c0b18d051b020b7c71687f11d1e1c4c3888df5132e3a0a0b1c70f103a205c40885f7103617d4242812f0052525c32385270d023a0c0b18ace815328cc25d84c31a7612fc72489610d7237740558297009e10dc319863b0d4a17dc2fa870b00be028c054949701ca149c00f8e830f52397c2a08543091e3a3c3138a0d1a0902a602f80a30dee044c183812f1a0a368432780370d16259c42e807d00aa016c91180a894671ae435b86330c761a9473784c9098a34dc72189610e1628cc6a68e5a9467017c6ec82971422044c0978d011b3a15042a18fbf1cfe0d543134a1598221cdc6074a11886a017c051804f0bee17d4a4b80e50a4e026c73985410a86123c73f86271a0228363258711006a04f45194a07802a52522d2c59f0b4926de2da886c8bab1754972406180c242c47ad82e1208d26b63b393ba8f6f0ec43db944f073e202c4d647258e1a1c924c0c04726e105be084810d02dd24ae1a681ad14f922de32a88b68f7b0cac193835d0e311a5e0f987cb0e320f943618247026d190e6388c730b7631f21d9c0c9274900a64958a350d2e190c50681e10f7a190c50683b31422281c4db81e1118e0a7c014829b053a006c0fb80c901c2101c1dc8a1505963d8c7ab837f1ec924ae3218a0d082a078234bc9d30c8628340f086970f7b104c4f74697936e09ec34b8a07118e03cc3218a0d08420784014801b03ee032407089c7080e4f5450a46438c860e9414f829b0f7a0eb41d38a311ba628423dec643074a274c49583a90b0228c2321ca4b0f7a190c0f088c71076108c1ac8a071302290a525c0290036038432181e1053e26dc50389ef0192108c524cf451f120cfc7b84a4786aa3fb2495c29f053624aa522c29f053a4374198905e94870a7c14e90d920ae0cfc87546438c8615f450c4643865a07843219250843709dc2e3821a9483220ca934a3f80ea32c251dc5bf285528e64198adc946f27ec11f4163855e49e433a8162946701749234a2ba10a0d048314a27850a20cc20b81e91a9217749a64a25821a00ba511d1bf09da54b22ccc1df04f2166250fc4fd2409286e05893b116ea5342153c6530696372c9fa82a681f702cc02780e50cbe1adc07d4a1784f23162509c819101e1eb247bc343054d0a9614982a48d231704691468f8d22184434746778cee53922cdc8f71d79007600e859a9237007448d4733803a1cca0f8c01d03e1164600e8590941f00749ab4693803a1a4a505c01d2a3d281600e95249407007498c474d803a1d320c8c01d03210f3600e83cc9403007451f49ff803a346a4fec01d1969021600e808481130074044416f803a05ba378c01d0de127ee00e937693f3007495346e3803a1b8a4d0c01d134127de00e923e81d700740754193803a064a017c01d005d191e00e864693eb176c69049f38bde1d84947889c87670a7c14d83b325211c0e13c870281ef09e407b49f187d63452137c83704dd141e260850693db193ca3b49eb808a36aa2b2c67b0ac90f4e0a883d2849b00f4126469b8caa1a6a4f4c3b51871279e327861e863b066418e49e581624e724efc0c31ae127760618e4693b7030c68149d781863a224eac0c31d0927460618dc2939f030c70849cd8186376a4e4c0c31b3d271e0618d38938b030c73649bf81863a024dec0c31d1926e60618e5c8217007417688c702151c0e41287029213545428648bd87fa494a44ec275242122361d68f2a83c326e444e85e3145207844de89b683c3231c4df8a0705960a740f090ef0a0228720f0c9bd03c11fe608288aa8d2f0a7c14d8185030e28446238a1e83c326dc44e89b91aca0e943de882f050a262c4df88c7084203cc5038a2505960fb42f681e1141a1a5c3fc890913a62844518827b030a097444688bd05e21fec3c644f1905613c24e1cf1b13830eac3c6894e937327bc4dc89bd8c6218fc07d49b993860a7c14e889d252a231c014801b1372270407089bc938700a400d8113137e038450388c7137b0b2c4de47bd8f7a231a4dfc29f053a227494a8a14937b0a741f98f670192033c4e349bba75a4e5a4dac0c31c5526ce47f8eea93630a04a3d49af8aee179a4c6c29f053626324d6c261085d263e1429354931b0edc6e94981859628524aec29f053a281c1ff83f5142a373c4f74957851649ca495c9d325222842484c29f07761d541b948e78c6218fc36548d9a0ce41dc1998fcc918f282c18286310c7e1b3245fcf111f1d21ee8b59083067e4442434c55f08f9213e37683008ff30ec4a8947b985961b7496c86fa8f6f204c40684071ada0f923dac4090e311e363b1818510fa232c4c481b526b21e2e3c5815727991d4637994808e37156c22e464187ca0f843608d128c7b1e4c3ce881e8c6f08dc05993128c03193403286010d1613e427f898f0c5f))) (q (ReplayFast.packedGroup 6 0x144a56dc22104e52b3e25f8da894f7012452d4a778f82102c3fa4a69817209ca533c76f2725298614281e7081208f251fc4b309621afc2d649a18cae2684a094001800228fa4c0c001130119de0008676946f000451b472580021c9231ec0010c792226000888894b7000474f4a598002331a52bc00119c528460008cfe93f7000467449f78002343a461c0011185272e00091d483ab00040ea49838002260a4ddc00115b526a60008b3092e70004a5a496b800251ba041c001010522de000952890ef000496b479980021e6241fc0012a65071e00081c6903f000464247c9800233ba212c001084918e600093408c4f00049db414f8002053a2fec00113f517e600093728bef00049a145f5800249aa2f9c00123ed155600089a88a6b000493c44db800247e225bc00113ed12ae00087c8894b0004586445b80022c92223c001103d09ce0008272886700040418dfc831301240c443198002088474f427189da4dba135cb7b0c4d029e01e803b1f89028e33986228003296c000405f8c321292000c26b1aa2000402180a70146017c326844a8147029c0008043088e028c249845b0be617e4a8d40a7814e09ac52c8db0814f0c64219827104d6116c05185f50bf23aa46ce84d3014d0c664728965086609c4000865108b617cc2fc805f063251f2219c973014509c66cc826b94ce00065308000839b504459540a9841a0b9431c40a789262f7a000c0a312e638fc7248ebf1c86134c0538a590152000469840a98bf212f45f640018152000452d80a3008e04bc75380e506f6007c58e40a7814625cc71f896b0bf2029c24981cd18cd029e1358e49014625cc0538e3e84d7017c52c8e59014601e44b580a90be617dc2fc8c7918ee09ac3c48e0903ae2c4413e818726424b7a135c96b0bf2319c2be8bbc839b3924053c4d31d7e390a051c0a314c233e453381cc8147296405181cd12d602a4000853f0a76322c6b38e59035a028c0e6896b191602a4000865327ca299400680a700ba501402f85550a6a151c6b542658e2222da0e6c0a90002073429f8d50839b33b4051896b015200040d68a591b6214ec2948d951c1a3692051c0a9000209ac52b826b19da028c68f81cd00be12ac6cc805d14b63544219803319a625ac054800104e209942fc853d0a5236c46d286511422144c09e92b72a1a238c47688e9002206ac48f887712da362c958851f23d63c2458781df0f6220846ce8da1026a028426d811d139620fa0e6ca5b1aa2110c01981cc84d725ac645826b14c2296c6b3426b896e00dc14980a312d602a400085f50bf23aa45308d311c8610dc050853d0a5239647268653027a2b2c710826b00be029c4dd426b815200043f985f90bea3aa4721843712d612ac71f805d1b9a0b841358dd4896f02a400084b70a7633e225bc0a319ca29a44b58a7711da228c2fe82e5096d29de5918ebf1a01028e051845b8152000429d896b1c92322c6d041cd92d602a400085f30bea3654326853d0a5226ac6d88da511da23a4508813d10ee25b43a08b2702d1028e58a80a9000214ec4b581cd1a02390c6ce8655159e017c05180a7272e410c904889b0a06512a0e6c0a9000214ec567805f0146116c6768d95007229dc25c864d089a238c4728841118223bc4b281cd09fa1a2a0e6cced297e3bac0e68d8b0b2602c417693ae88b725ac0fe864f014625ac2f985f919f229ec9cb889b12ca116c3454acf94ea29a253dc96b19f23654053920894ef193425c80a71cc129d632b87ab0e1618743664a7391362594a3e4a6f83be33ea535c037286d29a66c78a611c12299e4b58c8a94cb00dc66d4a61815214ec0004a578a7636524b5ca57084625aa52bca5914ae36c471d834f14b6361252bc0a90002295c6c883550a7e358a52bc35106a6296c6a8496b94ae296470e896b1c0a0d446c742db804e0b6a4b5ca5714b2387405480011b1e0d546ae823912d5297e00a938892d702a400085f30bea25aa52ed3651355295e054800114b214fc52b4a5b815214fc0004a59815214f40004a5794ae36c41a68d5094af0d241a58d8494ab0ddc1bd84070655294e01b897a8c8b18b43224a518cea1a72527c675149b1c2c9214a4b8c664c1a521c5b7168d28ce01e872882b704740ad44ab8bee17e424384aa8eb3194c19f875894231c443898da5165e3632506c64d008611324acc70b14c51d4e9b28d3284d71ae44a240a981521d4c2fa80a917e202a413585b91681205e20e80fd263a4c9a135c0a90bea09ac40e481182fa3492135c5b3102e2044132826b082e1fd42a282409253011ca4a8092903b2fe42db8bf09037007c04947a98b722fc23a9c5f317e5103e0c3840e8c4f162c5b985b716d9162e2dc85c519650c1e3218c74852f18ec31686cc81530c1c75f86270152123418380a91d7e336414b8e6e860f12ec26184bf060e12fc25d8e49091a02a675f80a9097612fc7248ebf0152162c26184bb1a763414387c48f12c1162e2a08d5700be3afc05484bb0a563a3c741858b027a1d4c49488a319d63682054c0a90c4f390c2628e6e815302a47378961052f132469b40a981521a9431d86b91bb20a5c73784c91a6e189c2428e5b025e2842313c0a90d72376414b86a500be028c68084810a82150c2958e5b1cfe189c73984350c961c444ac889919d63672054c0a902c7) (q (ReplayFast.packedGroup 6 0x37266e483789d5b461c84f91771f5a13048214e83a7a6179a3ecc8250fb2181a6eece8322e63772755cf21035a40ca572cae5088d37ee4a78dfa9d4b0fdc3814ea38536204c6ba84da9d432c549114e9f81ba037c0174e9d8b0e14bc9e14e9b87aa0d744d44dc783d2371a74cc7bf088d3a563b794609d2720bc70d4dc79bae079c6e34e918cbe1b4422a87bf002e14c200ec6e500393a3e39289fb0cba1f8c3684e8d96463fdc94841cd807a0732505cd750d011106505876b08813a26319863b0ef612aa743c22518f13a163258cb49d0745dc8b98f9c9d032fac5f285c5167d39fe0f08243048a01245074e7d83e216aa73cc2e11ddd39de7a882e320b939d617282df1edd39ce7c5907f05c243b25a3c5b50b862d1a738ccd508fd391e2e08e4698c30f7c0a8832a98bf318462e8c6327ae317a737cf7920de0b8486f4d358d8e1b14386870b140a34d43f187249cdb1694a1741eb87ce07ac5b983e29cd343c47c982e1210539962b58cf89cc73d1c84084c92105397e0f88b269cbb17941224e5b82fa164271ec7250b3e1f32466c8cd1c7a3d2272cc37927720caa72bcb3f15e62fac5d888bd17c936a607c8da89ca719747294e558afa25824fcc0f9246e27e2729ce170f29394626484bb098a3e6267cc5f519f1393e3bd87249c9b43dc170909e9c9730142de8b489c932b1c9d7801f08fd391e2e38b489c87174c5f14e4195ea2fdc5f993df17dd34e669c90430cd24112012cbb3175e2ed45dc8b9b004a2eda69cccdb1a7201147a24e3fa1d23e1c170907a8eeb010c796451b8096146a237c77508dd38f64668f689c774a1c8a684c71f0938d68708f7b05c241c26d0c70d0e0e1b146d048a58cd22294a5d4e338c9e32d2188cda7062225d2287cca9098e143a717c0451919154e32785529c5b150424a4553806e4bea1b2c3650aa524ae01a892a9c5719548dd4e2985962f4a159c5ff09a60aca713c4b91c471abc05584d3238a17fa710c2d51ac6260a671c00119c609ca70fcbbf15fe0eb460b4e1d916e18e41bc4e1b8d8a1b1c0758d9e9c2f1f9c35a86d099ff2d6c2e18c6a98af33fc62b834b206d0d3670b8335069a3fca70bd0370666447a54ac3ab1529384e6ba839e9c2335d494e4e0d81723b32705c3691d15361645b8d849c13195c6ec4e058cae1b326fecbd70f6630423c7c8270f1d37e63e283e89beb19547304ded82e600ba6a7cd4f130537ae89a878922f51dc64178771088d378e6598e149bbb12e47d44ddb8fe219746ecc9fb0d95375695487ad0ede0b1a0a7c14f0a4d36c63608db09b9305542a547cb8f96472a6e3c9fb0f9915762ae85869b8b011c77b89809b87197466886ca9b7725ac0744db9916e4e826b1c01f1ac527e6000847e8ee319dc23e877113f108660b082189b630f6416b4daf8e6e2eca533c83714cd36ae58a82be9b530a0c11f4da58ad611fa6d1c6c5105e368636387e71b3f35d42234d9d95ea2d040b08bb29b3341f483083411f89365e0008478826f179c29481369b2b20b441f4d93a91e507a6c8cd0717b1363e7a68c8b1f35363629a82c49b1709e413b8a9e9b130e4422347c58d6a1f143234ae595ca1dd43234a3b904228ea2aec55d0a9511be23786809b0b020c2a54d838cee48c23cfc6330f3d35ee7d087891f3d35d63bb87730c8d1cce39981f10b5d35ce2af92829ae315ac3bd4d6d845a17d26b5c6bf088d1e7e31d877a8f2b1e543cf844694230a045084d678d72191a6b1c0270345357622383e90c721dea6abc639235d35461eb80b90b1d353e1eb82729a9b322c7ce4d458fce1fb42234d3d89560b6269dc419281d34e601f8cda9a6f1b443dd86469a6b28143d64a8b819e033454541cb8382072c1394d33a71e3e02698c7f510261a040754d2593f627dc36845618ac21252691c77b13ed1906058864105a9348605d94c681c302bc0704d1f8ef627ea310cf331f163e5c7b986212512144a68dc67d1ae512de25b86ca9a2b18e41ca89fb0c8d1e4605787909a270b14507819304e5343e1348d0584c60902681c81310161eb2680c231044e09ca2c2c5630cfa0e640d185850ef5184601c805b0c2133fe62b8fcc8c2301f473088550c22526a67ec6f728f90ace159850a99f71964391928499f3068c1394cef8cba371a676d12f06aa3fea5bacb7522c912de50284b699d31fa445b4ce5809e0392671c56108f1336e3268dea840719341018ca899a70d547cb4cc7871250c265ac05b0cd2520a659c1c303a609ca658c34d210918be31785fe990f25ac07240098c9a12e42698009089932160a4802e98f304c4094827298ef019c9c146e18dc23712638c7330b5131660a681a298af0d241a690a28fab194c3ea4c398d72314a06ac03d01a92dee38893f696eb0d548094b738c720c9a5b6d20b25ea265a598cb3106920cc47f94b31a0060cf48824b2f9e8a41e41078fc483df07bc0f5802e8563196c1584b27817612d240fc81f28892c96131931a964706541394b1f9e2604748b24a2b96d628ac7e34ae78a1a514a3dbcbe715322f942868cfc883f107c0c28ae686370c6c20387b68217042c1804b1d85ea1b0a58ac07300de09ca375c2692456469c37584ee82b700e4263815a962300ec10791ea961f01a404380670be52c361ed827295c7194495c4add868218824a4c949249e) (ReplayFast.packedGroup 6 0x38a45d040018e0e1c346dc870b092a0004182830914ae09b42b0807508fe1c946c2854b249a43c429293f0a53f0c2407352998e1a0c2446f80e6a5272d241ff8c10a51f44e477f91b9217d4a268a79135218a32447c0528790520492942cc3f187613ec5554c5998b22c3254aca95154549fe0b88221000200ba93ed0e921c242bc93cc74319193c46837912d224a38bc85e4b9d87562a545e18bc9005a2e721e7caf515fe2bc456b8aeb079e2a0207bc0c901ed29fe13f827914fd32866508f10a4eb14fc29e837aa4d70fec70f4f5b87fe2ce2758d135208641da370cbbd176a2e6c5dc8a9310521b82521c5c5148529767c58f951eb6297475847578e921d5c323525b8c0621ac929cd7f26be03cc5d14f059e0a0d547604bad86e651a41bd4aef95de2eb2650d3c519422a7a8ecc02123b1494619489f08bef4a142fb9264a48f1fbc367524586124bfc54c80c9167d48fe29a8ea0a46b0534193517fa2fe4412919c28b107610ba7b1c305221e20ec1ac8db105ae4b6c7b15231885236c4223522d97d22f041d48bb094df20ac53742d385a60c0245cc6f3162e043c45c4d839b06213a913c7c90c8d487611a80e6a42753447018300a423033c0668a869a872bf457c8a8115ae2bdc48680c91a85481637991f4a3f32f7454c850117c93b8e7718af2a3ef047454c51f5821e0c028f8cbc90756303a8f3cb3f15322f945f593a717bd3b8e5e083ab17d10f3e16583ce85ab0bd44f1831b05ae3b8c16a4ebf9d7e45324f1c2f513c5478e9508a38a3bf111c33b877aa3b3007c0fa8b14a3ab4ecc1854e739dce39ca8e9c75b0d9d1d0e01c80431d811cf60a6832a8c2b1d0c30a873c9e2f3c5c94151d1892e13326f6c17f1bd9472e0a4937aa3930c148df51c586a244a28d9c2351b25116e094845aa35b187470251a988162eba8c4c27d1052171444e83ff25da496c4a8878910064daa810cc0f075a2be2577d02115fa0ea45775021875a40828c3c457266145fe8a8833f20ed45ce35b914794021fe2888d1111761450e36e893aa0f341e45f4469d8ce61a72888caf3074e2f02676cced20dd443e41d88dea1e3053419450eb9d8e419407350d786123d9a832c83711bd3b1e1468837085d38ee7638e3b226935ae6b584b30b4e139c1395055940213a20a7c5e7029e152a703ce0720aa0cf41aa90dca09f14fc9724fcba5421fd27d3cbbb209e2ee27b9d10f067a404a728c35129d12dd65ba90809bbb482c4f84c739bba39447d38fca98a33dcc42d8c72956731445594dc782fa1642515cf33097a404218bd18b21ee461c18b911c86770cec1a88337222d0cee848833b20c927c64f88a2a8e97371c11e42ad98820ab218fc31f0e95434e3f487e31b3d42d6a6284ec9f4f132c7d342eb819e0baa124c82104911f363e687248b0b099c2c240e981d2358c6dd50b1845e08941394bad977a2eb41d58aeca11b3d24367508786123dbc367446f88de03aa372c6e50d01417e47e8af49fbb2ebc7ee8bb8a0ab415482f4f93867a0d5485d4257a352095c7c984bf1efd41e65d883ad15e541a632e89fb0fc61b2a82ec64f267646827f8c9fb1fe141666b584aea08f52bc0a6c151029a09ca815cd6b096940861d38bcc9df72e5c77d8ae8905b20b43d6501d89164eca74cc8331d313fc63a789269ad71aec6b547a38f4620cc3f187c89fcb2a4c5dd850517713f8e859850c9fbb2efc7528b389f973e6c26191708e6b1cd428084ff15413f265f68bf509fa2a6a7e1c33b06a2419a0dbc1b704fa50ca7d0c5950c9e530a7b9d1791ee646227cfcbb9176a13e45dd4f9d907e363235ec6c10d7a1e527ccc7ef1b853cd679a86c29f2746a47bd4c41808a31027b3cf671c093e368b18fad041a40ca7b9c4c11f5d3be609b92f51df131ce6398f5f0982435a7b7c41913ed1e663cc8e049ed31ddc9834f678c6618ac34e4f35a76621323bac03f0ee9310601e80411e691636620858d187d3d8e3cf84468007193c0014f5d8dba4b725fecb3517262e647528b86943f2d2c60a8c0d1d4a2f620a0d23317fa48cc50f81409eaf28042774f4b97ea2a6c2828bf29e9319743f489fb0d993cfe9268534940735d45014f2b9e563cfc84684c31e913cfe25f84c11ea13cae7a590870996426a78dc351133d1616130823c80e701cc2c24b0f803e2c3a054c34f0151294e1a58a528b3316e42cc459183c21642751c80d1d453a4635b8e909a770c2469d4949808625222c5c5c30b150f3e2e383ce98c309e4909436f8e460dba53bc83314ed175641885d48acb1cac630407580ea15926e6c6c70d8a0c24014864686cf09dc1b34477852a11da21bc4371b991f8641087e0879f0fdc1e747998d661e624ffc1e113fd3c5e27691be9e234f145f94c73a1aa434c25e8f5c8e0731d462e8c730e062d7277ccee11ca1327664e91389b5f0d3c1a8900a992b005c9134c93822209ca647c719132d2d9662b93ec9037005c40d4b1b97ee36bc5fc421998ca32546498b651636323c13a82189ddf0d4419d90689c27384c14d839a9dcb13242628f8a9ca337748c38fad098245da6eece511bb92df65be8bb89dc718cc00f9222993332648384b7d9692304457c8b7d17ad280ea048a029d8f38ec76384c91ef53b861358e4a9d9b20d43d643e58e460f92763ce3b226d3afe7c284bd228d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa0493b92812966386422091a5082648b41848001017e2c9438586f726560d3491e8ac08453000405f8281061200a4919883b06b208e411d8229164a49dc4f481971ec6014c1e686b7291a38643bd8e3c817f22f405f8001246635543b9857f24591dce948930d0ee6472c4f448bd817e4a7c385800124661fcc45e40bf800215eca468001051648cc18480bf252227a41b18e8d005215fc0b78a68817f02fc5458000817f000494f870b017e27a429f88bc817f00042bd8e19291a4a7c3858001117a02fc2f3888f0ade167c7274a8ba46615fc5f58b3f245a2f942038ea517a10ece13f83b294d306648f34a5d911a2e2a49cc86b18c124ae02180391d8502d605a8a6883830704255c96b262511062bf800083e305244d4419983e24972000c0010af20662124c7890c9624aa0ccc00125fe066400088390522183c92487f307d6174c1848b8915e6491454c8be9167e2fac5f1827b04910d9e2af91de83e32a2c55441998aee000200ec41d03ba0d9a000c441127207c43858001106a0c240148dd308761dbc0cc87ad160e0f54255801c8c07140413f8603129a254448386d3099a494c6bf849701da22aa52bcbc917720e9c57c4939800224e40f8c1f1088200042be9110803b007441f49398876098441a842e83e324e42208a5700021c2c52e8707106a1df418486f7060a2a440f88e3b111e326464e853f0d86210c5638e3519ea2fbc5b24a919d163a9c073949703ee0d644d48e29226e44e477f90bf187a41c43348a6a94bb20d43c98e8e94af00042be8bdc927311040008309005234d4000883511be1dae2be8e5688831c2c00088351d2a11040009521082a101c2be8b3f17ca2f447528bea8eab09fc4128de888831c2c00083090052110441a83052a4210bc12f87552a621eb468187690ed643ac5d683e71c921b0c24a8ef917b922f671d80be911b48445a080c915351d563aa80008c932a4c5528a9f117a2a1a2fbc27f0861166e5848ad91d4a2c0a1e7ca9f150e2a947528a968743166c546434da29e44d48628f010c9a32bc4d5431d816e12d2000c001063a161c9558ee2863b00042c392ab15e62f945f48bc1063a44d483b888d19150c7618491f883e31bdc05f8c9d1932193c5638d77234102fe18486f7251217dc54d40018e160e8452b8001092a1c34383830900520c1421380bf15de3bec6d092ab1b72387c653814f204217040f8831d019a14045b2853f1f590c7655183ad150107c67458ea701ce152c204920b069a381c2808a9105962a5a0a7cbbd17722a4c0168b9a817f12541848029065a544c20a840701ce52349948bfd24220f3c955831d0c9219746c78ca108da02fc63984e5029e05fc01784ad1dc235347a8414f80a6053c256802e817f0c2401489af0a7e014c0f8802f021212b405f464981ce1b4449c86b704d231cc46688ab0a7a35dc650938f18a10f3e9088407082a0fac1e791f1152a32445ce85010b8653245ed43a194ae000438586490e1a1c1c184802915de3bec21788df2422098407383a10eee297470d926b1e2124e669c86d08c931c2c1968a5700021c341848305085e237c12f826101ce38fc49c83a12652204c93a8a391a722ff436892111ce601843248d5914ba322c02d9475252614047a64e3f8e1a1c2c24a87071c7e211c93a837b06e605248f14e3f8e16295c184870d11be0004759921101ce10bc12f8305291a34e436892750cba31cc5d686c30e32297477092111cea3d4269cc6b50d6e3a0c6394a5794ae417c0004a5794ae1c34a898415080e2f4e5f98bf916823a945e94c91969a0eac59d4a5794ae1c2c386800124ea53dc1848305085e0984648950117162fdc57a881307422e72648c30917162a6c5fc8b4101920ffc52e4a578e1a0c24a8980e68bef17dc6488a56994f1c346d886771c91324608e8eff19223ba252bceaf1ef600e46538f588bef3c0c08e8f868003000438584950dee17dc52b888f1c76327435b87f319de1b443248c991aee2b1c8d089750a7e2d9469c8bef9bbe38d43ea84c71e612b1e450889b11d625943458669217e43146548f5894af17dc38584950e1a1c1c184802914ae1fcc3f386c50d8e368457291df17ee2bd45f98bef1b0a055c9ef4a578e0e1c3452b8db90e161bdc000928906120c145d98bf917162fdc6508737158e377a6aec0b704e534e621383050e0e2b1c952923100ea353a52bc5f7082a295a653c669194d295e38580010bee0cb438686f7060a544c203932917fa38fc69c8e348bef000438584950e1a1c1c184802914ae223c71d86b719de288493a8c9921161b1c3f2867715ca367c2fb8d5d111214fc4f88b83191638d2845c309060a237c36185e70e322ff49088e6f05be3d927adcb4107f22e2a788cb831eb62efa52bc6f70e1600049448a570e1a10bc12f88df060a0c2437b8f111942422c563926894af1c2c38688df14ad329e7c38cdb1ef5295e37b8f1116822e2c1ff8bf8908f33a43f186771b99000638584950e1a1c1c18480290dee295c073949703ee443c20484172a260a1465389a91d4e0894a468e191b720004234854b0a4e246c3248e29226e41c44239107170544de2628b65191641da883d0711dfe42fc423928f2a1e2ef40168bb89c5344dc8aa90071292441a52bc70b060a4ec437b9299253e08d4204927d1716) (ReplayFast.packedGroup 6 0x35c46ec4c91906634c24e1cb8517262ba46c5882913852e8e73a8e771cd12c366488ad6960f10f4a074ab19da63b624f4d20d23fe32a246ec3fd07f22e621f7c3ef170d1ce621e8a77106626a2360ca0f0485166600b87388b1b05ec0b8802e8a2b14547c645278482078c0f48526873f10f46bb88331b090b5635c92a484af0524762872b064503ae12b86cf1aaa15dc0758543235a095c367802902fe05f40b9856b0a7e039c21e8a771aee0e7c6398b8b0b3251ac45f82d52652163c4f4801f192a4a2a1cfc2570d9e03ac29f8a390f5e10f46bb8a7702fa039c24b9265073e289445f439f8b1a0e7a2ccc141021222aa200cc0f17920eac57c439f97262e5459a8b9110561662195c2e51dce0b7c25f8f6a85ff1ae4a1a9328855b032c5c540eb8aee51ac3678029055a197c075883320910ab612b8379073e51ac14b86cf055a20cc1d8830b08560be417b80bf17461dec2b18b0c855b1b3c14b825706f20e7c8d683b106561a6ca35830b08561b040a088bf00760de419687cf0ad62c1c3bd8a8b13ee0bfc95e83c10802237446d88eb113e112c156908882a7054c72c46c1a8d60a5c185842b0d82043c0a687bd19610caea4b80e726a60caa05fc0bf088d27a685a92048b1b16344f4850109fe2ac2418c7eb0fca0d9c4fb439f86f6095a15cc83129e1095e12b86cf12ae07446574257995e46b415c82570d9e4afc52f802928d620cc6ae853f0ad610f49458d77061610ac0878a5b002e14c42764257857232bc52f86cf01ce51ac14b927304c2098c185853f087a03d453b8687233e0e7c57782c504ae2eca6aec65f0a8e2d726a3c7731ac614c2689cb3917060fcc5d74caf8afe15dc65782b906163f9436780e7170622fc17c8d77298a2eec2768bb9064a351c5da4ced917e2e0a657c6cf10660a5c4f88347077e0e341c58e57061610ac379810f195d29fe35c9329121648d4a1a432584fa29fa0a8c327064a054493448bf99da36bc45f4c4d8192309a544c0cd15112fbe7bd8c8b1e891dce3b98d5d0a610ae615c8c4d009a38943678237087a08aca3594971aca321c5f7830a989b0ae4a4b82970d9e0a14419929b189a33940f285e5048131362f2854b0ad6149a422d00322a241dc422914a93d32abc2818c4c857339740ba86cf1aca0efc142830b1cba0a5c0148eaf234646ac07a89e904860e8c0f282bb057205ec6894e759cea39a212bc3012426499432f82569d5f17943674e5d9cba1b3a6d7c2e505be3db2676cf4d20b60b8c8404cb19d5214c437991f5003e0b121a3cced068b3abc1a28cb11f8d0d161a383451fa533b66768daf20fa0d4c7e248bd901a22f268ecee31a3a0d1c1a590809dd343dc1e1911c9dc734748e290769dc31f141f34eb382822d92757c34906860d2c80d4deb9bd645e2132cf7b04ca3e0a74ad06f04ca44aa747d02f097a3cf2746c14d06453a0e9918a7e9577521c55d4e73a02e420c1aa916a83d71ad48e381eb071a27ea5afcb5f1e312c7e58f8f9696bf16d42e18b5e9ad335a481f4e5782820d32728cde90281393e03585689c9709a472f84ea9a7313b48df8d389bd3042450088aa90133fdc11f45598ec2061c404855896b3083c5ac403b9bd200ec0208f4c9bd33f3401e8f368a2b37a428a422d845a088c2fa4d859b0a149a584c01924b11a6e584869b2122192c8474e3f850a39fa71ec10909dd38c63278aca9c531774a174d979652365a667d1d9244532de08e824a957b08ac93f4abb996e16f46674ab595762af45448ea51569386e29e853f069937a610882131e6d25ce3f187e912e5341627786eb1a09375e0be85e51515374e7b9834f066e3fca6d0c56b168919263248a809b1f11ac24a4b7196e2305a542c27d138513068ad84c122bd11be2378ae48dff209c37f4a8395064c545424d779d32176407a4d4d98de31942e38b5a9a7313ac274810d1b0d324e58a838f192508f61348263047934d605b94c699eb0e2c1c68caf87be375c139433986723f32653c56b2505141654c8be70a0a2f9223ac5870a5e11d42b34a258e6a3d2a37ac6f5088d04260848a24952b36747204703952a1c0a64ed3f50c29323e03784ee98eb0d343438a5898bb13bc0848530887b203c21e4ba3829a26ea397cb471c950c7e3dd80f50e5e0c7c6e4472f8a5e0d7c39740f5901a03d236dc6dd0db62e8a52cca59296d1a7632b869c98a331b455b850318c91bd629a86f48f1f209c718878e97df3bb40854b9da36a0b0c6cf46ef8cd21bba5bac7c924852d7607587f4964f41fc886833f22b91cae3958b3287bf09cc1ef90f0964b08347dc4b098d36194c327917c960f4204768915888df20542374b039e7e488a56cc4c30996455a563c64319012aa60f485aa8d7f1afc63949e9848a499c343487b93d221ea2b2c2c11b56159429a469988421a6254bc0cb02412a5663a8b5d07ee3172445c32511162222548d053151a425a545c3790a96323c6e44a69807e3d3252ccfc3297927a677790ab066e448245ec81310322b923b9c6b7164d1d469d991b524091b0690291b5162d1afe35b91e914b21d42220c6770c8d0f368418fc7041e3d1a1a6cb751ca2428c1a98fcc85b71afc91042298456321a05fc6c107ba0b6c4dd4001817e160400040bf817e3594114414f829e2eca114c0bf000205d41148001017e)) (q (ReplayFast.packedGroup 6 0x1102092ca93176a13ec5dc40258afa0092084c223030100960a781d702be0efc0a78c95004a10ac09281090fde268c185865d0fe201e424493b31e9253448fd814107260e4435f88bf0371057e092875b0211053e08480250f46042409287e90fc600940148495061619dc24a87e90fc619743a4856b0eae11446b38f171b05049601281091b8610b45634109804a108c07540258e0e009432e80290e1a1c2c0848db90d8a211c869841109290426012875b004a1c342b588b70cba386408486d0804b1c1c211870b029e049401286c70d8a20bc014815f0912075c1df8c910fca367a0afc14f024a0094363806b1a361c9421289f70f7e2c840eb8c97192a114c1df8e3f08560c1429881f509d2324a0a7c4230e0e15fc0148025024a1b1c362882f077e10ac1828d751b3e3a4c21289f70f762ddc307818902be053a0c4cb8302bf328463a4125804a1b1c362882f074a00a4383870b031201e41d8848903ae32542158305275e328c23785770052105464889f70ebe14fc6eb83791aee0c346a384e902be04920c4c57f0e16125438380250d8e1b144178029082a0c141d891bf08de062407393b11bad06260148025105e1c1c36286c70e16125418291bf08de10ac20a818906be0bfca1a83b1082a00a42bb817d1aee14fc0bf81731386351c18f8de9194106260148495237e11bc1d884151c3a477c41887c11b91054e1cf854a824b32846a18ae8804b009403c81d7192a10ac2118305275e054c09281890bf24afc29f9363161e48ac2bb8c73064a06e661f8c3b15564a1c62141258aee054c01281d7060a32549d78423091215ac1df837d0e0e1c34215845300f200a48fd81251a5648f471e8531047a00c438c89a913e22ad43818137117e0334280862118c6320209bcc2f18562d4c7528c22824b5234a63813713e2053c0924137871a26a43a59215026e4e52092c125177906c61828e19260d04966178aa7185230ac410812482a700940eb8305192a108c2158079074a0ec40a9818906be17e49b18b0f0a7e076c4d1856b02ae0cb49d78b7f02fa14bc0f887c7096209ac6398ba3062e2acc58281b9036107c69d781f1117e0f3c2cf8af91bfa4a4c5fd827b174a2f5c6418816864b328445f41f196fe07c40dc81b10b362c2a0d8c1b1064a1f720dcc0f301fa2ab20a9c02503ae0c141d88c95275e108c383870d0856114c70e83790f7a47ec2988153135e268c639826b17462e2a0afcbc5264606e443c887d1192253c1c18b3b17922f340af8bc6804b15fc385802483e330845a88c1d1d4a307a084c3b11a3d009621181f1074a00942b58e19092a055c38380290aee14fc0bd8109140e39c455e4109850a263c8d5877318e63902012c495021220ec0f88305237e1c1c14283bf004a1de4234856108e2311c223863907be1d2c0568110804b04240f883a5291a0a1401285270a9500962bb849510760c1470c8e49291a1c1c22b85b30bb6009406094970f962ccc3d78c7f029e156454d8bf316361d545fc455990f60fec400860318022be46078a1510421562400ca9f15022004551487b954a180c60847cb935227c42fbc14f17050096182828514c2014c11e859121e24d8c4f8802483e3042441d8495074a17dc29f8a5f0a5e268c2b58c8908461664989853f03e24f6c2988c73152907c62cc93130a7e07c47ee8a5910f62a545fe83ed1dc917de21185f70a9615ac08489a3092a20ec70c842b0e0e0c1472487cb0e32265c73a47cb9bba3f72324c8dd07f62d3a2fbc109092a15ac2bb84230bce386441d83bf0e0e0c1472487cb0b660e947ee834d13e20c343248bd30a022df22cfc4fb16862f547528bfe881b3b9c83f41b19862107c0d88421183504261d8883b092a0e9470c948d084610ac3838a630b3e04240be840d1b91042607389a3060a1254014856b1c92270c545815702fe05cc6508e4126c604246398e5f1185167e38383050856108c2cf85770b6612541d88457074a2cf4060823706f20c342b58ae115062bd45fc8a9b17ee2f0c99185f7104a2702541c603154a2a045518a9f150637ea63fcb8b1726180c5474b3da91a0ec429f81528b3f0ec421189af10760c142bb80e7092a52343838e19065a15ac3bd91df1c9248542cf89c317a60f3c5fe88cd0a02033464592931f15270e45f89c294c71ad41b389fa84a32e1c5cc8b8504a22e5a3d1c7a314c50fb61fc83ed16792b1e1d8875b0cba24c43228cae8f971f2c1c69214860f0c1c5634b7f8bd617bc2f88cb896ef1a546c74b6196be2d82183c3070c8616d463f458b9c8e39dc5a7426b8b1609ac5b78b7f0b762dda73bc5c3182139d638c83e104d210ca235c46b1ead02de05b8f569cd340647e38fe11d863ccc3278cb69cbb475c2984e598c9e535c3464e5791a20eba6d7c57d01d5207e40f8a0695770eb4400458b8b162aea6c2c80b1b090b4e204933c820f041c1694c85853e32126b3c29d1acd29c6014830914e128b6014830914591e361d5878c902f17c440b466d84ee4b22300c66d0c01362e13e95069a2b0a7c68a431984be0c626c2c8151d350c5e8b18fad21ee0b8c18b4b07960e3e5a4e1cb3513862e5a6b8d33d048607942c74d5da65229dc5ab4c6387ea318a658d0ed05c23e2a583d0f305c2421255fd491160d2a0e49788cb15064f9c9ac8abe995f) (q (ReplayFast.packedGroup 6 0x104207fc1e1010a0cb44f880ff14b51b7eaa3911f142a448c0428113222e19340978f25084641b47bb8303275e444c02282e5098e32a436f90dc8957442c1968021002a467c83683491ff2297c0848d6c856f011c77b881b12aa21da0e4c66911f2210442888a312c60adc15583a90b2906fe7058235039206fc25547af95ca153a3bcc2830116021c2c846e18dc22edc5d9849917691ce668292208d7f1afca4b83288d7f202412246598cb62942304c24303ca1f722eec2df171116de40c8f490879167e329834b28360aaa26cc5dd0f7e20cc77a44d7885609ca23ac2e121d1116653f843f81f20bfa1d1c08500a2296a1b6ccf524690ba6316862905d10c6641786590fc61b143828ce9244d036e31386be80f7209413e8609129e24bc9f3898909b21d846f980db081e225422c807b0c9651f409e94ec833f36543498a6682e71adc68c414b851a04d207fca0f09ad03a6211808981d202241848be706da17ec29f8051051a021408980ff06062e240a584f917be041491b8a5b1cfe263c8d587cb00da2f8c5d187b70b6e206440a8beb127a11d20a5c8bf0f9616649d740ff86da02240f080e900a20e94094830917ce20ac0428af30bf6055c14684a514b60c6474f8c79118a067c2078be081130784074853f00a20a340428089094a05cc52d408980a20784044814b01fe04046428105020609a41b685fb01d214fc0ab8309043e057c09491a319820f8445f828913850db629f805106120c0c21189a317260db413480ff020204140948c851982087c45f436d81d20214028828d094a296c29f842313462f940f081738afa0efc4ff8e9f0632067440f40e982fa0c0c1b683bb07620da429f8157074a0214184842d01d22bcc5f38b9f167e2f045f484210dba09d40c28763104e1e344d18be50bd603144af8e810f5e1fd2074c17d076214fc028828d010a268c0b9856b01d105ce1b481e10762014414680850ad605cc04483a3026a345c67c808709de10fc27543a38a7e0eec1b483b102fa150c181836d065a0c241d1821f0e722afc367859f01ea3a64397473997461b0c75644df972a24fc5c943a3861206d404286a7102d06d60da882b20d506d66068827181d031613e80c5036905fe11b845a80a310b48278a4b010a055c00a8019009a012421180510612151426f83bf0a7e0c0c146858702fe1de40d091bf07461ce491b893108f5137e1d283b70af22984042830915e62f9c5e08bdf17ca061427c84de80a3298c0248051147d298e024804d002a0a34184923728d63692530c28d246d292e00d8017002a37b20bfc17f1d3a0efa51fc49506121e6251ec4a50212230a50cc57d235928561848a0b89263d9a4e1cb9517222cd43538a6f1725036601f80d88eeb108c6b2460598821dd2218c27d036621f44a78605086220ac60a486b96f2402a090c86b0241270627484ef04da1dca4cbc03d2341239e01b920686830d046f748dd865a1df439b8db91e250b1ea188c8f058d23661d888c99f960de2088c0670221031e79380c71d71222e1c882c090f72f945798be910f32f044148a849063356455882e51cf1205e5c28b9715d22a145c9459f86122fcc5a08ba10b3e2fd222dc08508b5200603e926f114d1f760f0858c8f9746ac93389828f7b150c24a47bb9e66334c7a347a38cb611523cfce2b1fad1d7e8b986cc800f1d7c6459063000e42123afc75f20fd1dee058936e8ebf432ca878f068eaf14ec24a47559262197c4738b571bf11d2e2c289830b0a189a07cc38b01f209ca381c05d14791bd62a5855b16d91afe87883a28d771fb436746499d2e1a32310c29728d6348a2fcc39b1ed24a722deca5919d916ae2de8bb08a9f19dc23e443f8d76392a1bfc37f087d11061fc854e87df464479091811f7e427a1f6c7e30fd2477a1edd4b923c90a2668983ed07de2cd20ecc1e11dc102ee05d84b283231fb43f38d4505fa1bd20c4c8bf0a2a0d345a9415385fa362207cc0b907b653ac878408d8e460542042c0f9025616ac0468cb31432021207cc57f0b5603e406e80df02ea054c50c819082a716ac0ba80f9025211040e290b11a0207540f185810ade0c241da86cf052e06240a940f98b5605d414480f916c60762128c251170516f65c483f9167d16ae2bd857f06120c0c1af459f84f2450a2cdc2ff16ad158659888d886bf0d7c5ee45599aaa1b3a293cc7317b90d7e5cf8b3f17ce0d7c5f244fb8c923c4207cc1d101f111c622e8301240a5262237c6511e3903e61dc85810ade0c2407c83b51b860a5c0c444699026202c83440f98afe07142bd856f05123c2c0818423076a10b407c444188820234aa34445a522292c70944419d960a242208b630a860762220c1d108810c965af83251e3111062bf83b903ae07142bd856f0a820a241da8303084610b44b080f98612044c91b813501f22ec407f8d97069a27c43db888b102a51741f344118d9e51ac5ae43dfa8062e621cfcd1b24250e4e32f94d086bf1b7450b43399ba6419c19c90808677458c819834f213d0c965b085bd18f90c7e0f291a70f3e40aa18bce8326462be2135c8dd166908c612a811e803b2f5c6088b49003a2e92114c27f24b5088e0738231190d07d636386c514163a4a0f8c64d088906e619d8b26831351ac3bd8f488303039c026822882bf28fc2d5414f93f6) (ReplayFast.packedGroup 6 0x4bc0998f770a8e442c8cf834903923fe42ff804914f61294084911b04724484264824b21ba291405e8a36832b046c891911f02fe446404090bb00ca044c334906d0c9e3bf401b807d2a1e32d48db885510be1be44608969273e229c0c783a9054505fe0bf81bd222d05fe08980812176046c891906d0c9e447c15f8efd032a543c1678e2b065a3ddc262817f22410afe836911f0236448c04090bb0cd20214327812f1eee131c654904311ca25942a3926122160eb41d482b189122c64686839c837b02142a1851b032b41b47fc8113010242ec08d91230c9e3bf402d950f1b7e065208dc1bd0226046c15f893e837b0ac40de9118857f41b404090bb057e39ec77e42cf898e047471542b1823624fc15f8efd223e020485d906d02360ac47158d3f023a238c7bb8841151a17fc2689463223506f604090bb057e3bf402d906d0236447c16791170caa0ac4730904300fe047419681a51eee46cc8cf802503790b3e2a1811a857f202408d42b1a23e131425c84c72242446c31b8f768527120c33982b0837b1c2c34e419581c2442a08dc70b0236445c7fc906d032a442c1bb8349091a2ec20cac7ab2839046e8368ff90082195422588ed1146187c8858c8b01c3108c4f840d1808e0cb4836910b233e279c77b8ff91d16235c05681c6813b4ec486e408980d6145a040c081224619d404482fd149a272c38589a08103022417a90dd20da046c77e80d101c2442c04082e11eee23840e08ff906ee06b41a48aed010a447c18289a31fc9020604482f521ba41b408d8efd01a20384885864f05da38046ff8d811132228444d88ad11d625944ca911b171202045c183771a963ddc25b82cf0c321ab43548e590d16209c3c1809d269e446465483688103046c77e808905ea4374176906d1b02226445689952236226c4b288a110ba0344885864f1c0237fc1a48ff91a963ddc25b82cf0c321ab4354868d0d16209c3c183ad269e047404040e1a0da444c1b9919f05be2e0a068c08905ea437483680d105be108c88940d181a241b408d8efd006e193c04482f521ba0bb46c088991142226c456884110ba25944ca8195223205b495780e1297e521413d92ce832b41b408d8efd01120bd486e82ed1b022264456899522362e240688f770cfe3bb407d942f222e00945c5911f18f213142d0912081a341b408d8efd006e193c04482f521ba0bf41768e011bfe12dc17089971132228444d88ad10c62594167861917121a34345877d0dee02743679119236a0e446a289f72226448410980d1022603aa08dd06d0c9e022417a90dd05f60bb42a3910b02360654196919f06923fe40de8f77096e0b844cb8899113622b44b282cf0c321a343be81cf1df50656035808905ea43742a3906d2216046c049864f05f60bb47008dff032a0dcc1bb81bd1eee12dc17089971132228444d88ad11d6259416786190d5a1aa43458e59104e1e0c9a78ca9091e445a0dec4a7025e3bdc0e3419581120bd486e906d02360bec5c182df05c2444c7bb84a7025e3bdc659411ba21641b402380491eee3fe41bb82e10aa102766c08899108200dc149805d255e1d1c07094bf280e046c08a88270ec2061c04e89772a390276499825d013a155a0b6c64f14e63602070c64f00ba239a044c089053605b477e9307194618a431983b51c210226044887702da3bf465180e114ce3bec2a3910a82db21dc891906d237e44640708d81255e226c089816c81c303847bb906d05ca0b840ca911321ba0f5c1ec8427085248fa044c58d01120afc2228efd037a17e465140898b1a022477e83b1194516361bc842306ed0afe2228efd00d64c1c94682bf0c5218cc18483b11dba1b2a222c32d10ee448c836858d022611122c6c32d10ee448c8369397113605b64b2816c888b3efc22243698902445a0cad06d05c24ca486e416d90ee448c836864f237e05b2044c32d10ee448c83693971136259432791bf06d202240b6d11919fa0c2a070c0e1094e3bf443b912320da06540b681cb272e226c4b288a110ba226442080370c9e447ca42844483970cb46c989f082db065414d816d233e27c411582211b562c541c7896b0b1905b60fb906d032a444c0b6822b0442190486e82df03960dcc5c1445b8ede20b20e5cb83076236aa0b6c0e1094e3bf443b912320da4e5c44d89651142217444c8841006e0654060864f1ff20de40e581ab237e2e6c88c8fbf290a51f4a4588a681c3065443b9123034a02140708ff913e205b40fb81cb1dfa328c18583b52465072e83686df272d05b604280e681c30214026816d01c2072c989416d82da013414d828104422c5401781cb815a072a0b6c08502da524a0e0c23508b6039a0cac423221621dc891906d032a3bf432791bf2232109c02e8dbf1ff208d40e08543222e322ca3a832d02263a2a0e0c085038111168df9118832b4c1c2538ca3084618a40ca844488b741b411a845b065a322c49fc543222d21de33a82c10e1629344d0826e896f028404f88772235025614d830b05fa12da049c093010a025243bcb1d21b9202650a949e8fbb083c00246dfa3c200122a3c1d70dbe151c04b46df8a8e123c012454782260c2450a9123223e1b7c0458087025604bc099842320da3ddc181842d03c2444c32782e501fe2cac45088eb1952445c32f859b21ba027c0548ff90a8e)))) (q (q (ReplayFast.packedGroup 6 0x83401784a51fbd0b8e22b8183025e285408982e31cde44a4896906f0c9e0f5c151824a85c70f0c17183d902660f8e6f883e3170d10c683d9073208a41d4326862e883b1074218907b20e6411432689e88863210c69f824b1589107689c90712a0a43821f3c3e720f641cc822864d1b4e527465443e7908634fc12588e3215e22bc87143d9826604ac18482970d9e05346f343d7807a3e82151c183098e0a841518369891e42fa151c183098e0a8c1b488f91146060c09783cb0d0a265c2478c9887970c245ca436986122a3427a8b948547123c89842a185420c24099830305450b9e0f7926885430a6c095830906064c1c314863508d60a82158c2c50c6a1cf2150c67d0c66064449842598ede251c1ec83d104dd060e2be8085025e0c0c1d281330256022c0c182591dba35949398efb14b60fac2058aeb15da2b5c57881dd05960a8445d8ed515ee2da457a80cf1e5e0d247a042a1916623541e5833105cd09660c18085060604cc043808b06122bac57e8afb15d22bfc158825915e236dc06182a084b3021457f8afd06062bac1848afb15d2209c12c8aed0e6e0fac2048ad706d215dc57c436984f217143ef42b1810a0c2457d8aeb0dba2ba44e983a5249210bc57c880b101e17ac1508af103de0f9c16486c30ff22bdc76a84f9245225bc56642a1904e1b741fa87b305621e0c3dc42598826101c56b8af10596096466f85b313462be20c1c133074a0a841d681830b9a0afe76e91a924e5060e15083ad074a0afc0c18edd1aca2ce20c1c2bf05420eb4042812f060604cc0958087011601e418481830f6620841eb83691df633245cd86dd1b6e1ee4061843086d320843d98303061210744f78b4b166a2cdc1b486dd0f7217ac218c783056110760978133010e022c2098dc687af0fac4ae83f51df6396c59a4183874a02141848a351c3e2d3c507841304e649243608591030630442d9815708610da618183a5025e04cc043808b06120da44d192490b66104c5a58259166d0da65a48c0d174a104c36085b304b10afe1d282bf1dba0da41f983f717310da618482a1074a0afc76e8577036a0c0c2b58369173230446838bf886d310743d98369172a2e045c78b930dba27ca1b4c7b303ba0da46068ba7113a483c9934369a3122e9460086dd0bde1d8415842bf8aee02141508303075a2e6c1848cc904ea2ee46cd905e8543021418183a5026604ac0458309057e07dc15083c106d23bec5de8a5b02c22ea416583d71c3e49cc99487f11f820d2c7f543d78f9e106c1b9436985420afc13a8303074a0c2476e8c13172e305c41181f706d209644ce80cf18a90da62d989a316e10a861848c13057e02141d281330256021c0458369177a28c45ed81ef04e6060c1eb82a11c3d0f5e0b0827500f206cc43e894f18c20e462bb8c0e86e7370c1a24369857e0c0c1d28bdb1752101c36e9249181e285c5fb42bf86060e9415f830918262f6c5d48b4d0dba10246b29249182e303c13e869117ed0afe0978303074a021c1848c1317522e5c5a686dd1aca305c41182590b66268c71f8c0f082609f434888fc84b31b7412c42b18f66209c64d896f13261bec3c487da85474c1c93989308473358c05a42039026203429a888a839320341c68b72838f48cc18541c198ba3aa20dec415077d06e60ca87f50da1065635a8d3682ff0cb46454005842200120a5c653006e51da08dc03506aa25ea070c8a728fa52fca0384dd28bd034632e9413281e1e546e1409181220c2a04ec64f00f202745838b1f1f2e166ca8782cf0cbe06e204ec64f00f2020418581132a1e0cc404884231bbd024635c890b0295020683680812176447c08d91230c9e024477e803700b602747bb811d28e20b3c56f8cb510aa445c17082e50dee230486e91130b2647f432f82ed1ab902760688ff920da046c8918081217619a40488efd0c9e070488980e10dee1a2c8dc896905da228c6c082df0139038608d912301223bf40688ff920da020485d80370382444c026805b02fe193c07082ed0dde0b7c71290dc81c305fc18540d1a0da447c08d9123010242ec0488efd00b6193c0ab8dbf2216038402d864f1b7e19a49cb8a6514d6226444d88c112ca4e7c34593590ec61be44c34091a0da0244022803d222e1c3c7bb409181223ddc023906d223e046c891817f0c9e151c096911b0e1e445c0fe84b928f20342048d06d223e046c8918081217619a40bf864f032a1a2c1018969222e228c02594cb12ea0b8417290dd2226151c35c8e0d254a442c30f8ff9038e12ac2478090832b1bdc2a3910b032a06f488d86b70392058c88b41c9810242ec08d91230cd241b4327911f1952131ca8188e311ca0b84460896521ba498436183a919e506f608d9123223e151c885906d032a0d247fc8081217619a48cf864f097a06f488b8ca92a06238c47282e11082259486e85ff24c21ae470692a522320eb41d481c7056106f62a3910b20da06541a485431ff1065608d912320da193c88f8975114223ac654859d222d05fe04090bb0236448c334906d0c9e447c089817f223201940ca81bd039225d444c889b025e21044b28f7708c617fc34584d1223613d4969884d21b907260ca81c920d906f60ca906d037a072601e812f1eed06f619681950236448c88f817f2232020485d8065010a044c836864f0256) (ReplayFast.packedGroup 6 0x46fa080c0610006108c2b580870fda1f9c0808103892a19dc14689f88203000c030857d0aee1f9c00383090136150c3fc8da9043e109c51c813680c3018421180fe80c3040c080830901fe0a5c32f86cd0c7e01842bb857d010a46cc18481310eea087c09bcb65026d040e07f87e7000e28e2080c0ff0846001c53b80870afa03fc2bb80070006040418482970fce0214089869b025204c451c8417236643c409b8b65187a312c0c6810328ea26ac577905f00b6238c1be84c5247235a485c8add1fb104de18481b5057e2e0c5dc8b391a0e2eca081cc3d031a51d402d90451f263f52080c56b010e000c24a830901fe0a5c2be87ed0fce001c9418f171a9650bc271854b1a8a477c2d38399051a2ca207fc833000e04c4094843d010e1fd43df942f0ff20784001830928d6104432f84950ad611fc2198015003e511455e854a81173a54897408786122862003c7f30fd6001c009406186121d7a003c0070bca17643f287eb0a6a1fcc184806113f63dbc36682e9051a0c0c6f28cce80c30c0c101400786121fcc0038e050c3a1e647634007800e000c3ab40078fe61fac0038013851a10ba003c309000e10642b5857d07621882003c28d0fca1fac04286770612001c0808105020611fc7788cc3088d001e04283090f320a5c3f287eb0cee1fcc2ec8003090215f409a83bf285e0c0c21f856b010a0efc1be85e5026a511406085df0b660c24089847f0ff21b5400390f124d2076c00980611f4e2eca030c3a50b66386c0428309036a021c03084411681021e57c8b49180205841fc8e6a80c313fc2208b4a80272e0c26f8e1a800f1a6c3e781cb252a0a240034003810a000c211812f030617342bb8013060604cc09583090afa0efc21f88bf00c206dc10f4061810a04cc0978003025617340c18423060615f41df843f091204dc3bc85770026123c043808b142a1a6c21181e105ce04bc45f87cf085a0c0c099812b061251ac14b9307054203fc7cf84d109de10f4294806119160a24658406180c21034302844b11c623a4420896d15222a34784909483071734001842303c210b4099812b010e022c1d8875b0ad6060c074837883070214184814d030633e420c81ef0c8a1cf2009c013026f03a4001401386120a5c0e680130006108c0f081330256021c045813705ce07f41d8873d06f107f60e68013010a04bc00184230ef22cd421681330256021c04582a101fe2c0413a8c27060630641848c2d0aee366c6154137839a004c097800308461de40f0842d026604ac043808b03fa15dc15080ff026e07bc1f042a183c20534194815d03de4cba0fec1cd010a000c21181e1026604ac043808b07620de40a6873d03de39920e6c3090d9e1d6c1848003025e108c3bc8b3501a21fbc4d185150d4e06de32e830902e6000c21181e106120a5c8a34013810a04cc0018303275e02d4211812b010e022c0db838b0ad6004a0dbc30308460c2417f86ce830705344dd81ef19f1058e28a8b3482bb18e41b6401383c2388411c81ef18b23302001c48f0006060c00984892275004e0018183142a004c244913e81a70b9419b899e80cb00f4170944c8027000c0c1812f002612247be40138006060c00984c701a5004e001818300261224839401380060f640c1801309124402009c01300060f640c1812f026604ac043808b01a634fc82188e5066e0cfc4b285950efa0194244914081a712248984065865a02141848dc31f321fc473f8a5b21f9004e00182a103061224860400383060a8400190c5208a2854863812f1eb2044c00990af2a0a131c1b44013825e060c15080031eb241141ec90b7218a115c1848f35294e430c2698b8d05ca42f423290c9067e07f41b4400388ae0f640c1812f0612000c7c08f4500263cd47bf85ff11f2210442888e31d7a0bb49d79329017216c43aa888f1a7e3dea009c12f03060f640018f451ee204cc009806506120cfc7c487f10d9d01960018183025e123c5f740139eca3dc47bc83c305be0f8a001c45707b2060c50a8079000644248308013220a0c24089809b1e6a43fc86c84c72a09004e01e910500ca0a5421a8457010a044c88194a7097a028415985ff09a61be447c88f315ee21944518013122e23fc069897502ba142425185b9036d000e22b83d90542060c09781330256021c0458a150612000c79a839308ae0214184888f02c60734758832f08ca45fa0e6c03d00ca0a5421a81cd1a7e44e489980a10bfe23e442888a30622004a0e6c03d11c623b442088c1114648342ff854d2292532c4ba8da705ca0cb419e837d224e28f48004163a0ee41c401f843081371adc0b140038006073404d8a1503060a8c83d82e117150a8e00181cd0136044c50a8183054607340c1812f02660c245c586cf091e1fb43f98e350c1e00fc3008bf28547453ca829076839b060c04283d9025e04cc095808701160c24a3586cf0fce1fb43f98e3b0c1e197c366863f0d6e1dd475f87331472296c26485610649026e001845703060c24872809b039a132436787f321cd07360c18a1521ca0a8409781330256021c045848f20ae02140898e3507ce1074821837d0a9a0cb419e8a3d1fbd026e0c19057142a43a4872845707ae0a8c5c5400388ae060c099812b010e022c50a811303c20b8c872905721d2437c17283d7066e0a8c0e680030136)) (q (ReplayFast.packedGroup 6 0xba481b809100121032048c011204640dc7e986551d9e02448058095013a410c1968347066202041618f3d023a0b3c1258fdb1fd60bd461c42c385d2060e3678297292e5304073409d8022408c17484c7097213143678f3d205e40fc71480e6812b3f4c76780912016004481186550226025404e8d3f208638ac8de8e6111c63f6c1d6800d00ba247c814871b0586117481d90410a9a50ec481409da06e02540089023098e0c4479e409582263f4c7678011204640dc17480952082121c814805d058e37d204acecf1fa600443418183013902467678011074a024482083d7013a3cf46848feb012a060c188c2e90821025600883a5004a1774435409185d21e62008c091091a004203ed21b1235004604880951d9e0ba4008805b0cb23f6a008c091012a3b3c66c8f3d07b2196c22a80191fa64674174807d10aa215c456889b0622184c30b836929420cb41b68feb0022497c18983c101020a5c194436d8122196c17494d086d30ba417094d11fd50c46174899705c20e4c7f5409181220da4767409185d2024404d902e812341047e980911b022284431809d06223cf424b836d206d0f6608e9036812341047e9809d06223cf403c82e905c23fac17a809080bf0284019811d00be3ca21ebc64f013a0f8c814841d05ca21aa188c65f009e0ba4188903685d31c2c82082e91d9e40dc1eb8f3d0dee3f4c04e864f1a123fac1ec83e10d16258c42083e72052154ca5f84d109ee15dc69343e78e1641041748ecf1fa6472404e43e18e1641041748ecf1fa6027433391c920510f667e9903712c22e2481182df2036238481f84c517b90f5e7e9870b20820ba476786f7013a40dc08e8553205219fc1ec42e987ae01b4814836905d10f5e00483d720520f8417443d780120f5c1f3836920450f9e37b8fd3012a410471783e71fb50f5e18483d720460ba4814843128790f5e2198f3d07ae40da219c309140e0c242b442e99fa6408c04a90410c9e1bdc174947c8863011c79e84c7206d107602e803711ce46848e1874702da09ec44c882728ce54e2206c41d0a0a1b3c2f1840d03323cf220ecfd3025e04cc79e84c718660b94367901b0fda1fcc30788c48823258481190370d9e10344628bdd0baa12e4a17902e881b14142f180e687c719fc1f143e780ee19fc00480931fa6011c79e83e3a06e0f6616183d920810f86025809285871c2c4d092170586272a1ecc3d905c2066c7f543d98c9e265c450886311d632a481183d906db03048178e8f06da035408e8ece87b3197c14d81950d6e026c3868b9c87af131caa3902286db40bc0048fd300d634e40498a23002e011c81494cf1e7a134c7f582e118690da6aa380098012123c8114009800602548208fd30c9e122481b9029001251f437b830b27662a747e44009891240a481b8003012a41047e9864f12c6259c42088eb1952002479e81f9205d0ba64b388eb279502567e98095142a195c385901d0615025624890230caa011481b8e672052025481784b909a61134471884111de17fc7758fdb08be3faa04ac491204640dc04a84c7298e02cc79e40958922408c7339029008a195422688ed1146238c4608a1528c61adc79e80951fb63af415482ed0d863faa15ac70b142a009490040958e16195c33a8095242d07e6023812c813b3f6c81b82e92046027415a804f03f21bdc32f831192c203ec36782970d9a01842bb863f292e39420fccfdb206e02741749023056a00dc334864f00b632d40fc84f712c621042318310856b0ba4811864f006e3cf4747811d196a1bdc04d409d806e40dc7ed86690c9e016c1b48f3d023a32d4a828adf00fa1bdc7f582e510aa1ae480d88c1056a0bb4629809c86d33f6c81b82e92046013c32f80fb143640bc7f58e230623433481442e98cd2016c17382cf056a3cf417682e92a061d4c43593b105be3faa174c05b0cd20b9c15a82ed059e3cf432784c5207e4ec44708feb20360b7c4f58adf1136140c65d42e780b6193c01b88a911822174475896300fa112428181f885c70cc404042c78972486481742578a6a0b1a0e5c11d1d0906e61348263047d06068f98d152555017e477884100ba134c02f846280e31174902807108e10136073853f009a178c99586ce809b013407282e30a7e00a4503818104da38940be822b046a08842a280c103964d4c21e8cd519c62b040dc829718ea31b455b8c671b7a31aa0dcc53f0a8a10f407a826d02ea1b1c41785550fea06e412b8e9d0d263b341c7868084af05f44178175118615b41df88de83970b8c02680e5016614fc014852f140e39f40c0826d1c4a05f411a8545291a1b3c3848ac105ce072c12b8c75060e317c774916285cf0b8c0c08e19234a05d411a853f0a5e4f0c48e89a30b0d0b8e503822b02ea08840c0826d0ad615f402680e5016608d42a28543004a03ac384870b13021ef4000867f08fd0afe41d830516050ace941839c85472bfc5e783ab182d0a8611b80e68217237c887880f02160c2a144c04302d2493c22641fd8cba0c644b941efa50a07bc55784f3155907be27b8501188907360e68c110b762fca0e6c5b51039072e0f3825707c106de3d387971c11051e1338d4e8213051c084418d9066004a081c52f0b323972080d09f191645da043c0030ad6021c3f687e700c20c240808edb0205060e24a81378606) (q (ReplayFast.packedGroup 6 0x2e247f08fc72026131425c901720221adca31942f19de1c645e882cb19162e7c4f8922f276506a67e390131ff606a426290170a7a36b400441a980f23fec08a8f331a123f8403f8fc7202600e480c864d1abe0784224904311c623b4472847b068a0cc442088ef10be259473091bd0a7a3fbca42805900ae0eb40d790170e46403c481868f0cfe199433186f908a240446889420822b3f1c08a865f00fe406432780c100f2404c08e81a91fc239a417084c9047a4abc38a90170d6e026c188900f1fae1c343f28462835306a4004807f022a00cc06081fd047a0e4c36186f705ea072a0fed013023a0a3c54d41a9a026047403f9019022a197c3278033018201e40fe8e690352403c97d805f0dee026c80841fda0260304264823d087e0c420d4c07f203206a47eb8cb50dee11a45ab84110fd219dc6b341a98d720784a67867f134e02e432387c507c9045603f90190c9e030403c900d2026047416784c71cc23f5c734805d0336403a03fd013022a1c2c32b81fd1e6601fc50a8091056a122c1858b17035101fe3858115201a12147e383c91ff601fc8218fd7068a1e8490b41fd822a403426381fd1d86047408a83c91d864034385801104160bb43088fd713420bf4190420b831a0c2a0fec1150e16195c50a82b509160c2c9d981a9a492050208ac48d0a823f1c004865309223b0c32f870b14a23f5c02d89611e661a0c6af8d610a76087480b82451ff60dec1a38b5b27ca31b49048201041606a408e811504ba25dc37e407f9f8e19542218ec300b6078469f904300fe238c19688c10e160f247fd8347074e1e846d38373201e121c0fe447b88863b0c23d8fd70ea63fec13b8bdc88f73b0c23d8f33023a404a23dcec31f8e34fc47688a3272e044c472896511c623bc32a892b1a1213f466d947d0cc2403c6848fe1065a0784073949708f6134477590110d6e50bc2b684e30e321c344d489f108a233bc390447b80ee329c23d44fd9fc2044c37b856d20223bac27e90128adb0cb4096942f00320a5c0b9871924a10f269e7827784ee00940018ec30792403c02e8113201a37d47e344858972486480843c984ee0094001900d1d86044c1818fc7237e1e7a13bc025201a09dc195d0110972404a13bc3090d9e05cc80984c701fe3cca118c003090a00920ddcf331e8e0d247bc414785ea36c42138429028e48fa0d9c27703762214443887d0da608c40d940d79e562e8c19583c901ad15a65a580c91729158e4fe8a128aaf06b43ee455180b600e432686690c91151e3268ca88a371974371863c8a2f34fc226864d20f514268df8fe289f31e2445344f58612021457d43c580860f12260c4c10422083c7ca44c1964a45a21edc13d07b511be108820d1f751086001808e87932b64260422984522f921e2c46f0a250bce02e880084471e4463c822283973ccc80c901303963f5a14cc42b246e03f211eca2b202506aea6287c724c905360368485012504d61c78daa813b08f43a54035813a3f3401a8ede81fb0bcc184946b051a05340d5813528ca0c0c778811305321edc07e41ab86121b3c9b481aa85e715dc184821f01f906ae18980fd829a0a3c21188bf01f90536184830303560ec41dd8ef10d9e0a5c094828f084610b414680e905e60de40a6873d11924a84a73862126d215ac1af42f38612474a0d5c30906063bc40948423085a0a340ae82f301d20ce40d542f38612087c14cc30926d21b3a0d5c12f02520a3c211842d06060a34042830917061b3c778815d06724a545da8aed17362ebc1658ef321de3b5486d8fe70356069c1e28c7a81fb13d427c8b9306120c0c1dd83b1172a0cb41d28113088a2e045c68b970db62e1421080fd0be2209c37f81850ec62e24179934f12e225dc4b7878f0ae219a449788cb121e48a43428b8f19ae4d1476a89ad0d560f2414c44f989ea2e4c5c189a30a7a108c074834c89eb0c0c2fd84f489ef1b6c49d44f58612044c2228b9317023d745ca44f38cbe026c2958c7089bf037411084dd832631e226bc309000e1b3a02fc05d00bd12de1be8e5688231fc4208414784d2051a003c7ef000d072640c81c880df01bc53c44af851e3892255ca15012d128e50a91da820f1bb4083428f86120a3a241c22b15b511d640c8d6a88e30a146b841eb8d6607aa231c29b1739117e1968c7488b320bc423444b8cba434a222cae9010a2a3a220c2790b86033c912886c887f1fc43f7901685b3094c53640b5816a0b6221acc6f156e2d6c6128a3b18d10ab64468b35055a2a3a05bc4b5016e12ba206c5d9285d0a3e181828e8643272c90b428f8d9e10341478a7726510a3e35c87f3051e0b6499482ff01724d6c19084330d72242c146845888671fcc0c644318bbe161a20ec8bd140a161a147c7f3010a1ae416c82ff004e107411c828f0fe610340428007052e14fc2c38327210e1e6c1bd441d8d720b6401387f305fe0a5c19390870ac60a3405a441199d21c8c17c82fe881b1974a6843e7a76a49221f1c53b13450f8614b921913fa1fe21ecc65f0136451a1ebc34320850db618488371d8e376c3d6436988ea41ea189c00306123c32188c65f29450ba695294cf13c602e41c784d6858f39347d642c3897e283204ec03700823b2204ac0952142193484440958c9e19548bc4091808e04bc0964011836e2562004c0112046) (ReplayFast.packedGroup 6 0x68c277952f084609a418e8a77082a475c0aa816e82070b0c363830900521adc6a28a051b461fc43f981a30afe4ecc277952f037a1dd4134831d14ee10548eb810302aa2bbc15a85f682df161c014816f176248b415a41a38d8e0c2401486b70fce2b946d184b3017634d400b801f004e3634211842704e6068c2bf809308aa0002208c9c11d510b0e3f386c7061200a435b8ae51b4619dc8da842305861224a1142c3861200a4000848108aa00543d741458cba05120dfc0cb16690596184802900c605943a287e30a35059641a80630f2627ec32e86d080c739540314083809a0de2031c70b01060eec3858083061200940318423009a02be4f88bb081070c245038707106a020a031c7070e1620d41848a0700c6020e6818f9d015e0002031c309292e1c1c41a83bb076e2dca021c15d13e100fe0218083090e00fc339806281870d240d6816480871044021803f13ae030c4ef82c308cd010e23989db008626e40df804700da075ca564473939e275c01f89c90186277c4f38899123e550c23342c3aa9226aa041c9b9008700fc23382c313ba010caa184728087248447880831c72010c01f847b13ae33c42a28d5288f711ec0618ce681072484478847b13b6020c49088f1008600fc4e88cf113ad06fe0df84738186277a0dfc03f037e119e29689be837f00fc29e84112a86248c4a08443138e17b42f581bf2a8a2752230c0cd1669104601f854113b90b0e2a0803e8187151401f4083818636d2033c06900ce120a021c5f10bde119a01fc9bd00860b0c23089dd138e00fc30689bf0ca2141c4e286b7082238144a28695105e3734382808288c30b0c4de85ed091a12044eb89b91c7223d4492854313be479429589be85870b0c2308043137a271c4e289dd0ca2141a161c461008626f44e389c5058614ec4ea42c38bda17ac26182c30c15118602189bd0bde17ac35b89c708c2277432f809b06223a4422a882f002a005c00d8531298e1764373877115ca54bc6004461a95610464eb841113aa272401f8461113e09344f684731369118649284610a5226fa208c03f0e4e104447687d7114626d44e489ed08e7108c4e744118bda17ac39384cb21590b0e4808925128611842e589bf041e14dc4ef425b8ca2144c90f88e50c3647020dfc9c713aa132c4ee40c3a3fe38e2021c9bd037e1b3c0618061008650bc12785ef0bd627742ea89c9008a183464f8521137d010e0df86cf0186093c4e2804313b9093e0308960808712144e684a91202250c4928905114626f40df86cf0f9e11844df824f13aa238429989b513be010c4c289c8849f17b42f584bf0b91030e0df82c30182039c36780c3100e17b4127825b0ffa17ac2f191dd199621bc56a42c3837e50bc36784d901cd06fe1848707037e2584672857719aa11ca0dfc9c913ba1c2c4eb8485139a0c244de80450822135c4e284a9120a23bc45188e3130a27b44da89cf1d4e06fc4ea82c313bd135e184942f0bae039a208c707090a273418485f10bda17bc2f5841115a22abc5698ad505be26d4753852119aa235c2a5441193ba1c2c3868485139a1bdc06080c3049e096c091886724520c1426b82df136a108c20889ce89af17ac5c94411808a26f44eb864b100e17ac1d2834b0f1210446e08669137227444d280771baa316a242d3b1060a26f4060828f090a135c0588ce50d72277495282710e2e277c4e483551915135e06188070be2093c12d87fd0bd62b444378cbe890b121418293b0890b01fc2f186ce88f717c42f785ce88c70e9457784292a25112631390f0887f079c2048240868b134c1a244118f1251644f643e58ee631ca1e4c04b011d0dce22387bf20b10d16a5f805d19b9017e7ff900300be400219fcd9f16e50cf67aa820f21550cae170899485cf1d04325865321523d4c7e88b11214d0ad66cc82b500120cf404042b5867e291a13bcddf06aa09767ef82e11e6108f69cb8037186d088e6998223047a1e24a779296847b428c17094ef21f5088e85082e129de43e2057c12f015b47ec05680af043b32cc64a41fd85fa42ca0d7c049194a000c94641a9869600220a6cf0d06122b0208ac275265903fe13e827516dd0396025814c80ff0a3c073407581fe01fc03a8ec32a8e403407280910655039603f80751d86551c072900c81ff01d4761848f00fe3f1c8068277008a3fec0d7900d00fe039679984c7202501fe5ee80751d8601fc07282451e66000c52e40e580ea3b0c0728ffb17ba123c13b40e597ba01d476180e5091e4032072cfc700fe3ccca81904305c20d147f086b919dd01fe03a8ec3008e0244097807f04461e448fd826d1bc609b424490132022403c27584d317d901fe03a8ec3025e47ec07380af04820a0464a4075822a3ccc0d480fb03c201fc03c865f009e258403a80e528d61b3c0ca893d0a8203fc07540e5822a3ccc0d49013009e2584184870701ca33540e5c577194101d63ab822309ae039ca4b85e5291a1b3c70c8de90e1a065403a814e835f404c03f9019098a12e480b90110d6e33bca138009202a1e243888345243d06a6806807900fe40648098fc703523f5c173859305da06bc000820b0d9d06be08a8f331f8e404c806807f203206a47eb82e70b260bb49d88fe104ee2f745c484b9059640445e88719285d06a608a8f33201a34240d4827717ba))))) (q (q (q (ReplayFast.packedGroup 6 0x26604c80ab1faa195c248870b09163ff4a6892191ffe3f7c8008e27200502ae8018fc5028e3f7c0558f3105c20364619954704ee3ff206ccfc5028e3f7c0558f3105c2079c12e90090c9e01ac001859d1ffa066c2a3899f11c60d1c15a88ad066e0362055c1471fbe3f1404884a72006400407280ab0d5e3ffc26988490e1e3ff20f3c1fd00d6079c38681ef24460e7c3f18e1883df07f412e82af03ce1c345b381471fbe3f1417d832b1e6207bc7e281471fbe3cc40fe81e720060c2412e90091c9e3ff42a388ed11460aa20f7c65d053607bc35b84511d461b44235837283df0b84801830900d6400438484bd03de07ec2c183c91ff90cae80181471fbe3f1404884a72002039405586af1ffe134c42485411ff9079e0a38fdf00d63f140f3832b1e62024425390031a72400407280ab0d5e3ffc269884909ca3ff2195c4690cba0a6c170832b1b1a367c35b90011716491c261900686571fa436741e7800604bc0f3425da5961c2c985921713420bf441b883e83f70b8412e8c3b1162134c19581fb1ffd0cde3f687e71b1a0e7c1ca82fd1a890a063f4844684bb19544758ca8813302648014147851e533c0a382f5038e325206cc2e1013e267c06c832d056a07dc20d83c107aa10a416682ed073d066e26384b91e6207e480040e589123f140728ffd03363f7c8018277010a11ec79882e11865079e79882e11711026680480991fbe16747fe8fc5008a09dc69f950311c60b8416f88ef1e623fec0978047025a400477584d109a63ffc244806d08b254b423c8fd50aea2b0c64640998b3a3ff47e2829d051e1ae48018277072e3fec8219503065a0d1c19b82e50cba3fb4798804701623424488809914063f540f38281295e097458443979aa210fc2498396887f051c7ea8fc50b3a3ff4801827705aa3544821828f008a402412e8c8d0dee119415a8de329dd0e5e16a8cb3095509767e2900304ee34fca8188e3108223042448fff0bfe3af480082ed01221b0c12e42778972131c80080911e61060e2408ffe82531c2c7fe81290d9e48643f99001097e401a094cffd09fa1c2c21f950320860cb415a82770d9e121414b81831a8a3fdc094813118f20e5c91a44fd8e16195ca68417f89fa05fc35144fd8fe21c1c386817f1b7110fe3d08a4f00f2000430e895a868b0a1421f42338e1a040a0f8c4fd068e0ad419681f1023a3cc4119851b1fbd08ce08e8f310a26092c1198ffe849751fc26989b311e508ce4708497219a1bd20f8c4fd006e125c0048653068e0ad41a28fff0a2607c426884ed18723f7c05586af196e212479890cd1ff907c627e8037068a3ffc0048653068e0ad4196851303e23cc41258fdf07a2163c119802713520ca43f6870d0c8907c61a382b503e2146e1e8891083e30d1c470900709fa3f7c8668ffd03e238ac4718fd511de4a0c567855b2009144e25d84bd200e23847984507a91a4e8227ec4fd03523c1227eced7197a3aea272c3e30281137614788be88ff373400e42b38cbe026c0ca8724844f47cc23f867b056503d63a7882d0bca03d205bc0b701e9037e11380df01ba1372141c28326a2078474f8609048912ce18c80ea895b09d41d69384895328144fb437586ea2d0a242c80f103227ec702412182422432241c5c1180911ee023943c88e7458c8b291612102119e02087d5114221d444c891f06aa25ec8f285bf23d5116670a804729c23bdc4aa85f483530d240d4444d8ca211321c6c0b127450d8645c830a853f0214215830306c20e344198723053e19743f180fd1402111a1b0c3610fe21c8c7078151077e1af405a441f8cee4b32208c001073f14d4911428185024a945919046863b0e5433e82c5004226ea18cc7e30fd202dc22387250cba380a05bc0b70fe21fbc2a28244816f151418c942f10321fc43f480b705061fe407e842e816f02dc32e87f10fde343c3f48a07050a10bc1cf830a86331c7440c87f103c21fbc8ee8d4908a21adc33d85390e72091205bca270fe2078440c84590e3a197436285410eb635d405b84591a561fc40f0831906121fbc3a785e30a8a0914a4b80ad295e1254560830506721b82161c2ed118e1bc2119c2f925b508963f187e906322dd201fc03f0d31087601f841e837f00fc4bc41bd807e4b0a0d9c03f0e01068e01f8892823f00fc44840bb8e9a1e5200ec1bd0612068c0fc8707005212240e0801d03d202ec25684ef04c608fc51b81cf08a502ee38381a30912070400e81e90d6e0c240de81f9096634d45088c94803b068c35b8309003a12cc05d8d350439007638381a309121adc18481bd0aee0c440128945028a4ecc27780ed0afe07e403c8317023e38ec2be856b003a2a8c54083cf075a06ca00ec1bf003a2dc469984c51af506f62bb87070612068c0de84890b6601e41f5857d0ad615fc64a94c7060a13bc0768317023e00745518aa515020f3c54f8abb0367101c2fb401d807e0fac0df860315f22e4c6008b49030e06cc00e8161080e2ee20dfc88d037d047e5f98a5d16822fe454d8939023d06f638381a3091208cc2ed841083470c2418880250d6e251424a91c9000105be15a8bee80e70c2418886b7128a12540128001291a0514073942f28c608bca4b8717044a139413980730b4a1c92081c7070fe21fcc3f386c70d6e0c240148da31a8a2b9450282c30206) (ReplayFast.packedGroup 6 0xf8c8ea8140809f0f8c007804f0a1a087a027c00f0136529c1818ef0806707345f884831815006e062801b0a7600cc2a18d2e806702a4062804f050a321a00dc4230e1e015c4b085410066031411a801b16ca08ec0fb94150a5615dc0638413060e190c1ad884480671504062910f12c215f403280ea8037150400d8543068e0dec01980c512c215dc8878fe480bf0c8c39583268067006c007830912c2015c48485410a8615dc019401b8036031411d800f1346015c5128909043d006e02780c5003609b411d800f06124cac02f84eb1941031e819914d23163c848c882492325031607380a98a820192052c44707aa26a2021c32d00860d1a02bc53b00ad02866508d2b1449015e00780a10a563314554881500ae0b6a050c04f2a165114694852b1cf9015e286805e80373a1c1178c86801f12044b0853b0902197c22a80150036003c70b80570e1a1aea02bc54f0abe1c9414b814e801f02a424085430b3a4674149852b0a82003c02b80a1014a0d443eb897a814b0024237813d069e05a4439889f069e4fac4ba82e51f7902862a084810a860a4c2ce80a90a56003c02b824500ea04f42338f9722da083c3278b4109c213241a64057848a028402b83cd1cc62d02050c009067a3d545a084c92145015e8ce80571fa23cb43258213168213240524057840e08443258b411ea61324850400f848a10e432f8455002e4674063800f1ea2420c7e790ab215236cc106813d0e22192c4388b41123e479428e85890a9a14c422e909b20a2028424d80c4801f003c739834f06a20022007d19d08ae003c03a916b22d204f43ea897b0e22194c44c889f280a247c4b691e50a3a1f443d893e70f0a492c496400f801e00248cd8fbb027a38c2007d19d08ae194c007813d00ae2b2c4398fb9113e4e5a007c711048a467479d903d05ca28cc15387850efe002c59a897b0fa61f3c79d824d1132247c45682e51af2194c10481ff07ee37447fa80d3001e04fca698fe905a20b3435482ed037e331c1778f6081a73cec32987110a3e14742c4854d0a6211748168f6100b610da02bc711087204f48f58db30272059c26082051a82069c9cb811b11320ffc48f872923ca14742c493e70a6224d47d48057023d02a6240865f08aa167414985430a5615040699199214a465c06390390c960354054916681ab14ac06984810a8640e42a090a50b3a197c22a80c70526465c24f842322a502a67d98acb001e02a408e918a81a7120432f84550032167414985430a5615040698fb71e723d3c7da8eb70c960d5467588a1113e226c43a896d12ca3eac24f8f8301aa03647c887d704220b9c5a084e10c360034345850324110366295859d1d6e0a4c7da84810a863ce47a7849f1f0615047db83550cbe115400c801501b23dd41ae8d8518ca353467f87ed083d0366240852b0a863ce47a782931f6a15047db864b06aa167475b849f1f060364675889f12da1d642e38bdc81b313845ad813b06ba3dd206acfab1e7207dc1228da909c204ec7ba835d1b0a07243928c5081a7150c2ce82930a56150406984c9231a42748c78f1f2062083c1aa8ceb1142227c43a88db0aae452c211847305ca1f5c20240d389022f72052c0351f9a081c840405780ae029415240c5852a4e0205ec34b05c502ae1ca9234813f1b3c04cd2470fe603aa03fc00305310196184824f0d9d017e027812c80b303f4009400b8016400a019c34706f63e7a005c00b1ffa016401994151e6101660198f3100163ff407d9001009e12bc7ef80991d82258480480590496060a02cc0331e62002c7fe80fb200212ec29d90068067027c01990090e1604740058ffd0136400425e848d0e163f1432d8a511faa016ca38885910c2019403f403380be002c7fe811d0066197c02c8fc52002154c71986b7145a3ffc7ea91b50cfe35d4159405f80163ff437b80590136400202cc00b1ffa3f14327811d092e12f465b805f1fbe0a3c2408a988017002c37b8fc500b23cc405584b9098a1b3c800840d200d02ae06983031f8a0164798800b018a40240558d3f11c6230405e8fdf05be3fec47086f713462892069c0990e863f1402c800b018a402437c864d1d8234fc6968fff0dee46fc7e28d3f11c623048048ec11faa38ac9018592817b026476093b11a120bb42c98fd480b3026476080c52012002c37b84c700b20b3ca8190431fbe3f5417294cf1ff602f423281f12001031604c8ec100161bdc7e280c51e6201641678fdf1faa0a3c8e740c59f8a195c04c8ec100161bdc22180ab02523fec16f807fa9a23f7a005c0c51fbe002c79884430132342400080d30972131403f86cf20022c4c80340d38132110c0058f31018a3f7c68480011faa1ae493c8e05201103160058f3108863f1402280c505be3fec04c88e11d82401c09484c52012145c47488e52086250c4b289150d1e1df40bf800903e21cdc8009463285e13442c4850b0a321742062c00b1e6202ae7e295031f8a12e42629001200e1adc4708cef068e3b4204fc0991d81002e04c8ec100163f7c7e28059813e1954170815a80170264760811d0016402426384431f8a38ac69f81291faa23b47fd867510ca0b940698f1b01aa3fb40048cfb2001002e04c8d5b1d82193408e850f0a8e23944b288ed10be131c3479471237a002c02b8059018a09f442582010379)) (q (ReplayFast.packedGroup 6 0x2f74033865f0da21c2c2ce852b0a76031c250881d1231019e2a180b10d8a019c09d9325003604c43f780dc80cf02c432f806702771fc45b284151765019e37b8a710d8a1c343839325060a019a06ec14506320372098c8bf069a309a083c8bf171502c605886cf143a0a5c1ec804e8163287432f946b032a026c36686cf07260c2c2768021020e484c672826917163f2445f84230fe6105c1f385af058e2d043d48bf280cf4ca49d782ff0f82009c19f4047808e0e341c28067016104b670c8d66824f1d6c5c140e38866085a059d41918e5029e19a8f4281230244022803d1f35024653490888083002c05380411e8901ce059870d0206386418480e7012201cc09380e3234a42c2093c0b30612039c386810309ae0244039870702ca03ec6a594a928c62384277826d025a15742119276816702cc36794a900c204ea059c6b70d9a1b3c3f387ed052e51aca549463285e2384093813f0166099c13085ad0c1e1dd431880e7010a4ad421185628167518c27387ed01f6352ca54942f11c202cc85880e7026211d42a5413f8a1a04ee20b80e6824f518c07191a509c642c46a2944510d1039635b86d104661b32008c70b0021020e924808281bf1e4c3ce8dd881bb14545a040d18e0e0a5a05dc5051a562b02036c6e90dce4f82028c0a70016193450688ed114625d48308b2f02760a22017cb89010a00bc18180fd0d8604143bd82711e4a0a62017c423010a03f401781e1085a0c24074805108d2197403683bf01760342036c105077634ec27784471c3a0d9a028c08500a2108c579802f1782061407491b100f20c241d2806d01ca0eec1bc88fb17d22cfc1868275273101b65d8813d00be27c2028c0fd020a00bc211828d061203a40288819102a01b459986cf052e423439e8419015d01b604280e908460c2409e84190d9d014607e87f905320c0c184942f0d9e05cc2ea84d906bd00be07e8105084602141d8802f0532014409e81e10612037406f812703d21b3c29885b70ff101461d8842303c20a3402884df074500be1db83b101fa108c0748bb1025e04141468309005e00540368e3f1f3227c414b8585089101b6042813c805f02148d88f2503c2064c0178b2900da31dc375813d976216ac8e68074827304bc04b412d9cda1c92094c085038d02c60f090cf016208841158c85005e190417b84a4823b199c82e40d996f61f52062c5410a8a3e2c7a381bb191502ae1a587892621027e33980c481271084049407780ee49cc1319249106600a4041830b0de615f4075865d0fc633a404f844b15ca0fb49d9409f8d721adc69c884e80ef49cc1318657013e008403b409fa4e6098c18586f3243222aa041cd65009e0084041865d0cbe05040738d1d055a34cc7d78f4d1f363d7c022885a81070084939804f04c601de909830a809f03f408f8d6507ce0c0c3f8808706bd00864198021060603f4146811f1aca1f9c29a839f247e4c1c489402180420c2c12e82fb05fa0bd4419946b24f6013c6b280d901ce01dc3f884150fe63514213839904e6348404195470a4d020e073860f0afe050403581af011e3acc0258b8318e6417c94b40779aca039c92489570282025c0d788bf013e058a027c8330846054c1db83b50fc60472010c30b05ea20cc03b862b0d6a27ec02784230f32054c68d8129236a00540108a0708aa15dc0a085431c5a1d5c12288c90311013e419808300ee27ec35a830b05fa0a6c1908d73025a1fc420a87f30156150c6b2852b07ce013c27980c71d660c92096c30b010601dc6b280e7106627ec6b986b505fa0c8431582f5249249cc0a0825f03b20c740968543117e0cbc1b88b828107020c18540779c0a1b3432e865f025202ac03b91b52a5a089c06c833701d502ae1858d6501ce0a5c17d82fd05ea04b420a87f31a8a109c05584951aca039c1f3814117ba066471d8f4d017a2ec2096d249028222fc24a8b8882530c2c17a8423004a545c5ee8b8915322f9c5ef88bf019a36f407385e317c9047e07e818c823b03ac04b40838cf219f4319819101ea0c0c4fb89a3010636bc5644083906619e433e8633032203d429a87c105760c0c15e82fb05ea27dc4d186750c6a0474a888d55175a10ac15881b5102e020c45f411d8cf219f407a88330a6a1f0431981910c6a117c18182f513ee268c5da8b8315262eec5dc89e1117d03d63f1828081cb025c0018423025e231426e409981961182045c5e50a76022c3f987ef0f9e14fc294800b0132063407340999f123de47bd8f8306a61c441e2408b8fe61fbc04587eb013203d4a9885e5031a039207ac11f013204743f980f4823f04743f9857d031a066208ec08b0fe61fbc2f280e5010a001c21840e581d60662045c5e501ca1fcc3f787cf0a5249d4184853f00160d1c08d820d011614ec892411b96822a2459a40e586121fcc3f785e501ce3de47c487cf1e8a0d4429d852904c9026638580e5000e039404c857d01cb1fac3f287c90cae1a7c4e587051c050366367876f211a116a06ac767031e034ea919330818b121c8d2407d80ca01f41f1814c80fb013c29d852b001e34ac37384ef04d201f48eb831080fb013c0078d2b0dce0702032c04f0a7614ac007844f00ca48f469586e704d20704184802923ae386403e4065809e15dc1848ca080af3e147c18f8908ce3d12027c00f009e) (q (ReplayFast.packedGroup 6 0x14447188ed0fe648e4451841b12ea0f041a0906080f300a41cd839d04ce09b4409881907d20c0420d8da3061501a6056800308a63254014848f00f2055c02481af011e2c3c034853f134602841f58427045a17f495f81db1aa215f41968415080e0d8c1cd8317079e2ff4044929717de032408b8ad7043a2cea050c0ad00060124047853f13462c3c0d78453192a1224251806b020a14bc2be80eb10764d8c217825f02be12c405082ad1a66001a040c0ad000601ac0408049011e02942be80eb26c60372082c4710215037605280ad0102000c024808f0a7e268c58784a300d606bc64a8029091e1224297857d01d620ec383842f04be057c06e86c71a6103762588c7319420372052c0ad0102000c024808f0a7e268c0348b0f00d606bc2298c9500520fac213822d0bfa4afc0ed8d510afa10542038363079e2ff41cd80891bbd02060358009015a000c22984a3091e1a6c24481050dee20ec383812d026234ac2778263085e04fc052808102ce0f9c00e40a58c720c9c052877708fd059e5498bb90a022eca09fc415003904c603580ad09461224247869b0012041437b812d0006072a096d19522a2428c8c1866703610416001806b091e122418593b3020a15dc0a0410596ca428c645917a815b15fc05640f789261224035801d09d232840038b651a6617dc20982ac815b16042bd80f70e16021405682b7039e01ac042810523f205a207bc57b039e02140358559176214145b240818012020419982b4815b073c042806b068e0dec3e1923301d62ec2035c06b0af601ac05680f70b9a025a07bc7ef042e4d2a056c57700d702b4367854100d603160eb80b100060092058c02f012d01ae3f880ad00d61974058820b018a025c0959212818b000c03b40b18fe2255a056c0ad03ae15fc05887ef01ca14b4a6a818881630c24056857f03ae1c2c32e85410a7a24a436881670d6a1ae463991f90a5a04fc1638b8a815b0c24014870b00d619742a080970e0e02b424480250a7a02c43c980c5063207d42a2875b15de002c71d8d9c818b197439886d10a5a1adc2508c7301420372044cb0d054603dc200406b80d615ec062406b818a15fc0628085032201ac38686ce80d703140428191011201ac32e81d7031604c414d85410e6214f470c812d260e0b140ca8451030214b403885a918e602ec06e418b853618d40c582c4818b14f40d387f1018a066a0d8d44113cd069e0d886ce818b129c0018c95299e06bc2a08025034e09142a082ad171603147738245055a2e2c5a08f5b1746410c1088f2c834f129c0fe8003192a150432e8c730d6e12d43688ea31d31066e3f1806b0fd20e7c18181918fe2025c9808956831718ec3918e10831319740c8818903160c243ce87931fe106462a2853d2a8e0c643f8818d012e206c8fc93a303a6070c28a83e51681062e29e954700660624184812f118a50646e1832d1d59062601985450a7a14b4aa3809723f2069484f914d20660d248bb909f231605ac819416996ca2ec4209837a82cf0c2404b80e5294619742c0830903f21adc40d84b5012e073c4fa8105861200fc15691f91a65039636380e512ad01460288368817b0c2446240a78846292405e80a71ea903f66268ab88133046c04c80cf154d00fe5f4800787222e5c0b485fb000e2dc460b8b4d007e304c1848aa301fa0ecc6b782531482253207ec03f18260c24551850117ed00fe0038c1702d22d345cb83ff10a62fda003cb9702d22d3400385c317ed001e01f8c1302d22d340038aa325e60fac1fc8bbd17d21d6c075400782ce20cc146840b002600bc07e83030006041491b877b252a0a7c0038a7682cf2f6c01f8c1302d22d345cb844117ed00fe0b48b4d172e00fc604816707f22ef40c1c7bf0bb228e20b3c30915462fdc2808b9702d22d342e180e70192059c33681dd17b6102c7c7416782d22d341298896807f0c245518bf70a022e5c0b48b4d0b8603240ef803f0cda03cc0b3403f82d22d340ef830915462fdc2808b97019209e41fc83f3177a2f6c6aa831b15fa2f340c2803f02cd05a65fb8183182613fc0b4808506062bf47ae8ba882d3064460b8bf7172e060c60984ff02d20a145178aa3131609fc06681891812412c436897d07e2200c36c86d7129625344a88937120e1b4c26784cd1afe49843268039093a094c07889630316165a0c8cccd030705a40c1910e82d32fdc1f58409082e2f6c60b87b3104a170496a899b12a6064c551808503222bf413e8168832709fc280930483230c2460984ff17ed06262e185b5169a289c604418386122a8c5fb850104fe0a141828423172e2ea406680f32666219c369922912a205a460b898b181216d430387fb05e20b24165935317b505a641294fc82cf0c145d4416387fe09e42e2904b100649520adcf250bf9054e70c9222829f1a1c35f414780ce00920a2c05d27c904fe5f98bf9006617146628b4082630b0c6c340b9a2862fca058c7070e161c94340819480cf01f40338423016204c436286f714e21c2c32f801b001e150c05c8813032a1f043f286e5134e04ee28a8245117e2cd205cc01b016204c436280670dee29c438687070cbe2b946cf83050856041c16a93af047202e40ea413180ce197ca69801b0846041a033c54100cd037654d8bf317f200cc5f8827f0f621f62033c5430162) (ReplayFast.packedGroup 6 0xc2414b8173228e047a052c1d7016102661d5811480d3046c04c80fc8087001c24a402d852220f430785df0ba617840168309135e4d2a016c8fb052220f430785df005900ce8ec839e805b174c92482910612039c2bd89af0af20f8c000802d080e00048e4821920f2223c38381c0805b476415f402b8b6600ac01684171aca20cc14280b700d2029c01980a505a6090c0f2902b0a86163c06b4033805600b420b82850b6609040f18d0f1aca01a44198319087a010c46c8032814f16cc015802d082e359403485e3172216d45c94033805600b42f18cf7177100b62d989a3005600b42e085cd0b6600cc54f89d903d220445dc80c1074a03440ba8af9075a00fc41b906506b2487434380a681a320445dc8285068a08fc5eb8b93029e034c1828ba528160b2c0688e0681a70e9439a8560818307a44088bb913b20a140608345048208fc0a78423056a034636781650a0d03060f4817b02e220445dc8a9f018247b4068898f014f2e4c06680a681a305d40528e8b018b443c36740c18f6a3894169402d8b66268c01686ce80d30a140f4898f014a0902016c5cd154a16cc0158033173203340f48811177e30440608305175600b403440c1850a07a440889d905a6263c11f814f014f1514053406982ca00fa015c02b00d2162a015c5b300560304034872f01a2031454f80cb03062ee441987bf01ce14b453b87f52416029a068c0c5153e032c0c18bb910661efc51492a329aa16b413480e701a21d240b994c708a21b9c33b84ee81a31efc2d681ed27b6060c41987f5014e4dec0688c48818b1efc0428af903062e4c5dc80cf02c20fe406985230a4a14846008187018a1d3c49e8a7726f62f5c13781dd14ae4b82062caf90a4230040c3803f018a24d444084ac81a72e4c067808515f209d43df93db0b5a2f5c0ed8215110e22d417582cb06062e92062c5110a424f4460040c180562d24034c5b3134500ae2e18b4701821efc0348ad706122a1c15680e70a022cfc59a86c70d8a1bdc13e89ef0e161c947d7857d1aea22f401f8b3b161a2d14090802d268e00ac71b406995ae2d2c27f80c5167e368459f8b4b04fa27bc0c3837500060a5c03483e1127612544029186818b2d2c27f8ad704fa2a1c59f82ad1b7a13c45a18b370ad62d140c38d8b100a034a060c5c30afe2cfa010cb9300422e2c28084ff07962a3a010c0210bb203045478b3517262e640628b8307fa2e2c41282d92751031659a8b93173235bc4a886d3129a220c4a788cb104a0304547802104f228245c582ad2752086c54b93a701da094c12a80f101e603bc08c8b87171a498c5c08407063607cc3e38b85061a031457481ad02b20e0c1c0876508ed03165c9828b032e0c145c780d5172903060108b35172609e41848b950bb22e641818b810dba1a445c54021966a2e4c13c85b31722077c2f38021151e11141848085172a20ac5c584ff136e253444180c501822e0c20a83bb0762205a060d39b02c20fac93180c100fd03161468833085e3b741f5939b170501fe03f818c8043044c2f38b3517222e4c13c85b317160ab428080dd0fee1ffc414882b007e2e543a78021132224dc9ff402183be12645c686e700422e14062866d03460fac0c287c315d1031607980c481bb2e4c5c5850104f216cc303894d12a2241c369812326be03cc5c68b810193474427640c5860a2e02056cbe510f22bca052c04d02fa08d411b822102ea0a0c40f819d077e15f401740a1a77e3c3c96f407f80fe00ba027c309009d023e32584f88113099c09a40878d720ba2040c7f106c901b6184806c80f31f3c46e406b876e0962034c30907b101063f88086804707a418f4021931a067a009c6b903d5001e00381d7018a123c058400780d602b42518007012e0c2409983030026299c01192ab0a124c1c01089308047161c97186ce802702b40038097060604ac09983092362128c03580131d8e0db441b953114261da43b68cf90a1a013c1e98097061246c40358023009249b429f822d0212268c2038313143e2f94579827d09ed008e52a8bb122220ad2009c0ad000e025c18491b100d6004c14b8a5515de0c9c0204013815a001c04b8133051e0c2408991b10272008c0248d1702b649b429f82671346161c2978567101a20645c4801315ce1edc116804f252e0b1c58682a30b8a1002020c2b51761001e2be806b015a1224034800706f60d1c9248003192a03ac41d83050e0e443c21793af2476098c2778b83024a22fa003c069015a000c01484a300d612242138dc5000e07f40208a670aee01e41828da301ed01e618593b300a3008436740418852328c26d927b060a342a003c57d0aee001c20586cf015a109c0018dc500d20202003c5770afa02b40018453008201442138dc5085201a464a8489094601ac03c8415000e0206182870701ed001e1b08bfd000e050411140799352034419440518852105ca89835913520ca4383862d281d0106056842700063714214806901023254247806b06ee01040fb83590b1e15f4028846300160ad45c18e351292322c83040518aee15f420b80031b8a0e6c1ce826d10320c0407b86ce808301a403580ad084e000c6e28081192a123c25183770afa014403c804115de05ba028c58f275e102c18286ce80830ddc03c8aef00160ad40208b8306d24a5c71a8ae3098e)))) (q (q (ReplayFast.packedGroup 6 0x34e402840138032009c03680130cba534418586cf02e611a403d92130fde0c6413480e7055a16bc083872f1f59004e00c804900a601b4211842b085a00bc18582970096004c5d98b831526033402c401380da108c215842d004e117c52c80130f8229dc8d7814903924eac15080f90716036c45f802080b32ecc5dc8a93005636f46be8bb50daa13b4087920502ba06aa029c06d0032108c0178027069a0c2c0258bb317062ee4549802b019a49046de894d176a241c064404b80da0064211802707720eec1d880eb10f5012600c86ce8083119c7d5401980321bdc53a802700da01041968007009200940a38481003600ac1f791811f5a3c8484f9191019a05b2024c04900562f72024c32d1e42427c8c893970c9e226c4b28049001e0402024d19128fa4602020c015004e0064383870d008205943d2842300920d3412285151671012637b83b700b2355c03a85bc8083009c3868015009601044fd870700da0efc2c383050856108c0d080b500a601240268065917e2e22029c0f51b71012e013801514ea01b4012804b090215042be830508461ef41a685f680970094383870d00da00a41188423192a114c0258e3d060a10ac6728111275e057445f8b830672152452c40418f36330c2c340198e0e14fc00a86f7003201041dd842300b204f2020c0190e1a009432f879b1a49006600c853b00490066020802700321c3421183b11b7201261a68bb08083006402086b50092009400a83bf004e108c43d40498cbe1b42020c015000e009c3868423077e387453a8447007e0d9c3ab80ac803300543868a7500da00a436286c70fe61f9438387250032367c57283bf1c3a477c00387570839009e01180650049008e05e91f880331b1c36284a8802b07440118019002a15fc182842310760ee41de828b038a009c04287071b721fbc18c82ff0c1e36ec024402780320c1421183b9076a0ef41b78723004e19743ae93af0119008e2bd801907720ef401194ff051600641dc83bd0046334418283b50846071405a8731074a06942b7803f172611145c78251173220a413f80a11b9e1a5c5214023838a0ef42bf856f010a0ed41dc8019060a108c41d828b00fe023401191f90125008e00a80850516321a00cc56f004600641458423077220ec1da83bd0af62e0c4f8804125662cd418281c5074a01fc4f887070c72054401f83df1725008e0e2857f010a4c0400c83b9060a108c41d83b5077a0a2c5d889f100824acc2b7807f10621c1c31c834d02a201ac8fb87ba803300541458085038a321a00ac57f010a4c0400a857b02ee15bc1da80190afe108c41d83b9077a014c1b7808501ce14f44d88d0f00461c240a6805f86722ec2029c423010a0054073828b02ee15bc18283b5003215fc41d83b9077a071403f805f015d00560bb8305076a006400b842310760ee402980150e0e4ebc5b9807d012716f419c88bf024d00560bb80530ade0c141da80150032005c2bf842310760ee41de80850e0e4ebc28383111c322dcc1f185bd08fa02ea03fc9831d1202d203dc7f10da21acc1b587f11ca6141a03ac07505220c141db88350ae61e6c71082391a7901d63cd80750aaa01ec383842480f70c1416b4075874a1daa035cf1109f609aa02cc423005e0a14182816500b2027429f87ca80b300bc2bc81650afa00bc1848b89009347e445f404180922222017c059182a010460680750b8a01ac01f8c61129a25fc01787e1177500be0208c0d005e2a8402c8c1500ea31847528bd906362f2c4a788cb00f62bec03f83a50ade300c0c7806b007e1d84049830d070e101c497931503ee15a409493a705da0e82049c4071bc101fe03d8afb0082303402c8c1500ea31844a78989119601ac01f940317763a940bc8bd90ade0c6c2038c03179622549e6938a80f701046068059182a01d4630894f131221f4035803f104a33845dd8ea517b20c6c2038bcb0ec6233c1d5878b013101d60178aa100ea01046068059182a01fc57d8be700d600fc2b58c03144a01ea03ac093005e01d45ca806b007e016460a8041181a2a841d58bcb06362f643d983f503262fd203ac06b007e2eec03a83ad01272bec03fc57f17cd01d65ca8059182a2eec1fd806b007e1cdc0208c0d00ea2bec3358bf480eb01ac01f8059182a2eec39b802f15420104606827f0ade300c5128e3680b30164035c57d17cd016602c8afb0afe2fd402c8afb1aaa00fc0208c0d00b22bec0da8bbb00d60e941d48bcb1aca0b745a58d91172901ae5dd8041005e00ac606850500b22bec0da8aa100d62d2c06580750bb2301c1ab8b9480eb039c7d6406b97760104017802b0a0a05d42f2914d08460cea02ccbe700b215ac601405980b233240178041181a28940d281b5081e0c3c20b84b280b31d6c5f3802f082a03aa020c87f0d9d00be367883300822d2c51384171aca179403f802f0506016423689088083024c5dd8b9509ea0fe40b08041031a03a403a404189ea024c5dd816103ee0214181806b0082013a035cb9508162f645d382cb0846024c5dd84f5001633241d3874f179606a40358fc0809f0a340428d93246e013a049cedd00db000c01740618c5618ec35b905480930c8c0368e8c804b000c01240418092024c1168a5e80070c24367800300820632001c003014e17340308298814f17343f881e10cba) (q (ReplayFast.packedGroup 6 0xc24009819900d200741bd402d804a005c184802900c21b42013cf811f463ebc7a680ab1f61005e00380110e16009424a8309002e2e240098bdd0056033401683050451009600391c900260044000401f800e000200dccd51bed0056009802c80231504004400b8006004c03b4005800e0044009801b1bd6197400290f50d72002c9949265134e13b4000846501062d5a005c00b002644d4008800521ea009401388991182007c17682f50029007e1478013275e0c2c00f883b0821006e00d803e804f00448bc9089002644d400290f5051e025430f82ab272e407c04880471e29009600290f521120d0c198915907a24452005c01b0022004c00588151016204c00d800521ea0a3c00980f5116e4e84234832d004a342448889e500020f740238370804b004484480951f3614b42a2853d22ea407c5ac9176803700448bc9089002644d400290f5012a1df4013801b1a0611a438f865d0dee359c330868912d2228c30f8024804f004c40c8707211a284a00dc01122f242240099135000a43d416a86b9053a006c41b93b1275e1b0c2238091003e22ac5028cad0cba45bc055917a8037006c31e917a8037004c008913521120d2c8bc800521ea0bd486a877d0036009c048885a804f0594367401b802644d400290f5051e0d6c07382ad1f35004600284fd21e90016002915900221c2c0138a4d000a4564008870b004e001c00d40278ce219bc6a2893080373c54009913521120044010917b0296227c4b680370efa0d2c32986570e1606dc3d387970f9e27ec2cf873b0e2645d439691148023004c89a908922f200443be801b22f60d2c01e901f13ce227c46880270066004c89a9179211200f480f89e7113e25b4008877d012a006c8bd834b01b245d412393f3222900ce0198013226a45e4844803d203e279c44f88d1003645ec1a580110efa009e1be83af000e009a019c01b002600f489a908900221df404a917b0696407c06c803322e900f629791750026006c01e9135211245e48bd834b13da227c4b687111b9500f6844803701223c54097804c8037151480f8013226a45e484489e71136259400291590fe21974008877d01be1bdc3474011807e004c89a9089000a4564008865d0102445419891790a5a45d40a18545203e279c44c88a1247221d418a83ab16590046009800b9bd600fa002c013226a422416f8343000a45ec00587cf002245e46f58c9d11a500460058005002644d4844834300221c2c3e7917b002644d48448a0b1e2a32740a54011a1120b7c002917b0ca6004c89a870b11ee22644568e45172a004490c91708023495c4ca83c70dba006a005c011001500c600180ea8017002c7cd800522f6004c89a908906860b7c1f58deb0d9e0c240318c4f177a1f5c1bd82a122ed002e3679089000a45ec126889b12ca00f4329801305be1bdc38591791bd6002c344866923924352002c013226a42241a182df07d60b24010865d22f202544698899113622b44b280051f3600c492f86190092012c37b87070e1a1a2445b877d0eba151493a813a8097422416f80051f3600c40248013226a0d0c010917911a62264456925f0d4a249a024d089002644d41a1802122f2234c44f88db0f9e1fbc201821322ed00c600283c10786445426a83eb059214f409d4005802644d401880050a8a009a002d08905be004c89a8343004245e4469853d22ee228443a802521120d0c0024031825e039c18c83eb0026031200dc7810f0e1e240d94017892a2a62005d16f023a45e2004c53b00fa00242ce806700563c82004c00b0012150c009807d0a564284851909d20ee09247e6400b8012150c033801b00261234295853b0f4601f400b80312146427483b8f4d1f9a427c5b281ad09860f6c84c85890a6100262958067005614ec03e8013229a462c8c987110ca614ec03e80090a8606a4529814b0f9e227c4b6873f0efa464432f848d0e164fa436440098b3a150c0098683001214ac03e853b018d00262a18067001e006c009852b0c9e002400581a902961e24450889f113621d44b689650fa2023c81385571f49002e2d9864f006e002c3ea835508ce012444c88a1113644f424b884110ba25940708fbe801300247c484c922a10026004864f0352030c0d6823d23090126005805708ce130c8a2403386f60ddc2038154804f3c540d6901e804b151480f40218f421c2c00885e9044900660099272802b45e486a85931e29004e009887f0d9e004c4d1853d084600543f282b8802b009400c801515e601b454c827b17d6004c41c870b0042108c38389a30a7a14ec34d80970dee009c2bc8bb1077e00fc1be80790e6e4344452916c804f16cc1dd83b1007e2f04410878d13324b0472140258032004c5c48beb07fe4bfc59f4021802620e41488305004a080c4fd8089016a00842f182871b9e52343e640218026268c41c8291060a009429f8020804b0e242b240218026268c41c8305040627ec14880210fca54d43f994350065008603680e70032004c1828839134614ec5ee853d040627ec1488e1905823a841d883b714422334211872516d6168c21a8bbc803315dc009c0190026009c0108024804f004c00c806d06160bec211842b004e012402583b1071e0e244b585f300bd012e00c8013010e01b4185875100a101260098423010e009c03240218136) (ReplayFast.packedGroup 5 0x247c730802121461c44006805d0a3a424c2a6848700e1006601283030012007400c83090d9e007c5d0835b01fe02e2012c009003a001c18486cf086600ac755401b80360eac2a84009800e0074042802500122bfc0c68edd15da013c3f88c56801302140128ad715d200640b18af90012268c47092488013021457483090012033c57a4025803a0d6c2e6400f801e123486b400f8a86007404280a90006003c01281ad15e500961848009000e3c8c012802b0a763c82012c0071dbe044ca82828f1de5003e00380351f9a003c81a864f000e3b240428113204a2bcc17983ad1f7d00760018b89051e43940038f01022641dc00e82df015244a4002807311c219548a6802b23763984862805d144644ea00fc30901c61b3a00ec28f252d006e31294ba80330c2401740178002002600980190efa007400d8eb51e9a3e0400b8fb10696002200bcf810efa006c75a8f4d001215141a48f3680133d3400b8655088602440048a6505563d7c44f84b72369006e7a68009002e122468b8f37014a3e041a4801b0a5a05ac7d5401b9e9a0d2400b8655088602440048fb1003629f47d780a31f5500767d180190efa3d34004801d00421eac7d88f81028a3ad42c084a2803b3e8c7d780171e9a19542218091001249c40038eb48033006400e86a11e9a00fc00b80131f0234cc0bf8f8f07ae00ac29e8fac803b3d3400b8487007e004c0018d3302fe01dc3674019800e005c2218fa31e9a02440048eb528be217c47693ca8013001c00b80191e9a004c7c083ad208600ac7d68eb5035a002200cc0070031006e00b8fb10ca2110c022834b13da3704450889f11363e8c475896d12ca006c31186290cc214bc3448f370dee47bc29486150f9e02ca00cceb51e9a004c7c081ad1e6e00747d78017007200641a5825a803b3d347c080170caa00847d8834b0296227c4b6852f00373ec43e88faa803315147d840179f3615047a68fb11f36150c79b8f9b0a7614ac0208fac802b000436740098a7e3cda000c70b000200940218541000e1c2c000802500121252000c015004a00040a680171c321b9c277801100de004c00f4017800200940a686e7061202ec0e0802900c2004c363882f0f7e111c072841c80031c2c3868001002e009469586e70382006401293b3061200a403086e70d8e1efc6cf82568033005c01286e7000213bc08693b302a5000600b8001004a1b9c27782631a5620bc08180188003005c00d8013004a1b9c277810d061234ac00e83110002010c655401b804a1b9c6958309002603ec00d8000803b00ec00b80251a561b9c0e0801309de00b432e802716ca00742ed81b8803b))) (q (ReplayFast.packedGroup 3 0x2a64001c013003e001c0018022800f004c0018bdd000e00640078005003a00ac29f85451b5a464a003c009001e001400e800702263b7c01c800d2142008400d904c804304dc00690a1001e00140038edf02261c0c849400d800e3b7c0078005022600848518651001a0094981805528e900960038edf209a016c00780050042428c328811328e9003601090a30032003c002801d06120bb4012904d004e121c04f86a10a5e1df43d3879708764274006837f05f202fc8334027800e3b7c02d800f000a00e408986b12125009617a800d801e001400380212146194476f80390032044c29f852f213e4274015844d11c6) (q (ReplayFast.packedGroup 2 0xf9c00a4001800a005400580050afa005400280010062105c0018001000e003400b4007801e0052002c0150026002400088c5002e2f7400a80010022231400284cb00320d6c00340198026022c8a6400f802600266b2800880171fc4000800a800f2d54003400380060ab2006c0031449002600180e6800f) (ReplayFast.packedGroup 0 0x10026)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36273 : (runProg 6 (evenMask 217) (s36273,get4 s36273 0) p36273).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H1_R1.H1 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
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
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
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
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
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
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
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
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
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
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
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
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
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
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
  have Z2521 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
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
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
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
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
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
  have Z3704 := (m.bitC 40 4 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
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
  have Z3894 := (m.poolC true [7] [16, 32] 0 1 (by decide))
  have Z3918 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [19, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4245 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 57] [30] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6085 := (m.poolC false [5, 45] [30] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6121 := (m.poolC false [9, 27] [30] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6153 := (m.poolC false [9, 45] [30] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6169 := (m.poolC false [17, 18] [30] 0 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6327 := (m.poolC false [20, 40] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6445 := (m.poolC false [24, 57] [30] 0 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6471 := (m.poolC false [27, 40] [46] 0 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [18, 24, 45] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [24, 27, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h20 h36 h82 h84 h86 h88 h96 h102 h104 h106 h108 h118
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u32 := (R u96 Z1606 96)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have good : Claims4 f s36273 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u63 Z3237 63),Z7110,(R u1 Z3 1)⟩,⟨Z680,Z4160,Z680,Z680⟩,⟨(R Z1522 u32 32),(R (R Z5299 u20 20) u84 84),(R Z1522 u32 32),(R Z1522 u32 32)⟩,⟨(R Z2475 u44 44),Z6447,(R Z2475 u44 44),(R Z2475 u44 44)⟩⟩,⟨⟨(R (R Z166 u20 20) u36 36),Z3439,(R (R Z7241 u82 82) u104 104),(R (R Z166 u20 20) u36 36)⟩,⟨(R u79 Z785 79),(R (R Z4734 u20 20) u84 84),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u108 Z1846 108),Z5583,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2645,(R Z6631 u104 104),Z2645,Z2645⟩⟩,⟨⟨(R u79 Z331 79),Z3666,Z7569,(R u79 Z331 79)⟩,⟨(R Z1181 u95 95),(R Z4938 u86 86),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z2045,Z6000,Z2045,Z2045⟩,⟨(R Z2884 u24 24),(R Z6822 u104 104),(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨Z506,Z3848,(R Z7778 u104 104),Z506⟩,⟨Z1362,(R (R (R Z5193 u20 20) u84 84) u86 86),Z1362,Z1362⟩,⟨(R u108 (R u106 Z2284 106) 108),Z6160,(R u108 (R u106 Z2284 106) 108),(R u108 (R u106 Z2284 106) 108)⟩,⟨Z3075,(R Z6975 u104 104),Z3075,Z3075⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u63 Z3265 63),Z7133,(R u65 Z25 65)⟩,⟨Z702,(R (R Z4231 u20 20) u84 84),Z702,Z702⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5326 u86 86),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2518 49),Z6496,(R u49 Z2518 49),(R u49 Z2518 49)⟩⟩,⟨⟨(R u1 Z201 1),Z3495,(R (R Z7275 u82 82) u104 104),(R u1 Z201 1)⟩,⟨Z881,(R (R Z4781 u20 20) u84 84),Z881,Z881⟩,⟨Z1892,(R Z5779 u36 36),Z1892,Z1892⟩,⟨(R Z2698 u84 84),Z6699,(R Z2698 u84 84),(R Z2698 u84 84)⟩⟩,⟨⟨(R Z376 u24 24),Z3699,Z7629,(R Z376 u24 24)⟩,⟨Z1274,(R Z5025 u102 102),Z1274,Z1274⟩,⟨(R u106 Z2110 106),Z6040,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u113 Z2946 113),(R Z6865 u104 104),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u79 Z557 79),Z3881,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R Z1392 u95 95),(R (R (R Z5213 u20 20) u84 84) u102 102),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨Z2330,(R (R Z6208 u82 82) u104 104),Z2330,Z2330⟩,⟨(R u108 Z3111 108),Z7000,(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3318,Z7171,(R u1 Z43 1)⟩,⟨Z720,Z4316,Z720,Z720⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5387 u86 86) u102 102),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2537 113),Z6539,(R u113 Z2537 113),(R u113 Z2537 113)⟩⟩,⟨⟨Z247,Z3557,Z7334,Z247⟩,⟨(R Z965 u84 84),(R (R Z4859 u36 36) u102 102),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z1931,Z5834,Z1931,Z1931⟩,⟨(R u113 Z2744 113),Z6736,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u1 Z424 1),Z3745,Z7659,(R u1 Z424 1)⟩,⟨Z1298,(R (R (R Z5064 u20 20) u84 84) u102 102),Z1298,Z1298⟩,⟨(R u108 (R u106 Z2176 106) 108),Z6085,(R u108 (R u106 Z2176 106) 108),(R u108 (R u106 Z2176 106) 108)⟩,⟨(R Z2990 u42 42),(R Z6902 u82 82),(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R u108 Z595 108),Z4002,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1447,(R (R (R Z5237 u20 20) u36 36) u84 84),Z1447,Z1447⟩,⟨Z2362,Z6264,Z2362,Z2362⟩,⟨(R u127 Z3154 127),(R Z7038 u82 82),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3375,(R Z7215 u82 82),(R u1 Z101 1)⟩,⟨(R u79 Z743 79),(R Z4572 u36 36),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1787 u36 36),Z5527,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2594,Z6580,Z2594,Z2594⟩⟩,⟨⟨(R Z294 u86 86),Z3620,Z7424,(R Z294 u86 86)⟩,⟨Z1082,Z4915,Z1082,Z1082⟩,⟨Z2003,Z5942,Z2003,Z2003⟩,⟨(R u63 Z2826 63),(R Z6758 u82 82),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z471,Z3774,(R Z7712 u104 104),Z471⟩,⟨Z1318,Z5111,Z1318,Z1318⟩,⟨(R u108 Z2224 108),Z6127,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u63 Z3024 63),Z6928,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4086 u102 102),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1494 u95 95),(R (R (R Z5271 u20 20) u36 36) u84 84),(R Z1494 u95 95),(R Z1494 u95 95)⟩,⟨(R u106 Z2387 106),Z6336,(R u106 Z2387 106),(R u106 Z2387 106)⟩,⟨(R Z3203 u54 54),Z7071,(R Z3203 u54 54),(R Z3203 u54 54)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R u63 Z3247 63),Z7115,(R u1 Z7 1)⟩,⟨Z685,(R (R (R Z4191 u20 20) u84 84) u86 86),Z685,Z685⟩,⟨(R u96 Z1529 96),(R (R Z5305 u20 20) u84 84),(R u96 Z1529 96),(R u96 Z1529 96)⟩,⟨(R Z2479 u44 44),Z6456,(R Z2479 u44 44),(R Z2479 u44 44)⟩⟩,⟨⟨Z178,Z3456,(R (R Z7250 u82 82) u104 104),Z178⟩,⟨(R u79 Z789 79),Z4754,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R u108 Z1853 108),Z5694,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R Z2669 u20 20),(R Z6643 u104 104),(R Z2669 u20 20),(R Z2669 u20 20)⟩⟩,⟨⟨(R u79 Z341 79),Z3680,Z7575,(R u79 Z341 79)⟩,⟨(R u96 (R u88 Z1228 88) 96),(R Z4948 u86 86),(R u96 (R u88 Z1228 88) 96),(R u96 (R u88 Z1228 88) 96)⟩,⟨(R Z2052 u36 36),Z6008,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u118 Z2896 118),Z6831,(R u118 Z2896 118),(R u118 Z2896 118)⟩⟩,⟨⟨(R u15 Z524 15),Z3860,(R Z7800 u104 104),(R u15 Z524 15)⟩,⟨Z1369,(R (R (R (R Z5198 u20 20) u36 36) u84 84) u86 86),Z1369,Z1369⟩,⟨Z2295,(R Z6172 u82 82),Z2295,Z2295⟩,⟨Z3086,Z6981,Z3086,Z3086⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u63 Z3270 63),Z7144,(R u65 Z29 65)⟩,⟨Z707,(R (R Z4238 u20 20) u84 84),Z707,Z707⟩,⟨(R u96 (R u88 Z1647 88) 96),(R Z5332 u86 86),(R u96 (R u88 Z1647 88) 96),(R u96 (R u88 Z1647 88) 96)⟩,⟨(R u113 Z2525 113),Z6504,(R u113 Z2525 113),(R u113 Z2525 113)⟩⟩,⟨⟨(R u1 Z212 1),Z3505,(R Z7287 u82 82),(R u1 Z212 1)⟩,⟨(R Z887 u20 20),(R (R Z4789 u36 36) u86 86),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1897,(R Z5792 u102 102),Z1897,Z1897⟩,⟨(R u49 Z2713 49),Z6713,(R u49 Z2713 49),(R u49 Z2713 49)⟩⟩,⟨⟨(R u88 Z382 88),Z3706,(R Z7636 u104 104),(R u88 Z382 88)⟩,⟨Z1286,Z5047,Z1286,Z1286⟩,⟨(R u108 (R u106 Z2163 106) 108),Z6056,(R u108 (R u106 Z2163 106) 108),(R u108 (R u106 Z2163 106) 108)⟩,⟨(R u113 Z2955 113),Z6880,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z573,Z3885,Z573,Z573⟩,⟨Z1398,(R (R Z5220 u20 20) u84 84),Z1398,Z1398⟩,⟨Z2342,(R Z6220 u82 82),Z2342,Z2342⟩,⟨Z3115,Z7012,Z3115,Z3115⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3324,(R Z7178 u82 82),(R u65 Z63 65)⟩,⟨(R u15 Z726 15),(R Z4336 u102 102),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z1735 u36 36),(R Z5408 u86 86),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2541,(R Z6544 u104 104),Z2541,Z2541⟩⟩,⟨⟨Z261,Z3572,Z7342,Z261⟩,⟨Z1023,(R Z4865 u36 36),Z1023,Z1023⟩,⟨Z1939,Z5859,Z1939,Z1939⟩,⟨(R u118 (R Z2800 u102 102) 118),(R Z6741 u104 104),(R u118 (R Z2800 u102 102) 118),(R u118 (R Z2800 u102 102) 118)⟩⟩,⟨⟨(R u65 Z440 65),Z3756,Z7664,(R u65 Z440 65)⟩,⟨Z1302,(R (R Z5069 u20 20) u84 84),Z1302,Z1302⟩,⟨(R u106 Z2182 106),Z6092,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u106 Z2997 106),(R Z6907 u82 82),(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨Z603,(R Z4016 u102 102),Z603,Z603⟩,⟨Z1465,(R (R Z5243 u20 20) u84 84),Z1465,Z1465⟩,⟨(R Z2369 u42 42),Z6280,(R Z2369 u42 42),(R Z2369 u42 42)⟩,⟨(R u127 Z3165 127),(R Z7043 u82 82),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3394,(R Z7223 u82 82),(R u65 Z116 65)⟩,⟨(R u79 Z748 79),(R Z4592 u102 102),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1796,(R Z5546 u36 36),Z1796,Z1796⟩,⟨(R u49 Z2598 49),Z6599,(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z3637,Z7431,(R (R Z298 u86 86) u102 102)⟩,⟨(R (R Z1099 u24 24) u54 54),(R (R (R Z4921 u20 20) u84 84) u86 86),(R (R Z1099 u24 24) u54 54),(R (R Z1099 u24 24) u54 54)⟩,⟨(R Z2024 u104 104),Z5960,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u127 Z2841 127),Z6767,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R Z484 u42 42),Z3800,Z7727,(R Z484 u42 42)⟩,⟨Z1326,(R Z5157 u102 102),Z1326,Z1326⟩,⟨(R u108 (R u106 Z2269 106) 108),Z6135,(R u108 (R u106 Z2269 106) 108),(R u108 (R u106 Z2269 106) 108)⟩,⟨(R u127 Z3045 127),Z6936,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z648 79),Z4100,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z1499 u95 95),(R (R (R Z5275 u20 20) u36 36) u84 84),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨Z2401,Z6348,Z2401,Z2401⟩,⟨(R u118 Z3214 118),Z7078,(R u118 Z3214 118),(R u118 Z3214 118)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u127 Z3251 127),Z7120,(R u1 Z15 1)⟩,⟨Z690,(R (R Z4202 u20 20) u84 84),Z690,Z690⟩,⟨Z1536,(R (R Z5309 u20 20) u84 84),Z1536,Z1536⟩,⟨(R u49 Z2509 49),(R Z6467 u104 104),(R u49 Z2509 49),(R u49 Z2509 49)⟩⟩,⟨⟨Z189,Z3463,(R Z7256 u82 82),Z189⟩,⟨(R u96 (R u79 Z794 79) 96),(R (R Z4769 u20 20) u84 84),(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,⟨Z1860,(R (R Z5757 u36 36) u102 102),Z1860,Z1860⟩,⟨(R (R Z2673 u20 20) u36 36),Z6659,(R (R Z2673 u20 20) u36 36),(R (R Z2673 u20 20) u36 36)⟩⟩,⟨⟨Z349,Z3688,Z7584,Z349⟩,⟨Z1238,Z4971,Z1238,Z1238⟩,⟨Z2083,Z6020,Z2083,Z2083⟩,⟨(R u49 Z2920 49),Z6836,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u79 Z539 79),Z3868,(R Z7827 u104 104),(R u79 Z539 79)⟩,⟨Z1376,(R (R (R Z5203 u20 20) u84 84) u86 86),Z1376,Z1376⟩,⟨Z2304,(R Z6192 u82 82),Z2304,Z2304⟩,⟨(R Z3097 u44 44),Z6986,(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩⟩,⟨⟨⟨Z35,(R u127 Z3293 127),(R Z7152 u104 104),Z35⟩,⟨Z712,(R (R Z4246 u20 20) u84 84),Z712,Z712⟩,⟨Z1659,(R Z5346 u86 86),Z1659,Z1659⟩,⟨(R u113 Z2529 113),Z6512,(R u113 Z2529 113),(R u113 Z2529 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3524,Z7296,(R u65 Z226 65)⟩,⟨(R Z938 u20 20),(R Z4796 u86 86),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R Z1919 u102 102),(R Z5809 u102 102),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R Z2724 u54 54),Z6720,(R Z2724 u54 54),(R Z2724 u54 54)⟩⟩,⟨⟨(R u88 Z393 88),Z3721,Z7643,(R u88 Z393 88)⟩,⟨Z1290,Z5053,Z1290,Z1290⟩,⟨(R u106 Z2167 106),Z6064,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨Z2965,Z6889,Z2965,Z2965⟩⟩,⟨⟨Z586,Z3950,Z586,Z586⟩,⟨(R u96 Z1421 96),(R (R (R Z5225 u20 20) u36 36) u84 84),(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨Z2347,(R Z6232 u82 82),Z2347,Z2347⟩,⟨(R u63 Z3127 63),(R Z7021 u104 104),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3328,(R Z7184 u82 82),(R u65 Z70 65)⟩,⟨(R u15 Z731 15),Z4392,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u106 Z1753 106),(R Z5473 u102 102),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u49 Z2549 49),Z6556,(R u49 Z2549 49),(R u49 Z2549 49)⟩⟩,⟨⟨Z268,Z3585,Z7352,Z268⟩,⟨Z1048,Z4879,Z1048,Z1048⟩,⟨Z1977,Z5882,Z1977,Z1977⟩,⟨(R u118 (R (R Z2804 u86 86) u102 102) 118),(R Z6748 u82 82),(R u118 (R (R Z2804 u86 86) u102 102) 118),(R u118 (R (R Z2804 u86 86) u102 102) 118)⟩⟩,⟨⟨(R u65 Z449 65),Z3761,(R Z7672 u104 104),(R u65 Z449 65)⟩,⟨Z1306,(R Z5073 u86 86),Z1306,Z1306⟩,⟨Z2204,(R Z6104 u82 82),Z2204,Z2204⟩,⟨Z3004,(R Z6913 u82 82),Z3004,Z3004⟩⟩,⟨⟨(R u108 Z607 108),Z4052,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨Z1478,(R (R (R Z5248 u20 20) u36 36) u84 84),Z1478,Z1478⟩,⟨(R Z2373 u42 42),Z6304,(R Z2373 u42 42),(R Z2373 u42 42)⟩,⟨Z3183,(R Z7050 u82 82),Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3412,(R Z7228 u82 82),(R u65 Z127 65)⟩,⟨(R u79 Z755 79),(R Z4610 u102 102),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1800,(R Z5554 u102 102),Z1800,Z1800⟩,⟨(R u113 Z2622 113),Z6607,(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨(R u15 Z305 15),Z3644,Z7440,(R u15 Z305 15)⟩,⟨(R Z1153 u24 24),(R (R Z4925 u20 20) u84 84),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2029,Z5980,Z2029,Z2029⟩,⟨(R u127 Z2850 127),Z6783,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u106 Z492 106),Z3828,(R Z7741 u104 104),(R u106 Z492 106)⟩,⟨(R Z1335 u82 82),(R Z5163 u102 102),(R Z1335 u82 82),(R Z1335 u82 82)⟩,⟨(R u108 Z2273 108),(R Z6143 u104 104),(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R u127 Z3056 127),Z6959,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4124 u20 20) u84 84),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1507,(R (R (R Z5280 u20 20) u84 84) u102 102),Z1507,Z1507⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6416,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u118 Z3221 118),Z7097,(R u118 Z3221 118),(R u118 Z3221 118)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u127 Z3257 127),Z7125,(R u65 Z21 65)⟩,⟨Z694,(R (R (R Z4214 u20 20) u36 36) u84 84),Z694,Z694⟩,⟨Z1545,(R Z5313 u86 86),Z1545,Z1545⟩,⟨(R u49 Z2514 49),Z6484,(R u49 Z2514 49),(R u49 Z2514 49)⟩⟩,⟨⟨(R Z193 u84 84),Z3488,(R (R Z7265 u82 82) u104 104),(R Z193 u84 84)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R (R Z4774 u20 20) u36 36) u84 84),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1873,(R Z5764 u36 36),Z1873,Z1873⟩,⟨Z2694,Z6671,Z2694,Z2694⟩⟩,⟨⟨Z360,Z3692,Z7604,Z360⟩,⟨Z1261,(R Z4981 u36 36),Z1261,Z1261⟩,⟨(R Z2104 u42 42),Z6031,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u49 Z2930 49),Z6852,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u79 Z550 79),Z3876,Z7839,(R u79 Z550 79)⟩,⟨Z1387,(R (R (R Z5207 u20 20) u84 84) u86 86),Z1387,Z1387⟩,⟨Z2319,(R Z6200 u82 82),Z2319,Z2319⟩,⟨Z3106,Z6993,Z3106,Z3106⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u127 Z3298 127),Z7159,(R u1 Z39 1)⟩,⟨Z716,(R (R Z4280 u86 86) u102 102),Z716,Z716⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5378 u36 36) u86 86),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2533 113),Z6531,(R u113 Z2533 113),(R u113 Z2533 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3536,Z7328,(R u65 Z237 65)⟩,⟨Z960,(R Z4817 u102 102),Z960,Z960⟩,⟨Z1925,Z5824,Z1925,Z1925⟩,⟨(R u118 (R u113 Z2733 113) 118),Z6727,(R u118 (R u113 Z2733 113) 118),(R u118 (R u113 Z2733 113) 118)⟩⟩,⟨⟨(R u1 Z411 1),Z3735,Z7649,(R u1 Z411 1)⟩,⟨Z1294,(R (R Z5059 u20 20) u84 84),Z1294,Z1294⟩,⟨(R u106 Z2172 106),(R Z6075 u104 104),(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R Z2986 u42 42),Z6895,(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R Z590 u44 44),(R Z3986 u86 86),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u96 Z1432 96),(R (R Z5231 u20 20) u84 84),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2352,Z6252,Z2352,Z2352⟩,⟨(R u63 Z3140 63),Z7031,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3353,(R Z7192 u82 82),(R u1 Z90 1)⟩,⟨(R u15 Z738 15),(R Z4476 u36 36),(R u15 Z738 15),(R u15 Z738 15)⟩,⟨Z1782,Z5495,Z1782,Z1782⟩,⟨(R u113 Z2569 113),Z6568,(R u113 Z2569 113),(R u113 Z2569 113)⟩⟩,⟨⟨Z272,Z3596,Z7411,Z272⟩,⟨(R Z1072 u86 86),(R Z4905 u86 86),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z1989,Z5918,Z1989,Z1989⟩,⟨(R u63 Z2811 63),(R Z6753 u82 82),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨Z460,Z3765,(R Z7690 u104 104),Z460⟩,⟨Z1312,(R Z5084 u86 86),Z1312,Z1312⟩,⟨(R Z2214 u44 44),Z6120,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3009,Z6920,Z3009,Z3009⟩⟩,⟨⟨Z612,(R Z4060 u86 86),Z612,Z612⟩,⟨Z1482,(R (R Z5255 u20 20) u84 84),Z1482,Z1482⟩,⟨(R u106 Z2380 106),Z6320,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨(R Z3198 u54 54),Z7064,(R Z3198 u54 54),(R Z3198 u54 54)⟩⟩⟩,⟨⟨⟨Z141,Z3432,(R Z7234 u82 82),Z141⟩,⟨(R u15 Z762 15),Z4680,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1813,Z5562,Z1813,Z1813⟩,⟨(R u113 Z2633 113),Z6619,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u15 Z317 15),Z3651,(R Z7471 u104 104),(R u15 Z317 15)⟩,⟨(R u88 Z1159 88),(R (R Z4933 u20 20) u84 84),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2038,Z5992,Z2038,Z2038⟩,⟨Z2876,Z6792,Z2876,Z2876⟩⟩,⟨⟨(R u106 Z501 106),Z3832,(R Z7751 u104 104),(R u106 Z501 106)⟩,⟨(R Z1339 u82 82),Z5185,(R Z1339 u82 82),(R Z1339 u82 82)⟩,⟨(R u108 (R u106 Z2280 106) 108),Z6153,(R u108 (R u106 Z2280 106) 108),(R u108 (R u106 Z2280 106) 108)⟩,⟨(R u127 Z3063 127),Z6971,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z676,Z4140,Z676,Z676⟩,⟨Z1517,(R (R (R Z5284 u20 20) u84 84) u102 102),Z1517,Z1517⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6436,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3233 63),Z7106,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u63 Z3238 63),(R Z7111 u104 104),(R u1 Z4 1)⟩,⟨Z682,Z4168,Z682,Z682⟩,⟨Z1525,(R (R Z5300 u20 20) u84 84),Z1525,Z1525⟩,⟨(R Z2476 u44 44),Z6448,(R Z2476 u44 44),(R Z2476 u44 44)⟩⟩,⟨⟨(R (R Z167 u20 20) u36 36),Z3452,(R Z7244 u82 82),(R (R Z167 u20 20) u36 36)⟩,⟨(R u79 Z786 79),Z4738,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1847,Z5639,Z1847,Z1847⟩,⟨Z2647,(R Z6632 u104 104),Z2647,Z2647⟩⟩,⟨⟨(R u79 Z334 79),Z3668,Z7570,(R u79 Z334 79)⟩,⟨(R u96 (R u88 Z1216 88) 96),(R Z4940 u86 86),(R u96 (R u88 Z1216 88) 96),(R u96 (R u88 Z1216 88) 96)⟩,⟨Z2046,(R Z6003 u104 104),Z2046,Z2046⟩,⟨(R (R Z2885 u24 24) u54 54),Z6826,(R (R Z2885 u24 24) u54 54),(R (R Z2885 u24 24) u54 54)⟩⟩,⟨⟨Z512,Z3849,(R Z7781 u104 104),Z512⟩,⟨Z1364,(R (R (R Z5194 u20 20) u84 84) u86 86),Z1364,Z1364⟩,⟨(R u108 Z2286 108),Z6167,(R u108 Z2286 108),(R u108 Z2286 108)⟩,⟨Z3080,Z6976,Z3080,Z3080⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u63 Z3266 63),Z7136,(R u65 Z26 65)⟩,⟨Z703,(R (R Z4232 u20 20) u84 84),Z703,Z703⟩,⟨(R u96 (R u88 Z1643 88) 96),(R Z5328 u86 86),(R u96 (R u88 Z1643 88) 96),(R u96 (R u88 Z1643 88) 96)⟩,⟨(R u49 Z2520 49),Z6499,(R u49 Z2520 49),(R u49 Z2520 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3496,(R (R Z7277 u82 82) u104 104),(R u1 Z206 1)⟩,⟨Z882,(R (R Z4782 u20 20) u84 84),Z882,Z882⟩,⟨Z1893,(R Z5783 u36 36),Z1893,Z1893⟩,⟨(R Z2699 u84 84),Z6700,(R Z2699 u84 84),(R Z2699 u84 84)⟩⟩,⟨⟨(R Z377 u24 24),Z3701,Z7631,(R Z377 u24 24)⟩,⟨Z1282,(R Z5028 u102 102),Z1282,Z1282⟩,⟨(R u106 Z2115 106),Z6043,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u113 Z2947 113),(R Z6866 u104 104),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z562,Z3882,Z562,Z562⟩,⟨(R Z1393 u95 95),(R (R Z5214 u20 20) u84 84),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2331,(R Z6211 u82 82),Z2331,Z2331⟩,⟨Z3112,(R Z7002 u104 104),Z3112,Z3112⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3319,(R Z7173 u82 82),(R u1 Z44 1)⟩,⟨Z721,Z4320,Z721,Z721⟩,⟨Z1712,(R (R Z5388 u86 86) u102 102),Z1712,Z1712⟩,⟨(R u113 Z2538 113),Z6540,(R u113 Z2538 113),(R u113 Z2538 113)⟩⟩,⟨⟨Z250,Z3560,Z7335,Z250⟩,⟨(R Z966 u84 84),(R Z4860 u36 36),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1933,Z5853,Z1933,Z1933⟩,⟨(R u113 Z2745 113),Z6737,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u1 Z426 1),Z3746,(R Z7660 u104 104),(R u1 Z426 1)⟩,⟨Z1299,(R (R Z5065 u20 20) u84 84),Z1299,Z1299⟩,⟨(R u108 (R u106 Z2177 106) 108),Z6087,(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,⟨(R Z2991 u42 42),(R Z6904 u82 82),(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨(R u108 Z600 108),Z4004,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1452,(R (R (R Z5238 u20 20) u84 84) u102 102),Z1452,Z1452⟩,⟨Z2363,(R Z6267 u104 104),Z2363,Z2363⟩,⟨(R u127 Z3162 127),(R Z7040 u82 82),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3378,(R Z7216 u82 82),(R u1 Z103 1)⟩,⟨(R u79 Z744 79),(R Z4574 u36 36),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1788 u36 36),Z5528,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u49 Z2595 49),Z6587,(R u49 Z2595 49),(R u49 Z2595 49)⟩⟩,⟨⟨(R Z295 u102 102),Z3632,Z7425,(R Z295 u102 102)⟩,⟨Z1084,Z4916,Z1084,Z1084⟩,⟨Z2015,Z5955,Z2015,Z2015⟩,⟨(R u127 Z2834 127),(R Z6760 u82 82),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R Z481 u42 42),Z3793,(R Z7714 u104 104),(R Z481 u42 42)⟩,⟨Z1320,Z5121,Z1320,Z1320⟩,⟨(R u108 Z2225 108),Z6128,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u63 Z3025 63),Z6933,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4088 u102 102),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1495 u95 95),(R (R (R Z5272 u20 20) u36 36) u84 84),(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨Z2390,Z6339,Z2390,Z2390⟩,⟨(R u118 Z3208 118),Z7072,(R u118 Z3208 118),(R u118 Z3208 118)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R u127 Z3248 127),Z7117,(R u1 Z8 1)⟩,⟨Z686,(R (R Z4194 u20 20) u84 84),Z686,Z686⟩,⟨(R u96 Z1530 96),(R (R Z5306 u20 20) u84 84),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R u108 Z2492 108),Z6459,(R u108 Z2492 108),(R u108 Z2492 108)⟩⟩,⟨⟨Z180,Z3458,(R Z7251 u82 82),Z180⟩,⟨(R u96 (R u79 Z790 79) 96),(R Z4758 u36 36),(R u96 (R u79 Z790 79) 96),(R u96 (R u79 Z790 79) 96)⟩,⟨Z1854,(R (R Z5753 u36 36) u102 102),Z1854,Z1854⟩,⟨(R (R Z2670 u20 20) u36 36),(R Z6644 u104 104),(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩⟩,⟨⟨(R u79 Z343 79),Z3682,Z7577,(R u79 Z343 79)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R Z4951 u86 86),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨(R Z2053 u36 36),Z6015,(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R u118 (R u88 Z2898 88) 118),(R Z6832 u104 104),(R u118 (R u88 Z2898 88) 118),(R u118 (R u88 Z2898 88) 118)⟩⟩,⟨⟨(R u15 Z525 15),Z3861,(R Z7819 u104 104),(R u15 Z525 15)⟩,⟨Z1370,(R (R (R (R Z5199 u20 20) u84 84) u86 86) u102 102),Z1370,Z1370⟩,⟨Z2300,(R Z6176 u82 82),Z2300,Z2300⟩,⟨(R Z3094 u44 44),Z6982,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u63 Z3272 63),(R Z7145 u104 104),(R u65 Z30 65)⟩,⟨Z708,(R (R Z4240 u20 20) u84 84),Z708,Z708⟩,⟨(R u96 (R u88 Z1649 88) 96),(R Z5336 u86 86),(R u96 (R u88 Z1649 88) 96),(R u96 (R u88 Z1649 88) 96)⟩,⟨(R u113 Z2526 113),(R Z6507 u104 104),(R u113 Z2526 113),(R u113 Z2526 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3506,(R Z7289 u82 82),(R u1 Z213 1)⟩,⟨(R Z888 u20 20),(R (R Z4790 u86 86) u102 102),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1911,(R Z5802 u102 102),Z1911,Z1911⟩,⟨(R u49 Z2717 49),(R Z6714 u82 82),(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R u88 Z385 88),Z3716,Z7637,(R u88 Z385 88)⟩,⟨Z1287,Z5049,Z1287,Z1287⟩,⟨(R u108 (R u106 Z2164 106) 108),Z6059,(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,⟨(R u113 Z2956 113),Z6882,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z576,Z3886,Z576,Z576⟩,⟨Z1404,(R (R Z5221 u20 20) u84 84),Z1404,Z1404⟩,⟨Z2343,(R Z6223 u82 82),Z2343,Z2343⟩,⟨(R u108 Z3117 108),(R Z7016 u104 104),(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3325,(R Z7180 u82 82),(R u65 Z65 65)⟩,⟨(R u15 Z727 15),Z4348,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R (R Z1736 u36 36) u42 42),(R Z5411 u86 86),(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨(R u49 Z2543 49),Z6547,(R u49 Z2543 49),(R u49 Z2543 49)⟩⟩,⟨⟨Z262,Z3575,Z7343,Z262⟩,⟨Z1025,(R Z4868 u102 102),Z1025,Z1025⟩,⟨Z1942,Z5863,Z1942,Z1942⟩,⟨(R u118 (R Z2801 u86 86) 118),Z6744,(R u118 (R Z2801 u86 86) 118),(R u118 (R Z2801 u86 86) 118)⟩⟩,⟨⟨(R u65 Z441 65),Z3758,(R Z7667 u104 104),(R u65 Z441 65)⟩,⟨Z1303,(R (R Z5070 u20 20) u84 84),Z1303,Z1303⟩,⟨(R u106 Z2187 106),Z6099,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨Z2998,(R Z6909 u82 82),Z2998,Z2998⟩⟩,⟨⟨(R u108 Z604 108),Z4017,(R u108 Z604 108),(R u108 Z604 108)⟩,⟨Z1468,(R (R Z5244 u20 20) u84 84),Z1468,Z1468⟩,⟨(R Z2370 u42 42),Z6284,(R Z2370 u42 42),(R Z2370 u42 42)⟩,⟨(R u127 Z3166 127),(R Z7045 u82 82),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3395,(R Z7224 u82 82),(R u65 Z117 65)⟩,⟨(R u79 Z750 79),(R Z4600 u102 102),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1797,(R Z5547 u36 36),Z1797,Z1797⟩,⟨(R u49 Z2607 49),Z6600,(R u49 Z2607 49),(R u49 Z2607 49)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z3639,Z7433,(R (R Z299 u86 86) u102 102)⟩,⟨(R (R Z1100 u24 24) u54 54),(R (R Z4922 u20 20) u84 84),(R (R Z1100 u24 24) u54 54),(R (R Z1100 u24 24) u54 54)⟩,⟨(R Z2025 u104 104),(R Z5963 u82 82),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u127 Z2846 127),Z6768,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R Z485 u42 42),Z3803,Z7729,(R Z485 u42 42)⟩,⟨Z1327,(R Z5159 u102 102),Z1327,Z1327⟩,⟨(R u108 (R u106 Z2270 106) 108),Z6136,(R u108 (R u106 Z2270 106) 108),(R u108 (R u106 Z2270 106) 108)⟩,⟨(R u127 Z3049 127),Z6938,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z656 79),Z4104,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1500,(R (R (R Z5276 u20 20) u36 36) u84 84),Z1500,Z1500⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6408,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u118 Z3217 118),Z7081,(R u118 Z3217 118),(R u118 Z3217 118)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u127 Z3253 127),(R Z7121 u104 104),(R u1 Z18 1)⟩,⟨Z691,(R (R Z4204 u20 20) u84 84),Z691,Z691⟩,⟨(R u96 Z1538 96),(R (R Z5310 u20 20) u84 84),(R u96 Z1538 96),(R u96 Z1538 96)⟩,⟨(R u49 Z2510 49),Z6471,(R u49 Z2510 49),(R u49 Z2510 49)⟩⟩,⟨⟨(R Z190 u84 84),Z3464,(R (R Z7258 u82 82) u104 104),(R Z190 u84 84)⟩,⟨(R u49 (R u1 Z821 1) 49),(R (R Z4770 u20 20) u84 84),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u108 Z1864 108),(R (R Z5759 u36 36) u102 102),(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨Z2678,Z6660,Z2678,Z2678⟩⟩,⟨⟨Z353,Z3689,Z7587,Z353⟩,⟨Z1241,Z4974,Z1241,Z1241⟩,⟨Z2095,Z6025,Z2095,Z2095⟩,⟨(R u49 Z2921 49),Z6838,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u79 Z543 79),Z3873,(R Z7829 u104 104),(R u79 Z543 79)⟩,⟨Z1377,(R (R (R Z5204 u20 20) u84 84) u86 86),Z1377,Z1377⟩,⟨Z2313,(R Z6195 u82 82),Z2313,Z2313⟩,⟨(R u108 Z3100 108),Z6988,(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u127 (R u96 Z3294 96) 127),(R Z7154 u104 104),(R u1 Z36 1)⟩,⟨Z713,(R (R Z4248 u20 20) u84 84),Z713,Z713⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R (R Z5373 u36 36) u86 86) u102 102),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2530 113),Z6520,(R u113 Z2530 113),(R u113 Z2530 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3528,Z7297,(R u65 Z227 65)⟩,⟨(R Z939 u20 20),(R Z4804 u102 102),(R Z939 u20 20),(R Z939 u20 20)⟩,⟨(R Z1920 u102 102),(R Z5810 u102 102),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u118 (R u113 Z2727 113) 118),Z6721,(R u118 (R u113 Z2727 113) 118),(R u118 (R u113 Z2727 113) 118)⟩⟩,⟨⟨(R u88 Z396 88),Z3722,Z7644,(R u88 Z396 88)⟩,⟨Z1291,Z5056,Z1291,Z1291⟩,⟨(R u106 Z2169 106),Z6068,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨Z2966,Z6890,Z2966,Z2966⟩⟩,⟨⟨(R Z587 u44 44),Z3976,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1423,(R (R (R Z5226 u20 20) u84 84) u102 102),Z1423,Z1423⟩,⟨Z2348,Z6236,Z2348,Z2348⟩,⟨(R u63 Z3128 63),Z7023,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3335,(R Z7187 u82 82),(R Z87 u82 82)⟩,⟨(R u15 Z732 15),Z4404,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u106 Z1758 106),(R Z5477 u102 102),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u49 Z2550 49),Z6559,(R u49 Z2550 49),(R u49 Z2550 49)⟩⟩,⟨⟨Z269,Z3589,Z7354,Z269⟩,⟨Z1065,Z4890,Z1065,Z1065⟩,⟨Z1978,(R Z5886 u82 82),Z1978,Z1978⟩,⟨(R u118 (R (R Z2805 u86 86) u102 102) 118),(R Z6749 u82 82),(R u118 (R (R Z2805 u86 86) u102 102) 118),(R u118 (R (R Z2805 u86 86) u102 102) 118)⟩⟩,⟨⟨(R u65 Z450 65),Z3762,Z7674,(R u65 Z450 65)⟩,⟨Z1307,(R Z5074 u86 86),Z1307,Z1307⟩,⟨(R Z2210 u44 44),Z6107,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u106 Z3005 106),(R Z6914 u82 82),(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨(R u108 Z609 108),(R (R Z4054 u20 20) u84 84),(R u108 Z609 108),(R u108 Z609 108)⟩,⟨Z1479,(R (R (R Z5249 u20 20) u84 84) u102 102),Z1479,Z1479⟩,⟨(R u106 Z2375 106),Z6311,(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨Z3184,(R Z7052 u82 82),Z3184,Z3184⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3417,(R Z7229 u82 82),(R u65 Z128 65)⟩,⟨(R (R u79 Z757 79) u95 95),Z4628,(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨Z1808,(R Z5555 u102 102),Z1808,Z1808⟩,⟨(R u113 Z2623 113),Z6608,(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨(R u15 Z308 15),Z3645,Z7443,(R u15 Z308 15)⟩,⟨(R Z1154 u24 24),(R (R (R Z4927 u20 20) u36 36) u84 84),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2032,Z5984,Z2032,Z2032⟩,⟨(R u127 Z2852 127),(R Z6786 u104 104),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u106 Z495 106),Z3829,Z7744,(R u106 Z495 106)⟩,⟨(R Z1336 u82 82),(R Z5164 u102 102),(R Z1336 u82 82),(R Z1336 u82 82)⟩,⟨(R u108 Z2274 108),(R Z6144 u104 104),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u127 Z3057 127),Z6960,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4128 u86 86),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1508,(R (R (R Z5281 u20 20) u84 84) u102 102),Z1508,Z1508⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6420,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u118 Z3223 118),(R Z7100 u104 104),(R u118 Z3223 118),(R u118 Z3223 118)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u127 Z3258 127),Z7127,(R u65 Z22 65)⟩,⟨Z695,(R (R (R Z4216 u20 20) u36 36) u84 84),Z695,Z695⟩,⟨(R Z1551 u86 86),(R Z5314 u86 86),(R Z1551 u86 86),(R Z1551 u86 86)⟩,⟨(R u49 Z2515 49),Z6491,(R u49 Z2515 49),(R u49 Z2515 49)⟩⟩,⟨⟨Z194,Z3489,(R Z7268 u82 82),Z194⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R (R Z4775 u20 20) u84 84) u102 102),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1879,(R Z5765 u36 36),Z1879,Z1879⟩,⟨(R Z2695 u84 84),Z6672,(R Z2695 u84 84),(R Z2695 u84 84)⟩⟩,⟨⟨Z364,Z3694,Z7611,Z364⟩,⟨Z1262,(R (R Z5012 u36 36) u102 102),Z1262,Z1262⟩,⟨(R Z2105 u42 42),Z6032,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u49 Z2932 49),Z6855,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u79 Z551 79),Z3878,Z7850,(R u79 Z551 79)⟩,⟨(R Z1388 u95 95),(R (R Z5208 u20 20) u84 84),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨Z2326,(R Z6203 u82 82),Z2326,Z2326⟩,⟨(R u108 Z3107 108),(R Z6994 u104 104),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u127 (R u96 Z3299 96) 127),Z7162,(R u1 Z40 1)⟩,⟨Z717,(R Z4296 u86 86),Z717,Z717⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5382 u86 86) u102 102),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2534 113),Z6532,(R u113 Z2534 113),(R u113 Z2534 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3538,Z7331,(R u65 Z238 65)⟩,⟨Z961,Z4822,Z961,Z961⟩,⟨Z1926,Z5828,Z1926,Z1926⟩,⟨(R u113 Z2738 113),(R Z6731 u82 82),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u1 Z414 1),Z3737,(R Z7653 u104 104),(R u1 Z414 1)⟩,⟨Z1295,(R (R Z5060 u20 20) u84 84),Z1295,Z1295⟩,⟨(R u108 (R u106 Z2173 106) 108),(R Z6076 u104 104),(R u108 (R u106 Z2173 106) 108),(R u108 (R u106 Z2173 106) 108)⟩,⟨Z2987,Z6897,Z2987,Z2987⟩⟩,⟨⟨(R Z591 u44 44),(R Z3988 u86 86),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R u96 Z1433 96),(R (R Z5232 u20 20) u84 84),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2356,Z6255,Z2356,Z2356⟩,⟨(R u127 Z3151 127),Z7033,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3355,(R (R Z7195 u82 82) u104 104),(R u1 Z91 1)⟩,⟨(R u15 Z739 15),(R (R Z4556 u36 36) u102 102),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1783,Z5504,Z1783,Z1783⟩,⟨(R u113 Z2570 113),Z6572,(R u113 Z2570 113),(R u113 Z2570 113)⟩⟩,⟨⟨Z273,Z3602,(R Z7416 u104 104),Z273⟩,⟨(R Z1074 u86 86),Z4907,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z1990,Z5922,Z1990,Z1990⟩,⟨(R u63 Z2814 63),(R Z6754 u82 82),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z462,Z3767,Z7693,Z462⟩,⟨Z1314,(R Z5105 u36 36),Z1314,Z1314⟩,⟨(R u108 Z2217 108),Z6121,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u106 Z3010 106),Z6921,(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨Z618,Z4064,Z618,Z618⟩,⟨Z1490,(R (R Z5256 u20 20) u84 84),Z1490,Z1490⟩,⟨(R u106 Z2381 106),(R Z6323 u104 104),(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨(R Z3199 u54 54),Z7067,(R Z3199 u54 54),(R Z3199 u54 54)⟩⟩⟩,⟨⟨⟨Z152,Z3433,(R Z7235 u82 82),Z152⟩,⟨(R u15 Z763 15),Z4684,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1814,Z5565,Z1814,Z1814⟩,⟨(R u113 Z2634 113),Z6620,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u15 Z318 15),Z3661,(R Z7473 u104 104),(R u15 Z318 15)⟩,⟨(R u88 Z1161 88),(R (R Z4934 u20 20) u84 84),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2039,Z5995,Z2039,Z2039⟩,⟨(R (R Z2881 u24 24) u54 54),Z6814,(R (R Z2881 u24 24) u54 54),(R (R Z2881 u24 24) u54 54)⟩⟩,⟨⟨(R u106 Z503 106),Z3842,(R Z7753 u104 104),(R u106 Z503 106)⟩,⟨(R Z1340 u82 82),Z5186,(R Z1340 u82 82),(R Z1340 u82 82)⟩,⟨(R u108 (R u106 Z2281 106) 108),Z6155,(R u108 (R u106 Z2281 106) 108),(R u108 (R u106 Z2281 106) 108)⟩,⟨Z3068,Z6972,Z3068,Z3068⟩⟩,⟨⟨Z677,Z4144,Z677,Z677⟩,⟨Z1518,(R (R Z5288 u20 20) u84 84),Z1518,Z1518⟩,⟨Z2454,Z6439,Z2454,Z2454⟩,⟨(R u63 Z3234 63),Z7107,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u63 Z3241 63),Z7112,(R u1 Z5 1)⟩,⟨Z683,Z4176,Z683,Z683⟩,⟨(R Z1526 u32 32),(R (R Z5303 u20 20) u84 84),(R Z1526 u32 32),(R Z1526 u32 32)⟩,⟨(R Z2477 u44 44),Z6452,(R Z2477 u44 44),(R Z2477 u44 44)⟩⟩,⟨⟨Z172,Z3454,(R Z7247 u82 82),Z172⟩,⟨(R u96 (R u79 Z787 79) 96),Z4745,(R u96 (R u79 Z787 79) 96),(R u96 (R u79 Z787 79) 96)⟩,⟨Z1848,(R Z5667 u36 36),Z1848,Z1848⟩,⟨Z2658,(R Z6639 u104 104),Z2658,Z2658⟩⟩,⟨⟨(R u79 Z335 79),Z3670,(R Z7571 u104 104),(R u79 Z335 79)⟩,⟨(R u96 (R u88 Z1217 88) 96),(R (R Z4943 u86 86) u102 102),(R u96 (R u88 Z1217 88) 96),(R u96 (R u88 Z1217 88) 96)⟩,⟨Z2050,(R Z6004 u104 104),Z2050,Z2050⟩,⟨(R u118 Z2886 118),Z6828,(R u118 Z2886 118),(R u118 Z2886 118)⟩⟩,⟨⟨(R u15 Z518 15),Z3854,Z7786,(R u15 Z518 15)⟩,⟨Z1366,(R (R (R Z5195 u20 20) u84 84) u86 86),Z1366,Z1366⟩,⟨(R u108 Z2288 108),Z6168,(R u108 Z2288 108),(R u108 Z2288 108)⟩,⟨Z3082,Z6978,Z3082,Z3082⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u63 Z3267 63),(R Z7138 u104 104),(R u65 Z27 65)⟩,⟨Z705,(R (R Z4234 u20 20) u84 84),Z705,Z705⟩,⟨(R u96 Z1644 96),(R (R Z5330 u36 36) u86 86),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u49 Z2521 49),Z6500,(R u49 Z2521 49),(R u49 Z2521 49)⟩⟩,⟨⟨(R u1 Z207 1),Z3498,(R Z7279 u82 82),(R u1 Z207 1)⟩,⟨(R Z885 u20 20),(R (R Z4783 u20 20) u84 84),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1894,(R Z5790 u102 102),Z1894,Z1894⟩,⟨Z2700,Z6707,Z2700,Z2700⟩⟩,⟨⟨(R Z378 u24 24),Z3703,Z7633,(R Z378 u24 24)⟩,⟨Z1283,Z5031,Z1283,Z1283⟩,⟨(R u106 Z2116 106),Z6051,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u113 Z2952 113),(R Z6868 u104 104),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z565,Z3883,Z565,Z565⟩,⟨Z1394,(R (R Z5218 u20 20) u84 84),Z1394,Z1394⟩,⟨Z2338,(R Z6212 u82 82),Z2338,Z2338⟩,⟨(R u108 Z3113 108),Z7003,(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3320,(R Z7176 u82 82),(R u1 Z45 1)⟩,⟨Z722,Z4324,Z722,Z722⟩,⟨(R (R Z1733 u36 36) u42 42),(R Z5393 u86 86),(R (R Z1733 u36 36) u42 42),(R (R Z1733 u36 36) u42 42)⟩,⟨(R u113 Z2539 113),(R Z6541 u104 104),(R u113 Z2539 113),(R u113 Z2539 113)⟩⟩,⟨⟨Z255,Z3561,(R Z7336 u104 104),Z255⟩,⟨(R Z967 u84 84),(R Z4863 u36 36),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1935,Z5856,Z1935,Z1935⟩,⟨(R u118 Z2781 118),Z6739,(R u118 Z2781 118),(R u118 Z2781 118)⟩⟩,⟨⟨(R u65 Z434 65),Z3747,Z7661,(R u65 Z434 65)⟩,⟨Z1300,(R (R Z5067 u20 20) u84 84),Z1300,Z1300⟩,⟨(R u108 (R u106 Z2178 106) 108),Z6088,(R u108 (R u106 Z2178 106) 108),(R u108 (R u106 Z2178 106) 108)⟩,⟨Z2992,(R Z6905 u82 82),Z2992,Z2992⟩⟩,⟨⟨(R u108 Z601 108),(R Z4012 u36 36),(R u108 Z601 108),(R u108 Z601 108)⟩,⟨Z1453,(R (R Z5241 u20 20) u84 84),Z1453,Z1453⟩,⟨Z2364,(R Z6268 u104 104),Z2364,Z2364⟩,⟨(R u127 Z3163 127),(R Z7041 u82 82),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3380,(R Z7217 u82 82),(R u1 Z104 1)⟩,⟨(R u79 Z746 79),(R Z4576 u36 36),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z1789 u36 36),(R (R Z5542 u36 36) u102 102),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u49 Z2596 49),Z6588,(R u49 Z2596 49),(R u49 Z2596 49)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z3633,(R Z7427 u104 104),(R (R Z296 u86 86) u102 102)⟩,⟨Z1093,Z4917,Z1093,Z1093⟩,⟨Z2016,Z5956,Z2016,Z2016⟩,⟨(R u127 Z2837 127),(R Z6761 u82 82),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R Z482 u42 42),Z3794,(R Z7717 u104 104),(R Z482 u42 42)⟩,⟨Z1321,(R (R Z5148 u36 36) u102 102),Z1321,Z1321⟩,⟨Z2235,Z6131,Z2235,Z2235⟩,⟨(R u63 Z3036 63),Z6934,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u79 Z646 79),Z4092,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R Z1496 u95 95),(R (R (R Z5273 u20 20) u36 36) u84 84),(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨(R u106 Z2393 106),Z6340,(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨(R u118 Z3211 118),Z7074,(R u118 Z3211 118),(R u118 Z3211 118)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u127 Z3249 127),Z7118,(R u1 Z9 1)⟩,⟨Z688,(R (R Z4198 u20 20) u84 84),Z688,Z688⟩,⟨Z1532,(R (R Z5307 u20 20) u84 84),Z1532,Z1532⟩,⟨(R u108 Z2493 108),Z6460,(R u108 Z2493 108),(R u108 Z2493 108)⟩⟩,⟨⟨Z185,Z3460,(R Z7253 u82 82),Z185⟩,⟨(R u96 (R u79 Z792 79) 96),(R Z4759 u102 102),(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨(R u108 Z1858 108),(R (R Z5755 u36 36) u102 102),(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R (R Z2671 u20 20) u36 36),(R Z6651 u104 104),(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩⟩,⟨⟨(R u79 Z344 79),Z3684,Z7578,(R u79 Z344 79)⟩,⟨Z1235,Z4961,Z1235,Z1235⟩,⟨(R Z2055 u36 36),Z6016,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u118 (R u88 Z2900 88) 118),Z6833,(R u118 (R u88 Z2900 88) 118),(R u118 (R u88 Z2900 88) 118)⟩⟩,⟨⟨(R u15 Z530 15),Z3863,(R Z7820 u104 104),(R u15 Z530 15)⟩,⟨Z1371,(R (R (R Z5200 u20 20) u84 84) u86 86),Z1371,Z1371⟩,⟨Z2302,(R Z6184 u82 82),Z2302,Z2302⟩,⟨(R Z3095 u44 44),Z6984,(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u127 Z3291 127),Z7148,(R u65 Z32 65)⟩,⟨Z709,(R (R Z4242 u20 20) u84 84),Z709,Z709⟩,⟨(R u96 (R u88 Z1650 88) 96),(R Z5337 u86 86),(R u96 (R u88 Z1650 88) 96),(R u96 (R u88 Z1650 88) 96)⟩,⟨(R u113 Z2527 113),(R Z6508 u104 104),(R u113 Z2527 113),(R u113 Z2527 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3517,(R Z7291 u82 82),(R u65 Z221 65)⟩,⟨Z889,(R Z4791 u86 86),Z889,Z889⟩,⟨Z1912,(R Z5803 u102 102),Z1912,Z1912⟩,⟨(R u49 Z2718 49),Z6716,(R u49 Z2718 49),(R u49 Z2718 49)⟩⟩,⟨⟨Z390,Z3718,Z7640,Z390⟩,⟨Z1288,Z5050,Z1288,Z1288⟩,⟨(R u108 (R u106 Z2165 106) 108),Z6060,(R u108 (R u106 Z2165 106) 108),(R u108 (R u106 Z2165 106) 108)⟩,⟨(R u113 Z2958 113),(R Z6884 u82 82),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z579,Z3894,Z579,Z579⟩,⟨Z1410,(R (R Z5222 u20 20) u84 84),Z1410,Z1410⟩,⟨Z2344,(R Z6224 u82 82),Z2344,Z2344⟩,⟨Z3119,(R Z7018 u104 104),Z3119,Z3119⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3326,(R (R Z7181 u82 82) u104 104),(R u65 Z66 65)⟩,⟨(R u15 Z728 15),(R Z4384 u36 36),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1737 u42 42),(R Z5412 u86 86),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u49 Z2544 49),Z6548,(R u49 Z2544 49),(R u49 Z2544 49)⟩⟩,⟨⟨Z263,Z3578,(R Z7346 u104 104),Z263⟩,⟨Z1044,(R Z4872 u102 102),Z1044,Z1044⟩,⟨(R Z1948 u54 54),Z5864,(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨(R u118 (R (R Z2802 u86 86) u102 102) 118),Z6745,(R u118 (R (R Z2802 u86 86) u102 102) 118),(R u118 (R (R Z2802 u86 86) u102 102) 118)⟩⟩,⟨⟨(R u65 Z446 65),Z3759,(R Z7669 u104 104),(R u65 Z446 65)⟩,⟨Z1304,(R (R Z5071 u20 20) u84 84),Z1304,Z1304⟩,⟨Z2189,Z6100,Z2189,Z2189⟩,⟨Z3002,(R (R Z6910 u82 82) u104 104),Z3002,Z3002⟩⟩,⟨⟨Z605,Z4020,Z605,Z605⟩,⟨Z1470,(R (R Z5245 u20 20) u84 84),Z1470,Z1470⟩,⟨(R Z2371 u42 42),Z6291,(R Z2371 u42 42),(R Z2371 u42 42)⟩,⟨Z3175,(R (R Z7046 u82 82) u104 104),Z3175,Z3175⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3397,(R Z7226 u82 82),(R u65 Z118 65)⟩,⟨(R u79 Z751 79),(R Z4606 u102 102),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1798,(R Z5548 u36 36),Z1798,Z1798⟩,⟨(R u49 Z2610 49),(R Z6603 u104 104),(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨Z300,Z3641,Z7434,Z300⟩,⟨Z1129,(R (R Z4923 u20 20) u84 84),Z1129,Z1129⟩,⟨(R Z2027 u104 104),(R Z5964 u82 82),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u127 Z2847 127),Z6778,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z486,Z3823,Z7731,Z486⟩,⟨Z1330,(R Z5160 u102 102),Z1330,Z1330⟩,⟨(R u108 (R u106 Z2271 106) 108),Z6139,(R u108 (R u106 Z2271 106) 108),(R u108 (R u106 Z2271 106) 108)⟩,⟨(R u127 Z3050 127),(R Z6939 u104 104),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z657 79),Z4108,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1505,(R (R (R Z5277 u20 20) u84 84) u102 102),Z1505,Z1505⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6411,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u118 Z3218 118),Z7095,(R u118 Z3218 118),(R u118 Z3218 118)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u127 Z3254 127),Z7122,(R u65 Z19 65)⟩,⟨Z692,(R (R Z4206 u20 20) u84 84),Z692,Z692⟩,⟨(R u96 Z1539 96),(R (R Z5311 u20 20) u84 84),(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨(R u49 Z2511 49),Z6472,(R u49 Z2511 49),(R u49 Z2511 49)⟩⟩,⟨⟨(R Z191 u84 84),Z3465,(R Z7259 u82 82),(R Z191 u84 84)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R Z4771 u20 20) u84 84),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1867 u104 104),(R (R Z5760 u36 36) u102 102),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨Z2679,Z6663,Z2679,Z2679⟩⟩,⟨⟨Z354,Z3690,(R Z7590 u104 104),Z354⟩,⟨Z1259,Z4975,Z1259,Z1259⟩,⟨Z2096,Z6027,Z2096,Z2096⟩,⟨(R u49 Z2926 49),(R Z6841 u104 104),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u79 Z544 79),Z3874,(R Z7831 u104 104),(R u79 Z544 79)⟩,⟨Z1382,(R (R (R Z5205 u20 20) u84 84) u86 86),Z1382,Z1382⟩,⟨Z2315,(R Z6196 u82 82),Z2315,Z2315⟩,⟨Z3101,Z6989,Z3101,Z3101⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u127 Z3295 127),(R Z7155 u104 104),(R u1 Z37 1)⟩,⟨Z714,(R (R Z4250 u20 20) u84 84),Z714,Z714⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5374 u36 36) u86 86),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2531 113),Z6523,(R u113 Z2531 113),(R u113 Z2531 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3531,(R Z7300 u104 104),(R u65 Z232 65)⟩,⟨(R Z940 u20 20),Z4814,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z1922 u102 102),(R Z5812 u102 102),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u118 (R u113 Z2731 113) 118),(R Z6724 u104 104),(R u118 (R u113 Z2731 113) 118),(R u118 (R u113 Z2731 113) 118)⟩⟩,⟨⟨(R Z401 u104 104),Z3724,(R Z7645 u104 104),(R Z401 u104 104)⟩,⟨Z1292,(R (R (R Z5057 u20 20) u84 84) u86 86),Z1292,Z1292⟩,⟨(R u106 Z2170 106),Z6071,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨Z2976,Z6891,Z2976,Z2976⟩⟩,⟨⟨(R Z588 u44 44),Z3980,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u96 Z1426 96),(R (R Z5227 u20 20) u84 84),(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨Z2350,Z6244,Z2350,Z2350⟩,⟨(R u63 Z3136 63),Z7024,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩⟩,⟨⟨⟨Z88,Z3351,(R Z7189 u82 82),Z88⟩,⟨(R u15 Z735 15),Z4408,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z1761 u102 102),(R Z5479 u102 102),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u49 Z2551 49),Z6560,(R u49 Z2551 49),(R u49 Z2551 49)⟩⟩,⟨⟨Z270,Z3591,(R Z7355 u104 104),Z270⟩,⟨(R Z1070 u86 86),Z4894,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z1980,Z5890,Z1980,Z1980⟩,⟨Z2806,(R Z6751 u82 82),Z2806,Z2806⟩⟩,⟨⟨(R u65 Z452 65),Z3763,Z7684,(R u65 Z452 65)⟩,⟨Z1308,(R (R Z5078 u36 36) u86 86),Z1308,Z1308⟩,⟨(R Z2211 u44 44),Z6108,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u106 Z3007 106),(R Z6916 u82 82),(R u106 Z3007 106),(R u106 Z3007 106)⟩⟩,⟨⟨(R u108 Z610 108),(R (R Z4056 u20 20) u84 84),(R u108 Z610 108),(R u108 Z610 108)⟩,⟨Z1480,(R (R Z5250 u20 20) u84 84),Z1480,Z1480⟩,⟨Z2377,Z6312,Z2377,Z2377⟩,⟨Z3189,Z7056,Z3189,Z3189⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3418,(R Z7230 u82 82),(R u65 Z129 65)⟩,⟨(R u15 Z759 15),Z4676,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1809,(R Z5558 u102 102),Z1809,Z1809⟩,⟨(R u113 Z2624 113),Z6615,(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨(R u15 Z309 15),Z3647,(R Z7446 u104 104),(R u15 Z309 15)⟩,⟨(R u88 Z1156 88),(R (R (R Z4928 u20 20) u84 84) u102 102),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2033,Z5988,Z2033,Z2033⟩,⟨Z2855,Z6789,Z2855,Z2855⟩⟩,⟨⟨(R u106 Z498 106),Z3830,(R Z7748 u104 104),(R u106 Z498 106)⟩,⟨Z1337,Z5166,Z1337,Z1337⟩,⟨(R u108 Z2275 108),Z6147,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u127 Z3061 127),Z6965,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z669,Z4132,Z669,Z669⟩,⟨Z1509,(R (R (R Z5282 u20 20) u84 84) u102 102),Z1509,Z1509⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6424 u104 104),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3226,Z7103,Z3226,Z3226⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u127 Z3260 127),Z7129,(R u65 Z23 65)⟩,⟨Z696,(R (R (R Z4218 u20 20) u84 84) u102 102),Z696,Z696⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5315 u86 86),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2516 49),Z6492,(R u49 Z2516 49),(R u49 Z2516 49)⟩⟩,⟨⟨(R u1 Z199 1),Z3491,(R (R Z7272 u82 82) u104 104),(R u1 Z199 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R Z4776 u20 20) u84 84),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1880,(R Z5774 u36 36),Z1880,Z1880⟩,⟨(R Z2696 u84 84),Z6691,(R Z2696 u84 84),(R Z2696 u84 84)⟩⟩,⟨⟨Z366,Z3696,(R Z7614 u104 104),Z366⟩,⟨Z1264,(R Z5021 u102 102),Z1264,Z1264⟩,⟨(R Z2107 u42 42),(R Z6035 u82 82),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u113 Z2940 113),Z6862,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u79 Z555 79),Z3879,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R Z1389 u95 95),(R (R Z5209 u20 20) u84 84),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨Z2327,(R Z6204 u82 82),Z2327,Z2327⟩,⟨(R u108 Z3109 108),Z6997,(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u127 (R u96 Z3300 96) 127),Z7167,(R u1 Z41 1)⟩,⟨Z718,(R Z4298 u86 86),Z718,Z718⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5384 u86 86) u102 102),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2535 113),Z6535,(R u113 Z2535 113),(R u113 Z2535 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3542,Z7332,(R u65 Z239 65)⟩,⟨Z962,Z4825,Z962,Z962⟩,⟨Z1928,Z5830,Z1928,Z1928⟩,⟨(R u113 Z2739 113),Z6733,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u1 Z415 1),Z3739,Z7654,(R u1 Z415 1)⟩,⟨Z1296,(R (R Z5061 u20 20) u84 84),Z1296,Z1296⟩,⟨(R u108 (R u106 Z2174 106) 108),Z6079,(R u108 (R u106 Z2174 106) 108),(R u108 (R u106 Z2174 106) 108)⟩,⟨(R Z2988 u42 42),Z6900,(R Z2988 u42 42),(R Z2988 u42 42)⟩⟩,⟨⟨Z593,Z3996,Z593,Z593⟩,⟨(R u96 Z1439 96),(R (R Z5233 u20 20) u84 84),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2357,Z6256,Z2357,Z2357⟩,⟨(R u127 Z3152 127),Z7035,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3357,(R Z7198 u82 82),(R u1 Z92 1)⟩,⟨(R u15 Z741 15),(R Z4560 u36 36),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1785,(R Z5523 u102 102),Z1785,Z1785⟩,⟨(R u118 (R u113 Z2572 113) 118),(R Z6575 u104 104),(R u118 (R u113 Z2572 113) 118),(R u118 (R u113 Z2572 113) 118)⟩⟩,⟨⟨Z275,Z3603,Z7422,Z275⟩,⟨Z1075,Z4908,Z1075,Z1075⟩,⟨Z2001,Z5930,Z2001,Z2001⟩,⟨(R u63 Z2815 63),(R Z6756 u82 82),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z465,Z3769,Z7696,Z465⟩,⟨Z1315,(R Z5106 u102 102),Z1315,Z1315⟩,⟨(R u108 Z2218 108),Z6124,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨Z3013,Z6922,Z3013,Z3013⟩⟩,⟨⟨(R u15 Z621 15),Z4068,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1491,(R (R (R (R Z5268 u20 20) u36 36) u84 84) u102 102),Z1491,Z1491⟩,⟨Z2384,(R Z6324 u104 104),Z2384,Z2384⟩,⟨Z3200,Z7069,Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3434,(R Z7237 u82 82),(R (R Z164 u20 20) u36 36)⟩,⟨(R u15 Z765 15),Z4718,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1815,Z5577,Z1815,Z1815⟩,⟨(R u113 Z2635 113),Z6627,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u15 Z320 15),Z3663,Z7567,(R u15 Z320 15)⟩,⟨(R u88 Z1162 88),(R (R Z4935 u20 20) u84 84),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2040,Z5996,Z2040,Z2040⟩,⟨(R (R Z2882 u24 24) u54 54),Z6817,(R (R Z2882 u24 24) u54 54),(R (R Z2882 u24 24) u54 54)⟩⟩,⟨⟨(R u106 Z504 106),Z3843,Z7767,(R u106 Z504 106)⟩,⟨Z1341,Z5188,Z1341,Z1341⟩,⟨(R u108 (R u106 Z2282 106) 108),Z6156,(R u108 (R u106 Z2282 106) 108),(R u108 (R u106 Z2282 106) 108)⟩,⟨Z3071,Z6973,Z3071,Z3071⟩⟩,⟨⟨Z678,(R Z4152 u36 36),Z678,Z678⟩,⟨Z1519,(R (R Z5289 u20 20) u84 84),Z1519,Z1519⟩,⟨Z2468,Z6440,Z2468,Z2468⟩,⟨(R u63 Z3235 63),Z7108,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u63 Z3244 63),Z7114,(R u1 Z6 1)⟩,⟨Z684,(R (R (R Z4190 u20 20) u84 84) u86 86),Z684,Z684⟩,⟨(R u96 Z1527 96),(R (R Z5304 u20 20) u84 84),(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨Z2478,Z6455,Z2478,Z2478⟩⟩,⟨⟨Z174,Z3455,(R Z7249 u82 82),Z174⟩,⟨(R u79 Z788 79),(R (R Z4751 u20 20) u84 84),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u108 Z1852 108),Z5683,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R Z2668 u36 36),(R Z6640 u104 104),(R Z2668 u36 36),(R Z2668 u36 36)⟩⟩,⟨⟨(R u79 Z340 79),Z3672,Z7574,(R u79 Z340 79)⟩,⟨(R u88 Z1218 88),(R Z4947 u86 86),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R Z2051 u36 36),Z6007,(R Z2051 u36 36),(R Z2051 u36 36)⟩,⟨(R u118 (R u88 Z2889 88) 118),Z6829,(R u118 (R u88 Z2889 88) 118),(R u118 (R u88 Z2889 88) 118)⟩⟩,⟨⟨(R u15 Z519 15),Z3858,(R Z7799 u104 104),(R u15 Z519 15)⟩,⟨Z1367,(R (R (R Z5196 u20 20) u84 84) u86 86),Z1367,Z1367⟩,⟨(R u108 Z2293 108),(R Z6169 u82 82),(R u108 Z2293 108),(R u108 Z2293 108)⟩,⟨Z3084,Z6979,Z3084,Z3084⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u63 Z3269 63),Z7139,(R u65 Z28 65)⟩,⟨Z706,(R (R Z4236 u20 20) u84 84),Z706,Z706⟩,⟨(R u96 (R u88 Z1646 88) 96),(R (R Z5331 u86 86) u102 102),(R u96 (R u88 Z1646 88) 96),(R u96 (R u88 Z1646 88) 96)⟩,⟨(R u49 Z2524 49),Z6503,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u1 Z211 1),Z3500,(R Z7280 u82 82),(R u1 Z211 1)⟩,⟨(R Z886 u20 20),(R Z4785 u86 86),(R Z886 u20 20),(R Z886 u20 20)⟩,⟨Z1896,(R Z5791 u102 102),Z1896,Z1896⟩,⟨(R u49 Z2712 49),Z6708,(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨(R Z379 u24 24),Z3704,Z7635,(R Z379 u24 24)⟩,⟨Z1285,Z5035,Z1285,Z1285⟩,⟨Z2135,Z6052,Z2135,Z2135⟩,⟨(R u113 Z2953 113),Z6870,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z567,Z3884,Z567,Z567⟩,⟨Z1397,(R (R Z5219 u20 20) u84 84),Z1397,Z1397⟩,⟨Z2339,(R Z6219 u82 82),Z2339,Z2339⟩,⟨(R u108 Z3114 108),(R Z7009 u104 104),(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3321,(R Z7177 u82 82),(R u65 Z62 65)⟩,⟨Z723,(R Z4332 u36 36),Z723,Z723⟩,⟨(R (R Z1734 u36 36) u42 42),(R Z5404 u86 86),(R (R Z1734 u36 36) u42 42),(R (R Z1734 u36 36) u42 42)⟩,⟨(R u113 Z2540 113),(R Z6543 u104 104),(R u113 Z2540 113),(R u113 Z2540 113)⟩⟩,⟨⟨Z256,Z3564,Z7340,Z256⟩,⟨Z969,(R Z4864 u36 36),Z969,Z969⟩,⟨Z1937,Z5858,Z1937,Z1937⟩,⟨(R u118 Z2790 118),Z6740,(R u118 Z2790 118),(R u118 Z2790 118)⟩⟩,⟨⟨(R u65 Z437 65),Z3749,Z7663,(R u65 Z437 65)⟩,⟨Z1301,(R (R Z5068 u20 20) u84 84),Z1301,Z1301⟩,⟨(R u106 Z2180 106),Z6091,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u106 Z2994 106),(R Z6906 u82 82),(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨Z602,(R Z4014 u102 102),Z602,Z602⟩,⟨Z1456,(R (R Z5242 u20 20) u84 84),Z1456,Z1456⟩,⟨Z2368,Z6272,Z2368,Z2368⟩,⟨(R u127 Z3164 127),(R Z7042 u82 82),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3392,(R (R Z7220 u82 82) u104 104),(R u65 Z115 65)⟩,⟨(R u79 Z747 79),(R Z4580 u36 36),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1791,(R Z5543 u36 36),Z1791,Z1791⟩,⟨(R u49 Z2597 49),Z6592,(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z3635,Z7430,(R (R Z297 u86 86) u102 102)⟩,⟨(R (R Z1098 u24 24) u54 54),Z4920,(R (R Z1098 u24 24) u54 54),(R (R Z1098 u24 24) u54 54)⟩,⟨Z2019,Z5959,Z2019,Z2019⟩,⟨(R u127 Z2840 127),(R Z6763 u82 82),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R Z483 u42 42),Z3799,Z7719,(R Z483 u42 42)⟩,⟨Z1324,(R Z5152 u36 36),Z1324,Z1324⟩,⟨Z2241,Z6132,Z2241,Z2241⟩,⟨(R u63 Z3037 63),Z6935,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z647 79),Z4098,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z1497 u95 95),(R (R (R Z5274 u20 20) u36 36) u84 84),(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨(R Z2398 u102 102),Z6347,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u118 Z3212 118),(R Z7075 u104 104),(R u118 Z3212 118),(R u118 Z3212 118)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u127 Z3250 127),Z7119,(R u1 Z12 1)⟩,⟨Z689,(R (R Z4200 u20 20) u84 84),Z689,Z689⟩,⟨Z1533,(R (R Z5308 u20 20) u84 84),Z1533,Z1533⟩,⟨(R Z2504 u104 104),Z6464,(R Z2504 u104 104),(R Z2504 u104 104)⟩⟩,⟨⟨(R Z188 u84 84),Z3462,(R Z7254 u82 82),(R Z188 u84 84)⟩,⟨(R u79 Z793 79),(R (R (R Z4768 u20 20) u84 84) u86 86),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u108 Z1859 108),(R (R Z5756 u36 36) u102 102),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R (R Z2672 u20 20) u36 36),(R Z6652 u104 104),(R (R Z2672 u20 20) u36 36),(R (R Z2672 u20 20) u36 36)⟩⟩,⟨⟨(R u79 Z346 79),Z3686,(R Z7581 u104 104),(R u79 Z346 79)⟩,⟨Z1236,(R Z4970 u102 102),Z1236,Z1236⟩,⟨(R Z2056 u36 36),Z6019,(R Z2056 u36 36),(R Z2056 u36 36)⟩,⟨Z2912,Z6835,Z2912,Z2912⟩⟩,⟨⟨(R u15 Z531 15),Z3866,(R Z7822 u104 104),(R u15 Z531 15)⟩,⟨Z1375,(R (R (R Z5202 u20 20) u84 84) u86 86),Z1375,Z1375⟩,⟨Z2303,(R Z6188 u82 82),Z2303,Z2303⟩,⟨(R Z3096 u44 44),(R Z6985 u104 104),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u127 Z3292 127),Z7151,(R u65 Z34 65)⟩,⟨Z711,(R (R Z4245 u20 20) u84 84),Z711,Z711⟩,⟨(R u96 (R Z1655 u95 95) 96),(R Z5339 u86 86),(R u96 (R Z1655 u95 95) 96),(R u96 (R Z1655 u95 95) 96)⟩,⟨(R u113 Z2528 113),Z6511,(R u113 Z2528 113),(R u113 Z2528 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3521,Z7295,(R u65 Z225 65)⟩,⟨Z917,(R Z4795 u86 86),Z917,Z917⟩,⟨(R Z1918 u102 102),(R Z5807 u102 102),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u49 Z2719 49),Z6719,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u88 Z391 88),Z3719,Z7642,(R u88 Z391 88)⟩,⟨Z1289,Z5052,Z1289,Z1289⟩,⟨(R u108 (R u106 Z2166 106) 108),Z6063,(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,⟨Z2961,Z6886,Z2961,Z2961⟩⟩,⟨⟨Z582,Z3918,Z582,Z582⟩,⟨(R Z1418 u20 20),(R (R Z5223 u20 20) u84 84),(R Z1418 u20 20),(R Z1418 u20 20)⟩,⟨Z2345,(R Z6231 u82 82),Z2345,Z2345⟩,⟨Z3124,(R Z7019 u104 104),Z3124,Z3124⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3327,(R Z7182 u82 82),(R u65 Z68 65)⟩,⟨(R u15 Z730 15),(R Z4388 u102 102),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u106 Z1752 106),(R Z5417 u86 86),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u49 Z2545 49),Z6555,(R u49 Z2545 49),(R u49 Z2545 49)⟩⟩,⟨⟨Z267,Z3579,Z7349,Z267⟩,⟨Z1046,Z4878,Z1046,Z1046⟩,⟨(R Z1950 u54 54),Z5865,(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨(R u118 (R (R Z2803 u86 86) u102 102) 118),Z6747,(R u118 (R (R Z2803 u86 86) u102 102) 118),(R u118 (R (R Z2803 u86 86) u102 102) 118)⟩⟩,⟨⟨(R u65 Z447 65),Z3760,(R Z7670 u104 104),(R u65 Z447 65)⟩,⟨Z1305,(R (R Z5072 u20 20) u84 84),Z1305,Z1305⟩,⟨Z2203,(R Z6103 u82 82),Z2203,Z2203⟩,⟨(R u106 Z3003 106),(R Z6911 u82 82),(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨(R u108 Z606 108),Z4028,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨Z1471,(R (R Z5246 u20 20) u84 84),Z1471,Z1471⟩,⟨Z2372,Z6292,Z2372,Z2372⟩,⟨Z3177,(R Z7049 u82 82),Z3177,Z3177⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3399,(R Z7227 u82 82),(R u65 Z126 65)⟩,⟨(R u79 Z753 79),(R Z4608 u102 102),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1799,(R Z5550 u36 36),Z1799,Z1799⟩,⟨(R u113 Z2621 113),(R Z6604 u104 104),(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨(R u15 Z302 15),Z3642,(R Z7437 u104 104),(R u15 Z302 15)⟩,⟨Z1141,(R (R Z4924 u20 20) u84 84),Z1141,Z1141⟩,⟨(R Z2028 u104 104),Z5968,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u127 Z2849 127),Z6782,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u106 Z489 106),Z3826,(R Z7734 u104 104),(R u106 Z489 106)⟩,⟨Z1333,(R Z5161 u102 102),Z1333,Z1333⟩,⟨(R u108 (R u106 Z2272 106) 108),Z6140,(R u108 (R u106 Z2272 106) 108),(R u108 (R u106 Z2272 106) 108)⟩,⟨(R u127 Z3051 127),Z6942,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4122 u20 20) u84 84),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1506,(R (R (R Z5279 u20 20) u84 84) u102 102),Z1506,Z1506⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6412,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u118 Z3220 118),Z7096,(R u118 Z3220 118),(R u118 Z3220 118)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u127 Z3255 127),Z7124,(R u65 Z20 65)⟩,⟨Z693,(R (R Z4208 u20 20) u84 84),Z693,Z693⟩,⟨(R u96 Z1542 96),(R (R Z5312 u20 20) u84 84),(R u96 Z1542 96),(R u96 Z1542 96)⟩,⟨(R u49 Z2512 49),Z6480,(R u49 Z2512 49),(R u49 Z2512 49)⟩⟩,⟨⟨(R Z192 u84 84),Z3467,(R Z7264 u82 82),(R Z192 u84 84)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R Z4772 u20 20) u84 84),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1871,(R Z5763 u36 36),Z1871,Z1871⟩,⟨Z2684,Z6664,Z2684,Z2684⟩⟩,⟨⟨Z357,Z3691,Z7596,Z357⟩,⟨Z1260,Z4978,Z1260,Z1260⟩,⟨Z2102,Z6028,Z2102,Z2102⟩,⟨(R u49 Z2929 49),Z6848,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u79 Z545 79),Z3875,Z7837,(R u79 Z545 79)⟩,⟨Z1383,(R (R (R Z5206 u20 20) u84 84) u86 86),Z1383,Z1383⟩,⟨Z2318,(R Z6199 u82 82),Z2318,Z2318⟩,⟨(R u108 Z3105 108),Z6991,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u127 (R u96 Z3297 96) 127),(R Z7157 u104 104),(R u1 Z38 1)⟩,⟨Z715,(R (R Z4276 u36 36) u86 86),Z715,Z715⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5377 u36 36) u86 86),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2532 113),Z6524,(R u113 Z2532 113),(R u113 Z2532 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3533,Z7320,(R u65 Z233 65)⟩,⟨(R Z941 u20 20),(R Z4816 u36 36),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1923,(R Z5813 u102 102),Z1923,Z1923⟩,⟨(R u118 (R u113 Z2732 113) 118),Z6725,(R u118 (R u113 Z2732 113) 118),(R u118 (R u113 Z2732 113) 118)⟩⟩,⟨⟨Z406,Z3733,Z7648,Z406⟩,⟨Z1293,(R (R Z5058 u20 20) u84 84),Z1293,Z1293⟩,⟨(R u106 Z2171 106),Z6072,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z2978,(R Z6894 u104 104),Z2978,Z2978⟩⟩,⟨⟨(R Z589 u44 44),(R (R Z3982 u20 20) u84 84),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u96 Z1427 96),(R (R Z5230 u20 20) u84 84),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨Z2351,Z6248,Z2351,Z2351⟩,⟨(R u63 Z3138 63),Z7026,(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3352,(R Z7190 u82 82),(R u1 Z89 1)⟩,⟨(R u15 Z737 15),(R Z4432 u36 36),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1765,Z5484,Z1765,Z1765⟩,⟨(R u118 (R u113 Z2568 113) 118),Z6567,(R u118 (R u113 Z2568 113) 118),(R u118 (R u113 Z2568 113) 118)⟩⟩,⟨⟨Z271,Z3595,(R Z7370 u104 104),Z271⟩,⟨(R Z1071 u86 86),(R (R Z4904 u20 20) u84 84),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z1984,Z5914,Z1984,Z1984⟩,⟨(R u63 Z2808 63),(R Z6752 u82 82),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨Z459,Z3764,Z7689,Z459⟩,⟨Z1311,(R Z5083 u86 86),Z1311,Z1311⟩,⟨(R Z2212 u44 44),Z6112,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u106 Z3008 106),Z6917,(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R u108 Z611 108),(R Z4058 u86 86),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1481,(R (R Z5254 u20 20) u84 84),Z1481,Z1481⟩,⟨Z2378,Z6316,Z2378,Z2378⟩,⟨Z3196,Z7057,Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3420,(R (R Z7231 u82 82) u104 104),(R u65 Z130 65)⟩,⟨(R u15 Z760 15),Z4678,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1812,Z5560,Z1812,Z1812⟩,⟨(R u113 Z2632 113),Z6616,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u15 Z315 15),Z3649,(R Z7470 u104 104),(R u15 Z315 15)⟩,⟨(R u88 Z1158 88),(R (R Z4929 u20 20) u84 84),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2034,Z5991,Z2034,Z2034⟩,⟨Z2859,Z6790,Z2859,Z2859⟩⟩,⟨⟨(R u106 Z500 106),Z3831,(R Z7750 u104 104),(R u106 Z500 106)⟩,⟨(R Z1338 u82 82),Z5183,(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨(R u108 (R u106 Z2279 106) 108),Z6148,(R u108 (R u106 Z2279 106) 108),(R u108 (R u106 Z2279 106) 108)⟩,⟨(R u127 Z3062 127),Z6970,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z671,Z4136,Z671,Z671⟩,⟨Z1510,(R (R (R Z5283 u20 20) u84 84) u102 102),Z1510,Z1510⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6428,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3232 63),Z7104,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u127 (R Z3263 u95 95) 127),(R Z7130 u104 104),(R u65 Z24 65)⟩,⟨Z697,(R (R Z4230 u20 20) u84 84),Z697,Z697⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5323 u86 86),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2517 49),Z6495,(R u49 Z2517 49),(R u49 Z2517 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3493,(R (R Z7274 u82 82) u104 104),(R u1 Z200 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R Z4780 u20 20) u84 84),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1885,(R Z5775 u36 36),Z1885,Z1885⟩,⟨(R Z2697 u84 84),Z6692,(R Z2697 u84 84),(R Z2697 u84 84)⟩⟩,⟨⟨(R Z374 u24 24),Z3697,(R Z7617 u104 104),(R Z374 u24 24)⟩,⟨Z1265,(R Z5024 u102 102),Z1265,Z1265⟩,⟨(R Z2108 u42 42),(R Z6036 u82 82),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u113 Z2943 113),(R Z6863 u104 104),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u79 Z556 79),Z3880,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R Z1390 u95 95),(R (R (R Z5212 u20 20) u36 36) u84 84),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨Z2329,(R (R Z6207 u82 82) u104 104),Z2329,Z2329⟩,⟨Z3110,Z6998,Z3110,Z3110⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3317,Z7169,(R u1 Z42 1)⟩,⟨Z719,(R Z4300 u86 86),Z719,Z719⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5386 u86 86) u102 102),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2536 113),Z6536,(R u113 Z2536 113),(R u113 Z2536 113)⟩⟩,⟨⟨Z244,Z3553,Z7333,Z244⟩,⟨(R Z964 u84 84),Z4832,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1929,Z5832,Z1929,Z1929⟩,⟨(R u113 Z2743 113),Z6735,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u1 Z421 1),Z3741,Z7657,(R u1 Z421 1)⟩,⟨Z1297,(R (R (R Z5063 u20 20) u36 36) u84 84),Z1297,Z1297⟩,⟨(R u108 (R u106 Z2175 106) 108),Z6080,(R u108 (R u106 Z2175 106) 108),(R u108 (R u106 Z2175 106) 108)⟩,⟨(R Z2989 u42 42),(R Z6901 u82 82),(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨Z594,Z4000,Z594,Z594⟩,⟨(R Z1444 u84 84),(R (R Z5234 u20 20) u84 84),(R Z1444 u84 84),(R Z1444 u84 84)⟩,⟨Z2358,Z6260,Z2358,Z2358⟩,⟨(R u127 Z3153 127),(R Z7037 u82 82),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3359,(R Z7201 u82 82),(R u1 Z100 1)⟩,⟨(R u79 Z742 79),(R Z4568 u36 36),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1786 u36 36),Z5524,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u118 (R u113 Z2573 113) 118),(R Z6576 u104 104),(R u118 (R u113 Z2573 113) 118),(R u118 (R u113 Z2573 113) 118)⟩⟩,⟨⟨Z284,Z3613,Z7423,Z284⟩,⟨Z1081,(R Z4912 u102 102),Z1081,Z1081⟩,⟨Z2002,Z5938,Z2002,Z2002⟩,⟨(R u63 Z2820 63),(R (R Z6757 u82 82) u104 104),(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨Z470,Z3773,Z7708,Z470⟩,⟨Z1317,Z5110,Z1317,Z1317⟩,⟨(R u108 Z2223 108),Z6125,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3018,(R Z6925 u104 104),Z3018,Z3018⟩⟩,⟨⟨(R u15 Z622 15),(R Z4084 u36 36),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1492,(R (R (R Z5269 u20 20) u36 36) u84 84),Z1492,Z1492⟩,⟨(R u106 Z2386 106),Z6327,(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨(R Z3201 u54 54),Z7070,(R Z3201 u54 54),(R Z3201 u54 54)⟩⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z3437,(R Z7238 u82 82),(R (R Z165 u20 20) u36 36)⟩,⟨(R u15 Z767 15),Z4733,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1817,Z5580,Z1817,Z1817⟩,⟨(R u113 Z2636 113),Z6628,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u79 Z328 79),Z3665,Z7568,(R u79 Z328 79)⟩,⟨(R u88 Z1165 88),(R (R Z4936 u20 20) u84 84),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2044,Z5999,Z2044,Z2044⟩,⟨(R (R Z2883 u24 24) u54 54),Z6819,(R (R Z2883 u24 24) u54 54),(R (R Z2883 u24 24) u54 54)⟩⟩,⟨⟨(R u106 Z505 106),Z3847,(R Z7769 u104 104),(R u106 Z505 106)⟩,⟨Z1343,Z5189,Z1343,Z1343⟩,⟨(R u108 (R u106 Z2283 106) 108),Z6159,(R u108 (R u106 Z2283 106) 108),(R u108 (R u106 Z2283 106) 108)⟩,⟨Z3073,Z6974,Z3073,Z3073⟩⟩,⟨⟨Z679,(R Z4156 u102 102),Z679,Z679⟩,⟨Z1520,(R (R Z5291 u20 20) u84 84),Z1520,Z1520⟩,⟨Z2469,Z6445,Z2469,Z2469⟩,⟨(R u63 Z3236 63),Z7109,(R u63 Z3236 63),(R u63 Z3236 63)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36273 ok36273)
