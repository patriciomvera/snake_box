import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1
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
private def s33649 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3424553) (lf 107764756545596) (lf 90117)) (node (lf 30239321546759) (lf 756690501989793808) (lf 30239321546759) (lf 30239321546759)) (node (lf 1035945575395639430) (lf 9298023796645367906344) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 9224444023324234301610) (lf 860290894329774122) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1006739467) (lf 3539287) (lf 9002857885863061717048) (lf 1006739467)) (node (lf 130304812884139) (lf 1117009263874179088) (lf 130304812884139) (lf 130304812884139)) (node (lf 46734814781461) (lf 7084369475098456277038) (lf 46734814781461) (lf 46734814781461)) (node (lf 136905641320661) (lf 1062977062656868447) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 29139004497941) (lf 4496490512) (lf 9002984000946279481426) (lf 29139004497941)) (node (lf 9076653869361651925142) (lf 864793387331960856) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16711885015) (lf 116555749425204) (lf 16711885015) (lf 16711885015)) (node (lf 2056315) (lf 8707754990291166740488) (lf 2056315) (lf 2056315))) (node (node (lf 51131384569877) (lf 13086867508) (lf 51131384569877) (lf 51131384569877)) (node (lf 68723839311925) (lf 1116978477548339228) (lf 68723839311925) (lf 68723839311925)) (node (lf 1990887) (lf 1117012562409111630) (lf 1990887) (lf 1990887)) (node (lf 2056383) (lf 7748515297854340235284) (lf 2056383) (lf 2056383)))) (node (node (node (lf 1597587) (lf 3375413) (lf 134153572876356) (lf 1597587)) (node (lf 1035927981128999046) (lf 981877083783626768) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 12175328519691862294538) (lf 1134999473396514856) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16980484269) (lf 14094426194) (lf 16980484269) (lf 16980484269))) (node (node (lf 24740152582149) (lf 3228003) (lf 8560262128882793775160) (lf 24740152582149)) (node (lf 1071961176664227982) (lf 1134992876326060056) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 134705007206611) (lf 7896071250339426730030) (lf 134705007206611) (lf 134705007206611)) (node (lf 8121147447) (lf 91268592222216) (lf 8121147447) (lf 8121147447))) (node (node (lf 116558702747794) (lf 107212852920344) (lf 116558702747794) (lf 116558702747794)) (node (lf 66524816023605) (lf 963886874261880856) (lf 66524816023605) (lf 66524816023605)) (node (lf 1810525) (lf 9298023804341949300790) (lf 1810525) (lf 1810525)) (node (lf 68727732084845) (lf 6789068428839538032652) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 121508719730829) (lf 1135014320695902262) (lf 121508719730829) (lf 121508719730829)) (node (lf 139101174472861) (lf 954848888547295260) (lf 139101174472861) (lf 139101174472861)) (node (lf 16443613413) (lf 630578720997998600) (lf 16443613413) (lf 16443613413)) (node (lf 17249018049) (lf 97867675353126) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 1220741) (lf 3506497) (lf 129756465823826) (lf 1220741)) (node (lf 15637881001) (lf 954858784151683088) (lf 15637881001) (lf 15637881001)) (node (lf 14832672909) (lf 7084369473998944649260) (lf 14832672909) (lf 14832672909)) (node (lf 1657395039200706664) (lf 882808887433527356) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 1140973579) (lf 3506545) (lf 7453376426261984362564) (lf 1140973579)) (node (lf 133053390676114) (lf 864785690750451736) (lf 133053390676114) (lf 133053390676114)) (node (lf 9003002018649834406036) (lf 1116988373153480750) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 70926621122617) (lf 134149546344456) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 48932092846101) (lf 138551552344088) (lf 48932092846101) (lf 48932092846101)) (node (lf 136352328261800) (lf 7895963154052764991516) (lf 136352328261800) (lf 136352328261800)) (node (lf 16980353243) (lf 954865383100809274) (lf 16980353243) (lf 16980353243)) (node (lf 139105067245757) (lf 6936804511016068513804) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 778255) (lf 136352529055822) (lf 778255) (lf 778255)) (node (lf 1581121) (lf 9150359772062875484200) (lf 1581121) (lf 1581121)) (node (lf 16577781959) (lf 801717705861644300) (lf 16577781959) (lf 16577781959)) (node (lf 3375377) (lf 111062083518506) (lf 3375377) (lf 3375377)))) (node (node (node (lf 13355901063) (lf 3342667) (lf 7305793456577180106802) (lf 13355901063)) (node (lf 129205167038635) (lf 864791188308672528) (lf 129205167038635) (lf 129205167038635)) (node (lf 133605361377491) (lf 9150539918246993887276) (lf 133605361377491) (lf 133605361377491)) (node (lf 16309182643) (lf 1062957271447494724) (lf 16309182643) (lf 16309182643))) (node (node (lf 3422724115) (lf 3219847) (lf 9003002007648207601732) (lf 3422724115)) (node (lf 1499191) (lf 102258474123288) (lf 1499191) (lf 1499191)) (node (lf 1108004270018969750) (lf 1116994970222805044) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 136905775325369) (lf 7305757404690416893960) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 12550643867) (lf 1116999921515298860) (lf 12550643867) (lf 12550643867)) (node (lf 9224227824150620029082) (lf 783712100559470620) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1810593) (lf 9150548936441364922432) (lf 1810593) (lf 1810593)) (node (lf 1056891) (lf 115458653700116) (lf 1056891) (lf 1056891))) (node (node (lf 4362346513) (lf 1135043458626453624) (lf 4362346513) (lf 4362346513)) (node (lf 680003) (lf 1134999473396023336) (lf 680003) (lf 680003)) (node (lf 136355080093864) (lf 9932890132) (lf 136355080093864) (lf 136355080093864)) (node (lf 3522841) (lf 115460666966066) (lf 3522841) (lf 3522841))))) (node (node (node (node (lf 155659) (lf 3195179) (lf 118759872987196) (lf 155659)) (node (lf 88858040197222780681601030) (lf 864776894657298448) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 7047159879) (lf 92366493564968) (lf 7047159879) (lf 7047159879)) (node (lf 68727060930605) (lf 945860936517435434) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 9597722763) (lf 3490139) (lf 8117450199120411656248) (lf 9597722763)) (node (lf 1062952877763674252) (lf 1135043453861691408) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 51133264076821) (lf 819750797209681966) (lf 51133264076821) (lf 51133264076821)) (node (lf 136905641205973) (lf 7231754255613330292744) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 46732801155093) (lf 107213926793232) (lf 8560280160873489334360) (lf 46732801155093)) (node (lf 35737953558581) (lf 105558351282200) (lf 35737953558581) (lf 35737953558581)) (node (lf 51133398278219) (lf 1135024762163740724) (lf 51133398278219) (lf 51133398278219)) (node (lf 8255135803) (lf 8117513223126915891208) (lf 8255135803) (lf 8255135803))) (node (node (lf 85837127663781805736280076) (lf 13087146036) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 33538661785629) (lf 7896026204447548293148) (lf 33538661785629) (lf 33538661785629)) (node (lf 1990851) (lf 963886876006727764) (lf 1990851) (lf 1990851)) (node (lf 1153058960071049406) (lf 9002893894868871446548) (lf 1153058960071049406) (lf 1153058960071049406)))) (node (node (node (lf 1409359877) (lf 3506487) (lf 120959567364166) (lf 1409359877)) (node (lf 57728185999399) (lf 783720896249823248) (lf 57728185999399) (lf 57728185999399)) (node (lf 1663173) (lf 7895990184446622285868) (lf 1663173) (lf 1663173)) (node (lf 7584211047) (lf 15570108479) (lf 7584211047) (lf 7584211047))) (node (node (lf 9887652997286160605194) (lf 3178857) (lf 8707908139066776682552) (lf 9887652997286160605194)) (node (lf 63225878454323) (lf 819747494782369816) (lf 63225878454323) (lf 63225878454323)) (node (lf 121510599237829) (lf 9298023799943902789678) (lf 121510599237829) (lf 121510599237829)) (node (lf 16712130803) (lf 8560054936911655288840) (lf 16712130803) (lf 16712130803))) (node (node (lf 1237015) (lf 4496719896) (lf 1237015) (lf 1237015)) (node (lf 35737953443865) (lf 117655261069336) (lf 35737953443865) (lf 35737953443865)) (node (lf 68725718556701) (lf 954863184077553718) (lf 68725718556701) (lf 68725718556701)) (node (lf 68727731888189) (lf 97865930522636) (lf 68727731888189) (lf 68727731888189))) (node (node (lf 8117414157133615939724) (lf 107214866874426) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1135012671898730652) (lf 8043735265026314502172) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 1876165) (lf 860290892048072712) (lf 1876165) (lf 1876165)) (node (lf 3227907) (lf 108862791794726) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1006706695) (lf 3227973) (lf 129756868477016) (lf 1006706695)) (node (lf 1400875) (lf 1116988373152940048) (lf 1400875) (lf 1400875)) (node (lf 12322920488879339946054) (lf 7084387488397454164012) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 7852679219) (lf 990895278490615868) (lf 7852679219) (lf 7852679219))) (node (node (lf 5301985295) (lf 3277173) (lf 8560181070686570725444) (lf 5301985295)) (node (lf 64325255864371) (lf 1116987273641295896) (lf 64325255864371) (lf 64325255864371)) (node (lf 1761367) (lf 864791188308672564) (lf 1761367) (lf 1761367)) (node (lf 66527500640313) (lf 7748434226463977652232) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 84628054252200188107210772) (lf 107212853329948) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 67623924949035) (lf 9297915703657241051164) (lf 67623924949035) (lf 67623924949035)) (node (lf 16980353237) (lf 954868679756595264) (lf 16980353237) (lf 16980353237)) (node (lf 141304224719037) (lf 7305793435686459179020) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 1319055) (lf 116561319690324) (lf 1319055) (lf 1319055)) (node (lf 11806492703664705601568) (lf 7822203205952626606120) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1908841) (lf 882782499154460684) (lf 1908841) (lf 1908841)) (node (lf 3490065) (lf 127554758180906) (lf 3490065) (lf 3490065)))) (node (node (node (lf 2751537157) (lf 3490127) (lf 7969939293626715226162) (lf 2751537157)) (node (lf 1053944578930204810) (lf 954865381221548048) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 8929188018558074372242) (lf 981879284283686956) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 68727597867093) (lf 945866978798223434) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 10403094675) (lf 3441021) (lf 8560199086184591867974) (lf 10403094675)) (node (lf 93694038668630720082395158) (lf 117653515960344) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 66526426882133) (lf 963875879145439284) (lf 66526426882133) (lf 66526426882133)) (node (lf 136905641238745) (lf 7305793433487435923464) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 12550627467) (lf 878304193596047406) (lf 12550627467) (lf 12550627467)) (node (lf 35738222026805) (lf 783712102304301084) (lf 35738222026805) (lf 35738222026805)) (node (lf 843877) (lf 1135012667536048192) (lf 843877) (lf 843877)) (node (lf 1007735) (lf 129752305074196) (lf 1007735) (lf 1007735))) (node (node (lf 319523) (lf 95660598820880) (lf 319523) (lf 319523)) (node (lf 1728707) (lf 9297978760649094119464) (lf 1728707) (lf 1728707)) (node (lf 8255283307) (lf 909808494965243924) (lf 8255283307) (lf 8255283307)) (node (lf 3473693) (lf 129754318340146) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 1138821) (lf 3391789) (lf 134153036005436) (lf 1138821)) (node (lf 96218610196615) (lf 774711497837576208) (lf 96218610196615) (lf 96218610196615)) (node (lf 5973254153) (lf 9150539916047970631720) (lf 5973254153) (lf 5973254153)) (node (lf 13429788191944845590572) (lf 12819300408) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 13624270987) (lf 3244381) (lf 7748524324844804292664) (lf 13624270987)) (node (lf 11142328850567594819598) (lf 85765396856856) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 64327672045637) (lf 837765193437495342) (lf 64327672045637) (lf 64327672045637)) (node (lf 1135043461982863572) (lf 6789068426640514777096) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 83418980840616371656237074) (lf 107215269134352) (lf 9003056064037875679324) (lf 83418980840616371656237074)) (node (lf 35737953558569) (lf 1116998268757737496) (lf 35737953558569) (lf 35737953558569)) (node (lf 138003407855819) (lf 1135043453861691444) (lf 138003407855819) (lf 138003407855819)) (node (lf 16980598971) (lf 8560262102494514708488) (lf 16980598971) (lf 16980598971))) (node (node (lf 103914386186389) (lf 878304194132918326) (lf 103914386186389) (lf 103914386186389)) (node (lf 106115557187757) (lf 837755300114546716) (lf 106115557187757) (lf 106115557187757)) (node (lf 7047258181) (lf 1135023662652325972) (lf 7047258181) (lf 7047258181)) (node (lf 8658067521) (lf 7969939277134040809492) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 4630683653) (lf 3440955) (lf 118760812511306) (lf 4630683653)) (node (lf 10920940896786378440712) (lf 94565516541968) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 15906463941) (lf 864785690750517292) (lf 15906463941) (lf 15906463941)) (node (lf 16040943791) (lf 15838576735) (lf 16040943791) (lf 16040943791))) (node (node (lf 10537246859) (lf 3309933) (lf 8117450201319434911804) (lf 10537246859)) (node (lf 92487031319405306755432466) (lf 954855485616750616) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 119311307415701) (lf 1135002771931119662) (lf 119311307415701) (lf 119311307415701)) (node (lf 16577880279) (lf 107761266884616) (lf 16577880279) (lf 16577880279))) (node (node (lf 12282159251) (lf 107215269134360) (lf 12282159251) (lf 12282159251)) (node (lf 106115288719529) (lf 138546787516440) (lf 106115288719529) (lf 106115288719529)) (node (lf 12839492372788973043740) (lf 1116992771199991862) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 68727329366077) (lf 108861046964236) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 270359) (lf 963877535526600768) (lf 270359) (lf 270359)) (node (lf 532543) (lf 1116978477548830748) (lf 532543) (lf 532543)) (node (lf 7986798631) (lf 1044940126038065160) (lf 7986798631) (lf 7986798631)) (node (lf 3326211) (lf 127554489745446) (lf 3326211) (lf 3326211)))) (node (node (node (lf 4765048839) (lf 3162439) (lf 134155183489116) (lf 4765048839)) (node (lf 90067113590792198824411146) (lf 105557411659792) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 50033618231379) (lf 864785693971841068) (lf 50033618231379) (lf 50033618231379)) (node (lf 16577896691) (lf 1098983325056270396) (lf 16577896691) (lf 16577896691))) (node (node (lf 18143082815497) (lf 3375481) (lf 8117513256112264724548) (lf 18143082815497)) (node (lf 33538930286613) (lf 837765192095219736) (lf 33538930286613) (lf 33538930286613)) (node (lf 103367511432038939215052822) (lf 100063074762804) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 113643491687329514818043960) (lf 6936804508817045258248) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 1269787) (lf 1116999920441557020) (lf 1269787) (lf 1269787)) (node (lf 103916399648939) (lf 6862963500321660567580) (lf 103916399648939) (lf 103916399648939)) (node (lf 16980353181) (lf 1116998268757852224) (lf 16980353181) (lf 16980353181)) (node (lf 139104664395965) (lf 91269397528596) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 1564827) (lf 117660831318102) (lf 1564827) (lf 1564827)) (node (lf 869299194305118368) (lf 837761893560385576) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 8121032745) (lf 972854491702034444) (lf 8121032745) (lf 8121032745)) (node (lf 3277077) (lf 7305793452179133595690) (lf 3277077) (lf 3277077)))) (node (node (node (lf 2751668233) (lf 3277139) (lf 8560262125584258891826) (lf 2751668233)) (node (lf 59927477723179) (lf 981890277923356688) (lf 59927477723179) (lf 59927477723179)) (node (lf 51133264076883) (lf 819750793317351470) (lf 51133264076883) (lf 51133264076883)) (node (lf 68727329169461) (lf 1062960569982378058) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 14161207443) (lf 3359103) (lf 8707836089169320017990) (lf 14161207443)) (node (lf 101717107957911) (lf 138546787024920) (lf 101717107957911) (lf 101717107957911)) (node (lf 66526426882073) (lf 1135012667535654964) (lf 66526426882073) (lf 66526426882073)) (node (lf 141303956185273) (lf 8560172030501967134728) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1286173) (lf 107214061568046) (lf 1286173) (lf 1286173)) (node (lf 33539064504365) (lf 9297942725255005323292) (lf 33539064504365) (lf 33539064504365)) (node (lf 942183) (lf 116555749425230) (lf 942183) (lf 942183)) (node (lf 909407) (lf 6936804515414115024916) (lf 909407) (lf 909407))) (node (node (lf 15369347241) (lf 105557411430416) (lf 15369347241) (lf 15369347241)) (node (lf 1026937276495052932) (lf 837761897184313384) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16040960235) (lf 1044916484390510612) (lf 16040960235) (lf 16040960235)) (node (lf 3408159) (lf 108863999754296) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1204359) (lf 3506479) (lf 118760409858116) (lf 1204359)) (node (lf 127004935774343) (lf 864783491727163408) (lf 127004935774343) (lf 127004935774343)) (node (lf 1663051) (lf 9298122875837170237480) (lf 1663051) (lf 1663051)) (node (lf 15906726061) (lf 13288128575) (lf 15906726061) (lf 15906726061))) (node (node (lf 7453250302387237781643) (lf 3318163) (lf 8560199078488010473528) (lf 7453250302387237781643)) (node (lf 131403384938639) (lf 954848888546885656) (lf 131403384938639) (lf 131403384938639)) (node (lf 119311307530437) (lf 9150422825756193669166) (lf 119311307530437) (lf 119311307530437)) (node (lf 2023543) (lf 7748299118475156291592) (lf 2023543) (lf 2023543))) (node (node (lf 117108525670547) (lf 119859854393360) (lf 117108525670547) (lf 117108525670547)) (node (lf 66524279136297) (lf 119852807864344) (lf 66524279136297) (lf 66524279136297)) (node (lf 990912328639266970) (lf 7822284278442500816950) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 16846250171) (lf 9003001974662858768392) (lf 16846250171) (lf 16846250171))) (node (node (lf 103914654638221) (lf 963877534855512118) (lf 103914654638221) (lf 103914654638221)) (node (lf 139100906021037) (lf 7896071240443822080028) (lf 139100906021037) (lf 139100906021037)) (node (lf 15906709733) (lf 9298276023513268551766) (lf 15906709733) (lf 15906709733)) (node (lf 17249050873) (lf 9002983966861419020308) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 13221568645) (lf 3375425) (lf 134153975529546) (lf 13221568645)) (node (lf 15637749927) (lf 819750793317302288) (lf 15637749927) (lf 15637749927)) (node (lf 1613965) (lf 94565516607532) (lf 1613965) (lf 1613965)) (node (lf 13577380161132323242088) (lf 882810542271004722) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 11610988677) (lf 3408241) (lf 8560181066288524214332) (lf 11610988677)) (node (lf 133603213598867) (lf 1134999473395925016) (lf 133603213598867) (lf 133603213598867)) (node (lf 134705007206549) (lf 9298113871936450363438) (lf 134705007206549) (lf 134705007206549)) (node (lf 16577650871) (lf 118756383326216) (lf 16577650871) (lf 16577650871))) (node (node (lf 14429905047) (lf 117660831105048) (lf 14429905047) (lf 14429905047)) (node (lf 105565532897448) (lf 756690502795198492) (lf 105565532897448) (lf 105565532897448)) (node (lf 16980353243) (lf 864793390553235514) (lf 16980353243) (lf 16980353243)) (node (lf 114852675792889672658288700) (lf 120955675049996) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 221199) (lf 117660831105102) (lf 221199) (lf 221199)) (node (lf 1581247) (lf 7084324435803647606824) (lf 1581247) (lf 1581247)) (node (lf 15638257863) (lf 765688908842614796) (lf 15638257863) (lf 15638257863)) (node (lf 3244301) (lf 101166478721066) (lf 3244301) (lf 3244301)))) (node (node (node (lf 13355786375) (lf 3162443) (lf 6936804531906789441586) (lf 13355786375)) (node (lf 102816082665643) (lf 119852807651344) (lf 102816082665643) (lf 102816082665643)) (node (lf 102158438020455122562727954) (lf 94565516820524) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16577880275) (lf 972885278027612228) (lf 16577880275) (lf 16577880275))) (node (node (lf 1224996691971784716) (lf 3473785) (lf 8560262135479863541828) (lf 1224996691971784716)) (node (lf 11363464596172608782356) (lf 95665028186136) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 119311441649815) (lf 102259816349748) (lf 119311441649815) (lf 119311441649815)) (node (lf 136905775554777) (lf 7969822176946659196936) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 3959644179) (lf 92364211773480) (lf 3959644179) (lf 3959644179)) (node (lf 138001394393259) (lf 7895981168451274506268) (lf 138001394393259) (lf 138001394393259)) (node (lf 778331) (lf 954868681635692608) (lf 778331) (lf 778331)) (node (lf 9445872513900345000124) (lf 103364025614356) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 2214830097) (lf 1117012567442522202) (lf 2214830097) (lf 2214830097)) (node (lf 1153027620231119008) (lf 963862685005807656) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 136355080093924) (lf 1062926485121916940) (lf 136355080093924) (lf 136355080093924)) (node (lf 3408153) (lf 103366038880306) (lf 3408153) (lf 3408153)))) (node (node (node (lf 92368171745412) (lf 3408215) (lf 7969840217733447778360) (lf 92368171745412)) (node (lf 12684992683) (lf 116553870327824) (lf 12684992683) (lf 12684992683)) (node (lf 51132995625029) (lf 95665028235310) (lf 51132995625029) (lf 51132995625029)) (node (lf 112434528969722038816768052) (lf 990910671653404760) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 7748434236364146507923) (lf 3473791) (lf 9003056051943247773766) (lf 7748434236364146507923)) (node (lf 100617327796375) (lf 963870381587218456) (lf 100617327796375) (lf 100617327796375)) (node (lf 8120901657) (lf 7516831796) (lf 8120901657) (lf 8120901657)) (node (lf 9445854497302812229816) (lf 7748524298456525225992) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 18143888187405) (lf 1135014320159031342) (lf 18143888187405) (lf 18143888187405)) (node (lf 68723570860077) (lf 85767141883932) (lf 68723570860077) (lf 68723570860077)) (node (lf 1925349) (lf 117655261069390) (lf 1925349) (lf 1925349)) (node (lf 2105583) (lf 7231970434992514236436) (lf 2105583) (lf 2105583))) (node (node (lf 15302197380) (lf 119852807421968) (lf 15302197380) (lf 15302197380)) (node (lf 127008023044231) (lf 7896071247040891846696) (lf 127008023044231) (lf 127008023044231)) (node (lf 16040943787) (lf 990883183862710310) (lf 16040943787) (lf 16040943787)) (node (lf 3522847) (lf 120958627840056) (lf 3522847) (lf 3522847)))))) (node (node (node (node (node (lf 155653) (lf 3457321) (lf 108864268189756) (lf 155653)) (node (lf 56628540153895) (lf 774704900767711248) (lf 56628540153895) (lf 56628540153895)) (node (lf 5973270597) (lf 954855485617061928) (lf 5973270597) (lf 5973270597)) (node (lf 1941613) (lf 882810541734133802) (lf 1941613) (lf 1941613))) (node (node (lf 2885787659) (lf 3211609) (lf 7305793459875714990136) (lf 2885787659)) (node (lf 12684992653) (lf 1135023662652096528) (lf 12684992653) (lf 12684992653)) (node (lf 64327135158293) (lf 7822239238048180518958) (lf 64327135158293) (lf 64327135158293)) (node (lf 139104664576213) (lf 1099005860212703295) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 46731190542357) (lf 13086425104) (lf 8560280157574954451026) (lf 46731190542357)) (node (lf 9076653869361651826838) (lf 954865381221548056) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16711885013) (lf 1117009263874179124) (lf 16711885013) (lf 16711885013)) (node (lf 8389615731) (lf 9002902895471056437256) (lf 8389615731) (lf 8389615731))) (node (node (lf 51131384569869) (lf 116561319460916) (lf 51131384569869) (lf 51131384569869)) (node (lf 35738221912093) (lf 1134992876326256668) (lf 35738221912093) (lf 35738221912093)) (node (lf 1892547) (lf 1135026961187029070) (lf 1892547) (lf 1892547)) (node (lf 2023663) (lf 7969876226739257507860) (lf 2023663) (lf 2023663)))) (node (node (node (lf 873778601320824964) (lf 3424565) (lf 111063962566726) (lf 873778601320824964)) (node (lf 1035927981531652230) (lf 92366493253648) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 99740291233317385788735498) (lf 9298275998224501112872) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1135037413930598572) (lf 14497079384) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 24740957921293) (lf 3260771) (lf 8707836081472738623544) (lf 24740957921293)) (node (lf 1466419) (lf 774711497837576216) (lf 1466419) (lf 1466419)) (node (lf 134704470319301) (lf 8043645202929371578414) (lf 134704470319301) (lf 134704470319301)) (node (lf 7986896951) (lf 93467615510536) (lf 7986896951) (lf 7986896951))) (node (node (lf 116558232961156) (lf 107213926793240) (lf 116558232961156) (lf 116558232961156)) (node (lf 31339638497305) (lf 116555749425176) (lf 31339638497305) (lf 31339638497305)) (node (lf 68725718605909) (lf 954863182198456374) (lf 68725718605909) (lf 68725718605909)) (node (lf 68727732084797) (lf 8559955859918876213260) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 6936696433977169445004) (lf 107214866595898) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 139100905906333) (lf 963856087936253980) (lf 139100905906333) (lf 139100905906333)) (node (lf 1941733) (lf 666607518017028104) (lf 1941733) (lf 1941733)) (node (lf 2105537) (lf 101166210285606) (lf 2105537) (lf 2105537)))) (node (node (node (lf 13221666949) (lf 3522881) (lf 134154512400466) (lf 13221666949)) (node (lf 15637749897) (lf 963865983540641808) (lf 15637749897) (lf 15637749897)) (node (lf 15906414733) (lf 7822239236948668891180) (lf 15906414733) (lf 15906414733)) (node (lf 1990771) (lf 909830485197799484) (lf 1990771) (lf 1990771))) (node (node (lf 1140973575) (lf 3539313) (lf 7748524331441874059332) (lf 1140973575)) (node (lf 1089973376620322962) (lf 954857684640038936) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 9002984002601856041108) (lf 1135002771931398190) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 66528306077785) (lf 6789203534629336137736) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 48932092846089) (lf 107212853116956) (lf 48932092846089) (lf 48932092846089)) (node (lf 1531963) (lf 8043537106642709839900) (lf 1531963) (lf 1531963)) (node (lf 14832853149) (lf 9298113878533520130106) (lf 14832853149) (lf 14832853149)) (node (lf 139105067180221) (lf 7453313345080875483148) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 86441664369572614215221262) (lf 138551552344142) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 11806208975238779568160) (lf 9297933724652820332584) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 16577781927) (lf 860288693293219852) (lf 16577781927) (lf 16577781927)) (node (lf 3408145) (lf 115460130095146) (lf 3408145) (lf 3408145)))) (node (node (node (lf 13356032135) (lf 3359055) (lf 8560172053591711318066) (lf 13356032135)) (node (lf 837765199746654346) (lf 954863182198259728) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 133605361344659) (lf 9298113870836938735660) (lf 133605361344659) (lf 133605361344659)) (node (lf 9224480056519836713138) (lf 1098986074036666436) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 5570207763) (lf 3375485) (lf 8707908145663846449220) (lf 5570207763)) (node (lf 31339772796967) (lf 105557411659800) (lf 31339772796967) (lf 31339772796967)) (node (lf 1108003719927611542) (lf 1135009369000722484) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 141303956283625) (lf 7969840191345168711688) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 14698127515) (lf 1135014320024813612) (lf 14698127515) (lf 14698127515)) (node (lf 9224227824150619963546) (lf 6715398554930970476572) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 2105561) (lf 9298122889031309770816) (lf 2105561) (lf 2105561)) (node (lf 1056887) (lf 118757188632596) (lf 1056887) (lf 1056887))) (node (node (lf 12953329821) (lf 85763786211344) (lf 12953329821) (lf 12953329821)) (node (lf 1614019) (lf 7084369471799921393704) (lf 1614019) (lf 1614019)) (node (lf 136355080077480) (lf 846758100181942292) (lf 136355080077480) (lf 136355080077480)) (node (lf 3375389) (lf 118759201898546) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 286739) (lf 3244331) (lf 120958896275516) (lf 286739)) (node (lf 88859811120682653817520134) (lf 954848888546885648) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 5973270537) (lf 1116985074618318888) (lf 5973270537) (lf 5973270537)) (node (lf 13429788193594314408036) (lf 990885382885965866) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 10403029131) (lf 3539291) (lf 8560172056890246201400) (lf 10403029131)) (node (lf 1433647) (lf 756690501989793816) (lf 1433647) (lf 1433647)) (node (lf 64327403610181) (lf 9150404811357684154414) (lf 64327403610181) (lf 64327403610181)) (node (lf 139104664461525) (lf 7305541231908302716936) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 46732801187861) (lf 13086654480) (lf 9003002018643323879512) (lf 46732801187861)) (node (lf 31339772813353) (lf 954868679756480536) (lf 31339772813353) (lf 31339772813353)) (node (lf 104576584825608357357961242) (lf 1117012562409111604) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16980599027) (lf 8560235080896750436360) (lf 16980599027) (lf 16980599027))) (node (node (lf 85837127663780156267462668) (lf 136352529055796) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 68723570810925) (lf 9297978754052024352796) (lf 68723570810925) (lf 68723570810925)) (node (lf 1089999768121016514) (lf 9150548947436481200212) (lf 1089999768121016514) (lf 1089999768121016514)) (node (lf 2105473) (lf 7748524305053594992660) (lf 2105473) (lf 2105473)))) (node (node (node (lf 4630585349) (lf 3522871) (lf 127556637229126) (lf 4630585349)) (node (lf 57727112241161) (lf 94561490010128) (lf 57727112241161) (lf 57727112241161)) (node (lf 1810635) (lf 9150368781461153497132) (lf 1810635) (lf 1810635)) (node (lf 7584211023) (lf 15570821224) (lf 7584211023) (lf 7584211023))) (node (node (lf 9887652997285959254020) (lf 3178861) (lf 9003074058645175894072) (lf 9887652997285959254020)) (node (lf 92484965266054652776169490) (lf 837761893560287256) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 134705007239381) (lf 954858784151945262) (lf 134705007239381) (lf 134705007239381)) (node (lf 16712130791) (lf 97865662087176) (lf 16712130791) (lf 16712130791))) (node (node (lf 3691192343) (lf 13086654488) (lf 3691192343) (lf 3691192343)) (node (lf 66524816023593) (lf 1117010363385823256) (lf 66524816023593) (lf 66524816023593)) (node (lf 1567320846287716436) (lf 9150539923744552026166) (lf 1567320846287716436) (lf 1567320846287716436)) (node (lf 70926889558125) (lf 101164465455116) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 8117414155484147122316) (lf 1116999922454822970) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1135011022429847708) (lf 954848890426392604) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 1892455) (lf 882780300131205128) (lf 1892455) (lf 1892455)) (node (lf 3285391) (lf 115459861659686) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1543577607) (lf 3260741) (lf 134154915053656) (lf 1543577607)) (node (lf 32438747504683) (lf 1135002771930857488) (lf 32438747504683) (lf 32438747504683)) (node (lf 12322920488879339945998) (lf 7822257251347178405932) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 7986896947) (lf 1044940129527726140) (lf 7986896947) (lf 7986896947))) (node (node (lf 11745222795) (lf 3309941) (lf 8707755023276515573828) (lf 11745222795)) (node (lf 33538661834773) (lf 1135001672419213336) (lf 33538661834773) (lf 33538661834773)) (node (lf 48934106587207) (lf 100060793061428) (lf 48934106587207) (lf 48934106587207)) (node (lf 113643749955258445950943320) (lf 7969795155348894924808) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 84628054252196339615170568) (lf 954870333855924252) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 94905178124558541550665770) (lf 6420241642551826022428) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 14832803997) (lf 963875879145553984) (lf 14832803997) (lf 14832803997)) (node (lf 141304224653501) (lf 7969876222341210996748) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 1564833) (lf 1117009268907638868) (lf 1564833) (lf 1564833)) (node (lf 11806492703664705568800) (lf 7895990182247599030312) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 8121098345) (lf 891789698409218060) (lf 8121098345) (lf 8121098345)) (node (lf 3522833) (lf 129753781469226) (lf 3522833) (lf 3522833)))) (node (node (node (lf 22541666230281) (lf 3539279) (lf 8117513246216660074546) (lf 22541666230281)) (node (lf 1053944579064422538) (lf 1135009369000722448) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 8929206032956583854226) (lf 1116987273641852972) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 68727597867061) (lf 972888576562495562) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 12013707411) (lf 3473789) (lf 8117513257211776352326) (lf 12013707411)) (node (lf 93696104730989123407855638) (lf 119852807651352) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 48934106603545) (lf 981890277923356724) (lf 48934106603545) (lf 48934106603545)) (node (lf 136905641238713) (lf 7748515291257270468616) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 14698111115) (lf 107214061289518) (lf 14698111115) (lf 14698111115)) (node (lf 35738222026797) (lf 7822203199355556839452) (lf 35738222026797) (lf 35738222026797)) (node (lf 876645) (lf 9298276011418640646208) (lf 876645) (lf 876645)) (node (lf 1007727) (lf 134150351650836) (lf 1007727) (lf 1007727))) (node (node (lf 352291) (lf 3489857552) (lf 352291) (lf 352291)) (node (lf 1613893) (lf 7084387486198430908456) (lf 1613893) (lf 1613893)) (node (lf 7315742795) (lf 945837291984273428) (lf 7315742795) (lf 7315742795)) (node (lf 3490077) (lf 134152364916786) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1204357) (lf 3457325) (lf 108864805060676) (lf 1204357)) (node (lf 127005338443943) (lf 783718697226534928) (lf 127005338443943) (lf 127005338443943)) (node (lf 7046995977) (lf 9298113868637915480104) (lf 7046995977) (lf 7046995977)) (node (lf 13429788193594314358828) (lf 12819333180) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 11476885643) (lf 3277149) (lf 7969885253729721565240) (lf 11476885643)) (node (lf 96218744414351) (lf 819740897712504856) (lf 96218744414351) (lf 96218744414351)) (node (lf 51132995510293) (lf 7896044228741662457902) (lf 51132995510293) (lf 51132995510293)) (node (lf 1117027414004498644) (lf 6936642379230459625480) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 83418980840614172431630340) (lf 13086867472) (lf 9003074078436385194076) (lf 83418980840614172431630340)) (node (lf 35737953558553) (lf 1135012667535654936) (lf 35737953558553) (lf 35737953558553)) (node (lf 120410684874907) (lf 7084387493895012302902) (lf 120410684874907) (lf 120410684874907)) (node (lf 16846315739) (lf 8707836055084459556872) (lf 16846315739) (lf 16846315739))) (node (node (lf 103914386186381) (lf 878307492667850806) (lf 103914386186381) (lf 103914386186381)) (node (lf 106115557187741) (lf 9297996768450533867548) (lf 106115557187741) (lf 106115557187741)) (node (lf 7852630117) (lf 9298276022413756923988) (lf 7852630117) (lf 7852630117)) (node (lf 8658034801) (lf 8117513229723985657876) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 9463472261) (lf 3473723) (lf 120959835799626) (lf 9463472261)) (node (lf 1333122668064743432) (lf 1116987273641295888) (lf 1333122668064743432) (lf 1333122668064743432)) (node (lf 14832722061) (lf 94563234906156) (lf 14832722061) (lf 14832722061)) (node (lf 16040911023) (lf 16376127604) (lf 16040911023) (lf 16040911023))) (node (node (lf 11610988683) (lf 3342701) (lf 8560172059089269456956) (lf 11610988683)) (node (lf 102816619585683) (lf 963862685005709336) (lf 102816619585683) (lf 102816619585683)) (node (lf 134704738771093) (lf 7896161322331974303790) (lf 134704738771093) (lf 134704738771093)) (node (lf 16577880247) (lf 108860778528776) (lf 16577880247) (lf 16577880247))) (node (node (lf 14429642899) (lf 13086867480) (lf 14429642899) (lf 14429642899)) (node (lf 136902151184567) (lf 1135043453861691416) (lf 136902151184567) (lf 136902151184567)) (node (lf 1567320846287667228) (lf 9298276005921082507318) (lf 1567320846287667228) (lf 1567320846287667228)) (node (lf 68727329235005) (lf 111060070252556) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 270351) (lf 107215269527616) (lf 270351) (lf 270351)) (node (lf 516155) (lf 1134992876326748188) (lf 516155) (lf 516155)) (node (lf 6912794663) (lf 1062924286098661384) (lf 6912794663) (lf 6912794663)) (node (lf 3350935) (lf 129753513033766) (lf 3350935) (lf 3350935)))) (node (node (node (lf 9597689991) (lf 3375433) (lf 129757942218856) (lf 9597689991)) (node (lf 90068884478223274941366282) (lf 5234917392) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 102158438020456222141603906) (lf 9150449846254446313516) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16846332147) (lf 891820484734795844) (lf 16846332147) (lf 16846332147))) (node (node (lf 10035172900632860393480) (lf 3408249) (lf 8560235113882099269700) (lf 10035172900632860393480)) (node (lf 64325524332597) (lf 864786790262095896) (lf 64325524332597) (lf 64325524332597)) (node (lf 103367511432038389123694614) (lf 1116992771199516724) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 113643749955258445145505848) (lf 7231952413996934955016) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 1946378259) (lf 1135014318951071772) (lf 1946378259) (lf 1946378259)) (node (lf 103916399648923) (lf 7084324429206577840156) (lf 103916399648923) (lf 103916399648923)) (node (lf 16980353237) (lf 1135012667535769664) (lf 16980353237) (lf 16980353237)) (node (lf 139104127525053) (lf 93468420816916) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 1237135) (lf 1117010368419266646) (lf 1237135) (lf 1237135)) (node (lf 1153027620231151800) (lf 864783491727261736) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 108807751488355205487820840) (lf 990868890211549196) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3293461) (lf 8560172049193664806954) (lf 3293461) (lf 3293461)))) (node (node (node (lf 79790579942186610048679940) (lf 3293523) (lf 7231970454783723536440) (lf 79790579942186610048679940)) (node (lf 59926403964941) (lf 105560632983568) (lf 59926403964941) (lf 59926403964941)) (node (lf 48933972369477) (lf 864786790262145070) (lf 48933972369477) (lf 48933972369477)) (node (lf 112434676557187077582389332) (lf 972892974609006674) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 12013756563) (lf 3383707) (lf 8560280150977884684358) (lf 12013756563)) (node (lf 135802102669491) (lf 864791188308672536) (lf 135802102669491) (lf 135802102669491)) (node (lf 8120901717) (lf 116553870327860) (lf 8120901717) (lf 8120901717)) (node (lf 136904835801273) (lf 8707745983091911983112) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 15944730714125) (lf 1116988373152940067) (lf 15944730714125) (lf 15944730714125)) (node (lf 33539064504349) (lf 819740897712701468) (lf 33539064504349) (lf 33539064504349)) (node (lf 942187) (lf 1117009263874179150) (lf 942187) (lf 942187)) (node (lf 115457138689183988937637950) (lf 7231952420594004721684) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 11544100996) (lf 5234688016) (lf 11544100996) (lf 11544100996)) (node (lf 1630279) (lf 9150422822457658785832) (lf 1630279) (lf 1630279)) (node (lf 16846266603) (lf 1062930883168428052) (lf 16846266603) (lf 16846266603)) (node (lf 3440927) (lf 111063023042616) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1597575) (lf 3162419) (lf 120959433146436) (lf 1597575)) (node (lf 819750800968704134) (lf 92364211552272) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 12175328519692063694914) (lf 981877085260431400) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16980484325) (lf 13289119814) (lf 16980484325) (lf 16980484325))) (node (node (lf 1155085) (lf 3514795) (lf 8707773031077955321912) (lf 1155085)) (node (lf 855780147877691534) (lf 963856087935844376) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 134704738771155) (lf 9297996778346138517550) (lf 134704738771155) (lf 134704738771155)) (node (lf 8121147507) (lf 8117233999950018412552) (lf 8121147507) (lf 8121147507))) (node (node (lf 117108525670533) (lf 13087146000) (lf 117108525670533) (lf 117108525670533)) (node (lf 66524279136281) (lf 7516831768) (lf 66524279136281) (lf 66524279136281)) (node (lf 1126020867820241050) (lf 7896071254737473241142) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 16846119099) (lf 8707908112678497615880) (lf 16846119099) (lf 16846119099))) (node (node (lf 103914386137229) (lf 981891933365026870) (lf 103914386137229) (lf 103914386137229)) (node (lf 139100906021021) (lf 864776897878818844) (lf 139100906021021) (lf 139100906021021)) (node (lf 16443580645) (lf 1135043453861691504) (lf 16443580645) (lf 16443580645)) (node (lf 2105597) (lf 8560280123490093989908) (lf 2105597) (lf 2105597)))) (node (node (node (lf 10000375941) (lf 3408193) (lf 118761349382226) (lf 10000375941)) (node (lf 128105521160359) (lf 837765192095219728) (lf 128105521160359) (lf 128105521160359)) (node (lf 1941725) (lf 1116987273641361452) (lf 1941725) (lf 1941725)) (node (lf 1657386792662171752) (lf 909824987639660594) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 11611119757) (lf 3441009) (lf 8560262131081817030716) (lf 11611119757)) (node (lf 102266796662930) (lf 783720896249823256) (lf 102266796662930) (lf 102266796662930)) (node (lf 134704470204565) (lf 963865985285799982) (lf 134704470204565) (lf 134704470204565)) (node (lf 9150697582724241866934) (lf 120955406614536) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 31338296188949) (lf 119859854393368) (lf 31338296188949) (lf 31338296188949)) (node (lf 1116998273120780456) (lf 7084306414808068325404) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 14832853149) (lf 9298023806540972556346) (lf 14832853149) (lf 14832853149)) (node (lf 114852675792889672121417788) (lf 127552744914956) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 778267) (lf 119859854393422) (lf 778267) (lf 778267)) (node (lf 1564859) (lf 774711500119310376) (lf 1564859) (lf 1564859)) (node (lf 15638257831) (lf 9395757068) (lf 15638257831) (lf 15638257831)) (node (lf 3260685) (lf 103365502009386) (lf 3260685) (lf 3260685)))) (node (node (node (lf 11208351879) (lf 3244363) (lf 8707691962986127622194) (lf 11208351879)) (node (lf 96218878664843) (lf 7516618768) (lf 96218878664843) (lf 96218878664843)) (node (lf 120410953392339) (lf 1116987273641574444) (lf 120410953392339) (lf 120410953392339)) (node (lf 16577880243) (lf 990899676537126980) (lf 16577880243) (lf 16577880243))) (node (node (lf 1224996691971784712) (lf 3506553) (lf 8707836088069808390212) (lf 1224996691971784712)) (node (lf 11363716799950966136882) (lf 1116988373152940056) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 1108004270019068102) (lf 954865381221548084) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 136905775554745) (lf 8560117987306438590472) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 6107389979) (lf 107213926858796) (lf 6107389979) (lf 6107389979)) (node (lf 138001260109979) (lf 774704905331245084) (lf 138001260109979) (lf 138001260109979)) (node (lf 778327) (lf 9150539929242110165056) (lf 778327) (lf 778327)) (node (lf 9445872513899808129212) (lf 107762072190996) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 4362346525) (lf 1135026965952036954) (lf 4362346525) (lf 4362346525)) (node (lf 565315) (lf 981877083783725096) (lf 565315) (lf 565315)) (node (lf 1117020816129425576) (lf 1098983321835044876) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3424537) (lf 107764085456946) (lf 3424537) (lf 3424537)))) (node (node (node (lf 11275411590) (lf 3424599) (lf 8117414170323392626744) (lf 11275411590)) (node (lf 11611234445) (lf 117653516173328) (lf 11611234445) (lf 11611234445)) (node (lf 64327672045651) (lf 1116988373152989230) (lf 64327672045651) (lf 64327672045651)) (node (lf 112434676543674628493180980) (lf 1062968266563772504) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 1220629) (lf 3506559) (lf 9003056054142271029322) (lf 1220629)) (node (lf 135801968418983) (lf 100063074762776) (lf 135801968418983) (lf 135801968418983)) (node (lf 12691900403601495457816) (lf 136347495546932) (lf 12691900403601495457816) (lf 12691900403601495457816)) (node (lf 9187586568371679461560) (lf 7969885227341442498568) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 51129505521685) (lf 107214597963828) (lf 51129505521685) (lf 51129505521685)) (node (lf 68723570860061) (lf 954848888547082268) (lf 68723570860061) (lf 68723570860061)) (node (lf 1990885) (lf 1117010363385823310) (lf 1990885) (lf 1990885)) (node (lf 2105535) (lf 8117414150532183326740) (lf 2105535) (lf 2105535))) (node (node (lf 15302230148) (lf 7516389392) (lf 15302230148) (lf 15302230148)) (node (lf 126458200121538) (lf 8043645199630836695080) (lf 126458200121538) (lf 126458200121538)) (node (lf 16846250187) (lf 1062940778773078054) (lf 16846250187) (lf 16846250187)) (node (lf 3162407) (lf 127555697705016) (lf 3162407) (lf 3162407)))))) (node (node (node (node (node (lf 90119) (lf 3506473) (lf 111063291478076) (lf 90119)) (node (lf 56628540203047) (lf 783712100156669968) (lf 56628540203047) (lf 56628540203047)) (node (lf 7047012421) (lf 963862685006020648) (lf 7047012421) (lf 7047012421)) (node (lf 68727060930667) (lf 882798991828877354) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 5033271307) (lf 3359067) (lf 7748515317645549535288) (lf 5033271307)) (node (lf 15906349229) (lf 1135024762163740688) (lf 15906349229) (lf 15906349229)) (node (lf 51133264076869) (lf 7896026214343152943150) (lf 51133264076869) (lf 51133264076869)) (node (lf 139104933028069) (lf 1099008064269221996) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 29138736029701) (lf 107212852920336) (lf 9003002015344788996178) (lf 29138736029701)) (node (lf 9076653868811560468630) (lf 102262098051096) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 136354006221012) (lf 1135023662652096564) (lf 136354006221012) (lf 136354006221012)) (node (lf 8389615707) (lf 8560199052099731406856) (lf 8389615707) (lf 8389615707))) (node (node (lf 85835946946058649289785356) (lf 117660831105076) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 68723839311917) (lf 7084369465202851627036) (lf 68723839311917) (lf 68723839311917)) (node (lf 1990891) (lf 138546787516494) (lf 1990891) (lf 1990891)) (node (lf 2023615) (lf 8117450179329202356244) (lf 2023615) (lf 2023615)))) (node (node (node (lf 1089541) (lf 3359031) (lf 115462009143366) (lf 1089541)) (node (lf 1384489) (lf 1116985074618007568) (lf 1384489) (lf 1384489)) (node (lf 15772246155) (lf 6715398563727063498796) (lf 15772246155) (lf 15772246155)) (node (lf 1957999) (lf 14765514844) (lf 1957999) (lf 1957999))) (node (node (lf 9887580933094851559428) (lf 3309923) (lf 8707854095871248138296) (lf 9887580933094851559428)) (node (lf 32439284441139) (lf 783718697226534936) (lf 32439284441139) (lf 32439284441139)) (node (lf 117112149942421) (lf 864786793483468846) (lf 117112149942421) (lf 117112149942421)) (node (lf 7986798647) (lf 7231889363602151653384) (lf 7986798647) (lf 7986798647))) (node (node (lf 954848892909928580) (lf 107214061027352) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 66524279119913) (lf 1117009263874179096) (lf 66524279119913) (lf 66524279119913)) (node (lf 51133398294557) (lf 981884780365332534) (lf 51133398294557) (lf 51133398294557)) (node (lf 68727732019293) (lf 91268860657676) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 8117288054694580748428) (lf 954870335869190202) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 864795044787617948) (lf 981870486714171420) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 16443547845) (lf 9127321608) (lf 16443547845) (lf 16443547845)) (node (lf 3162371) (lf 103365233573926) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1613957) (lf 3547567) (lf 120960775323736) (lf 1613957)) (node (lf 128105521160329) (lf 981880382318559248) (lf 128105521160329) (lf 128105521160329)) (node (lf 15906611341) (lf 819749697698054188) (lf 15906611341) (lf 15906611341)) (node (lf 8255348851) (lf 972880879981101116) (lf 8255348851) (lf 8255348851))) (node (node (lf 3154255887) (lf 3178869) (lf 7969885260326791331908) (lf 3154255887)) (node (lf 33538930286643) (lf 963864884028997656) (lf 33538930286643) (lf 33538930286643)) (node (lf 9003002017000365523092) (lf 9298276001523035996206) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 66528306077753) (lf 7231925392399170682888) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 84626873552489231146975240) (lf 878301993364799516) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 33539064487979) (lf 756690506821730332) (lf 33539064487979) (lf 33539064487979)) (node (lf 139103053766813) (lf 1116994970223247418) (lf 139103053766813) (lf 139103053766813)) (node (lf 141304224719085) (lf 8117396131735627300876) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1319067) (lf 963886881576763476) (lf 1319067) (lf 1319067)) (node (lf 11806492703664705601592) (lf 6862972514117985091624) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 15503777959) (lf 846753702135431180) (lf 15503777959) (lf 15503777959)) (node (lf 3440913) (lf 118758665027626) (lf 3440913) (lf 3440913)))) (node (node (node (lf 7305658333200028598407) (lf 3440975) (lf 8117459203021131530290) (lf 7305658333200028598407)) (node (lf 1053944579064430763) (lf 1116992771199516688) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 8929206034056162730178) (lf 963864885774172204) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 2007157) (lf 990900776048754758) (lf 2007157) (lf 2007157))) (node (node (lf 5570453523) (lf 3391869) (lf 9003056050843736145988) (lf 5570453523)) (node (lf 65424767508519) (lf 5234917400) (lf 65424767508519) (lf 65424767508519)) (node (lf 1777753) (lf 105558351282228) (lf 1777753) (lf 1777753)) (node (lf 141303956283609) (lf 8560136001704948105224) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 12550627475) (lf 107214061076526) (lf 12550627475) (lf 12550627475)) (node (lf 9224227823600260169882) (lf 6862972507520915324956) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1777825) (lf 981890279399964736) (lf 1777825) (lf 1777825)) (node (lf 1056879) (lf 120956211920916) (lf 1056879) (lf 1056879))) (node (node (lf 1319069) (lf 92361661284368) (lf 1319069) (lf 1319069)) (node (lf 1630403) (lf 819747498674798632) (lf 1630403) (lf 1630403)) (node (lf 1925227) (lf 882786897200971796) (lf 1925227) (lf 1925227)) (node (lf 3391773) (lf 120958225186866) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3309867) (lf 127555966140476) (lf 77978150488493595035746308)) (node (lf 88859811120685952352403462) (lf 85769423388688) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 7047012361) (lf 1134999473396236328) (lf 7047012361) (lf 7047012361)) (node (lf 13429734148749317144620) (lf 1062942977796333610) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 11476770955) (lf 3178845) (lf 9002893914660080746552) (lf 11476770955)) (node (lf 61026049810471) (lf 774704900767711256) (lf 61026049810471) (lf 61026049810471)) (node (lf 48933972254741) (lf 9297978763947629002798) (lf 48933972254741) (lf 48933972254741)) (node (lf 9298276040563618513108) (lf 8559919828922833928200) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 83417800140907063963435012) (lf 107214597963792) (lf 9003056061838852423768) (lf 83417800140907063963435012)) (node (lf 31339772813337) (lf 963875879145439256) (lf 31339772813337) (lf 31339772813337)) (node (lf 104576584825608357357895706) (lf 136347495825460) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16980599019) (lf 9002956938666584981512) (lf 16980599019) (lf 16980599019))) (node (node (lf 85837127663781805736230924) (lf 138546787147828) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 68723570810909) (lf 7084387479601361141788) (lf 68723570810909) (lf 68723570810909)) (node (lf 7315726437) (lf 9298122900026426048596) (lf 7315726437) (lf 7315726437)) (node (lf 8658067577) (lf 8117459186528457113620) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 1409392645) (lf 3359035) (lf 129755660517446) (lf 1409392645)) (node (lf 57728185999369) (lf 864785690750451728) (lf 57728185999369) (lf 57728185999369)) (node (lf 1941707) (lf 819749693805723692) (lf 1941707) (lf 1941707)) (node (lf 7584210991) (lf 15570108511) (lf 7584210991) (lf 7584210991))) (node (node (lf 9887652997286160605188) (lf 3244397) (lf 7305793462074738245692) (lf 9887652997286160605188)) (node (lf 92487031319406406334308386) (lf 864783491727163416) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 121510599237781) (lf 95665028448302) (lf 121510599237781) (lf 121510599237781)) (node (lf 16712130775) (lf 101164197019656) (lf 16712130775) (lf 16712130775))) (node (node (lf 5838675991) (lf 107214597963800) (lf 5838675991) (lf 5838675991)) (node (lf 66524816023577) (lf 1135024762163740696) (lf 66524816023577) (lf 66524816023577)) (node (lf 1567303803656110108) (lf 9298113876334496874550) (lf 1567303803656110108) (lf 1567303803656110108)) (node (lf 70926889492573) (lf 103363488743436) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 8117414157133615890572) (lf 1135014320964337722) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1135012671898615964) (lf 9150539909450900865052) (lf 1135012671898615964) (lf 1135012671898615964)) (node (lf 7047274567) (lf 909801897895477256) (lf 7047274567) (lf 7047274567)) (node (lf 3293443) (lf 118758396592166) (lf 3293443) (lf 3293443)))) (node (node (node (lf 2617319431) (lf 3293509) (lf 127558113624156) (lf 2617319431)) (node (lf 32438613270539) (lf 100059182432272) (lf 32438613270539) (lf 32438613270539)) (node (lf 12322920488879339913230) (lf 9297996777246626889772) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 8255332435) (lf 1062954528037240892) (lf 8255332435) (lf 8255332435))) (node (node (lf 11745222791) (lf 3342709) (lf 9002902928456405270596) (lf 11745222791)) (node (lf 64325524299827) (lf 95661001654296) (lf 64325524299827) (lf 64325524299827)) (node (lf 103366625961301253300994070) (lf 954863182198259764) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 113643749955258445950943288) (lf 8117369107938839773192) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 84628054252200188107210760) (lf 963877533110681628) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 94905178124558541550665754) (lf 774704901304713244) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 2072797) (lf 981890277923471424) (lf 2072797) (lf 2072797)) (node (lf 139104664527069) (lf 8560172032700990390284) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1269911) (lf 1135023667417153620) (lf 1269911) (lf 1269911)) (node (lf 106115557171361) (lf 9297942731852075089960) (lf 106115557171361) (lf 106115557171361)) (node (lf 66528037642281) (lf 909804096918732812) (lf 66528037642281) (lf 66528037642281)) (node (lf 3178773) (lf 134151828045866) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1677860873) (lf 3162451) (lf 8560235103986494619698) (lf 1677860873)) (node (lf 1417261) (lf 105558351282192) (lf 1417261) (lf 1417261)) (node (lf 8929206034056095482002) (lf 1135001672419770412) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 66528305913909) (lf 990902975072010314) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 14161191059) (lf 3506557) (lf 8560235114981610897478) (lf 14161191059)) (node (lf 93696104730989123407757334) (lf 7516618776) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 8120901719) (lf 105560632983604) (lf 8120901719) (lf 8120901719)) (node (lf 136905641107641) (lf 7969876220142187741192) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 14698373275) (lf 954870335063883822) (lf 14698373275) (lf 14698373275)) (node (lf 35738222026781) (lf 783712104586002460) (lf 35738222026781) (lf 35738222026781)) (node (lf 942181) (lf 963886874261880910) (lf 942181) (lf 942181)) (node (lf 1007711) (lf 6789203541226405904404) (lf 1007711) (lf 1007711))) (node (node (lf 417827) (lf 100059182202896) (lf 417827) (lf 417827)) (node (lf 11953940565910645915652) (lf 837761894902612008) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7315742763) (lf 972858889748545556) (lf 7315742763) (lf 7315742763)) (node (lf 3522845) (lf 103366441533496) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1597573) (lf 3359023) (lf 111063828348996) (lf 1597573)) (node (lf 100616656707719) (lf 92362466721808) (lf 100616656707719) (lf 100616656707719)) (node (lf 7047159817) (lf 963862686750916648) (lf 7047159817) (lf 7047159817)) (node (lf 16980484331) (lf 13154902084) (lf 16980484331) (lf 16980484331))) (node (node (lf 13624369291) (lf 3293533) (lf 8560181064089500958776) (lf 13624369291)) (node (lf 131403384971431) (lf 837755296490422296) (lf 131403384971431) (lf 131403384971431)) (node (lf 64327672045589) (lf 8043618181331607306286) (lf 64327672045589) (lf 64327672045589)) (node (lf 1135041812513980628) (lf 7231790284410349322248) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 83418980840616371454885892) (lf 116561319460880) (lf 9003074085033454960744) (lf 83418980840616371454885892)) (node (lf 66524816023607) (lf 116553870327832) (lf 66524816023607) (lf 66524816023607)) (node (lf 138003407790235) (lf 7896044233139708969014) (lf 138003407790235) (lf 138003407790235)) (node (lf 16846315707) (lf 9002983960264349253640) (lf 16846315707) (lf 16846315707))) (node (node (lf 88521223348365) (lf 107214598160438) (lf 88521223348365) (lf 88521223348365)) (node (lf 139101174472891) (lf 864776895597117468) (lf 139101174472891) (lf 139101174472891)) (node (lf 7315693637) (lf 1117010363386036310) (lf 7315693637) (lf 7315693637)) (node (lf 8658034753) (lf 9002956945263654748180) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 10000343173) (lf 3506491) (lf 127556905664586) (lf 10000343173)) (node (lf 12416524455) (lf 1135001672419213328) (lf 12416524455) (lf 12416524455)) (node (lf 1810629) (lf 954857684640104492) (lf 1810629) (lf 1810629)) (node (lf 131407344877742) (lf 16375513183) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 95118293049477) (lf 3285391) (lf 9002893916859104002108) (lf 95118293049477)) (node (lf 133603213631667) (lf 92366493253656) (lf 133603213631667) (lf 133603213631667)) (node (lf 134705007206597) (lf 954858786031042606) (lf 134705007206597) (lf 134705007206597)) (node (lf 16577781975) (lf 111059801817096) (lf 16577781975) (lf 16577781975))) (node (node (lf 12282159239) (lf 116553870237720) (lf 12282159239) (lf 12282159239)) (node (lf 136901614297257) (lf 6346436651858344083484) (lf 136901614297257) (lf 136901614297257)) (node (lf 14832853205) (lf 7822284280641524072506) (lf 14832853205) (lf 14832853205)) (node (lf 68726792364093) (lf 115458116829196) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 778273) (lf 1116999922857476160) (lf 778273) (lf 778273)) (node (lf 516151) (lf 9298275991627431346204) (lf 516151) (lf 516151)) (node (lf 16040927463) (lf 666609717040283660) (lf 16040927463) (lf 16040927463)) (node (lf 3178761) (lf 134151559610406) (lf 3178761) (lf 3178761)))) (node (node (node (lf 10134560903) (lf 3457353) (lf 134155988795496) (lf 10134560903)) (node (lf 90068884532266470469812234) (lf 116553870114832) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 102157552558725185994768402) (lf 9298023798844391161900) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16443662547) (lf 909834883244310596) (lf 16443662547) (lf 16443662547))) (node (node (lf 10035172900632860393480) (lf 3424633) (lf 9002956971651933814852) (lf 10035172900632860393480)) (node (lf 64325255864341) (lf 95662746484760) (lf 64325255864341) (lf 64325255864341)) (node (lf 119311441748167) (lf 1135007169977434164) (lf 119311441748167) (lf 119311441748167)) (node (lf 113643749955257345633878072) (lf 7305739390291907379208) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 3959660571) (lf 107213658423336) (lf 3959660571) (lf 3959660571)) (node (lf 138001394393267) (lf 774704903049543708) (lf 138001394393267) (lf 138001394393267)) (node (lf 14832803997) (lf 7896161332227578953792) (lf 14832803997) (lf 14832803997)) (node (lf 9445872513900345131228) (lf 97866467393556) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 855771900466610318) (lf 1135024766928781398) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 9445602264933595545760) (lf 92364211650600) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 136904835915945) (lf 1044940126306500620) (lf 136904835915945) (lf 136904835915945)) (node (lf 3326229) (lf 8560181056392919564330) (lf 3326229) (lf 3326229)))) (node (node (node (lf 92368171745412) (lf 3342675) (lf 7305757431078695960632) (lf 92368171745412)) (node (lf 59927477723149) (lf 1116998268757737488) (lf 59927477723149) (lf 59927477723149)) (node (lf 64327403610195) (lf 95662746533934) (lf 64327403610195) (lf 64327403610195)) (node (lf 112434676557187077582389300) (lf 990907373118521426) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 14161240211) (lf 3408255) (lf 9003002008747719229510) (lf 14161240211)) (node (lf 101717107859607) (lf 100060793061400) (lf 101717107859607) (lf 101717107859607)) (node (lf 5973385241) (lf 117653516173364) (lf 5973385241) (lf 5973385241)) (node (lf 9445854497302812360920) (lf 9002893888271801679880) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 51129237069845) (lf 1116988373153112110) (lf 51129237069845) (lf 51129237069845)) (node (lf 68723570860085) (lf 837755296490618908) (lf 68723570860085) (lf 68723570860085)) (node (lf 106994141370981130044981282) (lf 1135023662652096590) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2105595) (lf 8117396136133673811988) (lf 2105595) (lf 2105595))) (node (node (lf 15302230184) (lf 116553869885456) (lf 15302230184) (lf 15302230184)) (node (lf 5839118407) (lf 864783492666884136) (lf 5839118407) (lf 5839118407)) (node (lf 15906726059) (lf 12819152934) (lf 15906726059) (lf 15906726059)) (node (lf 3473695) (lf 115461069619256) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 1204363) (lf 3227955) (lf 127556503011396) (lf 1204363)) (node (lf 1035927981531660455) (lf 954855485616750608) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 12175256455500754599946) (lf 9298140890235679752232) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 139104127590573) (lf 13557555274) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 15944059559947) (lf 3162467) (lf 8117513249515194957880) (lf 15944059559947)) (node (lf 1071961176664260774) (lf 85769423388696) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 119311307530389) (lf 864786791201767470) (lf 119311307530389) (lf 119311307530389)) (node (lf 8121147495) (lf 8559955857719852957704) (lf 8121147495) (lf 8121147495))) (node (node (lf 85771907383428) (lf 136352529055760) (lf 85771907383428) (lf 85771907383428)) (node (lf 35737953542185) (lf 136347495546904) (lf 35737953542185) (lf 35737953542185)) (node (lf 1126020867820175514) (lf 864791191529979958) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 9298289549712696230074) (lf 9003056017858387312648) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 121506572181645) (lf 107214598438966) (lf 121506572181645) (lf 121506572181645)) (node (lf 106115557073053) (lf 9150449837458353291292) (lf 106115557073053) (lf 106115557073053)) (node (lf 15638241477) (lf 1564767) (lf 15638241477) (lf 15638241477)) (node (lf 17249050817) (lf 9003001981259928535060) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 1155205) (lf 3440961) (lf 120960372670546) (lf 1155205)) (node (lf 128104447402121) (lf 864786790262095888) (lf 128104447402121) (lf 128104447402121)) (node (lf 1810573) (lf 1135001672419278892) (lf 1810573) (lf 1810573)) (node (lf 1657395039200723052) (lf 860290895269298232) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 774704907278172292) (lf 3457393) (lf 9002983988851651575868) (lf 774704907278172292)) (node (lf 133053390700723) (lf 94561490010136) (lf 133053390700723) (lf 133053390700723)) (node (lf 9003002018649834406084) (lf 9298122879135705120814) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2039929) (lf 127552476479496) (lf 2039929) (lf 2039929))) (node (node (lf 31337759285257) (lf 13087146008) (lf 31337759285257) (lf 31337759285257)) (node (lf 136352328261814) (lf 756690504540028956) (lf 136352328261814) (lf 136352328261814)) (node (lf 139103053766869) (lf 954865381221711930) (lf 139103053766869) (lf 139103053766869)) (node (lf 139105067245805) (lf 129751768203276) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 188431) (lf 13087146062) (lf 188431) (lf 188431)) (node (lf 1564855) (lf 7895981175048344272936) (lf 1564855) (lf 1564855)) (node (lf 16040911047) (lf 12818939916) (lf 16040911047) (lf 16040911047)) (node (lf 3293453) (lf 107763548586026) (lf 3293453) (lf 3293453)))) (node (node (node (lf 13355835527) (lf 3260747) (lf 9002839868166017318962) (lf 13355835527)) (node (lf 129204361732267) (lf 136347495333904) (lf 129204361732267) (lf 129204361732267)) (node (lf 133605092925651) (lf 7896161321232462676012) (lf 133605092925651) (lf 133605092925651)) (node (lf 16846315731) (lf 1044942872669577284) (lf 16846315731) (lf 16846315731))) (node (node (lf 1224996691971768328) (lf 3539321) (lf 9002983993249698086980) (lf 1224996691971768328)) (node (lf 93091568025198314593337364) (lf 1135002771930857496) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 972895731106496662) (lf 963872580610506804) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 136905775456473) (lf 9002839845076273135624) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 10537361555) (lf 954870334929666092) (lf 10537361555) (lf 10537361555)) (node (lf 7010609527555859234970) (lf 9150359765465805717532) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 778319) (lf 9298113881832055013440) (lf 778319) (lf 778319)) (node (lf 9335178535360133824700) (lf 108861583835156) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 2214797329) (lf 136352529055856) (lf 2214797329) (lf 2214797329)) (node (lf 581699) (lf 92366493351976) (lf 581699) (lf 581699)) (node (lf 128108541542568) (lf 747678908379611156) (lf 128108541542568) (lf 128108541542568)) (node (lf 3473689) (lf 108863597101106) (lf 3473689) (lf 3473689)))) (node (node (node (lf 11275411588) (lf 3473751) (lf 8560136028093227171896) (lf 11275411588)) (node (lf 15906218155) (lf 119852807864336) (lf 15906218155) (lf 15906218155)) (node (lf 51132995624981) (lf 1135002771930906670) (lf 51132995624981) (lf 51132995624981)) (node (lf 112434676557187076642734132) (lf 1044956066809110620) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 46730922074131) (lf 3539327) (lf 8117540285406610391122) (lf 46730922074131)) (node (lf 7010591510958326464662) (lf 1116992771199516696) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14564384981) (lf 138546787237940) (lf 14564384981) (lf 14564384981)) (node (lf 9445854497302006923448) (lf 8117459179931387346952) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 33537050976269) (lf 107214866432052) (lf 33537050976269) (lf 33537050976269)) (node (lf 35738221977645) (lf 963856087936040988) (lf 35738221977645) (lf 35738221977645)) (node (lf 1876163) (lf 1135024762163740750) (lf 1876163) (lf 1876163)) (node (lf 2056439) (lf 9002857866071852417044) (lf 2056439) (lf 2056439))) (node (node (lf 1368103) (lf 136347495104528) (lf 1368103) (lf 1368103)) (node (lf 117661100425350) (lf 864783494948585512) (lf 117661100425350) (lf 117661100425350)) (node (lf 16846250155) (lf 12819185706) (lf 16846250155) (lf 16846250155)) (node (lf 3211559) (lf 129754720993336) (lf 3211559) (lf 3211559)))))) (node (node (node (node (node (lf 155655) (lf 3162411) (lf 115461338054716) (lf 155655)) (node (lf 56628540137479) (lf 85765396856848) (lf 56628540137479) (lf 56628540137479)) (node (lf 4765294601) (lf 981877083783938088) (lf 4765294601) (lf 4765294601)) (node (lf 68727060930661) (lf 909820589593149482) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 5033517067) (lf 3391835) (lf 7969876246530466807864) (lf 5033517067)) (node (lf 15906218125) (lf 138546787516432) (lf 15906218125) (lf 15906218125)) (node (lf 64327672078421) (lf 8043600166933097791534) (lf 64327672078421) (lf 64327672078421)) (node (lf 139104933028053) (lf 76974940848136) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 46730922074117) (lf 107213658325008) (lf 9003056058540317540434) (lf 46730922074117)) (node (lf 1515577) (lf 1135009369000722456) (lf 1515577) (lf 1515577)) (node (lf 1794139) (lf 117655261069364) (lf 1794139) (lf 1794139)) (node (lf 8389615675) (lf 7969939270536971042824) (lf 8389615675) (lf 8389615675))) (node (node (lf 85837127663781805736280084) (lf 119859854393396) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 68723839311901) (lf 7822239228152575868956) (lf 68723839311901) (lf 68723839311901)) (node (lf 1925315) (lf 1135043453861691470) (lf 1925315) (lf 1925315)) (node (lf 1958079) (lf 8560172037099036901396) (lf 1958079) (lf 1958079)))) (node (node (node (lf 872488965) (lf 3424567) (lf 118760544075846) (lf 872488965)) (node (lf 31338833174537) (lf 1134999473395925008) (lf 31338833174537) (lf 31338833174537)) (node (lf 1053962173196812426) (lf 6862972516317008347180) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 7584211051) (lf 14764728412) (lf 7584211051) (lf 7584211051))) (node (node (lf 9887652990688889487364) (lf 3342691) (lf 9003002001051137835064) (lf 9887652990688889487364)) (node (lf 32439150206995) (lf 92362466721816) (lf 32439150206995) (lf 32439150206995)) (node (lf 134704470319253) (lf 9150449847353957941294) (lf 134704470319253) (lf 134704470319253)) (node (lf 7986667575) (lf 7305676339897124077576) (lf 7986667575) (lf 7986667575))) (node (node (lf 116558702747780) (lf 3489947672) (lf 116558702747780) (lf 116558702747780)) (node (lf 66524279119897) (lf 1135023662652096536) (lf 66524279119897) (lf 66524279119897)) (node (lf 68725718605853) (lf 1116992771199713334) (lf 68725718605853) (lf 68725718605853)) (node (lf 68727732019261) (lf 93467883945996) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 8117414157133615939732) (lf 981891933633462330) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1135012671898730668) (lf 1134992876326469660) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 2007269) (lf 12818907144) (lf 2007269) (lf 2007269)) (node (lf 3187075) (lf 107763280150566) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1105927) (lf 3178821) (lf 127557845188696) (lf 1105927)) (node (lf 1044936279962468488) (lf 95665028186128) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 1062970471896088716) (lf 9297978762848117375020) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 7852679251) (lf 990896933999181884) (lf 7852679251) (lf 7852679251))) (node (node (lf 5301739535) (lf 3228021) (lf 8117459212916736180292) (lf 5301739535)) (node (lf 31339638579221) (lf 94565516541976) (lf 31339638579221) (lf 31339638579221)) (node (lf 9003002018649834291348) (lf 837769590141796404) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 66528305946681) (lf 7305712368694143107080) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 84628054144109948558278664) (lf 878304192388087836) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 32439015923739) (lf 9150341751067296202780) (lf 32439015923739) (lf 32439015923739)) (node (lf 1810645) (lf 1135009369001164858) (lf 1810645) (lf 1810645)) (node (lf 141304224719069) (lf 8707691942095406694412) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1319063) (lf 981901280086278228) (lf 1319063) (lf 1319063)) (node (lf 96718788228421268288241696) (lf 783718699374067752) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 9076870068535266164902) (lf 882810539720867852) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3457297) (lf 120957688315946) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1122313) (lf 3457359) (lf 8560181060790966075442) (lf 1122313)) (node (lf 1053937981860438154) (lf 1135007169977434128) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 8043744303020015894674) (lf 9150548925446248644652) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 68727329415221) (lf 1062958370959122502) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 10134659219) (lf 3416479) (lf 9003074065242245660740) (lf 10134659219)) (node (lf 65424633258023) (lf 116553870114840) (lf 65424633258023) (lf 65424633258023)) (node (lf 5973401685) (lf 954868679756480564) (lf 5973401685) (lf 5973401685)) (node (lf 141303956283577) (lf 9002857859474782650376) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 14698111123) (lf 878301994572759086) (lf 14698111123) (lf 14698111123)) (node (lf 1548349) (lf 7084333436405832597532) (lf 1548349) (lf 1548349)) (node (lf 140752254075040) (lf 1116998268758130752) (lf 140752254075040) (lf 140752254075040)) (node (lf 1056863) (lf 127553281785876) (lf 1056863) (lf 1056863))) (node (node (lf 1581217) (lf 94560952975376) (lf 1581217) (lf 1581217)) (node (lf 1663171) (lf 9150404808059149271080) (lf 1663171) (lf 1663171)) (node (lf 7449976939) (lf 891794096455729172) (lf 7449976939) (lf 7449976939)) (node (lf 3440925) (lf 127555295051826) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 1106053) (lf 3326251) (lf 129754989428796) (lf 1106053)) (node (lf 100617059377319) (lf 1134992876326060048) (lf 100617059377319) (lf 100617059377319)) (node (lf 7047159877) (lf 954855487496159272) (lf 7047159877) (lf 7047159877)) (node (lf 13429788193594314407980) (lf 12819251250) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 11476787339) (lf 3195229) (lf 7453376419664914595896) (lf 11476787339)) (node (lf 11142328850567594852366) (lf 783712100156669976) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 64327403610133) (lf 7084387489496965791790) (lf 64327403610133) (lf 64327403610133)) (node (lf 1135043461982863588) (lf 81372987424776) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 83418980732527781374738436) (lf 107214866432016) (lf 9003074076237361938520) (lf 83418980732527781374738436)) (node (lf 66524279136309) (lf 105560632983576) (lf 66524279136309) (lf 66524279136309)) (node (lf 138003542139091) (lf 138546787516468) (lf 138003542139091) (lf 138003542139091)) (node (lf 16980599003) (lf 8117540244724680163336) (lf 16980599003) (lf 16980599003))) (node (node (lf 86322065875085) (lf 138551552344116) (lf 86322065875085) (lf 86322065875085)) (node (lf 68723570745373) (lf 7822257242551085383708) (lf 68723570745373) (lf 68723570745373)) (node (lf 7852597349) (lf 1117009263874408532) (lf 7852597349) (lf 7852597349)) (node (lf 8658067569) (lf 8560181044298291658772) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 4630618117) (lf 3391803) (lf 134153707094086) (lf 4630618117)) (node (lf 1333122668064743462) (lf 954857684640038928) (lf 1333122668064743462) (lf 1333122668064743462)) (node (lf 1663117) (lf 837764092583641132) (lf 1663117) (lf 1663117)) (node (lf 7449731119) (lf 15839256684) (lf 7449731119) (lf 7449731119))) (node (node (lf 95118293049483) (lf 3260781) (lf 7969876248729490063420) (lf 95118293049483)) (node (lf 92487031301390908245950482) (lf 92364211552280) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 134704738771141) (lf 1116988373153202222) (lf 134704738771141) (lf 134704738771141)) (node (lf 16712130743) (lf 103363220307976) (lf 16712130743) (lf 16712130743))) (node (node (lf 5838921751) (lf 107214866432024) (lf 5838921751) (lf 5838921751)) (node (lf 66524279021593) (lf 136347495825432) (lf 66524279021593) (lf 66524279021593)) (node (lf 1567320846287716380) (lf 963870383332311094) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 68727329366109) (lf 107761535320076) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 270363) (lf 107215269249088) (lf 270363) (lf 270363)) (node (lf 1564735) (lf 9298113862040845713436) (lf 1564735) (lf 1564735)) (node (lf 7047274535) (lf 990866691188293640) (lf 7047274535) (lf 7047274535)) (node (lf 3318163) (lf 120957419880486) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4764803079) (lf 3342661) (lf 129757136912476) (lf 4764803079)) (node (lf 58827831877675) (lf 102258474123280) (lf 58827831877675) (lf 58827831877675)) (node (lf 1728595) (lf 7822284272944942678060) (lf 1728595) (lf 1728595)) (node (lf 7718199347) (lf 1062952873400983612) (lf 7718199347) (lf 7718199347))) (node (node (lf 95667109314694) (lf 3252619) (lf 7969939303522319876164) (lf 95667109314694)) (node (lf 64324987412501) (lf 819750793317302296) (lf 64324987412501) (lf 64324987412501)) (node (lf 103367511432038939215151126) (lf 963870381587218484) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 113643749955258445950812216) (lf 8560090965708674318344) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 84628054252200188107194376) (lf 107212853608476) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 94905178124558541550600218) (lf 6715389547731715719196) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1810589) (lf 105560633098304) (lf 1810589) (lf 1810589)) (node (lf 139104664527037) (lf 8560181039900245147660) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 1269903) (lf 981902379597906006) (lf 1269903) (lf 1269903)) (node (lf 141300197728441) (lf 819747494782468136) (lf 141300197728441) (lf 141300197728441)) (node (lf 7584161833) (lf 945832893937762316) (lf 7584161833) (lf 7584161833)) (node (lf 3227925) (lf 7453313361573549899818) (lf 3227925) (lf 3227925)))) (node (node (node (lf 2751602697) (lf 3227987) (lf 8117540267814424346674) (lf 2751602697)) (node (lf 33538124898317) (lf 954868679756480528) (lf 33538124898317) (lf 33538124898317)) (node (lf 1744981) (lf 9298276000423524368428) (lf 1744981) (lf 1744981)) (node (lf 68727329300533) (lf 1044946171204460618) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 12013723795) (lf 3539325) (lf 8560262136579375169606) (lf 12013723795)) (node (lf 101717107957927) (lf 136347495333912) (lf 101717107957927) (lf 101717107957927)) (node (lf 5973401625) (lf 1116998268757737524) (lf 5973401625) (lf 5973401625)) (node (lf 141303956185305) (lf 8117450172732132589576) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 8043618171440365453450) (lf 963877534318641198) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 68723839311931) (lf 9150368772665060474908) (lf 68723839311931) (lf 68723839311931)) (node (lf 876647) (lf 981901273039798350) (lf 876647) (lf 876647)) (node (lf 974959) (lf 6936777493816350752788) (lf 974959) (lf 974959))) (node (node (lf 11611218053) (lf 102258473893904) (lf 11611218053) (lf 11611218053)) (node (lf 14295801989) (lf 7896044225443127574568) (lf 14295801989) (lf 14295801989)) (node (lf 7181262891) (lf 990873288258060308) (lf 7181262891) (lf 7181262891)) (node (lf 3359007) (lf 107764488110136) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1138823) (lf 3457327) (lf 115461874925636) (lf 1138823)) (node (lf 127005875314855) (lf 837761893560287248) (lf 127005875314855) (lf 127005875314855)) (node (lf 1477237858288320520) (lf 9150548923247225389096) (lf 1477237858288320520) (lf 1477237858288320520)) (node (lf 139104127639725) (lf 13154115652) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 13624500363) (lf 3342685) (lf 7969903268128231079992) (lf 13624500363)) (node (lf 131403384971407) (lf 864776894657298456) (lf 131403384971407) (lf 131403384971407)) (node (lf 64327135043605) (lf 837765195719196718) (lf 64327135043605) (lf 64327135043605)) (node (lf 1135043461982748884) (lf 7305577260705321746440) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 83418980840616371656237060) (lf 117660831105040) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 31339772715033) (lf 117653516173336) (lf 31339772715033) (lf 31339772715033)) (node (lf 1126020867820241098) (lf 864791189248278582) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 16846250203) (lf 8560280116893024223240) (lf 16846250203) (lf 16846250203))) (node (node (lf 103914654638229) (lf 954870335600754742) (lf 103914654638229) (lf 103914654638229)) (node (lf 103916399599773) (lf 7822284264148849655836) (lf 103916399599773) (lf 103916399599773)) (node (lf 7852564549) (lf 1135024762163953750) (lf 7852564549) (lf 7852564549)) (node (lf 8657969217) (lf 8117540251321749930004) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 1122437) (lf 3350935) (lf 129755928952906) (lf 1122437)) (node (lf 11342766217) (lf 95661001654288) (lf 11342766217) (lf 11342766217)) (node (lf 1941701) (lf 963864884029063212) (lf 1941701) (lf 1941701)) (node (lf 62129856946281) (lf 860290894866645042) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10537246853) (lf 3375473) (lf 7969885255928744820796) (lf 10537246853)) (node (lf 133602945163411) (lf 1116985074618007576) (lf 133602945163411) (lf 133602945163411)) (node (lf 121510330671253) (lf 9150539919346505515054) (lf 121510330671253) (lf 121510330671253)) (node (lf 16577781943) (lf 115457848393736) (lf 16577781943) (lf 16577781943))) (node (node (lf 14429642887) (lf 116561319460888) (lf 14429642887) (lf 14429642887)) (node (lf 136902151184553) (lf 6420223628153316507676) (lf 136902151184553) (lf 136902151184553)) (node (lf 1810651) (lf 7896071256936496496698) (lf 1810651) (lf 1810651)) (node (lf 114852675792889672658419772) (lf 118756651761676) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 221207) (lf 116561319460942) (lf 221207) (lf 221207)) (node (lf 516143) (lf 6420241649148895789096) (lf 516143) (lf 516143)) (node (lf 16577798375) (lf 747674510333100044) (lf 16577798375) (lf 16577798375)) (node (lf 3178765) (lf 97867943788586) (lf 3178765) (lf 3178765)))) (node (node (node (lf 11208302727) (lf 3539273) (lf 134156257230956) (lf 11208302727)) (node (lf 90068884532267569981440010) (lf 117653515960336) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 102158438002440724053245970) (lf 954857684640317484) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16443662515) (lf 945863680263340100) (lf 16443662515) (lf 16443662515))) (node (node (lf 1224988445433233416) (lf 3449251) (lf 8117540277710028996676) (lf 1224988445433233416)) (node (lf 64325524299797) (lf 954858784151683096) (lf 64325524299797) (lf 64325524299797)) (node (lf 135804250415315) (lf 864793387331960884) (lf 135804250415315) (lf 135804250415315)) (node (lf 136905775554793) (lf 7748461248061741924360) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 6107144219) (lf 92364211552291) (lf 6107144219) (lf 6107144219)) (node (lf 103916399583387) (lf 7822194192156302082076) (lf 103916399583387) (lf 103916399583387)) (node (lf 16980353181) (lf 8043735284817523802176) (lf 16980353181) (lf 16980353181)) (node (lf 9445872513900345131196) (lf 101165002326036) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 2214830105) (lf 119859854573658) (lf 2214830105) (lf 2214830105)) (node (lf 1153027620231151776) (lf 954855485616848936) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 136904835899561) (lf 1044912086343999500) (lf 136904835899561) (lf 136904835899561)) (node (lf 3375385) (lf 101167015591986) (lf 3375385) (lf 3375385)))) (node (node (node (lf 9195012228) (lf 3359063) (lf 7453331383668640809016) (lf 9195012228)) (node (lf 1351139265865949226) (lf 1135012667535654928) (lf 1351139265865949226) (lf 1351139265865949226)) (node (lf 48933972369429) (lf 954858784151732270) (lf 48933972369429) (lf 48933972369429)) (node (lf 112434676557187077582258228) (lf 1062964968028889170) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 14161436819) (lf 3441023) (lf 8707908146763358076998) (lf 14161436819)) (node (lf 135802102669479) (lf 954863182198259736) (lf 135802102669479) (lf 135802102669479)) (node (lf 66526426865689) (lf 119852807864372) (lf 66526426865689) (lf 66526426865689)) (node (lf 9445854497302812360888) (lf 7453376393276635529224) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 51129237069837) (lf 1116999921649516590) (lf 51129237069837) (lf 51129237069837)) (node (lf 33539064438813) (lf 864776894657495068) (lf 33539064438813) (lf 33539064438813)) (node (lf 1892581) (lf 981902372551442510) (lf 1892581) (lf 1892581)) (node (lf 2105591) (lf 9002839851673342902292) (lf 2105591) (lf 2105591))) (node (node (lf 125355869667460) (lf 117653515730960) (lf 125355869667460) (lf 125355869667460)) (node (lf 98531217821735768159698950) (lf 7822284270745919422504) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16040943819) (lf 882796792805621798) (lf 16040943819) (lf 16040943819)) (node (lf 3490079) (lf 118759604551736) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1597579) (lf 3326259) (lf 129755526299716) (lf 1597579)) (node (lf 1035923583082487942) (lf 963862685005709328) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 12175328513094792527882) (lf 1116985074618597416) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 15906676909) (lf 13556768842) (lf 15906676909) (lf 15906676909))) (node (node (lf 15944059559941) (lf 3195235) (lf 9002956965054864048184) (lf 15944059559941)) (node (lf 1071961176664260750) (lf 1116978477548142616) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 121510330785989) (lf 7822284274044454305838) (lf 121510330785989) (lf 121510330785989)) (node (lf 8121147479) (lf 9002677715489687502856) (lf 8121147479) (lf 8121147479))) (node (node (lf 954848892909928580) (lf 138551552344080) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 35737953542169) (lf 138546787237912) (lf 35737953542169) (lf 35737953542169)) (node (lf 1126020317460381850) (lf 9150449851752004452406) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 2072701) (lf 81373255860236) (lf 2072701) (lf 2072701))) (node (node (lf 121508719730837) (lf 1116999922186387510) (lf 121508719730837) (lf 121508719730837)) (node (lf 139101174472877) (lf 9298023790048298139676) (lf 139101174472877) (lf 139101174472877)) (node (lf 1908965) (lf 860264503768612872) (lf 1908965) (lf 1908965)) (node (lf 2105593) (lf 9003056024455457079316) (lf 2105593) (lf 2105593)))) (node (node (node (lf 13221601413) (lf 3473729) (lf 127557442535506) (lf 13221601413)) (node (lf 12416524425) (lf 95662746484752) (lf 12416524425) (lf 12416524425)) (node (lf 1941645) (lf 6863008545114027376684) (lf 1941645) (lf 1941645)) (node (lf 1657395039200723048) (lf 909828286174543928) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 1171471) (lf 3482023) (lf 9003002003250161090620) (lf 1171471)) (node (lf 133053122240658) (lf 819749693805658136) (lf 133053122240658) (lf 133053122240658)) (node (lf 8117540287063797563540) (lf 981880383795314734) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 66528440393785) (lf 129751499767816) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 48929945329673) (lf 136352529055768) (lf 48929945329673) (lf 48929945329673)) (node (lf 136351858475176) (lf 7822176177757792567324) (lf 136351858475176) (lf 136351858475176)) (node (lf 121510733455517) (lf 963872580610670650) (lf 121510733455517) (lf 121510733455517)) (node (lf 139105067245789) (lf 134149814779916) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 778263) (lf 136347495546947) (lf 778263) (lf 778263)) (node (lf 1564847) (lf 774711502401011752) (lf 1564847) (lf 1564847)) (node (lf 16040911015) (lf 9396019212) (lf 16040911015) (lf 16040911015)) (node (lf 3326221) (lf 108863060230186) (lf 3326221) (lf 3326221)))) (node (node (node (lf 11208417415) (lf 3293515) (lf 9002857882564526833714) (lf 11208417415)) (node (lf 102815948431499) (lf 138546787024912) (lf 102815948431499) (lf 102815948431499)) (node (lf 118211795902611) (lf 954857686519414828) (lf 118211795902611) (lf 118211795902611)) (node (lf 16846315699) (lf 1062957277017636932) (lf 16846315699) (lf 16846315699))) (node (node (lf 1204243) (lf 3187075) (lf 8560280149878373056580) (lf 1204243)) (node (lf 11363716799950966136852) (lf 100059182432280) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 1108004270019068054) (lf 102262098051124) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 136905775456441) (lf 7231970428395444469768) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 10537361547) (lf 981891932693938220) (lf 10537361547) (lf 10537361547)) (node (lf 9224227824150620029098) (lf 9297933718055750565916) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1810649) (lf 963875880890449984) (lf 1810649) (lf 1810649)) (node (lf 9445872510601273245884) (lf 111060607123476) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 4362346521) (lf 138551552344176) (lf 4362346521) (lf 4362346521)) (node (lf 614467) (lf 1116985074618105896) (lf 614467) (lf 614467)) (node (lf 1117020816129425576) (lf 12819005460) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3490073) (lf 111062620389426) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1138699) (lf 3490135) (lf 8707709980683172020280) (lf 1138699)) (node (lf 103915460059277) (lf 116555749425168) (lf 103915460059277) (lf 103915460059277)) (node (lf 64327135158341) (lf 6863008546213539004462) (lf 64327135158341) (lf 64327135158341)) (node (lf 139104933028083) (lf 1062970465587028060) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 29139004465171) (lf 2349006864) (lf 8560262143176444936274) (lf 29139004465171)) (node (lf 9076653869361651925158) (lf 1135007169977434136) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 136903762043093) (lf 981901273039798324) (lf 136903762043093) (lf 136903762043093)) (node (lf 9445854496202495295672) (lf 8560181037701221892104) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 51129237020685) (lf 107215269134388) (lf 51129237020685) (lf 51129237020685)) (node (lf 35738221977629) (lf 85769423585308) (lf 35738221977629) (lf 35738221977629)) (node (lf 1925351) (lf 119854284357710) (lf 1925351) (lf 1925351)) (node (lf 2056431) (lf 7305793440084505690132) (lf 2056431) (lf 2056431))) (node (node (lf 56628003282983) (lf 138546786795536) (lf 56628003282983) (lf 56628003282983)) (node (lf 126457193447558) (lf 9150449844055423057960) (lf 126457193447558) (lf 126457193447558)) (node (lf 15772246187) (lf 11409285162) (lf 15772246187) (lf 15772246187)) (node (lf 3326247) (lf 134152767569976) (lf 3326247) (lf 3326247)))))))
set_option maxRecDepth 524288 in
private def p33649 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x11aa1e9c3b907a50f561dc83d487a30ee41e8524987ca4922918c5a3246149762d391c4a39f078c8e75187877a461a92dc59b0d1d496646286788fb7235c3ed525783b2028c34b81b903091fc63f881c2a4ab1604347480191ae200243fc89b10fd209e46b8826a4a701ac756525182c2068a927c84d119549360f183d6a4971f4c46545c38b8616ec37b524980c617142005247819a032c01141f7802a15f40fb52459eca402c0be8f389f233e4423a848f09163e027c8cf91090611fc7c14f919f22125c867446987d211a2921c1db06da05540c3524189064342869c4970906434a3f6c8450fd948fe0ad870908a2142a91ec71106bd0fc601c83f091ab235c46a4319863248f45568315155148f6196831b17c50c66197831906562bca2edc5bb0bb547962d491e4a4773e2486e847721a948e67ce90e109024412917c7770efa1d52234c66108d12f9e5f3922ea46f057c05781a2a46b40847b58481208511a607b8468a4670f9c2ff858aa46300f414381f686c30eec1b04075806e015c03a480f906e203a5f3d23106520c4c5f3523197fe0c5c68f522f95fa2adc1888b10a45b03b4235522b802a006c03a5227a44a489a914c01900e9489e02b8220a44b170c2df8788855f07b4157522387d203b423452218e220d8290fc3e908d145661f285b907fd08762dd821c902b18fc8ac88148b63031414842e78b62192c173857504161ecc45345578aae486a1b1c3bb06c548761dd871106c5486e0b081a8a43317fc04b8268a42f1e34335873885430efc15052158772078c1e852138b4e07ea908d20b21b1483e7938f2d04e23cf2128c1eb01060942906c29d21df18cc318858aa1b307ac0418254a18b43bc86c840d2189201e1398806a1df104c20390ee87b31e8c1ec520ba2aa1eda904cf571d5a04fc7fb5131a26248249058cc9065a334a905c313063633ba904d13115de2b7c18a8ae2a40f010408e52058efa1dd437e52038f1e1ce2900cfa7045640728ffc02f23e947f61dd86530cae0d7a8fdc1eb010e09528fcc28323d947de3488655097d47d62ca83ec900f16542f683db03d6020c0178255100e0fb2426c899109947ce2d4804503f147c62d3868e8fa722643e951ef807a07ca8f6c03d03f547ae3a891e989561a428c2c3db02fe45fc8c291e7909e1f5641b87d4a3cb01140fb51e39e123c6423f8eeea3c3478424a847d1e19478678484831e31477e2bf85810e3947762bc857b0e3944de2e29136a3b7042c0c351d987721e8c0f383d4a3af1e743ad51d58f46079c1eb51d38c5a0edc062828ea3a3239447388b8a39f0e843ce83d6a39b1e441e351cb9e5e0a0c80051538b26454a378d1b50f321e2236fc6df0de21e228e4c08704a5206e46f881aa38f3d6c09f9018a38b01040fc51c381ee11b2175c3b505d547062cf81f6a37f0f9402e8400856f008c89e82b7060146f601e81f6a37723cc40a47e591ce1f928dcc63f236f456443151b58e1a1c2c2c551b38bee18d28d8c3b90f420ccc1ec51af87720f628d6c1b901b1151638785450eb546ae316863ea35300ec3ff8022a34f1c240ad834ca343152c2b3519b83f2011402084c6835b198407b82be835706ac0e281aca31715d48cd8610a30b0b3c24b80e102291bfe8c2918b1db216a48d046fb8dfe1ddc37d51a582e204728d1c87711e61f5a8d0c413210d467e3978610a33b15f42bb83fea33722ac46f889ca317462c8ccc03700ed465e05e818f032a07528cac405210d464e1ab81d4a32318448c7c849115b233c456518d833202f28c5c059212610142d49086a3131cc433d518382e2047a403d183100d1eae3d588c90cf5461e35c8139060146162cf90a090b321648c1c8df108d460600b801100ed45fe2cb8031092e0fb28bec48301c604528bdc6b90272137a8bcc3e10c8e038c22c517781b6239447387c28fa322d43e8517590b2237c3db51738dae1b8c3c45171825a1a7c0a6916f8da645b63ef889b11b545ae2598120a2d307240e382a10f060c0a8b3c70f0a35049e2cf81f48243049c009812080fb023405e407b80fa003c03d51658bb2458e36e86ef0f11184e2dd823b05ea017c110460f8c2615ac30751618ffe04728afc5eb0c21457638c835e8fff03a407381d48ebf206c46f88c4853f0efc14f475d8eba1dd43af47b38f661ffa8adc7730c7e23c48acc8f3116d455e462885191be21623d3c7a710a1455646f8806a29b17b48a651538e6218428a8c0bd003a0472438c7ab10e1453e2d481faa29b22ac308480d8f5e20328a5c6112293216446f88aaa28f1e3c31f47fd91c21ff242fcf2d050a3cf214dc3bf05351ebe3d7885e90131ff44708808a28b12c48a147fb91be1fea8a1c3e307e1202e467880aa28303b424e81248f8f22fc3e3513f826604dc011513d826a04c401143d787720f5a89dc1630a3544e606280daa26f018c11051358726078c1eb43c987620f22899c0eb057d1a5e05180d28d231a5c2bd8690a26344c48998327061e2bca899d1311a3e0c34588513186420c2418f8afca25f0dc469a512d81d644ae32b82bea253071c0e681a8a24f163c3628672a24b07240e781a89df71014209840f1df5448e2c082b5044544863bd877502c20d8288fc31f064224fa88ec05b00be075288dc03b0249446623984851f25445e13a82711e4d) (ReplayFast.packedGroup 6 0x344495d8d0d0c121e3c67d862b018e18f44608aef0f924b3e03680daa5773434688878f07b20d9c61d839d19de49f695f926e8c8302fc0dc864099a703ec0a348ef8f2e23ba5efc29b054218c413443d987b23432445c7db0f890f6652e836707b24aec67743d991162e0452e81d917be0ee41ca83d919c22bbc19883b302aa334c67d812b00da157406387f50f8e49f2966d1d323761f02965c3c725934a0c0a652c7860e44c4107829b0542096c3c192c5a27a0c0a961c0c908994aee5c09289107e22f442088690f921e5c0ed92baa5831c6c28f51c9820605220a9c153030d340e1fa86a7025e1342445cd0d1a222e045ef83671a0630ec1d686090f46079c8d7830706622bbc66983b5025629740eb878f111633ec0dc806d0c56472406d4d039a221e3c5c083671a0633bc0ed8a5d25124afe420883f0f9221a445e92bba57649f295ec62b25294aee67d862b2573031c226840d0c7d340e5ef83670f46079c8d78391060e0cc46708aef19a60ecc0aa812b14ba222e0eb8cfb00da157406387ef03861fcc3d887db11da222c3f1814d1a0613942b352b780260afa95ac0c525670f2494d80d885731c540b282b906c94ac631688eea55f096414f48efa5124a3c31e47f18fca1fc23f6c7ed11dd49ae0c4926b01b114360ad850ca35b46b40c452ada5360f22945d28b028d4aae2d181f4a553058c28e52a78c56112a685c7050a19340e29085370a8e342c68181570e0a142c0c3848324054a9641b88eca547077457752a182da1c6c28e529f8206061a3b2c1470fc2222a320c34f04920a7a31dc6410eca18ea944c1db24df1e5c1e44bdf97be0d9c9379289074233bc52e8d0d19f601bc0f08797018e4a761e480db25371f244205299806e07e294bc17f1ecd4a56063844aa52722f431f52918c560fd4226528f9086230a944cb8124de297403d8bdf15de01ac9388e87014630ec1cf9288a51b00dc930528b8fca1f62941c7df108149be941926f1a222f7c577807100f64a241ce81f50b4e168c760872f1d7d4a265778bdf19de0d041948eaca50f0fd420b528580f63ab2941d26f17be2bbc038807b0a9e3aea940c1570e0a49fe228850aa4fb036c0638cfaa4f7467c06d52798c560fd406d844d24ef218c3e052758c5e0a42939ceb91d62122c7605271850647ba937cb811a222f7c57781d700e233ec52e8d0d018e18ac3c785cf24db036c8cf863ea4d71f1c3f4526990e2212a92cc86d24b1499e382850aa4cb203c3fc5263808249862cf81f8a47f04b40a4523b895a0482906c05300aa07523d6c7ad0fed47d60e188a6a39b03648e4c63d233f1f2c461519787720f628c6c0c701b5461601b81f2a2e311fc7ad51699d0e3afc1398ea2a2733cec82982731f912f9e07b8661058123f675f85951d6123ee0078019024923e639c85930e7523de01d9196856f0ef415b42e783d20b9a479c3bf2419239e278917091cb3e4491d48e18b26467a34bc1d90d2d237e2ac923e8b630edc2d8431986322f9a46bc3b12399233e1ed91f4917f00c48c2489b8bde472244cc1cb22d12226019918c855707b415543cb87620f2a147c3b7051d09560f5825484af07ac12b425383d6094a211c3df084521160f0913885db0ed4176420b83d2082a104c1e9041108360f4820c85230edc148441f87be107a174c3b505d10d2e1d9834a856307b415842ad83da0ab21e3c3b1078d0f161d883c487870ec41e143ed87b60fb222bc3e108ad0fde1ee83f688a70f84229445587c21152286c5590a19112e2ae844a8fe721143f94843908a210a415c84510551f8642287e08f9721143e541c39136070a3f5c89b0fd521a644d8868906f226c44447c991361f223efc89b0fbd003641b800c8f7f20dc3df481f906e207a3d6c8990f59225644c88948f7b22643de4873913221ca45ec8bf1179219e45f886690ab22fc42a4817917e205a409c8bf1025200e45f88029047235c411487b91ae21ea464c8e711c9221e4738886905f239c417481191ce2042451c8f311451ec647987b0910b23cc442487791e621da431c8f310c520b6479882c904b23cc41248b5916a2322449c8b511252246467889090b7233c42d47b9919e1ee2441c8e11105227646f889c8f4b237c3d2486d91be21b23b9c8f90ee523d647e877291e323d43b948a791f61dca452c8f70ee5228e47887728aeb228c2ba48a1914215d244fc89f0ae9227644e85748ff3229c2ba47f7914a15d20e1c7f703851fd63fa81c28fe71fe40e147ef8fe6070a3d8c7ef038500363d8800c8f5b1eb400647a98f5200323d2c7a500190d361d9834c869f0ecc1a7450b8ab2142a267c55b099d134e2ad84d2899b156c26644d18ab61342224c55d089111362ae844c883b0f7c20e442187be108220dc3df083511661f08458a233123488c523d877648f21f8c3e307e1497e11b807487b3079c1ec522187764882916c3e9245947ee2f791faa38719848e1517f87b645fa8d0c1e52341467602c919ca34f0ecc8d351458b3a45128aec3bb22b90a761df829c884f0f9c21342ff877a0bfa181c3bd06050c161de830488cb0fa4232436587760d921afc3bb06bd0d761dd835c88db0fa4236446787d2119a17ec3bd05f90c061de8300a26b0eec89a440187ca10021ffc3e507fd0fee1f283fa87fb0f941fe446b87d2)) (q (ReplayFast.packedGroup 6 0x3b4253921e9cc7003c00c812286770ef41dc833a9c730eec1de8e6327da38e2a0bc083014d50562ff809704d5504e2f6889ca8231f4c08a540f846a47129fec58f059e4ff2a06c55d0192070aa05c9ed062a27c29fec64927f950261de83bf280f17140318222a80b15fc00b8222a807135402c8400a803021c2f78420a7ff021405553fd8d86123c33c53fb99020c6c56953f987760ef407b8661058545160219144a7ef22b430853f59ace0c6c68e53d387760efc9e953f3808a16a48a153f187760efc96853ef8226492c33c53ed8cae0af29f5c5a3050e47b29f4c36d19c54f9e2a68754a7cb155c05553e3810602aa9f0c19d02414f7e00e8122a62b010c98a53dd877a0ee49edc6ed06794f661dc833ca7af166c34953d596ee2dd41b78b82a7a7023413153d1862a335a9e7c4d524454f362dc8400a797193c0728456a793129c9e3c0ed02454f162d284af07e14c562d29314a76f1c7c0b883a886774edc19d53c38086450a9e0c5a507e14efe3248678a77b195491653bba7760c4418b8ae2a7772a9c1898bd2a7730ef41dc8338a76f1dec1de878507720ce437b53b5806e4ece2d381f8a7630eec1de82bd05764ebe2bd801303f1086e1de83bf00ae086a9d6c38111ad4eae1d9870711454ace3cb81e125654bd632f92f4a7531c1c39d53298046491c99453a7853e0a8412e82130b154e9634f84ed0d954e8e3d287cd02254bde06492f6a74305b438d851aa73f1e6434386f8a73b1e7c37c539b8a964e663cf9390a5374a6c1e5539782aa1c1c1a653958a9a1e6c31083990eb54e4e35b8304a72307942b3538f8f3e151c2b3538d873a0f5a9c5c33727094e261508bdf0ef244d29c3d02b080e40729c2c7a1235d46a604691a8a707172c61153818272138a9bfc69f0d9d03c607a80f103a94df60d4921b02be09a29bdc1df07021e4418f83c6a6f30eec0b081d4a6ef05841b152bf80da4afa99fc12f267d4dd62fa826694bb0e6c52e450d8e1214329b9c16124414dc632b8692a6df15440f2921a8bc7055c29291da8bc317842bb85e2a35b07643e487eb23594db67b2819b1e712e060ec810100da2e040a7536b88b6137a9afd35f02ce0aea9b4c5a10d1d4d9e026820aa6cb01b40a6535f835a4d7c15e53638bfa09a29b0c10103ae061a414c7df10514cc69988186a6bf197c28d535d806a01da9adc13105f94d6605d839724354d5e15291a6a6ab0a941a653538726475247ac12f11e930ee0368c3aa6a303ac15d534f8272138247ac55b07661a9c15282eb105623d29a6c0c7018a32ba9a5c46d09894d2675f84072059343643188771a1a11329a3d24705414d161f483e70a3119063128640a6871dfc1505341837a036a99fc6a705d505de3e3817701a94a8e31587c10f92218c46092a2a67b00d403b933b8032047299cc67102163e72577caef10c94cde3f9886aa66b49dc06d5333866246bc3bb8779264d4cc63f588348fdf1f6c3f742df90460b7a997c04d0b5e1eb2996c7ed0e714cae01d80bca653096c14f5325841e0a7414d878326494b76226844b0b5a4b742105327841e0a84992c1d306054abe1c892aea6471efc427415381fe054a990c85b0f514c7e03381fd0b92091a98ec7810eb54c6e8988feca5934b241e55319806a483401153178fb620f41e553158976450a989c1630a7606a2988c0eb02454c3e2a79124a61b15e42c28692a617169c0fa52e984be4ba2984c037260f168c0fd530587920624981c7eb10814c0606380d8a5ff15e48f652fd8a9e486a96ac59f04824712957d2af04b20f5c0e281c925a94bee11a829aa5d30acc01152e18abe3aea963c155258d4b4e0ae815f00454b1e1bd92d2a57f04ac0a652a3889a102431f4d1182c606a242bc7cb10ad34363b784d099df173c037863b233e0372670c5cf00de49b261dc14d1703222c06d4a5d82c248724c5c7770efa1d6a2abc7bf11650f664c58c3b07b247546778b8114ba4a8c68692e90aae153c3cb83d9257e10fc937836b070a33846888c7b8f361c443ad455787b2475467781e51e5a0dac1c28ce10aae34424c5cb8101760f648ea8cef1a1a1e5c52e92a318f62e044c592bf0a9e4b841e581ab224a3444310875d24ba010496352f98d621e2297bc62f08954bd632d8788a5e718bc14752f18eba4bbe0209212a5db103c80052eb808207ea971c427088d4b763d787f6a56b00bc0554c7b94ba31ec0628d0d07b24754677879725c630ec97480d925ba4ad43e082712376474a974c7971702079452e83d901364afc2a783c924360dac67052e39a1a0f6463d91d519de1e5c5c08a5d018a4b8c06c92dd0f82180c8dd91d3049202ec14452e780b201da971cb8103ca0f6404d92e31a221e6c2a881a92436057c31082890eb64b962fe826aa5c734341ec91d519de4b863cb8b8103ca29741ec92bf0a9e0f2490d836f19c14b7e38785390eb54b76062862d23994b6e3288692a5b30e1c3c883c8a5af031406c4b81a5ae2e02957c2590eea1de41b181cf255d4b5e52e83d925ae475467752d79a1a07641ec8797257e49bc1c1836d070e30ec6708d110c421c443cd854d0eb54b56957877f06c54b4e383834ea5a317d413252bb8b4a450a93ec3c90e7633ee464883a95df21ec26843d99a1a0f641b38aef074233bc52e879703c249f2577ca5d2546) (q (ReplayFast.packedGroup 6 0x164ca5c533989da51b28c4c59323114afe0ee92bea5631e5c95852278a524ce210dc21b244d54162da95049b3f11f46cf5525805e0fb2a91c59522bd4b5e0f092d6a5031494940425384e6094aa8cc23d2a3153fe09a94fe8ff308ac3fc54658b4a51929cbc37b272d4f3e24e93cea72b1c449ca52d983b64b62989c1e5262547fe1ed91fe913707ac44d550f806e543a9dec4a727794e6e281939aaa430e9c1d6816106c9547e2d491f884a7020c2f68252a84f0104a13551d8ffe0492a8dc03502454d3e35c934eaa33166c37485daaa2f16d42db8788a71b078c9c655158d420baaa89c59f048d54460468089053d543e12191c0aa1b160c2be85d888c31c4c230550b80c20ff2a84c1cd038e0692230c16308c2150c28d55078bee109aa82c5f10b32162aa81c5bd07fd540602e81d4a9ff085418154fd82460692a7dc491092e3e6aa7cc23f00f54a36121928c867749748e2859f067553de97a82c0a9eb077c0a454f387ca17148da49399272162aa24c1db03c2077c4f145318a12512429894f1912221baa77ca9f02122eb2a76d4ed29de339c0808b0aa9df042c0818ae2a9db2a5c5bb8109172d53ae22885251f2553a615282dca57318ac0638841107e1f2443488bd2572036aa73c6090f1e18f2a72c0c70c561132a71c1e70f46159aa70c08d04d1537e3bc877f0ea953763cc86f487ab078c1ea54db8c920aba6cfc0e31b3d09fe0cd808d04fe4caaa6cc6570d1d535e0198076a9ab169c11a81f8a8c31424a309408a9a717ac00554d18b4e3a12a67c46f27e5532616b94c8a83f0b54a0f54cd846e4ed2a65c019057d53260c0873322f9531e11a91f280eb08fc03a54c58d0e0eb2a61c08d04cd067e0cf8120a82707ac2c69412a98302ec09054bf863e52f60a49283078d380e072864f1c0552ee1378183015552e63978672a96f19b46c85337803a0492991c0eb023948a61f6932301551fde01a922902451ebe2fa826888974cdc225400b8a120f7ca04885d0f5e21c43fb800b08b152d62fa8622a8931424a2454b381d60b0294cc23f253152c62d394af806e07eaa56c27327c64c8c46754ab8d9652a646a88a4a94f1cd42f685950c2145f6323924b22f94fde2f693f7118d529613993e2a9470cbc47354a190b2233aa4fc283291952762d284af27851eae3d5884aa937160415f549989320fc2a14c2732851525e2c2846ca8af515c4275495812e17fc21354938cae0b028f3c02d01c60f8424091e723fd524600b80bca91f51d49f581a4a91b169c8f6548b802207eaa44c3050679492e925867aa5e70324979548786060af28f3d1e7021d52163cb862b03c2520e94983ca8f531ee43d454818f2e0f12949d293107d51fe67d8738a8fb168c8e2547b81d6481aa3cc0ed08cd470e1f491c2a8ef0a149555475850a51ce2d192eaa8e301641fe546f8f3615449c8546d8d3e04b43ca832d079620f43ed887b11aa0534a35c4d1081a1b4aa34c71b02da0d8aa33c38706f62c0293ec7910e0a49f2306c5950c19519625183f0a8c703c424d921ea8c315cc22c464d8c9a193c1a647d18fa21eeaa2fc351243151763878516814f0214053441f810a17ac20f518985ae46240be88cb0fa645f286cc5ed04e64362a2dc2ef04411fe62d793668f671ecc3fc545985de0afa43ac87528af1f5408953818d724e028a5c0850bd6452c20f536f87364dbaa2ac25f02d20d72a25c3bb0772067ca2542039c121b3a100c1e90402080c3d65453a5b21ec441c54518dda47aaa27c59b0caa51363748692a60b076c982544981ca5122a25c751075151263278458a81b503445354478b421a52a22c009056150462f68610a7630dbc6184e858dda1a4a72fc6ed0d21392e3ca86cf1c730f2c704c84311b9380e1588e01903e1fe26eac7950795371e08a87d110960fb26e1c3bb077a0ee46638cc906da2dca6cfc50908b1263609e8aa88ae315c41574675a88a22c4308426ba88238cc1dd83bd057a15ec13591f91b7909aea1f94411baa0ef41dd82bd0b0a0efc15d801d04d6367c6ef864301be180c6e393f90f021dec3ab86751c06382471c8e008ceb0b542f686750e62384a33ac21d03d20ef41df83b918fa33c466a898d040a0c5444e88c50ce9367ea1f8ddf07760ef415d82bd0af6037c9d88dd52882371c9fc8e151b3e47e47258e209b3f367c6e14e4b8c061e043bd87571c7238f411f82411b52104c7254e39892e00c41dd83b905ae1cc48c48ce319e2232c1b694109bab37547174ddb84f64f4a6ead3eb1b79367e11f82411b3e104c6ea4dc79bb6165c2c98dc727d6397a6edc3bb077a38e42ca93ed1bb64fac742460d87da463c3065445909a45faa21c5990bb151061dd83bd27d946262418647231138e61518e38a87f0eec1de9350a87b0c541968acea87711fc33c54398d8a19e2a14c5ed11c1386e04285ef1c3550260428e1b8a1210826fac4051c35087610e8e2b1bea50a4a048e1b081a369a10ecdf5077a0efc11c821ca86f195490f54358b3612bc8a154338982450aa18c3b9226150be2598122a85b1ba42ec52658bde49948fd540587760ef41df8265280a098aa15c27d27e150a611b821a90fb219c43e5427833e047aa12c12d26fe508e8b68148a84322d433c53bba7762f3aa0fc6c507b150763a691e8a837161434754198caa) (ReplayFast.packedGroup 6 0xdfc1c08b70acc30d941d450f5a1c2444420290f4acbf172c78b90f3080e437ab21c65723e1022e045808903a92f7e3c38295052e2f7a8c9c7872c86576c8c9565d80ba0ffa862c69f07ea4314268565b8bf2099ab2cc09303a9595e9128222acab16d42df8246aca74ccc2615651864e2f4ab27c1010fd9590618d9640a8d70cb4a35564d865a13dcb15564b8202075c3c6866b28455926a4582668fdb1c1429381570fd9208641082daac8f46bc0e38300ac8b54fc36856438bf20992b20c78d2c812e1e0808109170d581627b9604ac83075c27b81030cd2508ab1fc10317ad58f601e807caac704ac3509562932724c418d8992ac77243418d8902ac73148426245e386fe178ab1bc30d188158d63a78694ac6721a442056318b6a1772b17c1db06fe0f1ab16c5810b0a18d2abdc10106fe55eaa35c12d0d3e13e40ef8795070e235c965883d10f62354a35557b83ae55ec1e3562b8206077c1c3852911ae55ee41e88410fb61facabd47ed830e1fb490b542382561a84a114b5196a22d341b68c2e96a30dfc1b48b50ac5305a413356278b7a46ca101c32d26f619ac101445d88ba137ab12c1c507ad573e29495ceac4714049a756218b0e18d28edc15506e6476ab0fc5cb0da5587601d811cac3717c431156198aaa06aab0bc5530eb155eeabd8148a6634e5c1bd8155266158562da85d8ac27172c36855c589e20774ae255fd89fa57f2b08cb5b070e31b2b07c78d0cd21b3ab06c54d0eb1582e18f94bcac130e345a9560783ce4e2aaf6d5ed2b4552f60ef94bcac0b04243369422ac0700540fd5601863e0f62a5ec10106fe52f2affc20f066a091aafec45d2bf7137c26d813707fd57e61f483e509b54cce1f486610b1522661989333041e2262afbc00f03f557d6491858a92c325842c555f390d24a42af8c5370a2d57be384815b0a1557b634f887711a21b4a577c0c715dd57ae08495eaaaa3172caa855eb8cda053aaf4c0ad157a2b0c0858a8cabcf44fc27046d58caa1a4a368c6d50ec61b42af2c7510d2143a677b90e908264302af1c16308d557863348738abbf033c0ea55dd8cda19ac60955a989c256a426d55db811e099aaecc109167d575e084810316c157560648aef825e2bbaae9c6690cd62b9aae8c70502ae573e39c87ed030d573609692caab9719c41ec55b991aa232433595b895df0fd43538aeeab93209c1755545aa8a0cb41908abcab8f04b40a355c580da468a3d4c7a90155508ea1186ceab87007400c80ceab8304e418244cf825e133aadfd5c12b7e2dfaae0c10102063402adfc109175502b6adf80ad169956fe0808103186956f65b98103199956ee335878d0fb21f7c46488db2b731cdc3b486ceaa83172caa055b78c7254fc36a55b582020522ad9c10129dd56c60e2851a95df2bbc22655af89f213d46c755ad865a0c4c69855ab825a341a8d1c12d2b46468c0a655a9826611aaa7ec01d02be53f2ad1c4f9025a568aad3c12b2a29569694194f4ab470fd434f84d091a7232446955a18a721472acfc5490acd43160de844c9ddb43147764bdf97be0752acec6a106361b4aacdc7ef0291566607981d4ab2f13bc633516da2da0532acac31f062630b2ac9c7350e62429aac8c7211145563e2d983f6ab1b05b40b2846aab1705348b686ceab1304e418155878a021bf2ac2c4ad033d560ea8d801900ed43de1fa94e49e373c6c871840721ed55960799564ab03076c1c388d6aaff221c41d50f181e211aa865c429086a1472789d0cb1e263c042018ef2a19743c4865840b21b543c6203841121e155f60808144831b1bcc2f0418b831606bc0c651a189f2053a0d8c4fd2341053e36a88db0fbe052e0a781b1029555ee0db8186aaf313f4a7151bfa49246fc14d557787fe033414d557580c6540aab9cc1f064e2f72ab8c32f161d55be27684f316414b2e0ef92caaab7022caad5185847e4612ab6c5410ea955ae0b68364843f018c10f516f8d4245bc95f556983be0f1c70486d2aa931dfc3bc9548a96f19ac9bf4efb8cd652da776cf111df63bb25efc1cf17be0a6a781cf031e3a101477a556780c21364200556586a60b028f1c06d23c5558e3ed882711aa54540a482cf0d9d4f9e3bf877927cd55867c394fb1f3d557e3c6866b0d9d5576350812b23e952460079490aab7064c05e5151807645428c7d18f119d2ef6182833890a70fd494384d110ee214a5ddcbbd177555063c9954090ab215446c4bdf86ae024c5ef555986ae09a25dec3f51779555e2a394e2aaab15542635553872a0b02aa8c5d1177d553e20684132195553661a8c630cd631828a8c19b22a1552e00e80bcaa93154c3aa5547841e0c0aaa2cc31064e2b02056c10916ad02a605680010151550e02c9158a95352a436955418d4218e4369953f91aa22eaa9dd53b2a7e0c8418f8b2eaa7f0f64a9ec32d15d954ee6b38ced064e2c3aa9ccbfd183e0cb455a5537852a18d2626d53707020da4626553798920dd462a4c5398a60f6418f8ac8aa5754ac5df55358ce219b4637553380b20ffaa98c6492a5f0384158552d81e60afaa95c5cb178154a602081f2aa4f0384a6d54c985de532ca2d4e0387c2380a8bec48322f94e3e281938ea4cb0f7c932542589e250929d3d0ef274d0ade2c482b6a873163ca1c453188f214c2a5dc47d299152e604194baa8db)))) (q (q (ReplayFast.packedGroup 6 0x1e643aa575f8ede18fabaec75303495d6e33f94dcaeb31ab427048f5861223d2babc62d018a3382ad4c5770af657ecad4846b00320ffabaad6cd2ea73ae4823841320315d468259051090a4082b66d6cd082a103c758566987f659a4ba7c5c10f115d36a8b85d8acc715e42c29662ae831e8c9c655ddabba5d02ba5c23f23e55d262039020ae8f3fe47fe872f1ffd5d16276972eae874924b3482a0acc71c34b3156e18046491c02b82a0a1a75b848699560ae830f64608867118455cfe2e58bdcac8b172cb2296c2ae7b0f9c1f18446ae7715dc8a1573986ea0e0469a53b183c20f229d2c5cb0c5a4ec49d2510783c21e5c95c83c8a1f743ec8888509220d5b0e3c996c2ae6f188c223572f8c561e4c2e5863f1176230443d972eae6b0784b5457338b021a4ab98c59b0bb216049eb572f90d24312b81c5810bb144be2dc85d8989744bcb818c3506d2312ab81c37d06d6336a897cc4f225e339ab70cf9f21c95b7eb8196e12dbd4ab695680dcae5b1604b2e56f3ade6406c82884971ec95cae2499016aa7f15dc2bf8622a76354fc31f4aef8c562bba617cc4d185e4ec461e5729a036104c75d57279822172c60757259c2a37d66fa8e2aae47406c81e84811ec95c86310875cae3f0e043c8947f26f55c762f98622ae3718ac31f57198aa61d72b8bc5cb0f26456aabcc5492af1045e05d81aa822321a440c4003822e000c08857159a02339c52a948519e55c4e2dc85dc847708ec0c657118b6a50b2b87c17f03063d6294bd2971e755c3659d8c0106f62faab85c36f17655c268269029080a406a8c4c02d231154de2fc9536ad2b0774b4a445d8d621172ad0c70f2b41569e18d95a6a58718bc96155898d72562210fc5c5043d4dce1cd93728897157422557079ff63fbc2028ff0ae0b5ae436386c920a95c0eb6f848b091a3daa118c231100220f2b80c5b50c69200e40187dcadff23947c8848d08e63e52b7ec14d2df74a0c1e155338b7a54cab7cc1cd0a355bde1f696f58a565b7644888489f3f441c2408f9ea46b1e5c9655171adba45c491a56f3ade63dac2488f5aade712542499020a51f4a3cacc55378b7e54da7d1cead1ff608ac7d156f18b6a167c2ee56ef9e6e5bb674384111e5d59be2de8634aadf59bcab756eba51e49bab74cffb1fde104c75656e780e20532746c49107d93a2e74584051d1943e6209840721f15b962e885cf1b1d5af62e885cf165d4ce60ef9338a51f4a3cb5e56e39ece3f9c45f904c8f5b01443d64e9fadc63a5474c847f1d3d5b8eb71849709023c32b71cef509063baab70d04b092e3d8ab6fd0212032123c7ad56dda46a120c24b9016adb7191c33d56d9a04e40642038eb8adaf409c75c840d208d5b5675c904704563eb2b69d6d31d7a3acc2028eb0ada74e1c206841320255b4618a8af4acb70a54b2d558f8cc2563a701c1eb068a380ab67cfef1fe2101c7565349a692407ab5fd6bf2d9e40ac201901cad9f10242079012ad9b3af4208901cad973eec139900ea22f09bc88b8fcaa5271e5c94992889a2f0c6c68b56c98636508ab54c7952d520f2ab63c0f108cd5b1612592f2ad87172c31f56c18f0616f4afd96689f273e4c23f8f84ad7f409c8238405203156663cb83ca932756641968992ad7b1e5c31e5171a2e23d82b5dc1df028d5ae67fb90470d8a412a7a7c4071e9d58a6947926ea47b48f4b149220ad6f1c140ab85270a155ad60768662ad671684a6c552d86c654b41af56b187461512b57c01902dd5ab6a8a81b706995aae335937b2d53382436856a789f24afab4cc4f92d315a9653b838d14a15a8e028820a85bf0b7c41e516d825a45b49bf4d39870234e297ec1e525f95a861989196a53f14a494f485380da172c34f812d10a552f627894bcad3f14d4abc569d838e159ab4dc37306ea2e7a3f6c38d0fd94eb6335878d03c20c849d68e0926fd443e887855f22255a66036814aad2f15243ad569583be075c504569385064752b48c1d72d1f04048ca568d873e4752b45ccf1061e34828ebc39f23ad34e61ba8d38ad1318742c551d78c42475aac7c0f708d529d6ac7968914ea0c9c4f85689863e0c844fe558f87b2294419689eaa8170144ac74a6594ca502c196831b14c1299653a89fd06262992b43d68707020e1c5035687941e0dfc52f56858a8e1312b3dc78d0ab659eab41c43d29c55a0607684bcab7b2e1cade567f8caa47c2b3ec1a9095a068aaccc993062a24b28cac2a5266142868499195214103be0779598acf71a7c33593ab11a24e92b3cc797078d59de11f8237060559d63ca83c6ab6f172c3c995b6acc71a4c3aa55b3acc633b469c8373173553bead994eeace751ec1cb94b2ab5b2bec18a8b0ea7eb56b49fa55698f2a55a2b38c45f09bd34be34f86a11a5d59beb37840f082a3b7ab37d0b308223b92ab7d0bb215e104c7714d8baade13bc27c84f51b1555beab78b2509ce2caab36c59b2c2959ae00e82c0acd316f41fd5667802e003c10a913d00c94176165905caccb35a45cd837b1a7141668408f71059e4162ad9d5b302162c9215bd4ff056d579eafc95e692ff25fc88f83d9065a24aa4bfc97f136a0c9c4984b9386d20dfc1c08b92a97b04b4a5e56538cae594a667c69f199d31f6981818496c32d841c38c7cacc7598c5bf836d19bd598e1bf8369172158862c1962096e3) (ReplayFast.packedGroup 6 0x1bf2bf3c67f0d0a162abf0c39d24292c06589837516015d7e5768309161d5d761c68d3a95f7334457d831f1a39587e7c484871f09574e13c9212a76b08fc9da55c18afe109aa6dc6ad09bd4f562fa93d4a50f16149435337815e4cdaa22c27b29852c2e04e8b0aa7df0d14a228254a7ab1ebc132808f05414ea65f39186a6df04ac664511786ce445c9074a11a6de284403889e6a6df01bc0368aa2a67f1ae4ae0533589e65912956d0571e7e09cc7e6528784ba23ca8fbc5490f36159a85fc5810af61762858d0bf092e42c28e6c1e10706028c956519f8d3e13b4b0f4815902a474a89ac36d2511370e18d84f92a8133be2bc85850d292c868fb868e926b4f545c9969b171923e61dd81cb03a20ee414283a52eba0e9a42bc4912a4920ce17182c51b85081e40d81e90c92038444e87a5040e536a409d14f088d177e2c0857b0bbd200623781212de51fce09c86b9230e0c1410783408f5b191c07193ee8d4b1ffc09146a387560f5a0d9cfb91fae0d147f640dda7ea2cba06bc0d7036603721a5c793107a20fc46a88bd05d35d7c36942db876a04ac3f9422f818e4aca100c7110f364dbc1cd843f0eb5054e0f080a1818e4cd4a72409f86820c0a04ecb2305b62c943d080a1153227d40ec893505d22b0c0f3834b16064e2c55891d5232e46c41b3839f060e2b9c57b8b27054a1e3c3839397106220d44168801104e1fac471933f16421ab428085670a4246b40a993a911f21ce404e809f0c0a199433386f504021724117466f8ed20d321a5c2e9035e2b0a174c9f501422a6405182db164a07641748b270c12079c9c58cef15610ba64fa80a11532028c16d8b2503b2079c9c58ab10a9a538c58a84e50a02173c0378b2101ba215c94342db93ea0b6c5618b2301422a6405181d9162a031c31580d9233e5b0a16dd1d505b61af41cf8b270d22574c55886bd13ea01ec03785d10bc23c7216dd19706622b9c57b91d506ce0e7c1c88b2710422c0a127c39f2f090936031934e835f0e448ea41599d82415420990208143473c59397e1164a078c3d0938d158646bc18391b115ee44d4581924d06ce2b9c1528707069609341278b1510260d340dc81b7035e05644fa8b230aba0a9449a878f0c1218ac31e91cd1176230445b80a11046209c43493ab05b60ba4a7286a30d4a19bc3d64813a39e2c9cbf08b250f424e345618b15106622f4591862b29cd0d2e8e78b272fc22c940f187a1271a2b0c8d88af7226a2c0c926836715ce0a94383834b1066204c13b860916455f962bb85810d295f8e2a794e2afc35d0456186bd239e2c9c57386912ba60e2cbf08af72fbe2c0c1c99010afc3465cba08ac3239e2c9c573838b2ba61af4348833120222c8c304947720ad5f7e1ba8820a1e319648785659811e5962156c649068a0ab2beec6af0df95f6eac79380afb30f644c095a313090abe07282aeafaf17542eb858aa22b16542c88597222955c61959570afab2cbc1948d66afa715fc2bc85d8afa3140c37d57cf858a331a9d1c1e9009a04f49d157cd805a05f405557cb803a004408e55d58c5e5752b87d70f1e3e060479651c180824702be4c1eb01061e92adcc7d102251eb60f487ac91af1e4419088d7107a56e441d57c78d0e537222cc64708b15ab655a8b4502022f72410c30f054a1c1c3358821104a20b4b5657c58a46237abe1c06d028d567e281959e910f1ab426d4879910e21e2be0c6890d02162a319c3bf0c661e22bdac5b907f505ae0b597b4af7f1ce467d9674af7b33ec1e457bb8ca6195489d57b982da1c6c1b0532d8a524cb494f57b78b361a32bdac167004545be18d916eaf67151c6b752c182da4b022a0c5410a2d1c4e38987170b155ec632c8464af5f15742ac84fd1add4cde0089336af5b16dc358858aaf5700e497357a984da453abd3c043094a450abd2c85908455e8e2488e78af435e44bcfc17f10ba5e66449852c807f00fc8a154039b9e5e646e58da10b02500a211c55d0ab2021c2f78422af3b51d4720543985aa50e2a01d4031ba15e26bc997892f2d5e6e35686f4af2315742ac9790af33373c6da8dcb279e3742bcbc5592f29114e2ac855b0c8e114aa78c5590ab6191c23d979729e2114abcbc5590e5e11ec29552698ab2156c23f864724d2233abcac72f0a5549a69348452af2715742ac85eb08355e46042841caf1f05fc22a94f10a595e360bf852c88ab15642ad80e308a95e2e20e978990a22232bc3c1c709b90abe32782aeaf0b1e741e9537584fa4dd2210c5eb0841453e022914eaf070ef43578788aeff07f4150516f89f245baa51c1dd00d6528ababc4f92b393f4e3cb975680c7018cbbf4fd18d5a1bda752cfd11fa61034752517d82fe45f2bc0ca1500da2a9abbfc5c507fd4d8e038806f13d5138635a84e086b30d649b140cb81960a72bbec4031d655deebbd89cd13c219b44c7577bab96272c3358982ab9719a4ae546598cba19643c440cb819609a2bbcc2792eef090409348d391a6485abbac6530ca21e22bb9c5a70d295dc63888364aedf07841c283c8a4eb032493a576d8d561aa42c5576b879606f441e87db26c95a260f08313262e4afa30bc6172d1118f6315863ca537078494d576986ce4752bb3c1e1018e1e5c315926caecb1ab427f86f4aec70784035929ba536036a9b2c1dd26c94a0e9419598aec3)) (q (ReplayFast.packedGroup 6 0x24da466c4e52b9e151cc0a88ccb04f031c48a581d9396152c4a8581589ea1394ae784f3127d60162a389c50b1215f42c3858309ea24e2bbdc62d13795cde0ed8157030d5cbe38287910e715bfe8cb8910a87713c44e548cd89f2272a40fc5970c920abc40f88cd28755bbe35782fead47007c4b650db8b2e164c86d568f82c20d7285dd0b7080a42ea9f4d1032a292e4e9f48b92ac4b0f8c1f49624ac9f16242be868f27361a52b12c555097958163d083d2abeb09b40fd55418972111aa8ac3e307ca5b62a11c62b13814abe3be87750df149b63cb8913120618ac0ef9482a4571424a0051cf8b665a8a890c3e307d23e4486e8f999f32120488049af8efa1d5a4d3c9a12702275228fc4e52dfd0f464a389532fbe25120fbc1d7131e5dec9968982803f24441e8801f03ee153c28f497d872644824a7d38d0f420cfa28fd8210a3e253c4a19197060e0cdc4a889210d421e4c0ee812b2c0a151c4a5496183ba01ac06d495f8f26257a0fbc01f03ee24424afc0c70c561734936495b8afa0054ba081fa83ef15f400a81f703f520860f1938a83ef15f40fb8015239d07deba08944803f24441e8851f0a420f941f481d92456007c95781f712b6257c410899512f626442ae80c706ea04041d981550e0e061c3f187eb0f6223b4094812d242e26644d7899e92bf15f400a91cf1341256e0fb801f255e147c010858905c20b0c0b8895b303a26b24adc1d90a42256c4d1897d0aba031c1c687f102ae14dc4d347f182560ed43f8936092b704ac1da81d90a4205541bd968f1302157406387b10fc64a7c2a3898283ef147c0fb80c7126507de00f851f03ee24b4410c899304107de35192af03ee055449746a38aba24ca0fbd2af076a07644a0892f06f607dc0e18835272e0a9449541f78b1215f42c3858307ca0fa4094812f1272138c356893f104224aa00fc51f03b2007c0fb896302e216242be85870b060f9c1f481e70f46581c8ea86a32bea25841b392c112b6593c4af540f92764b04497401f8a3e028c0b8801f002a02f400d83e30abe01dcb77522b8a9a0f4228fc9b323aa0d9c48d87a3271a4abc1cf8905121e242c48f81550a3e1e3c2a389151362075c4814907921a4e0448b451f87ce0fa438087070e12247c48c879d073e589428f43d192220f4448351cf913207e2483c9131236241c48e950d104a2454a7184fd09ca5cbc48b48259236172c489862b0aba0f941f484f321e60fd448b9381121a1a841da85cb0f26006c1f1801507ca0f9c1f4963b120601dcaa097570256597c46888251146545438087250546145c48f981512321c2448750f387c60f941f490f3219211e487649079236244c2be858307ca079ca7185012716245c9158903120e17741fa80710b9e3bfa1e8c9112846473cc1381e327160f44c0283e307d216242be868f098a5cdc1eb8779136660a413d940f224a0a82c14d40f05395cde2be858707c60f9c1ce9736b04f5d040fb53858b1215f41f183e90d1e12f21e8d80503c60f442c4857d0b0e0f8c1f383e9073a4e1434784c52e6f066cb9b538583c64e12aaec9df135a270c4ed89e11282268431587930766056c2ae80c70e120774aae5805b00a609c2be91ecb04f473c2be858707c60f9cb9b580581760e74c025423a8462442b49c02107c600541f48930a8475a4ca115825928a4e044a65693803e0054b4980bcb0470f8c1f296d2a847508cc10c57d002a07e2a51c7930b9a528ab9ec3e707d25172a11c9b328462264957973d133a26a44ef89892fbe581c4ee573d8c425cf2a11c89907c60f9ca1189b3255e111c0108589058626cc31089ad134260764c782a512a6008400a8941023a04047aa58158f3a0e54b129220a8471e3c44c83e30e3e1624010857d002a0fa48cb960729c60474183868f09ca1314bbd90512846580ec0a894aa8471c7cbbd81d90a5202744e5899713060404a1155cf8d5a57e24dac26d136715f4b0149b1821619c4ae749af8a021372498c11d097d244648889af00da24c24d7c911136626bc31580c7303a036c3e087c910c6230494896c3136226d4c0fc6ad0a0257e2c0ec1dd1261606e2848f0a8a830f9c1f4870f0a8160662a19812a207006c00a8076a1d70f8c1f48f8d21a2120c7c24f8d87ca0fa4881840521d612047c65103a20612047cd50fda1fa435c23f910ab02f02ec22358159242006c1f18015120a01dc0368eeb1e123bbc2408e9a9e1311f423c8e949dd70f8c1f48e991e12124c775581382c64d12c08c3e307ca437c77790c7881a431ac07c62b136d6036c048936b017031c4db580987ca0fa4095812d300d4486890924cb00f265c9c089c4b007008400a98030afa02ec8f6580580420054c01c12303556006a498be701e6459abffc3330d5e0c040e391b0affb13f48fb57fb8cba1192bfcc66909ee508abfbc12d0fb621eca7a847d09994fa61c38934972724d45c993e890ab0cbc1958b128a231e2428897f6882f215420b57f78cb211aa928c39724a12f8e18f830d17c55fd62f885f30f115fce04595deafe3187c30c858aafdf2ffc5f9836f18455c2eadf8a9d02162bb2b32c6af273d351e3cc86fc97235994b858b91070e351ab85c36d2e15506e2bc941aaebf117c25f4afb95f65d7c189830d19d95fb609994daafd7195423556718d5a59c2bf4c7830ef2) (q (ReplayFast.packedGroup 6 0x76406387930c5660348fa4877923a13242a685252a1a05c410185890afa1a4c43b44c989921fbe10184e700360054282897889930ecc48e8709122654342a6815b0ab2112c00d801507ca0fa4264938100ee25244cb899f0fde254448249978896080c48a89c9132e26ae3c985cb22dd267e00d801500ee0ecc27387ef1212246c41289072c76172c48886a106d655a23f7c0c703ba01b44b8899d02560c6c3f796a692e30f8c1f283e90b96597c77884791e1525461f183e70c42605a4a4c559089624f44968793127f18ac2e5915a922724fc22582031292244ca378505126626f426487930b9645bcb49493f923a112c101801b07c60f944db85250a9a26f4a8685cb2cbe437c9ae8f8c91af112c10183e507d2235a48ec44b13ae1e4c10189c707ca0fa42a689192a1a26ec2e590f307ea273c9c0899b22de24ea267c451099d235e34f86a1300d2336315862f12e114f61f283e90d3e1a84466444b8406272c2c4857d2a1a112c34689e10a7a2764c0c89510a5214dc43bc02107c600541f290f5023e43aa29ec44b13c216242be82030d1a54344e5801b07c60f941f48523127e14f487a90eb26ba478c48e453d89ce006c00a855f12f1112e4e0854d0a8254344ee9423003600541f283e9089601dc4cf938121d1112e49f801b07c600541f2891d00ee01b42258eef1dfa101478b444b923a0774063812b076a15044ec85590406272c273852512a208044d5815b08961ec428487d719a63baa101c877138221dc48e893f040614f44ec801b002a0f941f3879b0a92235c4e9807700da0fd477c8ef6935b01b4486497f89ce1b3c36886a12b9121de2c3858310ee080c2be85890f36152446b893913a2172c88182030f36152446b950d0a7a0f9c48b981b00da3c1246bc3e507d213f4bc3856690ef21dc46b892a92f301dca8a496987660edc4b4453d8a7a5cf246bc87712165bfc4c0487790ee080c46b84c92e7a006c00a80772a1a43a449948d78aa6080a43bc8d71222077c3ca812d064e080c27383e307d215244bc866510ed25e64888795064e077c2738e3926fd258e3c993a491af235c4d9495b880a3d6a46bd68d040514fe0eb81dd1209080e27385890afa1a3c10189e1136a4fa44b188d70a8e263c4a084fd13aa0f0400f802107c600541f484c5023a078c4ef87930a7e276c193895b11a2467a4adc97913be18b43c98559124a0edc451870926b226b2492c3e507d21a7cafc48d78406263c4f08941064e269c2c4857d0d1e139c1f183e912221e54abd81df12a6152c43bc4c501f64c5ca7a420384060edc43b84e727d216242be85870b0625dc46b893f125a1e34aaf88d109fa24e42ad895b11464eac492495b8c5a24f246bc5890afa1a3c01083e3002a0fa4a3588d712b6244246bc97f136621dc4bb85890afa1a3c9bd883d0fb6235cc0e497f90ee25dc2c4857d0d1e25fc48887912af525fe2c4857d0d1e00540108171023a21dc4d9897730420f8c1f484c50a42139c08081d727d2465c198897f0f1a19acb25942509fa26624bfc99f23aa46541c889aa92ef0c1c8cb897e92df0c1c8cb49258e0a503a101c8770406447c00f8925064e25da101c8770b1215f43478203127e25dc00f87912c71080e43b84e7136616242be868f0f1a25bca1d869f275a080c481543b89ce4fa42c4857d0b0e160c46b84fd1271235e1c0866b0f1a139c1f183e7040655ec0ef87692876235cbdf86030a42605a4b7c01f124a19ac3c684e727d213f44b7937f11b621fcad1896a90ef26cc2c4857d0d1e24ac43b891100420f8c00a83e92e8251ae08e968490ef0f6419684e727d216242be868f09fa2614a3589432c4a1f5c43b97d8ac4b139c1f183e90a96589426284fd01f660bc4c25639a6f620f43ed981d2af7139c01083e3002a0fa40b8957b023a58e2c0ec46f09ce0f8c1f48951303a589426284fd01f6274cc17c12d29e924b62c4857d0b0e160c1f283e90d3e1a8449c93811259604e191832f07b114fe29f9812b05b07f493a582b8f820352c14c55b0ab2273a876c933025a26e2874c3e307ca0fa4874981b07ea60a477c982b00da246c876891cb0570f8c1f283e9127e24f4876c5cb2cbe14248764ef987ca0fa477e85091df160a6273891913ae24ec42989d8b03716242be858707c6160c1f283e91272274c48b89d1139e01b42e5981b2cbd43a62c4857d0b0e160c1f390e907ea24e44e9891713a201b42e58f04a1d30f8c1f283e721d15bfe03681dd09ce468c183832d2dfd60961969580a81f0f9c1f4940ead270f941f48995270226e2483c3e507d2241a861c40d0826430a4d3c3e507d204b409589a6abf31a844d355c98b962672a1dc3e507d21a7c3509824a81b18bca06538589ce4fa2466c9cf2702266a273c4e507ca0fa427384dd038e2334afc87770acd44663cf8566929b572441849318c565baa273c8cd09ca16242be85870b06139c49c893128de4e649c289d309ee2712498c8cd09ca00841f1801507d224c4273894d0b0e160c2be85891272233401083e3002a0fa44e2811f020644647c284711f01139e46684e528765a4c273543b919a1394c14946f270a50ec49b84e9127d50ee275943ab05323342729398b02b1e4494d580587ea4b0aae7c7970c7d2336466854709cf13bc2738936919b60144668547302a) (ReplayFast.packedGroup 6 0x24ec2a08695244e25020a4c11f303e007c273853f02021c9435189c5301224542ad814900da602c3ee8e9b02ee566a392c101023e607c39285410fde273c43c89168fdf0f941f494eb123201b44dd83f51d2d1c962c4857d07c60fa434a8e9f244e1c923d8c93d0036005403b891b00da26249c2811f00420f8c281855f024627247758f0902123a6a392c06d123d1c26841908b081a3b4a367ced5080a3b6a1f3c407082642521e9cead1ff610347f843d1803e0f8c1f283e9212242142038ed6803f006c00a807709ce4fa408f98230dd20f4c27393e9003e047c1f185030abe24dc1e8847908f640821eac55f088d0f4e1f183e507d23adc8128407202d07de2e496d282b73804157401fb04207dc183811f0b1200840ad801f06260f541e989ac87ab007c00d801500ee0f941f483e7120e1b3c9c083d48d9f007c08f899913722744bb385c92bfd0f9e00f83e7132a24341fa815313390f9e08f858900420f4e10783d282b70f9c0ad801b002a01dc36784e72a2a047c37482e103ee1af42c4802107c60fa41608eab1d6e3ac476082c9103d1b3e00d801500ee608a1f3c3e702b514f63bf875887cf01b41f3444b88263f521f3c1f7023e162401082c112165ffc18f891087a70b04b77415b82b625bc488415b83ee25a41898991135a24344b383d3108a077c08f87c1303e26642ad812d0f62056c0aa899b303225121eac995133a243408f981f133226b41fa815283ef07dc189844b03ee0c7c48583d503ee0c7c19486cf07ce0f941f49381003600544c2895513121c243cb95f3118218fc2e480772bfe047a1f3c6cf07aa07dc18f830712ca0f9c3cb898887cf047c1d881df07d20f9c96083e5270260a43178985025a1c944c3853d02ae250c3f792f3103221a43fa47ef823e008400d83e3002a0fa41248a5d0fdd1fd694889888a7b18bc1f483e72582261c0ef83b1023e008400d83e3002a1ec43fa8839102e4ec41478367049248744c7853d12861fbe9cd964f1306048c03b806d1d3d1c960a881cd0fea080c40b81fd05211b3e0fb831f130114f61d8815728a50f561ea81f70626112e18f897a87ab07dc194831f07aa0c1c2be801512aa4c9412c81fa87ab242c062896487a7259c062890c83ef0c1c08f89110f4207dc1e942038d5e0c0a0fbc9110afa00540fb420187260f520fbc39103f5047e29e81f70406008400d857d002a080449b892f281e1b3c2a6811f1242543429280771f1a6042100c53d0a9a1fbc00d801500ee08041f283e9270214f42a0844b040600842be950d132e1c94367811f104a040c43b89d7123621e6292806d1d3521de1f183e50b96597c23c8f868e4b07dc22589a910ee243a100c53d03ee112c101801b002a1534a8680770e4a08044d289a9121e24bc43bc06d12e11c963f7801b002a14f403b950d0a9a0f941f4938103ee112c101802107c6047c4128725126e503c49e85252cbd20960108015023e580a392c99707c60f941f48eeb02061c767c584071f011b3e388879b073615449b993710eb114f629e844b07ca0fa43f793811282277c4d089ab123d14f636781f710ee14a443c87250a7a1c740fb844b07ca0fa44eb87ef0c564e04a078dc313351c9622584e70b1215f4101868d0d9e19a42918725104a442a392c44b09ce16242be82030d1a1b3c33485230a7a10ec887453d90ee1b3c29187250a52112c334878d0e3a15742c4857d04061a340fb84e72a1a21e429e89d70c56172c74194aa90f30f9c1f492c13032251a43bc6cf089619a49c2855f0d9e16242be82030d1a00841f1801507d2048c91c482587d21b3c22586690b1215f4101868d00420f8c00a81230abe48e238ec6cf0b1215f4101868d03ee112c27383e707d226f4a8689c31346172c33492c1221a26ec2af90fa8d9f080c4db844b040627343c683e907ce07dc4d292c1138e1c1410186a307d20f9c0fb89a52582271c2ac88d7089624fc4e446a387620edcb5144c9908e45fa1e8c3e307d2414481e847f203507de10183e507d21fbc9c081f7132e24da0fbc4c903ee153c1f283e90fde4e042c485870686606438e844b0d9e1e3438383b30cd20f4400f891107721e8ca86882510ee58843c4869912de139c4bf88db11a21f7c45181bf26ca1a8a1e8c70707820dbc4c983d103c2077c48143d18cd21e3427383c72f7e20f429188d50a7a583a0fbc44b040607dc4a585890afa1324346834309ce008400a83e507d204944a1912107a24e042824877919a5dec4b54709931218ac4c044cf899e21e4be246cf87ca0fa436793810fdd1b3e26481f712a660641a1955d123d07de22584c903ee1c24367879313bd1c261f383e90e021c24af889da8d9f13240fb89c3099207dc4ef84c903ee247c2ae844b099207dc49283b30c5605540ec80c723ea269c4a041f78766112c10183e507ce0fa4383878d03ee14842938529138e235c48a89c9268a145c0e6877d136e602cc0784e30aba229caf989c483ef080c0fb893703ee235c225878d0e0e05541d9820303ae6024367896d136e1574a0646cf840660240eb844b003e26dcc12855d1082609c0e141f786f6112c33484c90f1a1c1c39c88ed0fd623a446a815509ce07dc9b08977125a1b3a0fbc20303ee24aa264c5410766112c101891d0ab21c240ad8913099221dc46b89151392))))) (q (q (q (ReplayFast.packedGroup 6 0x43ce2fd8426846308c41e547d1810a05fc01680ab0fa2000a877c7130a3943b6387816ea1d7038c0bf802d1a221f3408a50e98c8e367a450d049207640c47d690451142412a869c4ef16b122860f484588aeb2f9c95091c288b3164c2f583df0a12191c450857510b621c422c40a7805a56e405350d18f121d541dd83a8a18b05a485bc16500453b8e7718407216d430e31696c2a13b0cd499250918b325c4a7eac35117cd3f4e3cd854d0acd3c162948f0499a70b246694f9984f652327cac4af27e53e4e9c9813108d93e4616795269f13063c0ea4f819f223e247ca84911f013e2623c847b1f113e467c98f9c9f1b13dc8e44f8b83b60c7cabe4ce1818e18ac6704f09ae061a32782c78d2bc13bf608184f72d9120960ed837f104a178a77cc9830df13bde0c791609dd701841ff4ee58f3e1404bcd464f8b0215ec2ee42b18c9e0ac23afc64905c6549c3af94389db709ec97f94c29daf09ec8f74e9f8c8e504a741c4a927e52a562d08a949c73003c99d4e0193da0c244f84dc3895a546a089c0e1058e044a688c85110da5182686c06b015133ee8bf88471036038432495270b2e45fc4ec884b06365082669c2e3055d2f7e2dd85dc9727525c2134a958bea1d3c140862288b31084004845893c319243d549df8cf615cc8a949dd8b96173c5a349db8b2200c41f649d9a2fe00c4a2b45df8bbe4f5a4ebc57903f527562bd81fa9383077c4e049d38aa61a1c91749a183ba26824e8c54f2731273e19396aa939b519c54a836f152d272e30a861b1305272632485930e6217b433d88c522aa206c9f747ad85aa04f43d649c7859249649e547ab8b2e124439787ab119d136e26d813309b92716387956c93871ab437c49c1825a52fa487c157121d26f627895cc8d63149c35849bba8224524a0049b989e21a7c193955e936f18b408f49b58b4258d24d9c59b0d2926b62cc862280c30184a8049a98f1e19ac190873719f652024d3c16d0e364e8423483608bff26140d24097812e17fc13349a5885e0692485c70712151ac60ab92672afe560226dc4db269e1ac415f487390e622c24d1cb67170a2e54aea8b989343031c096806d0e4a60aa4cfc53509fa159c0e3936a933b042418f84eb025a56941e1499b83ba01b493d96c29333010c07684a5024516f62de974e802b0054bf34997802a5fc230bc0150c2d265600a9346932700549434991802a5f5a4c7c0152f811c4e00a871293130054bd6416b802a05aa4c3c0152dc1261600a92d293070054bb64981802a4b124bfc01525d125ee00a966692f30054a824977802a4ca24b8c015274d25b600a91a892d700548774969802a4c62479c01511e51bc600a86f092cf00548da4965802a44f24aec015227d008e00a80228b1700542c546398c721dbc36542eb907a20e4413882d05d52556397860e92a70e5c08e495183be5bf249bc57b126d24ae27b892a90f31e4443c4817870e205a273c48709cd252e31695ce92930f045c948f9a7d623e2156c2cd0559251e3c9919e928b07847e949438b365c42490c795124124765ef891c92371ac448d494189fe59c242bc59710ad24fe3cd959e927b0784acc493b8d525d6a49cc015248d24de2c09652926713b486249318a4e5742497c4ef2bd924b6187956292570c9caf5492589de468a491c3072e09248619694bc923f075c94f491d8bf2464a15bc6b3056d246e2c095fc92331954a31491783d6499248ac3692d35244e18d96a68bc7076c2f1460b8b2a182a488c79b25bd243e2939360921b0cdcb02490b82aa26c2484c1e31a21241ebb883a4920b1e44bb74903818e4a6a00dc1e10f2e006a472c5cb2525235e99f850490a713e442948cd83c224c243cc36f276121de1949762899f1a9c26748258fca20ec1e1481f8e1e1d6240bc5272e5d1fd63c786090e6d19be0ee806b02890bae33782ea8fdf151c28184c08f6305841d381aa8e4b0fd4686471d866e01ea351c4d524911a26315811e8b1313fcbac458795da182457845838db21b943c4457da6ba460402a805311ed15062498481213914fe3c187790de9147e7c888e50a3e3e621e2c79128fe0f12273c48b08ea4342238c487090a11c486a43e9ae1e49121f2c37b19e10f8e1f1838106fe2eba1f1cd05070e2dea0fbc13d02823ae20bbd4490785047e3cb94828043008476f840d2165008620384051dc9007e00a86810d124e9a00dd2b92b31005601087b1003e006c1f1801507ca01dc08f81f724d9047e273811f303e1ec40108797003e0784acc883d25721f6c8769365126501e6036929a80430fa400a801b044a01e42be85830f62177427393e90042047c48585030b9e01bc2af817687d32444010811f2c0e25521e8c1df250653d20bbc02107c60fa47858ef11e2e11e44c141498f2e5a22010c57d002a57d400d801500ee005427393e9023e140c01081230abe0f8c0a4895d124604241e8853f00da24220a4c11f0a06157cc0f81493032005401081230f62007c27381770a826024c01891506ce0e740369235122115061f1810907a214fc036891708a2246229fcf091d350f461f183e507d21c747754177823e16242be858707c6160c1f283e9126e24e449d845107a23bac37986ed2186434a0a4c015023e140c01081230abe607c2c4857d0b0e160c1f48825029224dc49c810b29d6) (ReplayFast.packedGroup 6 0x52b601794ac926f161449b563d8cbe5a4a85cc27b2c79250613e931691f351d447c4281850242e2099c133128159ae1a8857b04f215e4b358268a44b07f491247f183ae1fc29d1c02927454cb60eb932cac3f0c6cbfc557389d65fda4d8c38d1361435ec0995729f3b173cb8d4f83890a3e727bfcf831efe587a7c1d0d721ba12547c1570ba8d2470a7cec48b1f391fb60eb87eca6c305549b05705863a0c8c589570397f20fd45fa56ff92ca0c02a11d4f50751435623e942321a95bf66ae838d172d5b861938d5aa1270c8418f8b24a10f102c8414ed9a10e3b642039092ad97196426f566184f25982b64c0150df158e6b1c8b1297d32fa455c56aba606062ab53cec1082240821f2c3e519ad245648a975cad47257426f542184f647f4bb9524196820e1c60c5239a47250849208f80aa8b2524b864d478d5a351a629d54518a55a169848246a5f34be43c45667987a5a146185609acce582462a569b9306545439e8788ad270d5415e568b86aa53daa31d4632da55a161c38b4c9f1b075c7c652c9825a4b22b38c12d029a1c943eb566787020dfc5af4907920e0eb2912c21d2449594ea859652acbf16f4a475653843e4e4c1fd499d83be2672b27cfbd08263a8a875c47d21d5592e0e6809912c958eeae68b77070a2e0a1bbc37716ed43d61b5838316e905961b1816521ea0d7ab1ccc01062e348235ac4151d650caec09832b063a0c94588432b86560f62197c6b50b8d0cae197832b15c5118e2319166aa3b00eca8e56358dee4f1437e56258aee160434647ad80521eb20b5c06502d558868ac83fb001e13fc8a156058bfa1e22b01d00108223aba92cc06124b207527e8d29f1fa259a2affce8b089609cc752424d849a4cfa553caa7155a0c8455b55fd88263afaafcd00d1d5e104c80055f3a01a3abc1158fa4a41f3cac7fe82751fd9445e88b96cb241d57c68c39130abdb273455055eb9c2a369c2098e2a930b01944c255e19bfa09c471755d784de3f22ae8cf3b1e5e101479855cf9e7609d482955cd86fa0e241c58b9e92b73d9c4ad8f5cab933ef47978273203d56e62c8858d203d56b67dc8ffd04e63caaaacc5030a0210b42b295a12d8d184e0e986130541024e0499558ab4b01b4512559f89324fca777c4951ddd566e9ad830493b3125c4ec53a7aeea4e9aabfc161074d55f62cc950ca37b167c8de46d38f261b4aabdd5d7151e042c566556d8b361d04ba6471586ca1c549d24f9d9efe3e72ab5c59f25d555a6a8991f8aac71e0c3bc86f8aabf1c5438c8990aabb167c8fc554fa9be1bc2270c5b909c1549e38a8364aa0b1df4a82551593061bd2a86d7f50c455416300935aaa030e5419e54f58e3655aaa75c5a12836188aa65c61b0c2a4d6a3f6c1010fd9530e8c39248a97f196490f547fa8fe43d24ebc26304ca00444eb54bdab7e5c2c59153a9a75245eaa4dd77523e1525e0518b7ea91f01842005483a90607ec007801329360ffaa41c5770af6532c1ff547f85f60bcc123546b8efa0d5418247538ea6503aa33d35b0f113d3e3be83550601261e00b89869e93274cbe34e8b9e923a2c2098f4ea8c7003c74b54578a0201841fe545380da288a97fc1f303ea003c97f543b8876538a5f4c31317d150e691282209e933d247a6840d1d11136e0d684daa847124c7c054219f02125c91c540f8392073ca47540d8be61c542c54987801e261a97cd2f90d6a162a9fac01923314fa652889eb062629329eac58504d14eb6b458d6aa74f196426253a58e32162a9c2d219088d4dfe24d94d0a6e707940d250a78aa6111a846d0a70926125484650a7a112125c853537189223dd27c7c497092a435a7bfc48d091e12248704e978b7a0ffa74ace951f0e3a742038f8e9d2b3a5420984051d2d3a5674a840d1efd4d6e35b86b30b152be63508af88bf717ec3c45347a41a535a9a2c6db0dce1e224e3c649138d198e1a88662a6774f5414e532b8bea162a994c4f70212052a925c0f912710d5e1ab83a4a1730d5c04987aea16756fcb85809c9e371d0c3a587889e030ffc010408f811e033a779cc8b06262b6a754cea9216610248564ea98806103c85c4ea7a4960452752cf1b2a9e3bcc2028f0088973a94754844b1d4d3aa620284071d5149ee4c186f68043008493d90aca633171c4b352b7a56e07ea98bc5a329694bfe2bb8220a5d3499c31152df83fa087497a82fb2fea162a969c7990ead261e00c8986a58b13fc92452c1839e07240d3529f8efa1dd437b5287a50e0e141c18baea50f35741c78b9680bf023402f932aa4db545c8b2496d8efe250c3ac48f78b3217d4936405f811a23dc0ca805f12d949ee85c84131dc149b631183bf052a16ec2ec926793061bc2932d7750b15496626c83fca48f12cc3485245ac5a25e291ac0eb0045484639787352021478e8f1921113d6042c4f152118206042450351e393ea29540808a0aa3934844a0b51b59e6e102479851a9a9260af4098913ca347259c3aa519f8c564a4a389c71321e546560e881cb0349464e1308600a2df060439a8b82a2934d6c898513f930244c206ed3f52b5a0372693cd510626349a89ec203060616dc2ec51219ff205fc795511f848647ca887d1572811440e35695fa9df3263c77c5027a08a1cbc82548a1a04e3eb42d988a0a1f7505cbe487b6a1eb4bd415f45158a2a)) (q (ReplayFast.packedGroup 6 0x1e0c3bf893901d65ad2583c3bd07f6594cb34950b07fa160402e835a960347f49b4494997662e7c00d8ba6926b0ee41dd83e4922b2c041b48381160d0f961f28935129224521f2c94907ca24d24aec95d0f113b6676c811b035534c6bfa966f0f1114f63bc853c9a5f34bc69886a71b2936c670a8e230822103c6d85841b06a137ac1fc50106814f7e00893de92bb489431a40998132257230ec61d307b259c3ac57fba6a244ccb9cc65f26ed0d6e0ea835b301156365d58b97141623345d0538392ca0c12882c70f2ff544061a58666a1fb187c30c935b24720c121afc35f06ba1dd40e28566a1c314041fe50cf9806441c50e44e7a7063082238c47109cd350eb9c8d5d06d2350a238c47121c2124486750e188e2440486e50b195c22bc41b78ae28cbb51a4ac7865c89cf43f427390e108e6441232ec35f06ba1974ac64f7ba1623deac1dc5cd23550f4609583d0b073058c28c5837b06e563a886c413221960dea348be6b06b1df43c1878525f1433e23d90cea1f316f42c550ed98e6329c1938ad2a19b0064876505f85aa3c0e78190f9219a10348724d5b9ab6417c19083091a55356e82f8d19061e356a82fc3d919ce0c546664f6fa0be0b541648f6ea0bf417c7be583380324f3282fc2c720bd60c625993d6b05f3cc42038e869d2700c40158e92b057259c3ab58298b3e07ea8c7d18f0c1d552e009954aab0f03aca7b4e018d5a561a592c6c50b1e1eb2384cb2516160c8457346cf9c024fa21f3c70907ce1b3ab3ec01124c1144626b85109db344a4b3e912513093b4e7698ed881df006406780eea0fb1d042c15073a0e63b44209907cab272a341898b4ea157564c85587332149609e808900f0e5e402ac12c06d1559608e75d9029080e406ac10c2e315bd607e79d84131d0d5b2e7b48f5304e63c7ab52cf2b1f7209bc7f6568783de008a9b8d6872d4a28220b5c1cd039e05aa846ca1914020e1c5134f73a11a3dcc9b88f76ac9708940935605a7a65814a70460d805e1832b1cc5ed0c1957b60e9964aaae31c441d24f6d859a0b5c7b650878232063c03080228d171a0c345858a9dab02d4057898095572aac5564989adde0c2a270c4e10b162624b654ed39daa421c7694ee39dc642ba188c59d27850c2e1858310939b2734af68b1306da2c1a0b7c01902dd4eee2e78c6aa3a310d4a714e91897247448b94be9ac7255c45f4431186224eea0fbd2091d2207da608cc1109ea13cc55b4c1198220272c0ec0a31d15606e0518f2cb01f018cc074c1189f23042c0cc12723ca5d52774c4151dd1550625d9540b02f0b241ec58138f12545c31a41f79fee07dc7b15811aa2e162ac07d58907f6542c2e0830282df005c0b7911cb01b4d6c17f5599a03e400413a8f2e9d23050c0a08e8e97c718542c54aa9805600c4748495f8c122cca33ec5f90bfa45ca33bc06b03ba257a2b6c67d0ada19da333c1df2b310c5e333889c86232f8c554430b86160c5c571831115bd0c5e194831719914746329873f13653b5620884031da91fd61c586090fea474431d580b956e172c55a40f381e60d8ac04c0ef05815bf615f81ad2fd90f8e1f196fd19cd3e0e7c18f7ead731614b5c5711b0125c446ae837b1a696026b88838706da350a98cd4df2631601e316862b16d15f76178835303a94a1e9438c63189e0e1c5ab577b8f0a1dec37a55058f06541292ac57724a948e6160962d29ed43567ac9011059e3f627c0d2391f02125486a561f8f3e1e6c34855978f3e5f72554caa906122ab237bc7850ef61bda850d61f2ef5420e84190a0925f1e4c4974ac5873a06aa276c4ed2b2e2b22276c4ed09f22b125f1c32317c5600e2d097f50e7a188abfccff71ff610247f857f78e7e1c3c8798446afe33d6c23c8f60afcf3d9c82a82cf1fcd5cfe1ec85d12e7d5b8eb719054afb33d5c7ff82cf1fad5f5e9ff8f5eafab52b47dc430b86460c741858af2aac31e6437b54fb8e9e5e1286fd56129f6437abe2c6570d295f066738ae706522f5abdfcff71fde12347ab57ad8d2a17eeb1697748bef17dc2fd4909873a2422b49d0f32a0e5e0a0a5c10102955946b498031005e3c7a553c6ed23d10cae1958aa72ca258061969600aca359445ff579b927625acb4d5787871e0e0c67847a18f424e32337c7db0cdd425618e83231615420e841908b08064252841c409081e420ab0fc5d12c3e359abbdd61f17f953eeab094fb09264442bb7c7990eb1519e1de9466aae30ca41888afe97d32fa4b1c4cfb892e33eaa9cd5392ae25f52bb6c57f0af21772bb1c77d0eea1bd2baed233088d5d6e8088f59092e4002ba8d00904ea3cdaba7c547098d440623c910095572aac1b78ab8ae7b3ffc7ab84971fdd5c6eba8971b20321244822569b8f325a6ab8dc48b090e406ab88cb8f175e0dbc5cb570f8396068ab5cc57b0c4527764ee8bb10ba22d12491c9232d723fec3618ffeae1b25ac15056939e5e00b47ad561f8b9e172c5ff50dfa1ca125486f49bd8f2a26f2b04d35b130146fe10f85c5237d5016804904b05ae3d8a44dc7911205203644d880d2801017ea02805e9dfb075c77e475f85aa1d7a67dc2cf19f51eb624187ac937b0cb44de49c9859a2722485c375121543d63c6961e96a343d45a855cdab9a582287ac37d21e93e3e2478f8ea6530c9c99449938af2264a7cec7971f39) (q (ReplayFast.packedGroup 6 0x1dfc3ab587b8ed21b32c3cc79b0ead60be7b3982f1d1d5cee1fe83fb001e5ceac3bc7312e4f17b433a56e5adca5c9abedd7db230d54d62fd94d0a2f3572ca9a8c3c93ab004c4ea487590ea45e2378c6350de1422684485411ee955c63aa95710eb961be37485e0ae6715dcb9958039d2a0b44010566792ce5dba88ac021089609bc74550e7b0de3afa871d11521ce43942c990e2a1cf16342c790e6a63b1dec98e55cd9ece104c74746758b2619d29ddd5cd277558ee3439718ac0743f49e69754ab83580c8045551aa065b4aa95d5c107f54eeeb1d96668f570b243d5539faa5655449dd49d393a64e7a624cc4906e62d4aaeac7770efa262c25c8756812b03d404a4b938efa1dd4c01437186e20dda04ac0950a262e4a38bcebd081640aa28bd3a1243209a438b85168697172c1a54d1d994a3474aea8d5eab2318dcac85875a0423ef47ed89c9203d61ce8059051209e3f944e48fc6b0e300f40fc4af984564152069c1bd01a5200e34f8af8829b0774035823310060532c37cea31d5e3b044e48eaa88bf007422f96a289b74d3c26d578781624adab1dd7872c7561b630a92f8a1f35fd487c586b892211e4821586983220472c33c6b70c653eae1158faa9e4b3a1c1158f24a1830f6c1ee90c0a893512454b56d1ada22c22842c47d2109619600a89830c65618e01d8122b0bf3f5c7f682cb1ead60c61868d20af9f0b8cbe754558812400a85bc35d28aa42dab45c92310ee0f62a9ed53d07b1138e09193c709c5579681e847f20a1023e149808e9a6f2e641b98d36a84357b41014d27a842523268bcd171a4d3bde0e88ef69f0713947c14d3b8dd260c2626c79b2c2d18a63ba8628939309c44e449a189de2682231cd3b1899059e0b384629c031e7c70045f98972579214bc5f9052d145604a8514a8ff1ddca3f51a98cae46a2103c2cf040d59c62779670a4d70764935542185065082b10c5b92c413f4637b8fd0aadb1d24ab6496d8ef225b222cc47b08b13c262cd8f089def071477b516d89e245b24d4c381135118a63bf968a8c4f189c314889ca8b722d42b65223a8b615ec9114d17865a345a779cef3194d02660e681d301314d6e9ad985e8a7b14f4b0d4f219e82060c0c08f20971b0e241c68c6286e30e245a88371171934ee1be8371071634ea95bc11b0232008a079c2bf01e60af27b8c5a3256d3d067b8907b02fe3d02271c0e709c5617eaf68300abb717d491e92d086ef2d4466b83771861207e3cd8539103d0a5e14b95daa24b083cac44985a24a44a44c281a8b0bb61741ec58358eee60d282cc11d003a5bfa1b1d40d06c521dec2f88769edf3dbc82c569d85fe0bf43bb969cb0c33fb47ff82cd1fad617ec2f8f6b05a24042c2fc2d305aa3d62c2ed0ed065a2b32a9ecb77065a2a428aed53d19d921de7f68fff05ae3d5a337c797079621dc41e81bd0cdd05962f983bb22ba05941de82f32fe960fe28193f2aefb5df479b582f84563d42796cf2d1eb2401480590eb200d608eab281a48d63113c358581f9d1e3d9c2068f5caefb04fc74355dfa07a3d942419050a8b751e40b195dea1773b0475d847b1d6d25de21b815c842308444bb50af848a01ea0aec15d2efa01ea754cea9217642baa2cc01328b21604a2d552791e60a6c0e79526aefb08fc0ae48d791ae0cf2ba4c197032248327bcc4951ef1562e350812b2b155d0e12d9850ae5b103c79756d9a05e5d2476056a78de66162b40d81f1e5d594ec2383e4a5f7146ca0350fdadb243f4208977c960f2c1c7114ccf8d42333a87eceb10816404a763d82f1e5d0576142815c9293159c0e3975884a31014763415d82ba0c1c8ea82510bc2424437986eb0c4210ec21f89d12db25a9cc1196030e665bb40c18949141d2c1e70a84111b4d2c0625e968108d90946120815d84a247540ae96d32eaa15942b1983f160e0ce20aec62123aa0574143827d03de5d542b2855f0dda140c58080b5816a06aa580c121216a57e20aec25123aa5d542b2855f0ac62c041438235243606a489481d102ba43f419e4b01aeaa188413e828703de08d42d1855f23aa0cf4afc83e516021864216880126b6594caf683e3060a482e262861f89fa15d2128d2fb0c420944ba1843b28fa045a128d2fb051609b41a18259087e187cb96947d03f20084745844b1d2a0094041825102fa482c0555743a3aa0f94baa8021307e0336ba180cd07f94beec2e843f261e09f497d585d8c42475430f827d2e5a008411a81ef07ca0ae647982b930a15ca6b5984c4aaef5ca4826451bae5a018c2bb957682d714dc0b5851aa38f471c758534b89fa4d2ac2dc1c90acd421e0ca9086b0b309042f05857a81a2e9c15a8364b0ab166492a85d8b0a71cf43a2974cad035a04263585192720a6ac27c5032a294d660f2854f26b1613626384bd01da481ac25c54f035554563cf9514b093405c810847b20355caeb91847d2e553e4e2c091c31f2502d609180e9035102be05780b50045611e01d961d264603a41ae5845a49245eca03584399ce34d41b98b96abbf488ca3c858121dd0bd688e82f52bbd5cb603188f32e5a0a6ab5ac041262142d61f183e50cba3e027bcc4911ef13df67be84932169594e9ad959ba8f6481c0738304a6d3506cacd833ca4970a6c0e781d324952ece0e781c903452e9e0e6835306092e7e14e88f30536) (ReplayFast.packedGroup 6 0xc7c56d46299daa44a418146278e12189c84996e08c4f0f641968ce68aa31e642ea85d7305515163bb89ae87430744b87439b8bda380a17ac7470e7e5dd4c0842818f2a1b320f6d823035506a6b9985a724c902de05b81a90746453a0d4c1a90aa210e40d541178eba1d6cb9985a712cd02de05b82810aa21d740d481ab022e52320afc33d12f60d0205bc1ed050206a4a3785650f36154405b86ed0de61d543c082f5088e064c52e94572da502de0f683a107360e8c14081a928de15943cd8551067a0d041de815f0eaa0bd405b844685eb14544d2415f83da0a040d4946f0aca15442a282f5034a111c0af81632a0d0bd61d0833d077a0d041cd83a3050251bc2b2879b0aa202de0c980b701620bd22a2c1ed07420cf41de956d0e821e6c3c486b92cd20e8ca5896d285eb259417a949f29be48bc3aa96050a890bd610782f48a8b0c1414e862900325fca0f6c3a3035251bc2b2855103da15140d2862710262974aae83e694bb15949a348139dd615dc8f6454583da0a04a37879b0aa207440af816303261514280881314ba5c1c37485d70baa1b74aa74a5daf6a59a43a08fd09027140403d84472a565b3a2a2c19302c6057c0f682810f361544223842721e615e42c297d30d2606c4a95970683db0e841d182810f3651bc2a8854503a2057c0b18193088e07b4213950721e615e483e956d2262314cc0794af2bfd15161d08281035251bc2b28551034a1514938879b293e1d4e3aa93290e1a1c2c4c8462785021e6c2a88781293e1d522a2d131077a603c9a3955d2da50a062a281a90aa251bc2b293eb034a0a041d185a303f6003c47c875326124aac21b879b0c4e16042c283ff102618d414d82392da5204e2c2858125d261b49d385048c4f15140d4855128de15949f581a505020e8c2d181fb001e23e43a99309255610dc3a1879b0c4e0904c4246278b46189c9128be28c4f0a6c123924524d915160d48551087e06aa0d4c813085a204c2148813035207b63cd94950a8a5ac41cd92188353204c217881328de15943cd855103da06a428a875a83db07b41d192ee8c175b741f641ed94ba4bb407d879b0aa21c7c3ae94df0eaa066c38087810e1e1c2cac3922d03da14cec24986b2bc907b60b8936d0a6622344498895109622bc46581ed0c16408480f94291f79182e8ff885720ad07b64368f3f1b763cbc7948dbf1e6a3c9c79e859707b607b432493cb0bda182ca36869f0c4e5c5a976c81328de1e6c2a881b1096212cc97683a326be43cc8c0801707fa528a9b6c1712036413c7e394ad26d9528eab596d2a93b3ff479597d51fdd4d7e2168812a5db1544216875c9027204c1d1946f0aa24d7c05d92eca6bf18844095329a53e1d52978d80f2701204ea37855125e2204ca3992ec90274bc42a89475102514c67ec90052002401c298900aa5e315440cd843f25e14bb63ae949d088d49fe9f18557282149e680492ed20193a9e2378ea6a1a718ac3168cae9d4f487c2384e9f877a5dec19e4e4b806a560a61dc57b0aee53225acc1ad27424d7a5a9c3e11d3d2d2e0ab927e917f3fe47ab8f2b1fde3f5c45f8ffe951b5564a21491392262a3259ac84707d9280e32480e11d4d244e5018b5312de2cd45a580c503ba244c5ac812d09de30ea5a9cb351696244c5ac812d16a6280cc4b8e4b00da4d943ee87c71089392e48990d296bb04b4277936489e3077c278869f065a392a5adc07b30312d56062862d133521f643e9804966b2cd45a9989712262d642778a03166a2d4c09693650fb620f449e8b5a969f04b427796e6966b280c5ad8b5516ba244c5ac94a3166a22644d58b4e96ab2d540f3938b166a2d6c501891316b2077403580c724f1244e4898a0296bf603cb11491392262d740ee806d16b614045aa932916a6079c7e98b5f0f1e33849c58b34a653054c00d83f32c46564a489c91316b618ac5aa5101865a4402489ca0312262d525abc1dd00da13e43ca832d169b5dac94d491383ba01b4063918d0f8a1f043ed8863122611345a783f3269e13f45ab93291699626e063918d0e4a1f02c4cc1e7271d625e18f8b4cb12b0e74a945813893a4f1a9eac2bb057a00749ea56c98bee604a12ac5ed04a926264c4832a92a30c7c4a8494bac52252aad8c79913961854b64473b8f221cea933c59924ce510a4cfc53b27210a4e29a845b133e159c3be95b080bf0a4c02f55318dd23c2277fc2cf2a611ebe13e92ab04fa168c0fd80110f5e09f42d194b50e2210dc11f824103f6003c1df879b310920a648988292b4d3ace2088efe977728445dd8eb29dff100c77f589394224e7c75e4c479356311a4f0c02b13c162462e78d9a82234b0c08892f2abfb57f480f588f895a12c4223588d8c5a5912c45c5fd04cd595e3c482f72cad318662f85cb18c161b63a5874330d9584627e958ea04b19b4b224717a04a103481f46b58e2e102435a50efac223142624c4c1086a130a5a8d5a12a7e43ba1bbd6df0abe5bca1b8cb5106e231241bb58898e66484482b5887a09e1cc482855cdab9a3d6aa44c3610efa5d8ca4458859d2e5b4a4ddc5091375620e013802d1d1d62062c9858d20a94c663aa922f2631429e2a990f3214d5986b3083ac841716bc10540ad815a2b0a879c9c521e61d52056c0ad1d29177e37485deb0ff34ec37490beb0fb1ba4b9847578ef2)))) (q (q (ReplayFast.packedGroup 6 0x5a3c426408985f206cc2be92ef27d6271c0ce819b0eba06540c7956b229e09ac04481d52bf20dacb4782f106b902260d9826b30c600ec4e38089210e15f4ab5914f2da50be60d992ef229e4facab592eb0af6271c0ce819b0afa47bca8982f9129e52cc135818f032a447426581710af200ecc0986ff253e44ec4e492b7084e14ccc398c4b201e484429849c98162271a17cc26b031e065488e819b00765a3c1ae9377246a0be4044835a929f41ec3ae94b319c51bfe135818f032a44740ce85332f0e189a2bec1b304d615f2265c9c7032a066c0c7894f03664bacab591ef25de09ac01d84cb047e08dc90692150df61bfc0588969246a4522265c1b31392271c05892ef033a066c975857b229e00ec26593c708e25a0cab5914f189657e24e4c9c7016206cc4a7956b229e09ac01d90871dd9271e0d989c6929f06cc4a789c7aa96481a4a7c4e503664bac2bd85772ad647bc9f5914f25de09ac01d819d031e066c0ca875d0162132c4a79391085e1ddc3ba851d1dd6579c5808d8a929f453c37d823f066e21361b595f88997066c0ce826b00765a3ca34835d26222c04843934e868f3f6480882c91fd906ce14191d529820d1c01081b304f60a1c14184cb067a02ecb1d9652899708d413d8287050602ecacd95d52ca50d1e01081b3047e0a0c75792d50506403404d84130872472a0d9c02103e20a1c141803b068e02ec090947b240e5f2c71c916b097606cc7f684cb026649e49469602899744c415b96ff2baa1a3a0d9c121097612e423797cb050609ecc23947b050e09b401d83e50d0e5754b7f913109963ee40d98fef1ff2335c2ca88ab11624554426825500020fb2462d2492da5132e4a78fe8868f02ec01d828304f627244628cc720223fb47ec82c91f76026c07d84cb024a03b4803834708fe11ec8e5844120150d1e66d8a5519ce34045bd83470f2e4ec40f08c7c89970a0c80886491fda0b24143900f0b2609ec7dd826d08de481c71c80ed200e132c91d84b12016400490893f725b5132e23790111fda0b2480486c707b2271c37d813309964f348014da98076073c77b4cc7a16e5a3c71c49c9918a09ec14189c92d1e611a4e4c283050e2724b8c8da8939336a4143828327c21d724a7cffd1f960b141a283d927a2331a010d25d04f60a1c14198710af6008489989c9033a0d743ae894f06720c2c83d8ce3b0c206cc671494f929e48524e4d8710af6008489991f324c601ec92e827b050e0a0cafc812108de01ec873987508262722010c28323aa47cc931925d04f60a1c141803b1b6200841958ddb017651ec82c4ddb80f6151405d965320e500866d8926324ba0a0c37d86af2ac2376c25680210c52566a6edc03b26224cdcb7f4db1a4ba0a1c1418341298236c4b8c80209b630d0435780bb2b3500868f9926300f609ec14180bb240e594c09991bf004127267f390531f92272482a4da981760f9252ed86113c30b141698fea926b104c83648c581d602ec90347aba17e47c21cdd845048d0cee83c8ed1081641d2156c7770efa1e0c52e426b84d611141568db107361e04c3c89350f5509ae04d84391b620e6c6ed826b1c2a10fc7098e331c1e38946fe8e2f09222722156c4391c2a0ab403d935d048601646fa42ad873606747128e330f560cec04d84391bb609ac70787331c2a124410e82cd0c924b6c462881b055a0b8c70882412bd50ab61568dfc8f5736c4709433b833a0e6c04d84391b6209ac70a9231067627847288e371b5238f47238e4d0c9200ac3d549e19c66383c6d38e251c5e0b344f0507f9c6611fc7104db1813610e4135828320fd2c1e25893f287370e6c946931530fe2c1a1cdd2ef050e3e64a4f803b1b624ed41de912d2792384c708821d0ef60ef43c283b9226258d47158e0f1bfa38bc71095b90b5e0b141cd4db1a4ba08740fe824727ba4c546d8507fa7a607441dc819b120d41ee855908120f61cbc83f43a399e20e8c5bb53a789ea58aa9bad7b907ca150c0d5534787b2335418a8cf0a45300bc914511b8302124c6e3c0311b8d3dde2d0985299af09b4a4f827b050e3fb47dc94a71ff930f69fa94d71eee446a617c5992a7e4d1c2ec4c2d8f0e1de43c1957c88c730cc5158c2d18722bbc61b437986f2124c246904486f33d8c2428f6486d7118c1bc8cf1187a0dac67143798e3e30bc1bc838519ad4db67ed8f5b059e40829afc08527c90d760b097fb06b94d1e37786dd2af903a60749868a5db17d4b2c8268a5b7165c33d495381d6254c9a850c5a18a4872945d28b2bb22ce2945c1012c7d2d2e096928a8ecb04b40eb85251696040c3b2403f8b4a12bc01f526da2fe0b54a2d884aa4cb57b4a828302a48b08fc8cb5237ab0a111a5efc23917bd48b62dc910d8b3650b2876c17d122543963a794eaa1bb1684b8e961b268a53aa86cc4d52f69424e01a9140847b08f403d507d8d5e558282ec7af26e93f4612092609eef014c0078ef7032a48327b6c08310161ee445690d901560deca084f1583323baa77acf6d1e3a3bd42078f149edb3db4208910c9edb439420a90dc9dab3b541c6838717a53b5659c83811675380e5f3933e97c7503499592df06c90bd62cd86e909560bd4bdb4a5d8f12160c96d49af8082604a4d2c041278d25ee04295230aae4ad2409cf6d20ba3dda3a3d3df246d1c26c2e90ed0642) (ReplayFast.packedGroup 6 0x874708943f1066383a12ac255251a08247088ddf1b4e04f470983bb07722734310854d2639095605d83a081a3020c1dd81cb03a20ee406882551c56384c71782ab1c26377c1048e1105a20eec1df950f1b4e04f44a742ab850e068c31083e484ab020ca1f821d07760ef47158e131c1e08241a297cf1c21034612480830c0603441358289222e4bbca1f8e2b1c2638cc707820914ba36c20bccddb1bbd034606882091c550346301808307760ef41dc8e2b1bbe384c708928d05a203446d38e0f027a0c2c89893ed0aa20bc2068c2490c06384caf08e150b2a08741dd83bd068a0b8c0708c3f0556446c144881d1c4a202c21982551c39020e0418ddf1c560d9c10e80d102f2383c1048e11058e0b8c63841799c2a0eec1dc93f92882388483f8e3301c6165c8bf884b116a04ec6e393b72db504ee16a82091c210346068809b1bbe38541dc88f91c5e05e409d93f92882388483f91e703be0774b4a8a6f0aaa465209dce0f1bbe08741de82091c220b1c09d9820841309049dc40d1aaba36f2041ce2b287e383c1b3821d077a0ee496a8e1105c6020c664872d1499020e10e826b1c5636f4a3a8e2f0b3e4714112943f1c1e4b5470882e325d609e46fe928d1b4e01341048e150b2a0f6c2f682e704da020c0178d9d06ce1e1c1648e891c6603442fc83af06923892104c20904a53a268e482a721f51e96070810c8e5b078463843af877a0ee457d4349843a0a340f483bb075e0ef41dc894b1a260d24153915b0f4a1cb48a64c71877a0efc1dc8c711992252c6684e85aa2e1bf2728c4d5286d20be9f9867b0b524a64257882e967360d4b5148f189461b52395c2d70e5520be4179052906310a481b482f9d7e1054824482795222ce40358a068e571ccc5c14721a3c60274035928a8cf709048f9859f251a17742f085b90de63c4a176c3b50d4252a2103c3df010e4cba0b9c49700620f6c32480e10cf647fc4ec8dc70e561c84423884b03ae05cc40d88b51f223bfc9df812b258e1a844188835105e209c0e188f105da02042f382069c9b165488d455784ea17ac04291530aae5f3212ac271068a021c12a4e4784ea277a43ac0e310e938f6016802900623a2271bc2db11ba56726facf7f1f1e3e0c249910a93bf1cc42c989de9bb705f47094dc3a0aa19247f3467b8b2619ec92791fe9b631cc42c985ed282222ac8aa881b0c924fba1d5cf5904e23d4a0c7c3ab2f96063c566d0f3088d21f643e95a2929f2b84566824b157911663b0987a888701ec74743f1a45e5372005d1f3278a3dac88f8f670b1e52647b0864707e212a47b2846f046e3d440f485af08b23da421884431ebe3c7c00585ef129e3d4a22cc45919c710a47af4cd78b16259cbfa875a9013136c2ba42099012082222fc01308bd0d6e3c0835a8bf3512c2fc4cc78b3a588263ec79b13890a4e19a807a811f13f4149405b80b6023a625c3df218106560ca826b1f112a36a6c9368934f0d9c85a49798af6615a48ac3bf2f3524263c1947e8be3166c8d441658be20592288c511297d197e39e97f686b7197c1ad461d8c3a1d722fcce910bf1150e2a180bb1211221e2a697208f5f0cd4b3246b58d0e5d8229ec50322311366c07934e865f14ec1cb89a6826f536c09b86ad110e57ec8ac95a92fca545214ac6b52dad024e48a80930a9a186c5a48295086e1594197853d123a1364b69432f969210dc049832f0cc7018cb694295a7e217d430d98350f361cf43c48a95169213f42808093016e47543498a950cae04843d795db0fe60a54898824730be198a48ac969019a024c21b96d2865f1e6c30d93f10bea4be448a832f0e2213642b292ec92db58448e148f783ae07640ed89f08cc75cfc7fd429788f63a62049d3f11692186c3cd8c4b11ee331c2a680b70bea31f43c1877f12860a5c4b689790b6a465c04983a5151a198a63ed3f10f36312c47b85f524ce31f4a8b4cc78de65d34b0a8c7d8e224cea5a4d3f10bea2d240e4843b262e186c3cd8c3d189623dc9a1974d2a2e31f4c3297792ccd31f630d974d2a2e56c2625d3f10bea4b44b8087112a2e499a61ec4372ea92ecea9b824696933f4c98b49c99daa30045f0837f1691271e891858b042e0afa4becf211e823d140be8f7492d317d41338011260d1ebe2d085f50f5e59224a7c27d2611245630d896725f1137626f84dd0b820ffa426c1df06fe5bec7c547ff86ce06ac94346ff8b0215dc7424445a58211145d9457da332091a29fc02d2f9a05f4004810e8a63167c5ef44cb92ce45921aec15d25550bf6145984485f31404bac42f1922a42c20d9d3f51b8506760e781c90349063e1d283ab07723c6a0afd18725be562208cc4b3024202dc72f408d8dde1754c1e8c2e8113609cc44988680bf04d417e403b83664bbc135803b23de55ac9758579011242e40469445031e065402f8119047e067417889390046618c9c480610a06057a178c1b3229e022485c92eb23de0464135956b047e06542bb87ff2cba5b4a0cec1950336063ca70808d04d600ec0ce80eb01ce25f4a44419d9272008c4ca938900c214fc0af411983664bac2bc80892172511402f91ef04d6067408c8c3d2a25067604481b3217202349758579288a017c0ca818f2ad647bc1358969048d02264e3819b23aa06cc97793eb138e06740cd875d2ad6453c2be808901d6)) (q (ReplayFast.packedGroup 6 0x13fc356936a875f0a8cbff435da6ba3b721a4c01305665bfa146c0832f5908ae19a8b5e8453020ca8b9225048d089e0908e8e841b3a3ca0c8eb683ff020c26a891881532d84639408185c206b2010c22500f6089404091f324020ebc0548f3b27d649c476b803d23de414caf98fc9276609b42f683490e62008433a982e81530ebc0408225044e3e8c8f980a906ba414a054c1ff2be602041d78fb1009a08948f99201045200ac2ca827523fe211c427884b10921fec3ea87bf116a22b47b6822b305e01048e2925d0af60d243988e4722a6183c166856f0ae6179c7f38673226603ac3c982e1041a20543df91a5015108ae29f817d1a1907fe04d83af1f62020411291f3240208a4a3b905323fe211c40d81ff04563f2489c828c845708940f9801103ea15e4a94982f26160ebcb3582690456370cbf383432a5d0a368ff884f0f7e00ac037941683ff47fc42488ad108e45542ca804d03d238a4716802b07b609b413c8fc9100e17b4129963928225f241a18707051a07fc3c780df22b62274325864305823f9a1d7c081044a47cc2099200874319549bf422988de02041138fa3074260bc24b848d09020d24b6a83af04510e860408225008249741a4848b08fe5b54c098228844f08b41138fb084533eac81f4081844a3a8475e82291f4647cc75883a11d824974c17808108de12342408eb91d6e0ebe32a94d081033af41128ea104523e8c1d08ec1261647cc040815d1d7d020675e82251d420e8476093b3007a3c94985826d004a4974c1791f31d6216448ff8847109e21248aa87bf115a0204af982791d4652b4403963904a6505ca0881d902fe1c1c90180c522ed020611291f31d6247fc42787bf0faa211c3fd8849261609b49d98025002616442d7817d1eda14fcbe680a903ba001400480811b8e0b2c755912b05c208341d785e7051e20643e480da875f183496689608743089475e91f31d6219941d0982f092e0ebc009803d1e4a0efc75f91ff077621242b986430c92191c4568eab1d6e0b041a188071d463f54af983dd84ea454a1dfcebd044a3a841148fa3077b47cc1ae43bb9d7a19941d0982f075e00f479282251d4247cc75884970b220f6c2d781e923fe211c42588491036504c44e88b5115a3a8c2f58eb5077648640fa83431dfe3aacb3595f305ae391a1ddc26d07750ebe11291f31d6207e40f985a304da3afc1d78e8704f60a0c75198772be50ebe1128ea11d7a07e42d18ebf03e609b48f98eb1092e0f6c2d791ff108e212c42488b5115a0ebca098ea3077709e4af982d713bd0ebe11281f303f2168c75f91f31d6247fc423884b116a212445683bd1d6e09b42b9864922a63aacaf98be704f20d0c4038ea28743089475e91f31d620d24a94804128fa0e8475f83af1e4a47fc423884b109222d445683bd1d6e604c1dd43bd84da3af42c78ea10b5e191c5a98ea304f257cc39886730b9a183a1ddc225077347ccbaa43af804254a21d0ceb108fe49ccc098eb686933b0457c8fb484573e84755822b1fcd0d1e11a8c3b03f1005604185990dc61b5c2ea97f5002a54321a2c97f042a0822173cee305ce102c2018ede85cf42b42088ee08587140406642af89223daa155c2390bb509ae021932284cb2bc41c38a9084c309841328cc9070e3352132c38d06fe3482130cb8516e60e045c5418982e20c7c08096ab02ed029e293870502ae076c420883b0fd620dc46497370312342c285873b242e038c30480a681a707640c587e70fd21f6c3e380d3028d097e5a280a3177d0956041815d21b9087619394b68413098412f9608840f0774941936483a329741a341cb810a17ac99741a38bde081a0bcc13d02fe000a09dcd172da22c72068c3dd231502ae47b96952891020e04193f3015638441048e2b01a238cc2c78083229e09b4a7c8da70b521e043c3877b0f0a0ee409d88f923f209e47178dbd1bfa009c0bc8e2521a21cbc0b8927e82f3020c1de84a92ef64f6209dc0d101563844104878107761dec1dc8e130276585c1f2413b8106072c0e8813b096212a40d3413b87723a7a068c0ab1c220824a7c8da71c56034420a8e2281a302ac9ee8e10815703440bc8e33015638ac18380830ef61e1435e86f9228a377c09d911f1d06567c9f98da71c4a38842378029027a1eb443a85930a1238bc2188e1c82f302ac71580d10dd2020c2ce81cb008a450c25a911881a30ef4a1840ab87760ef40688e0f27da17240688e0f287e377c18380aa81a3020c06893150b920c1c71986f70d8a605a068c21d05c6172418380830ef61e146ef80d12c6a05e4a0f8e3281a3377c10e82290b920c1c06841798b920c1c041877b077a1e149e296351c461b240a08afc81a307f41de8247131a369a041c0831c2a034404185c92e4a016403d8179043a020c2e481fd0af902ae0558e3282f353e40418e1501a3104c6d340ab8dee507a041c0d10106385410e83bb039607441de83bf1c56384c6fe94151c3a02ac96893d304ca098c7178dbd0b0a007413a82c31c1e09541718e1125aa068c0bc891284ab09d41dd83bd077230fc620836d06de25ea055c3bf0776505470e8e131c2a0874136825504d636f40178085055605c405587b70f7e206c42888b3287e0824a158e0f1c2238bc17182c50bd610848a982af0a0e38cc9de8e208557095496a8e1304aa) (q (ReplayFast.packedGroup 6 0x176c445814693a74de44e641a782c20e4c0d349a39a86339c66d836f1a09242638a83fb0e5a05848ef48f1927a58cca7248ef9dda23bc2078eb291df23bc20584091de123be77490c88e2b01841fe45ef95ae17bc38a8c9f063e31da38ac5ef0e2a2f2484a8c768e2b581c38a47af837a176a2f7c7af193e1c5447785ef197123be6558a41018e2b5c0ee871500da176cb3887c50f8232cc3ed8863196a1e3c95194e526ca0fcc09482f88f5f290456b81dd0f5e0f0c42087c900da46346554887889e5ada3d7c7af18ed1c5665b8a4119562b5c0ee8cb50f2633845ab8bc90e2a327a3d7c38106fe32e405b8b6a8e2b465c5208331190626ac56b460188324a822e3c62b11dd16ae03d90fc8983130457b830915cd14561be8b7a89830c7c1898ccc8677340477d8d8e842b0dcc9b0405780ae085419d839b8dd6616219dc057042a453c9ca85a906760e6c25786e9286a14140099493230d0e6e2a6879b0ace071c298913c8677130405b80ad0f36153402b82150872453c9ca85a90ace071c0e4839b223e02ac98a85c90cca23c4be985d911f242fc2f09131308216e44b8833b12fa56ccc039131023e14545bb8d3709de268a1f7c5651211085602b821507371a1c9f94215a29e4e5431080570b521534056879b11e210a42608567038e07242d5873b0d260fbc1cd833d068245ec4b882150b7e171c3a082790c02519a2dfc3fd07f60064a499392842b085c10a896716c10e6e39d88f123e625c42df97ab073516fe2df82948b8f262c2e38cd68b7f533403b93f52926017c2df45ab8a9a1e6c2608567038e015c2d488f1015a1e0cb6091f30b560a54b3b85bfa2625fe22d5d6c129f20a52260cf9500ad04d6aef8d171ec211ec7b540cb8426032a02bd3f300ae18848a740d1a8ce25742df953712d60ad438a405780ae0fbc2a6922f0f361d5438885a9234602b406894df0e1a1ebc10b85ab04821534a6f879b0b52468c05683ef01a21d54917870d0e221ebc10b85c7016e566c2609393267e04d41fe44c197ce1e0426080190fdf13f41fe47af868201ec19585ab0b7636c22d5d60905fe00743c040d18b5215343cd8503127e10dc7a487af038e27143aa91a30b7616e432785890e224e4ca598f930fdd015e2d4854d015a1e6c02b93f30a0610dc7a489d32346175419c4057a7e60fbc02b80ad22620cf42d4854d0f361c7c8a791f304da18844438755234609e4b1e85ab1b7a16e47ff8ffd1f723fc47eb85930c9207ac2f680d09b7b44c419e82471b6317141e940578b5215343cd80772f56015c88f914f0c424c620a4cce714aa340457381491999369e8d3834d02aa2ea214bd1e11ed60a5c74d4d9d981e433c5fb4d31816e048268bd5df08fa12548214d0d94aa3404673822f19e5020e0418e8499af020c66b42ad81060ab2617c083185d132e04184ca9a17020c7bb408d81060232638c0832e9131060418f148353020c0d44c3f8106515a61dc08321b90bd604182f49727020cc364b8b81065f725b0c0832cad2d7e041953495f3020ca8e46f181061bc2566c08321f12576041895c8a23020c2884a9b810634c2547c0832b0d138604184e094bb020cbd849df810652fa4e6c083301105be041816e8cfb020c33e4995810654324c6c083172525fe04192388bef020c2fb45fb810617ea4bdc08321e125860418f1a929f020cb4d49198106597a484c08324b123e6041956c91ef020ca4748b38106526a44ec083121120ce0418e96903b020ca1c481581064d12405c08325d1201e041911c8f5b020c7754061810601822dec0830b79160e04185828f13020cbfa46a581061a923c3c08322c51e1604196c68f03020ca7b477b81065d32045c0830115196604186588e77020cbba472d810659a2390c08325e903c604180f08e3b020c90646df81061b7a37bc08322e51b2604191648ceb020c8b0464b81061e220eac08303a91906320894318f9190e374849b1e11190604185630e1e31f4a8b859b22c9183e9b5845b2df102b60569196855f124c15745f9810658b432c4515951e2a7454f89631535059e00e930d0d26059c213418f895e4aea077c0832472007407740ad8bde616404191d5073e15343d185f90c1e02b43bf94df0c364614a3181fa815b020c30791d5015a186cc3680830f461d0cb34839f230a5b4a056c60f0bf247541cf83950a9a02dc3d1922f0c8215dc8c2818f015a52441ff96d2815b020c2a687a30eaa1c2c63e91d5073e0e540f38fd3016e111c87992190a2a0074775934b0a223e04aff80ac8c831e8c2a691d5073e17e430781fb23da0044566418fa2a2063a307d1d5073e453a2fcd1d5073e453c2fc460da9c24e122fcd1d50e820e7ca58921301061e8ca3145efa3aa465c04181e71fa614042a687a30de61c742f784370e8659a4b6945ef8dda1c7419b86f303ce4e3c05b81210a025d8488285ef024242cc30685f9013a1c8494585cf1d7918368288ec1208611f439045f9892a577a2f7d5cd2e76607a2edc1dd259d032e065970c8b0b0fa488b89128afb020c37796c8859b020c73180cf0d490b2e16582cd1ed515ce2a3854f02410846008801d042110c600884308ac320b43204551865a59d229fc8d10b965d5a219c6fd0bae3be2218c01d2e85108631280bf2efd08461088994877f15842b284c68777) (ReplayFast.packedGroup 6 0x1fc01981951b92396c24a803b1bc90656019807f009e38d42488a410076374a019c07f032a00cc015841d047a0004217827f1cfe0254736427f9c6a165c1f6884b1126211c42880010ab20f742958e710e66108c727827f1c1908f603f8195006600ac20e80011c6a156411e84870822101c428886d08a610bc22d917f1ce239fc42584231126383429681712171121e0ca8033005638d42cb8b34847b000471a8def07ba37ca0cac07f009e000471a8dc91cc208f472d403380fe013c0008e35006637247308e5b032a08f6bc4842f1ca906560198dab00fe396c0278dc91c6a121c24a847b1cb237940ca8e56806701fc71a860b0066124423f8a41196a36bc73a8195a6ba424c02a8053032900ce305807f006608f401d8dee847b000403f8e7f0062025424540338c16000471a86c700620f746d980011c6a00c41ee88831d0208f46fd803325ce399c2d987a70991220e0198e3500620f74000840525ce399a363c60b000238d444788830d8e00ec6f68df32f2e53c44468deb10a21014bc98de700c237a2441c8830c1522569468da2911f103c3638883a51a00ec6d146c7807637c2305ce3500fe013c0008dd91ba6368424894f12f2e107444680310f4e497c6db85b32806372c20795431bad13ee2078dd6891710bc73643dd8b2e0f7223ac4fd1829116e71a859707da212c44980952f2e39d47368e6500c239e220ece350b2e013c0008dd91ba60f763059796812b5284bc9407f809e10f46df404f9c6a02542c9804f00fe00bc93483ed10b2212c449979707ba39a42158e7487bb38d404a804f00fe00bc2c983ed1096224cbcb88470f4e0f7420e842b1cf2103c73e928d082236ba20ec0610856399420284070b6639f46d7823d1bf10f76017859307da212c449979710b239b41ee855f1cd50f762c98859081e39bc94684111b5901fe02780951c6a156c1ee807f083a10a421a8e6d0e5e5e5c4478893112a220c45788cb2852381c22d80452b3e39ac23a8e6f223e36b409f84fb0d8e3f4471f44758d864ff42b68e3b05ae3f54721445b87ba01fc214841d133237a220ec07f07ba013c04a8e35083a39a4229886f11225e5c21a8e6c883b10a403fc3dd1c6a025472a807f07ba39540278095000238d42ae855b083a396c3979797112622bca148e05292a31f46be845b1ae910761ee8b6080ff395ca78807e87bb013c71a80950aba107c42e88932f2e0f7472d85470aba156429b8d6e87bb10d42ae841f10ba224cbcb8e26809f38d4237804f083a0f7465a93f31cb50f7620e80951c6a11d42458ad7086a03b41ee8b61885639521eec46f0aba17ac20f88511156509c1ee8e4095af122c56b848f086a379256bc4351cb1122e23785930aba125c2458ded01da2d842158e6b22961cc456b4b6184ea2b5ea138e4488eb10d423a802f091649a473944759cb211d472b441d8abe10722d9c55d0ab6502a20ece27009f11bc71a849108f6125420e804f27e6395a20ec487092211bc9f98e58809f025471a85210136013c9f980011ca60184223404f8e5e15649f98de501da1074297888d0f4e03b40278b6a883b01048c1404f809e15742ad840d07ee39742d985311bed025600080951cc2533c20e48fb810a15742ac978b1a2d107600080951cc210a473885a9010a000404a8e611c6a15742ac841d10ba21c444984531cee5e9c6f98d17086a39fa04ac001012a39ec2078e810adf100c7339543082236ca04ace350b2e00042b78e6711f639dc0308e7110b212442af8e7e80c313541fe80950aca018247dc0011c6a165c23f885908a639c4438842b1096215c73f456f800210147408407251a36ca03fc42b1cb5000621b8e171966320c2168e350b2e000442c846f08fe124421d8a411cea03b403f8e65279e13542c08401244623ea03fc4072a3636ba000ccb3190601fc5b0843f1c6a36d400084910876374a000c0010abe374a000c55d0ab2156c000884710961e9c428886d1126107420d84530a5600142b78dcf0e3e0fdc6558dca8003165c2ae855907da0004a3a841d1b8a2174399889315ad32ce641807f086e2d8421f8e35087632cc2cb8cb510b237442078dd70822543c6d04cb589165e8a659c5591b92379472c8e5b090e5e4442e88930a5a060cbce4c8380fe10dc216843f1c6a373472a8de9190610ec7364c8399061ccca3a8e4299575ae49e7407f886e10b45b0843f1c6a156403f8cab1caa125c6594cab9c6a10fc5b0842d086e01fc65b858f195632e465b858f00fe32ac65a4d178ab25e3203fc55d0ab237246e68497087645fc6e988471096206c42888930846107420d852d1b7201fc2f2818104d237141a183511dfe370265bcd17196e37246e68dd70b3210ec8bf8dd3108e212c428889308462b5c6dc871f296932de68b8559196e3954659c43b22fe39b4659884a9a2f125c65cc4950876396a65bccb50b2e216265ac55908765e44bcf8e5a996705fcbcc4cab892e216264fc5591b5a5e846d74c838ab2215c24896f490b35e4442c952498ef4a346d04b6baa3636aa5b0c43f1c6a09f46df8dff086e385c5b084910876389a5b0c59716c22daa5e4c18324512dae2168e1e96c35e94a9249c38a021e7c4e14ad78ab214aa520c491092e37ba285c88d0a590d6e3be835b060111364318885089a1dac285488b80da)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1e46b8406187ba001411e800129c6013c01987710aba156c5d18d4b00f235e2002c0050002538c03f804f00661dc42ae8559292a35346bf806100f305f40bf9293081e39e2030c195009e00cc8ff884b1126156429694ad1c15001e1898078800b01fc002842d0002013c73d840f1d010016000807f009e10b42b78e7a8003065403f8033009e156420d8005000205fc296888d112621b4425827f23fe10b403f8e6700c239da000c3dd009e00046f3841f1b46104c9168df0800b00cc02784e500fe0f74000841d000a37c42168df323fe115442340058066013c01787710eda15742ac81bb036a06fc0e0855b02fe14b44468897112645543d387d50f7e212c20385b323fe54942b5856907ee001400392b5014a045408780db0f8a1f043e187db237620b4408936505220b1c168834d04ae09da20dc19500fe013c019841b083e39942028e7d08b61e9c216884723fe39fa20fc56300020164a819471233a4384419873b09fa5ebc387868c883736bc027841b082639f220dc0011b5e169c02786e90bb216e42038e64832b013c0ca841f0926120473c8e7508a6399420d841d1cf9106e027841f0926065473c84811cea000432a841a88b7000420385b31b5e54646fc441f832a0f740278def1bda11e46f584531bce107420f8df088ab1e9c20385b31b4654646ee445380c201fa20fc00107ba013c6f784791bd619540ca8ded083711bc2cd944c832b0f7420d804e80ff0f74027845300fe065420dc48d090a37ba0cac03308a6106cbc8885d112601fc1ee804f08b610440ca8894883701fc272845307ba013c01985591cda37a420f817f0a5a224c42589db082239bc0cad28d193d01fe22983dd0066013c000855900fe39b46f48e6b02fe124c20d852d1126212c4ed91ff1cde39c43748d0b0c8501fe22983dd0066013c01780012f222174449845500fe02540ca845b0dd2121e685985488b7013c01988590b220f7473e8d171be101fe22983dd009e11bc22d8def08f237ac2438df10826368c202807f1bcd121e229804f07d6121c000445b88de114c02783eb0002124c2408e7508b639f4243d5310dd2342c223445b88a6013c2098daf080a01fc732445587ba013c0198e791bda124c68b44538a6e114c2ae85592f65114e2298454883f0f74027841f1bd111562ae85590a9e2e92229c0010eda15742ac81bb036a1d9c22987511b0626c467b445388de157c1ee804f0002114c6f684731bd61954235840f080600646f891591bcd114e027803302fa123472244238b421d1430a85bd0b15107e2468e6a87bb000420f84b90966129c07d83dd011e108a1eec001083e12e425994e3094e15742ac855b163235dc6a6917b07ba0c4c69243dd8aba156400084b90966538c6a683dd0ee206d4aa08603251e35fa20fc57307ba013c1f580010aba15642ad844708a61d3c20f961f02421a44c1c93910a0235da229c0fb0aba15640da81bf0382114c58c8a7d1ade13d44454453a62604821eec3dd0242000421583dd016e33bc9ef84272f765dca1eec42b01f6000425384b3084615742ac94e3011e35fc6a68a7d07ba159c0e38b1929b62d5c6c043dd8ee215742ac81c10f3e36044cd8b18811f023c3bb83dc8847538c02787710aba15640da81bf0382156c6bb8d7914f6352c9d08d3f08464e445d18b1706da4a4c207888a8847156c2ae85591aee4e8469f87710eea1e6c3cf913b1afa35ec5d1836f11c9107e253865513691076202804e832b06546f9441b8ab239b46f4978f1cd1065673f88fb1ce1013e70b84291c2e00cc0278e1f00024c546f080010aba10d49f9846f094623ec73a845510de216c20f84231cfe2a54705404f9c2e10d421b80011c2e4c5401981951bd239b47388e43009e2234436827f27e6128c73441958002385c98a8033083639fc6f78e49005a05f413a81948837000470b931500665e4442e8893083637cc0278de2883700cc70b94cf11f50f763ba860e84ff11f422a423d8a76058c9b94195af2245d49ff404f8ab2060c39a852e806700040198db5009e4c546e4404f809e103c2088c771bad013e6e88001006636d4259804f2a62375c20281951b4200cc6da8dcb00b24d720cacdd1000200cc6da84b3009e54c42098dd6809f00cc6da8001096634c2019c0010aba1564019846f009e3724018823d1bb210b46e681951ba2126c6e7845510de21c442d884b083615ac1f64195809e06546e4423d809e3724018803308de0004467884710da11546e7849b1ba206562078dd7009e37242088c76809f00cc23780010946373c22a886f10b610a46e69793086e3762019c0010066374c02781951bae54c4374871f1a16376411e8559092600c42ca96f6832b06546e5827f080a372213fc001278210346d04195832a3684209823da7e637220cac04f0066374c00093c11b92124c4ed884710da11546e7807f89aa51c2027cdd1009e372427d928d1ba2013c6e484111b41013e00093c10b4a36842058dcb2286003c20a91591bad00ce01984351b9100ce019848d0abe3742019c4351b9200c42158dcd087602546ec4001809e00cc03f8001086a374a000c04f00fe06546da80011bb200cc71a84952f1210a46e6419580fe013c0ca8dcf000237640198e35086a53c46e94195806612949f9803280ff10e4019c04f1c6a) (ReplayFast.packedGroup 6 0x122e332878f0b92122c34c86f498ef20fc45e8839237621043e487970c5a16c48d5931f108931c61d380b7074931beb008b3306422bc2633c1e103ba2c3a62dcbb1065a2a725ceca9f063e2e72623c4131fcd3106aa8864a97c7530cb774bb3a12243f218cc31907cd2e9628093a884a309447674a8f8a024e623bec77d1e9e2a3c18049cb946a2b2c6368c4718dd22263cc89cb0c95216eab883ac8bf31abc4c0446b8bf211aa078d5c301e11d2e00b800f1112556c38e46c9974a3cacad6826d2d4a3ee47fc85a325d610dc7f78bb310b63ffc45f8857108e07d40fd930910a2004c3a5961b2d7254fcb8e86c92aca0b0415f96850ac62f8a3a5c7430e9608a4216861526663fcc70d8ff490b7168c4c6885b0e9e586c2c14bb39fee3fbc136930905d92e9621d95ac90ab57a442a49c189de27025d1c7912f7a5cba5c5c707054a0dd41a64b6b8cd6584a5b0c15526a92cd68bc954c965701c44ff4773ae961dca519d1d518a11dce21c93f30ee6126425484b1278a10a459544ed98ce2b2451984ed0d8e316a3b9d7ab223e1dca595c8771e592c662cd85d895fb195c06886948397009c2c681ca95af12dc9e1412581da19540924abf8b4e61c254ac6e9221a015cb124a7d8b72559a53dc59f225d2906142930693b70484a768f5693ab272cab049b5abd204847ab4993824257a46298f5692871a44ae58f6a91f70b4c1688f6a91cb270cbda48af89464fca2a0d0890a824212453c9f516462c2ca428b14914b06440cb81d48a6b14044e8408f8a6a023a451d5bf02423d6244bc89914b644946838aed025a33b40ef806d09de626c67c48958f2a1e446cd488f876e18b422a4873a6c65e0207ac0f52bc5200e15d9739057d1eee32583550f011d1600c921e834707ac0d146618b5e534a2b8c98d0e8a1cec2114559963e354c6c393391af90ed63fd881b0ae24d9a110c3b507620ecc689416f82de08820e0c80315fa1a9c59540f7818a036c93b92f6807303dc7ff8435278210e423784291e5600e40c781c1212e447c84c97ab0812423a0e0cf5728ca3fe4016817f1fea038cbd4855881ef1994bd48429087210dc7ff8f5703823d1c84d802d086a21cc852817f27fe1eec45a911f2b3e42a485193fd20b603dc33091f30aea0afc11b9588838310d47ff859308723d5c7958ff91fe600b40bf81c090e721cc7fa41c18e5e0702439c8731ff92236016817f0ab121ce7ab97a91ff2164c323872f111a3d0c8af88731b3d223639785930906038c016817f24fe46248a7888d1a2241dc13c8fce911b1edc9ff8ff29107024c4a0485b850a43920d3c1e3034d216634895dd10ab04847b548338ce23daa408c6db07ba19fc342896a824f0894093822525fe00820afd589042e057a3f8c30703de08dc89f47a7892e40723b9d00d28aa40223b8c309157d1db642a8ab9065a30023b3c20306151d4e779943d27f51b1e09681dd00da626a35ac1d7064e56d2346d55f2409190e0388e8e8c1f1bcc75c460b88d256240d645c180f63af2092c0412ee602dc09245bd8a3654cc5d945b3880e3d722d2c4bd0cb22c022c8c6552ee515e632b97728ae70de47ad84892031117e8da8f3a87f317041fc845f004515be79d856b882a3a1a2b4d72d1e7515764c996088ab70344a6c45599a221edc9ff4035806a4d74638811c85eb1ba44a197d3217e0bd2297c5971d190bee080837f1eb1059e3cd969681a30bec34287410a5e1d443a786b501a24fcc0b381f503f652bc19a800f301e136cb0141678ea21d043a782fb0d6a4fcc34291f90a5e0e640b3844685f714bc17d80d10e921d0402b85a70ef61cb4b5f42fb81a245ec5f383990e921d049a78833001e484a068c74f0cae03441cc82c100260bea068c74f05f6004c008800f0ea2527c02b84470a5e1d243a085a7295e4c2c2b280d10dd21dea068d4930cae55943a48741113a0f742fb80d112d6091c0678b8a8a5f195c15f80130ab50bee2d382fa82cf1d443a48657058260040b342fb8e921d0432b855b05f65e0c4b585650ab203ba17dc6570ea2527c02b84472aca1a4c24d916705f6541c00e855929250bee32b87510d26527c02b84470e821d242ad82fb016e519c2ac80ad0aca14bc1d2455ba7da15661cc92128a5f264c077452d953e2a5c1908a9085f71d243a0922505f617dc3454167803a109cb49857902cd14ae00894fc89f73fbc176c4111d59000600082ec89bb0004a5444c9800238da0b9c00102e5122e000959088e700048fa445b80021fc222ac00122b50b6e00082da88a70004a55441f80024eaa20ec0011149070e00081c2883700043b9440f8002229a1fbc00111450f763a487410c950abe8d9844684ff1e643a9427788ce2754232425792325b4a0e0d35f22bd06fe2098eaa83775cacbf89722836b3de47be41959f063dfc6fa82af1f2d064e2d3869282fb13741fe4115893650da052c473200d02560c98c4080c316e488197b48067126c7284001800200ca002d4c325f5000600280011c6201842178de11c3e00c404a843d0926389a03fc7cf112214b2019c0331c2d01e62cd912e80c300ec000404f8936513a019c4390001001621f800180fe10ac1ee804f000200146f6840f080610446f88de72a86368a002c00129c606541ee804f00661dc42ae8005047a01840478ba11a92)) (q (ReplayFast.packedGroup 6 0x4cc41d78be4904b2f740808c21144607640b8825321ae21643c6866b0fda509460d808f18291d361bf8bdc8dd70d047fb46e782ae320a255c4ab0bbd095621b815d131a168412a86db0dda1bac3739047203a265449d8423080640aa12ac43702ba1d34872843702ba09542d0900d25de07eca46801103560fa479d905d2bae244a3a6d7d31a1626b212ac4370e9a0952285c0e30a12344428544878dd6121a052d009014a400201ad3f50069205e922807a8abb4c9412d855c8e8b229471c46b187f60ff42c08744877716e4a21435d8b6e510a1a3c347001e516218dcac70636319451886c718b10c6e56383bb0d621e8c0d880b7102e14045188c5f18da31ac334878d09ea0774036831b188a30e43488c9f273e04241938f6b0662398c1ae431b8636562a40bc3bb2fc61ac662883bb0a6a31ac5ab8a308777244c4128c6d109a314487783bb188a0c4c35893a718bd1ac651992d91076232442088370fd6149c40b96b72e6e199422780fb09fa31221ddc82518da244c4268c5125b2210441b81390d6231ac60384ff077626d2603c825109a43bc1d688a28d6320946368913109a3144196964d18be13f4047917b0d6231a2426c82518da244c61c9197109a0ccc635866b0fda31a4b4f869110a921368cb8c45180e21346354c079872209463689132c821fb462f8a33811e31a2426c337109926d68bd888718d120964128c38909b049c5df48259226075c412957918a228c418f8ab3078601b4420884d0f924d02412c79b1226075c62f8c11188a0c344da8a33114602b4628833d074a0f0c41286ad0e22301a519c367156628ca608cc11156602b46284c11815a228c35c8c5f0f36244c0eb8c51074a0c7c1e18711104a301e420864b18d221a4312816d2b421064518929518b1204e4098f6e980b168c4ca495f965e257c564446baa7e5ae42d186bb132903c6078846a81a7028c03680d2968755ec2f74b4198222d045a18bfb183628841c39107180d2d0e0478bf9143e3054920910718092d065a0808f1685304660e808f1831302eb3b807a97ff3c7c79f84971e5d1e9e82a87a71ecd2fce46a841c8ecf1d9c19548cb9a72232a0cdc19b23a92f0616b8f5497770b2c86a4b93a44660e2465cced06de337a3e9d347275a0c241908d3282f3232c3e98178876b09d487642e381c20b8c1da4b618e5e45f25a3d01d1eb640847d3875f1fb52ade8c295f8945b04848f18f59145a2acc5158383140d2ace1bf837d122528b65288a2d0712282254ac0ad2ae1289647c87aa8cdf0ca43374a1b86e62d8238cc7192325243e1c6890e8d8f13bc36348fb8f2660ea041c6ab0105204e47d8812912b1e5c44a4a17895e2a521a4c01d06910aae2cf82aa8aa3077c2a84125894e0492047c4fd011d17ee2fd858a942301ec5dd408d8b3202324e6c36726e926269a584c692f316044bc494784e649fa337c1df0cdd213618f884c90eb125c936476589d61d923ecc3071311139e3cc93288907186c5c941658bea059223ac0ad2d710f3e0e381d313990bbe241887484c72ae45138c0d0d8e3062129c21d17fe094c05b8b4703b6307c3cb826304a602dc5a38bff07060db45e0939517e5094e5ff8c2304a60bbc1c297ef26b22f02177cbff183e1e5c55b81df04c70f245ff8c1f0f2e289495c8c0a84a7308c5a38c1f17fe0e1c51291071815092e0369815043f06f4103421da3aa052e8cb806980f60c1c12980693016052c60f8a231972077410e824b016e32cc27381090f1a19acb72916d08e9052e131824b04a601a44ee980b09ca01ec1838cb305de2894ad2814b0fae1f643ee88630fca1f1c10f885909fa305c87b8c0a85df094c2e5806884c7094c034980b079e178403d938d016e624c27386090b965694a3b8ebe8497094c125806884a7094c131424bad5a5cfc4ee81010495098e2f0807b1d72411c65c824b0b965692129d4e30a8e3042125c5cb156d087627c807b060e01a42e58a2319725a643ec87dd0fbe1f943e388db043e139c3c6824b196a32cc27e821d1829092e65c807b2a523a3a10fc367016e0e7c4ee9257273d01a603d85e11d7a01ec2f0824b0042098c4bb91f300c63a9413185e100f6092c010821f04f2018c8f9828304da01bc2258e8b04a6455403487b7282d098e12585e1004201ec19f8cb305de4c2ca9497e68497098c1258cb884c7569403682631972139403d83071966286c4978a1f09fa409450e4263997218ac0368a1a8497092c3158aae84972adc03d8cb3060e0f041258b0b0cda4cd2125c4fd1566251c46d887f10d224cc557421f80f632cc2728307043e32e4316824b156e430c45d964511aa19b44a3809d09fa2aca125c21f197218b403d8cb300da28941258391073e32d450b8a272cf613f450f424b843e01b45128cb9051601ec65985e1142233dc3358a27072a02dc50b8a01049604047e48f672f96098a67bca2509ca0c1cc464cb9a8a62ad210fc28b0bc2008410f85e123e64e1a659d73f10e632ca65bc06f151532d61ce8121073e1a442af8cb52dca2774b9f810b244e21647b5866d312132d603d8cb310e60e7c1ce807b1966048434885e120aa3d9caee806f23c532ce2f08ebc993f327c4b784f50da2236c3ef87c919571ebc9b24c9f80da1a441ec81091ed6398c9ae8ec099074b641c39303123d) (q (ReplayFast.packedGroup 6 0x2c545ab8d7282ef09140b284e500a204e41de8335006a057418386030f3602dc30d854d307a207c3ac8121145a085c9c985f31eb225b4a5e94ed1f0205dc466834b1ae509160b2805102721ae41de803502ba09143cd80b70c3618542a6874309060e94216856525422474179820f12b90bce35c83bd066a235c4bc896d159a4e02122c15d00a204e41d383ad03ca153ca07937883234eec1b581e525fa4de401d844482cb014401a917b049a2f9cac78537085a4a82028c051077a0cd401a8505048a0eec87e4051806a0ef419a8d8b0a0a08fcba9403582ba10b40c8803508d6158cbbb84fd0a0617d4a9f83fb1896168c0ae953f07f60ef41128623132a17940b286bb05e60bdc170833106d6400c7d28fd9201a404402885ad03d2082c324858f0f6511ae0ae94732e9d06460ae96b90bea140c14d40358a8e05741de803509fa168cba794e303220eb430a85f51322613a0c8c15d13a2079405b8191067a54fc3d6934e806b10b42a3815d006a168ca718b0125422d440b183a4806b10fc0ae83bd0ac6140c2fa8035090e0cc4235403582ba140c2fa953f07f65ddc01a96d2890f0eb40f284868beb25dc1de85f5047e024a2fac61b00ae02b44bb860b0a9202dc19e83a5299610b495083bd046a25e42fa460b8a9225dc40f8c4d0e16015c30d85f5a8e607ec00989888be70dc438893ba8bbf1c7c4a145c58b3a44ba2c8c70d0e16264494f45738242478c7ab451f83ce46ba287c5cf136d133e267807100de27d2267ca1d00da2ac2255c4fd2ebd123621f843b0f620692243c555034a55fcb0c43ff886e57e214dc29b2d7e0a6c85790fc85370574bbb815d08d20cd42d184870876123414d84ab0afe57dc1ff44ab8b46188cb37894e891b17d4a5a948b122a099a243c5c52aea4bec2fa880a88d301ec5d99754877f453cbaa4379966a2152086c9ad185a17cc36f97d281bf0de42b9901a8007147c3ea8003092e00c43d284871fd611a4240848d08de037c8348ec90826177c83640df80621f543d283bf000611bc2468481021a037c2348487092e3fac26797eb0a1e19542558ecb0b4e104c83893d72c621bda255c03309560942267d06f1d9a41ac019840720c9121e24387d5000611bc37544878faa000c07d83eb22e211a401887d5021a0024001846f077e1efc267848723dd133e07d83eb17fe125c95a859120ae4ab47ea84ce8b2310ec828451f88d201ea267d0111e7e09d495a448784f60a0cc1b446980621f5400184970f4a03ec1f58469090e3fac8b8846f099d121e243846900621f5408680df0006120423787a5047e08dc01b82ad1fc2147c2c842ad8b4e15e457e9213055a44aca4994ff04124312243c46900621f540018481091a1e9411f8237090d133e11f82370c1511a626780310faa043406f80030902123424b846f0f4a0fac2348ef50b4e1de42098ecb0e9a3c1a3bcc5a720e243fc3a6c5790cae50dc349912b066a351a234c7d5000600c43d2810d099e11a406f848108de1bac3a6803304a30944203841320cd1d3649a8ec88dd715e428fc0b7152111a6240849708de03ec7f584691f3e104c786446987d611a426a8f02899f00c43ea87a5000611bc24b80fb07d6133c11c824130fa3fac3059170899f08e4120848d0902121e2378fe30c1640ea1dfc493000500562cd80150f561b5c3718995050a00543d586e30baa1b5c3c489910dd2121c2cd8ef9132a09f48fe89d127e64a3448683e52b810056685862100290a6e14e829b0ef2616a1c7c1ad17ce5624b85438b8a3e189a16fcbe117a22f3c5ec8bdb099e2f5a12fc0111fa1069e0f181a70076486a100ce8f1d560b3c9858ec081a7288c12f8c0f156a07741c78bdd02120e2c5f290f504a61e7c0698367071a0e045a2924d17f9034e16f8bfd01a62d142a782df17fa08041c7825f181e2f74338871f29c6397c03d8cb91d8108061c78ab504be303c1c58be517ba0c340698b451446077408490f504a61e7c7ab82010fee2fc49a882a519723b0a16fc38f156a097c60782df17b90e2e12f8c0f156a0e3c5ee838b077e2ff416fc31f0ce2042416f937a877f079c8d880d3168a0e3c12f8c0f17ba19c455a81090e3e1a447b5989504be2ad46078bdd02120e3c338871f0d223dac3fb838b19723b9a1c5c38f17ba0e341ba838b168a2fc49ac8bbe871f2ad412f8c0f184202dc5a28103024201ec65c8e8e84bf097c0568ab5071e305427e83bf04a654e427c86ea877f097c1c78c1509fa5ff40e38057016e1ab434397592f8e0efc71c9158871f097c65c807b156a02dc5a280ad09de0e3c12983af8a063ae21c7cbfd0e9a26f212fc25f17fa079c9c7821c84bf097c61083c1071e2d142938b410f220e3c5a28ab5025a13bcb058bdc871f0f046048a2327362ad4129953909f2571460a84fd0dd5097e2a3807b19723aea069c0ad156a209405683af063630841c78a2317ba6264607810b0a52097ca718ab509ca034a12fc3af18422f74c4c8c0f0a520c6c1c781711446097c085818b0fc62214426853718364a0460a8501033e5a0c78f484d83ce2ad49c788a2875f47541d78ab49077070c41a43af87222fc45ee839f1842288c0ec8101104a0ebc27285030a0232e46078c150a522d2c8ed43af873e20945ee810107222fc461081e71446076488c85212d22) (ReplayFast.packedGroup 6 0x108e12c94f4878f5f0484a8ab1063e2fda0c4c7990311093e05b824f2a96554a1ded4d72ad10ede1b58b7715220c4c5b9436b86d62a5c1848a9286d70c7c1868b84862b54f4296832717390a6e027829a85eb06ac08d898485d75364a0d81c085030e6c02792088443175436b86e30736013c33e8432842317dc223410d870e2e8a07cc2811c123752065c8b7228d02e60208674809f013c2cd86e90ac61dec086986f2c2a42fcbe9910d24b61c44065404f8442166c37485630ef661bc086910d0b76585485f804f142e08444b888f3039e074c12c925b1a764fb432f80f9017224e2165c5411ead08862cd86e930de043488685b72c2a0904993410d8dd21eac08686e907b24434374986f217e34ec17a801511f231ec1b585bb2fa6166c12085f130be0706c069130821b1ba485f810d09fa4f5a086c10d0dd202dc3d5410d86d6139433285c9021a02ac0e096a9065a2c6c56a8963162d07065368c9d1a9e2d54584410d821a0bac1b586e909ca166c33285c90156158c3bd8701044203743a98a650f2618ac1db8b5503821152110c6d12d52236411088bd05950bae88685bb0dd242fc1759393144a0734910925a85d761bc17a86e9217e00542cd855b18f6496a086c36b221a16ec37497d309ca166c33285c9021a02ac17582cb1176235436883070be26032175c2210f2a5aa4175832d0d3e2ca2175c6cb11ba210c1e582eb079108866af8ca510fa2c3a086c36b221a16dc2cd86e92c2a139433285c9077a08843b087690e021b2c32588d90f3622f40868b908443088418a87930c560b2c22988c30d421a7c4218d151a3644d45c443159a5e34743ca83c708a65aa4317831519110f1e0f081db14190ef6374836b077a23e49ed931a877b1ba43d5436b8dd202b43d542cb8c560b2a19dc0c705e718ac8dc92a685d7316c1b68d45065a2c12165c7930c7d0a6e00a8468848b038c44642339d4e11c4076819483c744dcaba9782836f2c2c581836d1531062e1cc8c7a829b0f04585818503ce02b40c5814d1a0a2a0c9c58c13212a01ac2e78233100a1f7c5ae85351b1905360c587a10316079c1e08b0b030a06dc29a89d109ca078c6b68cf3025a4e2c60190950b9e05320f1c18507822c2c0c581b70a6a078c30481dd0f1e079c063863d11821f2406d938b099d078e62e86c718ad06de0c581e7104246c40938a1c8317078c0c283c1161602b40c581b70f1e478c0ee81e727162cfc6708ba083c706141e08b0b015a062c0db878f23c60774080960717ae338467941b7975e0404682418b8316465a0c8c4e529c5062e0908337099e110a0c4d5630df24abc444922e830b078c0c280d3164652f4090807b0c8506160c8831b03c62eac680838914fe028c0ec8b23297a062411f829b061a356469488990bde031403686970f8a1f0c3ed87e50316061429081b729c613940a3418983c6064418d8bab1a020e2459188a3048a1e7c53f80a303b20c1c01a83371ab20eb40c483c30a42210442d87c910224b5c2f7429b863e2c8a122c2cb1b2209140568d58832306446ac829b2d1a364214dc29b05971c7c165429b8322581c6ac419183220a6a165c1e306761a4409094bd1ed50a6e1658d8f053620f43ed8b2314fe078ca5e96988597078c1658d91047e2c8c0f18bab066a340409094bd1a520dfc0ae8f5907323502165c1e31756560441e87db164629fc03682cb066a3404694812b1f150b2e0f1823e85371e540f18bab2c5e34020f1cb231a02078c6ac8a7f016e36449bd831f107a1f6c5ae8d890a6a2d5c6c741e3816e36440f1878d0536363a0f1cd0114fe2c8c03681dd0f46078cba0831b0a9e159c6b884e5231a1b1c3e287c11b1223548dd853526a6363c6a08327125a5b141658d29113217ba165c0b71b1e56bc19d96e50da10a6e0f188210f4246c409380d284ab169c57e424594fe363c5ab8b22847f0484a5e8f5683232c8c18f8d0082bb055418f81db06fe04ac15282eb078e1d843b1894d143504363b0876b0c7d03d695092a9074901461f28772806b25dc1de8035002a2634028879b016e1d3c05680570c2a153421f80f50d0e1a0c3458423067a1adc319896928e60fa4489823f222903d621f805100ae153430a80ad016e00d42d08d3101ea162c34986ff053503d63a786550cfe180c0dd825507d231845cb85152b19014661d8035886e10fc0ae803500a211d4a39810d01ea10ec40040f583ce153c0d280f522e104360ae9473006a0ef4028833706620274086815d015a50ec27283070c0610ec21f82f30322348c6948d2d048a34aa0c8c19106ce0b2c5c681ab10522eb2179ca79150629fc54082458c5619acadb419180da077495f87dd0f8e46346ba95bb1ae504366808a55199a26ac1ec405186d604342a68051006a0574698824522e20644bbb90df1e063a5424b8495218e0bca1b5c23f07790bce7818eef1d29091608680351a620574bbb803502ba04343cd80b70a9a05dc301958d087e0ef411f95772b9a05fcb4041918d62135414d833c82ef0d9c2f9875882cb028c980410d82ba54fc028833d02ca04344e88ee5075a4eec1fd8ea882cb014419e879f02ba1b846024051806a05741de8603066a014409c8165048a05dca9f8c2f03220bcc1b58e6326ba3c021b5c1e509190bce0908a2d1eb252f4a76975b119a)))) (q (q (ReplayFast.packedGroup 6 0xb8621b846882bf00d4165815f24910b6e9f486cf063e0c3453042cb8016091a15bc6ad2bcd0a363bf828d0eb603448fc8447236659548fc81f926161f6400982791eae0b2c22942ad89f23fda02cc78d00b10a9622c921684bf04848f185de841732fc0478cba8387140c0a641538ca64e9208ac28904be4b9206eca8913fe13e4533811501ba2a2454388dd0d42172c369413b8c565b0a08aca8906ce210c08a8a770aa227fa08ac7e11056299c06e8a8913fe04acad38115141e3e345418a5f0fc21ad42729556822b0e4c52f82a514d50376544830f14bd01dea7698431eb1017e9dd85f30eb50166334932c80ab2a2c9ac8aaa80a70ecc0e140518d0e0622023c79f12364e3c0e48971003e175cbb240398bee109a005d25f006e01ec03b918127ea53e4121800b008e4fcc21a93151f2a00e48cb805700a617e490289d10a7a44ac0e2805080a744c4b21805e808f002ca7c803700ee01ec9fa918124be011c02c82432e0e5afc2d3805300aa00dc8cb85650a0652c489887f105d60d6c02f82b70d6e1be430b8166808f01ec121803700ee0164b5f855f27ea002ca1794f92e0e497c156805f008e06ec8cb86f0808f53e492f803700ee002c9fa807b00b2090cb5f82ad00be5c1c08a91971c0244c2005c07b048653e420480471ff6157c82680dd0b5210e42148b070016567c79d903506c243ac81f40dd806e01dc204804700f6090c2af94f9232e037402c902b24be3ec47fd8225203a413482a813b108e1fec8e782e1226104ee8bf88571ece00ec79d40dd806e01dc02c807b0486011c92f9055081253e48c085f9080a205c2af9709203a124406e8ffa808f1024a7c803700ee016403d82432302497c1d38ff1205e011c2fc8405102e157cb84901309220376be886f0808f00dc03b8059074e10242af902929f23fc481786c500a601548cb85630aca011c2d1902d22620d6c397875518de35aa023c03700ee10242b2871d02a20164a7c83a71fe240bc8cb8a75079a261c01b807700b2497c7d485af03d2163ca7c8ff10d8a386402a804700f60894033934d01ba0b84ac48c0b0cfa082c34c85e50ff61ff445485d321a604ec3cb815303c22c744df8d7b113e04b4322847282772c446a886c71ac103769a680dd0ea604ec961815310d6347c58881dd05b50f3601b807700b253e41d38ff100aa497c3c18303102e44c21d3d4f9232e1024a7c803700ee01ec121918124be0f342fc855f074e1016be893f2874f090c94f840500a6016402a8fef20425c241d390012ede0b4c399847715e10e9e0588745074e5bcc0d684c50de10f3620294f9006e01dc029805900aa01ec12183cd1fde408436283d9283e0b4c4ad874520010f3620494f9086e4fcc21a83cd09fa015c2ab84eb14e9155e2e5953a89d713ac04483670d7e0fd42ab8d948d7f2c74b008d508aaf0fd48838d6089d72ccc22fcd870d8e3662204d4f9006e01dc02c807b0486497cb5f89230df610dc9f98439086a10a4237919700ae117c27586bf081241248259045114240c439784a5151235ac6c38d9b1ec6155c88346bf80ce06645448d6b1b0e5d9c6cd44eb80ce40bc814902d0e5e2a246b58d8702a6366a1e6cb0700710e9eb798b472ba25b8c20283a6877b09e435f43a79f523d74817875f1fb90d96362872f10e90ace89c916908265722128d185229e169cafb9550849f0c741908252846f09448319061081a3b12111c32924a5083e2a49570834313ac91f40bd806a53ea045d49f007a0a0c8a791ed016246142bb955d27d610f404583ad0f3655c2045c3cd2da65d5404a9567011602f20ccd05320aa1cbc8264095812a5b4a058c0b10506453caae96e905061d2ca6b40b1850602c43a591ef046e0ef2058c2830446093c058949f0506453c01e803b23de0684b7995692ab606644038023232e00f4141955d229e47bc11195692ab631c437f820f12ca0acc76d83a706c91bfe89885f10de1093e8cb83ac84470a0c8f6857b0aee47bc9f5803d293e02dc05e80b7292255a421e94df245e5444111824f0f36216a127c79d049e591a37cc55b040644aa378c4c1161634641868ce68dd7105480646e98c061994397875d175d000e001884e8dbf11f4bd482448d970214071932128111b0662493f28d7f59ac0fd46bb9fd23ca41398fb685973dcca1b82ca81ef106407b46b9807a3f420d4d30d03511ac628295891ab50d1e11a83468d2f076c1b683c88d171c1c78242cda7be0b3233ed1812c110e9e7a783a68ceb00d4123443f887e3a2a099c01902661002321ca5b292e0c6a319d71d2a4118be15f96fd306515760f781f1041e15720e1c1550385135614284d489af1ddc26b89de8b7716042dd94868c470ea41f28f588c3731cc569810116cd02a65b880a889ff16e4bda84ff0bb1182e02796d28b3316642ea86dd0de117d603183e68be35d5496296d28b5b58a431d45418b96173c12942b19b163fda072c0e5056114b6951918c8a2b16742ec44d58b6e16d44b0953e88ab1afc36086c508a912368ea83e48907609450c4173859e05ca1b0d05505aa3d9a028c0512cc20d82164d7d905aa0b247aa447799aa0c4c6784475a2623fda235d2a52e5d114e7958ff902fe5272028c3a900a1048e020812301ce269428094da888b3fdc7ab8477091e427a221c1091065) (ReplayFast.packedGroup 6 0x4af429c860081ef1a1c33f8685029a05445378d4906a607644b585ef011a026c585854d00ae111c03680f682a30d4c04f86870cfe1a144b581850bde02dc0ed9289108220e43f591bb042a29e497982490242478c7ac8187248603440a8977114d108561a9809f0d0e061494488410fd61894149835b235a028c62b93951a7a085458a435ba512076c42088690f924634a72840d25250d4e04f8687029a061405b8a0b172e0c3e8838ba0813f1a1c149814d016e027c5cb835b272a2aca04fc687029a0a4c05b837f0712610c9ca809e85271a1c0a680b716f6339c149838306da30d49ca8cda85271a1c0a6815e80ef1a1c0a680b70e7e1d04388873d0e1e01dc5bd8a5519b633fc673836d02422b9c0c28f590f2e0c3c42087c9106e0a4c0bf806d01ad0a4e1b68155260a143404d841900ae111a03bc293105a20e438887410d0e053405b80ab00ee06141ad926e85271c3c38887410e021a1c0a680b7024201dc1ad8f5906ba0d4c6d382c706c63fb419a8293099e3aba1b1cb8715ed01de090807686bb2c0c0808b8e86b70da41bf8b8e86a7286c9ab8ba8861f2dec34b8cda86175af4c0540518aa6014215fc37b0d1509de23785de834f0e4c0d34061857e01820e9c77504ed01760e9805c86071e0c26b42ff87363ab2170c035105d0afe66385c4857b00d433d40a7870e029a0e5c1e903950aee03185be85630774445429f835616120b9c59302e50a6e36e857c84fb0b3c50142778efe1df20bec5cb125d017602e817c84df06043954233a0723d7c1678fde83db17bc9618d4882ef27fc0378ab882cb0cd42ae40eba9da3e1a05cc1c50a31027e0a68c4e81270f8c0af408d811a020c01a85a327d6024c142800b0876159404f80b92d6a03ac02091c50a06481c1658a7b130902e613e8035050a027c1c78621085a10ec21b91d927d6168c301984b02ca5f148b889a70171059604185032e5102e61f4885f1eb2402c803850b2009027e21b800b00c614c4b694093a8e64fac04680830abe158c04f8035232e024c2d194af28e6453c9f5808d0106180c05c8ec72da617240278c2f02ee5b640d282d502ca190a0d2ce8f0b663d6a05cd80f2905027e041855f0aca02dcb5c81ec81270d6ca3980351eae4fac04680830aca157c0498c7106a60d440d286c92242244a049d3eb006a020c2af85a3295e51cc0d5897d1226220c364408d806a465c04680830ac6159421b800b0b4600d4049938f0a02027c310861924f65f941fd96d2813f020c00593eb0b4600d4301930728e6220c007809f21c20f9c74a843f046e112c16394bd2bd2478ca7680a304de23345bc4093811a10b421b800b27d6168c01a809304fa1864b74832b226207bc9ad4093811a10dc00593eb0b4600d49839473001e220c04f80932be2314c53a831507fa607204fc0b70c66612a049c0350d92020c4c984fd07fa0f9a046c42d0106158c2b284370876002c9f585a3006a013c2989197011a140c27f9443217e0d7426a82ff1db244c404f93eb0b4609f447980931c725f2c06780b8812700d445f408d806a465c04680350a620d7417f85e114f6020c02793eb0a0a44c4049809fa8e622fa049c03505fe44c49f581ef09c622fa046c035232e14c4041804f00164fac28086dd2dde5ed43c48233011a024c93188be81270a14041804f0b924fac01a85d503de027c4c297150242204a046c083006a465c298804f0016168c9558c2f011a31c42cc80932a4d08ce0418531009e002c18586f10baa027ca398c2f011a45c488280f504ed027e9f5828504fa18740f789850242269c04f4217a83a020a0b2c165140e29442e38a5282cb18ec46087c9036a2ddc6728c3103b205920dac1e10b59057e0c28a5519e6441c673409f836a3dea041c083006a057c9ce89c30d521aac4cb8437013e4a34983800f2c05057e04f928d077610dc87e409f801630f2041c35b01061d3c05b809f006a057c8a794b12616005430a821706e248f447785bd0ae1085e041815f26160054a58874f042d057e31080838b42020c34790bf086e1a4448d925507f65afa041c083086e0a6a041c5a1006a4814bf4879f13a2020c39d932b288e265ca6280f316b64eec21b800b02be0b9a10bd14f2add03ce14f81c9271d027e07982e1006a565c04f96b3061d027e079809f0cae0c3a04fc79b006a002c07982e12b2e465c2d1809f30324c1c2a6800f0026159c16081c7113a00d43c49547138e0c0a04fc5a3006a185c142827d0d6e085c1608711243a08a491281cd013d085e35b8013003a07e410b898081e7168c0798233057e0af4009801903f6290413e90c4846703cc05b81ad001600d48cb93eb0cae196c9ce82331692453ca3984c322621b244c942338c4203ce0d68035232e168c4a0838b050a03cc2c086570cb64e74a2182b10576200c1b181c5039a073c26f80b904650ac69ce81ad232e004c00e80eb2d4608ce89882b081e70e2c1428941006a465c2d182bf057a44cc079801303f21a348f882332d150e2eb5c8f7085631bec2228c4905610d6e01a9196861f50ec01a82e12b2e10dc216843b09b215d425e847105610b8601a830f0d5e4e7400a82e0861f50ec11942eb9b1604841c58ff684670eec26d85e1002a42fc01a8437085a10ec1198575097a0ac631382b082bf00d4165815f280d)) (q (ReplayFast.packedGroup 6 0x83c5bb81d919ca031c07584150a5903ae67685cb07b23394528820f16ee076406a8cf10f1e33845e9828d018e2b8ca768187056208ac9b740d594a203540a883d919ca33b43c985cb0136023406380570a9a111c20c82f281ab0a346738a5101aa05441ec84f319da172c2a680eb041e33940468ae329da048403689a113563e6c7cb8e9b19d2332432090af2a865f6a06ac28d19ce29441078b7703b233b467280c719e21e3c6708bd315c653b4090806d09ea268413b80d519d21f1411587db199204ac0a340eb81d60fac1468ce7041e2ddc0468a5119da14842928529092633ac6788c7d1222054447c83d90b96073c0908f22839f10bcad0945d038a073c7e981ff15f2256a075c28d19ce083c5bb808d19da294414985250a5233ac6788c7d1222015c0a888f907b2172c7a6842f2b4236a40754293851a4fcc1468ce7052610f42af8f4b09ea2b8a149c28d041e53b40908f84851b151c6728ced0c562944063829319e22b8c0a8828c852729441078b7703b233b467280c70526149c675808f19d24a4443287db15c601b409689a109de05fc0a3429394a233941498ce90d8e2b8a149cce519da29441078b7703b21e3c6708bd309fa0a4c1ec8ae319da172c528806d09f226ac5aa91091e1e332415a8c72852729441078b7703b233b4672938f15c6071c03682f907e60282107c20f19ce4e6c149420f94a233b46728ae3055e19dc1ec820f0a6a33a2157cbd3041e33a42378ae319da294405b8cf1055e33ac291854f0a6a0f6434895cb0b962d544d5806d222231cc6648f19056b42bc89242af841e33a429d8a8f05272b8c6768ce50c562944063828d93360f62107cae319ca1b1c52841ed99e20e8c04f41db8b160ad4c0641b58b961e4c27c81b51186237417441b58f961f8465541958bb62b8a0aec79f00ee083a0a8c1ed02a200d40ae80770f3231f40ca893f2a9215240e3922f0eaa1bd438681db00ae16920cac057016e048403b81b50a9a06520dac09f06ce06d210ac76f023d07b60a8803502ba02dc04f836700ee1e64280850318fa048402b854d27ce29747c081b5961606148838b1482a302dc0f6812102ba01dc2a68057051a17240a88f73114d05462a6805702a2140405b81ed02ba01dc10a81b510022c2a10ac801030906d614685c9016e07b409080ab02ba027c1b380770f3249bc3cb883f117a06d431f82150c06189454c89c514ba3e02146c07713aa139a10ac09f06ce01dc3cc81b52526180c31289c504fe29747c083c683db140c0a8c077255e558c0a841db8f32167c270415d82ba020c04f81db0a9a015c0f68283088d07b603b80832ec21c2c3cc922f0dea17dc87989912cf9076e3cc808300ee02dc04f854d10b5057605b96950a0205740ed8b990d8e2e520edc4e500da02dc04f836703b621043e485db037a25445bf879725722de20edc3c324de0c7c5bf415d8a06140427280b72d2a027c1b3815d03da076a0fcc1850f2e441c8e68c5683db07b4081815e83db01b40f687c50f8e1f6c41f96bb24de56aa0f6c06d0bb646340de96bb0fb620f49378cf883b705740ed80c719c9076e0ae85030a02139405b818799d253b409682b082bb1594281850109ca027c1b38077020205740ed8307061a061c1588129025a346c83e85310405061e05b812100ee02fc0638187011a31f43c241db813e0d9c272815d016e140c090855f0aca01dc3cc89db170200d405f80c718fa537c4bd818780ae45c46a4415d80da254418f81bd1701054603b87990a9a22243aa4115ab925b2c24b92ac813f01dc04f803501ef15343ae409f813e01dc3cc85912c19027e02b809f23aa140c03b854d00f602dc3ae8801006a03661e384cf1d59027e3cc807701064b4c2a287570e224abcbb191d501063f44bbb86b90a62004c08a87810c262ef203bc09f009e153403b8687016e015c09080de813f1a1c9f9854d00ee027c06f80f70d0a03640fc800b0a9a19fc3cc86d919ae05443ad92250ce905463768685001603640fc824729e65b4a07bc687016e048434280d9293e1d3c0fc800b0a9a01dc33f80f707ba25ac06f86ed2caa0aba07bc6ad0db21b6c123924911dd0366005800f008a036435586ad0db2100447740d9808201142a6807701be19fc34280d907ba25ac3a0874f007a0104022800b0a9a1a1c3cc86ed088e46cc9128501015a0a3206cc08d0a9a01143cc875b002200f432f409f816e1a1c09040778d0e01dc04f85830f32192c35686f7102a5e0c06c84c100ae1cb484140d980ee1e6404f88152f061a1c0a680b70de2276a04fc687029a19fc342879912d617bc04f852101b229bc6a48b0b018a03dc3e0886303da0fcc3638d550a02252207bc14d0bb629ba06cc687029a02dc04f852101561a1433f808d00ee1e643ad80d106ce25ac0c285ef0f060a4c3cb83c9107246ec06c8a0b14f227d493a92f3063e07f412485730dda159c0e281c72ee20c14534815d14c50366343814d016e027c29080ab02421a1433f808d00ee1e643ad836712d603642f781850f2e0f2406288410f92148402b894b256621142e4809b02fe019c22396271d29036604680770f32027c290875b06ce1a1c0c280b7061d027e1a9809f0d0e053433f868512d606142f7815114de35240ec80c501ee036493587c102aa055c4318d351aae) (q (ReplayFast.packedGroup 6 0xa1c21b82bd096e129400584151d760a1475b42878976002c760841520a90a1623786c30976620439786470ce6231c456800b229e09b48af8429082a3ad213dc56f1e6d090e2c98415054a4fcc822903b0852531c2378647206219847d64219857a0d9c08b85930e620b5c78f82750102002c10c98830486184445884290f7a5f5a121c5eb19c508661f484350101080e8f9808083ff453cc2641bf816e154c3cd80ad011a55c20c9d7cb084d04d68a78081822e0204946813501fe0b2209ac081251a045c07f8877026a064c0d282d52d9d064e0f480b10a62167c53d851b14fa1bbc36e913d2c7a1e1cb138a9b07a904d6040928d01fe21dc0f483670b3e5b7c0fb90fd0b7229ec28d85dd2ac604d449b8721030a17bc58589f50f1631dc9d84135b01e18ba07fc59f04825a9c09a85dc8103045c00595cd2eaa0b5416b96e92bf200d415e90e301165944b40819303d20d1c07f8eb11f7a40747d38081115650a42af9576810316bc3fd8b530ff2020480b40ffad020b54b74803507b645fc423884f0f7e06fc75e91391f623f2402693e301fe5f220dfd17f108e0f6c15e84132c9e3a848b481eb2e4e17b42d783168327045cae682cf2fce06fc9b64095acba0fba045c00b011647e42bb8094822f045c0c9800b02b107a613c81fe836f01ec0ac4193822e167c94681932e265b620c9c11704824a34b6c88e514f5045e7b58117008a47cc8a78fd1047200ac43b8fff050a09e41638feb0852167488f8ec104063f342f68fb5009a07a479f802924ca40e40d683df20861b2c21a9050822f3dac8a7802b1e7e045c0a9c4350852567c82890390dbe410a08bc00b1d824154059c415209500fe2f682fa805700ac1418287007a00fc018855327661d72018c28700560a0c01f855313165c6434180b303e20af404f803d007647543cd8057272a335c0058031003212ac1fe860b2c0500c601182c104324e0c19e913130be045a015c03f0a8e0a1c15e8439032600fc237827b050600ec136802b1eb23eec800900b0bda00c446782fb108e02244288153085e40149159007093649e20a9c04f04865702015c0bb01660a1c21c8193007e09ec01e8283007610bc136802b02a612fc0db91f123fa12320dbc04f0dda002c2f8824682a707c424d86552cfe24341f2946902a615d42368019216d054e15b83f902a608aca96402b857a11bc26284c7011200ac30f82bd30e606dc8b74193957e064c01d91f3007e10f4217920b098d0d460fb89230df62cca015cf530bda3d6c17d802b061b002c74742fb8b2a464446742e1887257e20c9cabf050600ec0c981b7a1aa2eec5e08fea83272afc141803f08de09ec143800b10e6439a08bcff91fda3d5c7eb8fef01c2393207bc79b022d02967ed8fe109023d5201fc0f70326013c05281850506475414382bd04f600ec005803f2bf25734b69855f0ac60fcc28d957703021cd405d8baf172e282c5d08b5f00c6027c35888f08327029414180f704f600f401d800b27e6064c05b82e1036e5702170c09f0b4e0b820dbc00b05f607dc0db42fba7e6002c7e897548327029414191d501ee09ec2bc819305f65a3c4d142fba3aa5c4421e835e83274fcc00582832b81029601d80a503264fcc06f4193814a0a0c07b803b007e06ec32a830d01ee19540c940a58abe110414191d500165d5407b803d050600ec7e881f7014904d62dc90fc814b5cc404f8d272ee60bc432a80a481ef02ec14191d5026a0a1c14180f7087a02245938baf0076357417d8d04826b0a0c14380f700760a0c13d813527e61234bad41358cba45c4220813485df084c2c542e1a3fa1a4a169c2751d0d0af6101800b1d7d080e1708203203e16a458397a7209210542059053205a018603085c48407019c17083eb0056104420993492092414c0278a7d21b2415c820859708fe191c1f688471096206c45a82bd0a62167c0208a7b1ffa080c7d986bd19a619e47f482d325d6254c80742e185de0b8415e905285c30b8400595fc85c30bbc1709057057a414c0058ebf1ed2531c20a90490b1e453c01493f32b3e12a4820904f2976403c141835085df0bbc8248f6900163afc20a90530822407c21a904f091210e42148f3d206e16747fe813d008a4fcc36f90410946415c16a95f50fa10bbe7b4800b1d7e3ff409e802906a6567c7ca8e832082415c82782d505de142441843539ed23ff400595fd20a6013c82b82d5269229f480f8ebf027a167c29889d919f644f40718fe9035a41021a8cf3d06a210a481b8435209e172403391f3229e091c13682e120ae0d4c436841527e6412424c988f208243a47b44353804e1edc9ff841502fe41245838f6886a3019cafe4017802e5aba187c07707e105de0bb807104c50c3604f977285e7286403889f08187030c06d42e99c0645ea166d1370631024604880ce856b0cf423a42af84f2508a152c20f082a3fda149c4391e75065e0cb82cc851b1404bda420f80163ab2016c17f005a52920ffc35127aa275cb3581f5113231c20e7c07b1d7506563c685cd032a1dbc3b588d30d9906563c6863f117622e446a88c90549014e9a68052830f1e3438285270e7223a447188d507ee18dc36641478baa1aac37e40eb89ea5f0a06ac0d519e229446768ce50c56031c075914711821f240ca40eb99da0354678878f14a2) (ReplayFast.packedGroup 6 0x2c08d8ead030213d475c85010abe3aec9f98eb102ea124c23c820c83034e6c03480b71aba0c7c682411b801602749cd8069016e0c1c19a93f3023601240ba81851aba2a0c00d8d7482eb3b04758927309224b820a4cd0501aa297c6878cd509ea04ac103411b82360e6c04083771a09046ebaa96cd0dda0ddc0408148821f002c05b89ff00d22c4c598810f060e05d2087d39b013a043c2e48e0105964fcc462410f816e2cc44ff806916265d9c58f409d80d202dc03d811b0302043c756970515e202dc034807b023606040878ead2e0a02740b8832903d9060603d939b016e304c55c8a2709ea01b475c850104c5046e9cd8069016e0c1c08d80d318262ae46008a270f2e13d4036821f2535046e1838069016e046c0bdcb31162627fc0bac01b163d046e05b810f2736046c03d8a871506173c27a860f0b81046e05b810f13a214d40c685c10b9e365c3638d84813b01a404e8b5b0a02139403d80b70abe098c0878ead17d2603c8f296d30a62167c89e91c1237a5422087c06f1655027603d80b713a214d4272977704c60084031810e80d302dc8cb9741013a01a419981270a6a2ae45138c190d8e3032034d1d5013a49c405b919723aa027403d80692e8247cc19f85e100420bdc1c987a32a5207d40f9823d23ba003c620410fa3e65b4a04ed197006a0af48ea83070f465d0405b83370662037404e81b1021e046c5988b2d2e8a2c7a08dc1dd036a01b46cb89251b09043e22f895e813b02dc8cb833723aa0cc406e8035057a5d04348854f29c6139404e8d8712be0f646c98d33018e042409582b0813b538c8cb8307013a043c6878119836a2bc204ed197060e06140da809c821f19b408b914f135e14ca082c1050f5100b672f802c81cf039c7258049016e2c1ca94810f066e2cd408c410f960e392c02480b7021e31546278c310ce2046681084131d81043e4d78b0700920c1c087855f0a65043e27280b70636318c561824b145d039e18d84e500920c1c05b80fb20aa2c1ca9489af166a407419a903f066e11fc5618c4f07a2310a071cebd0b1a05e4743914f1d062c1cacf94c71f2a3aec1438e8f31063adc760817f016652ec13c8eae810b3e540a1407f833209f2030d293091620e2025c54101a5012602594f9009204641cd8121097623ba025c0490096046409281210082047407380611c720ff2030c45d2fda47c2025c0491c72012c25c807725de04942d38041009204641fe917b00c2259c8eb833c80c35f2c1fc404b82420126024811b094e12e425d80b702320e6ca7c94d50b4e4e6c0f294e324aa0cf4546917b039a23dc4774049816e0464016c9d10d2100a613d80291e765eac8da40298ad23cda006c437057a00b479c8f3308fa14240068f951e7e43a443788912f2900360168f391e660914227800b0b52011407d977d00c20fa40ba817b030250cc2848dbb0052038c1f092132ba609b479381eb010e5004430885d101e003443891fb0092012c6cf883b0c990186284847d0052038c03f810e805b091401480e3008a03ec21b82bd00c21b7c0bf847d010a3e54142903100ee04fc08787cf0f7200b47e081a32ba606ac8028735175d02160bf80fb2072164c39794bb16c2251c802823303d23f02030c24501c60f840228437057a40cc042806127e63e5423790510c8e0a4c82681430396531c7d7429381c60f847e885311ff23ebc16a93a280c309148228061082a4132030c44f081601848144285848a1b7c81882850b8a102c8114285a062105481a424580163aec74386df1d69068e25a84bb008a002c25784a308de4ecc8a7822104da068c142856b082a3aec1228eb4850b411479b82452061068e214829302a741347b3903f048a40d2059c00b3106026c0a1827d006a453c2c782bd128e3a8c7a981a302a602ca0d1c02704da0af414282b704f20a947e38faf1fca038432481a3085240ca15bc2bd050a07a41528fc71f5e504420a85af115641145a9959f20790a96013817f128e10547e284291f82567c36f8fc2850b03ec15e81ab07d21d745c18219201610a424a8415200a1ba4a0286df0932401a13ec179028600d415e988120aa3cec75e8027008a0a147b38435209a05fc24a894704fa3f247f383bd03561d74137900c850b10d482a8143133240fc826847b006a0af40bc82a51e7505e6015914e8287050c0058437057a62049f9846f056e0a145838439093205e479f8e871e6a2c9478f417980162c1c21a82c1085210dc15e81530d8a05e20a9cb0702a63daa0bcd8830e5e05e47af8f610bd6191ca049157224d05e639782d516c215b40bc8eb68583414475d8f65164a40f2142c6fb12460a1400584391e6e412c9f98437057a10d41219045204e12941a881f71ec602dc0bf8a9e850b0adc9f9800b050a139437d84151d82507c74742b7886a4fcc7fc82b71fee2c1c21c842909323d5c7958ff30dbe3fd215bc415041d0a1e760872f1d75050e7fd814327e610dc15e988100163af482a84b1095212647b38361209a40fc0148b6129763ceca8f900c828710d47fd800b0df6248c21b8ebd208e050c0cc80571665090e822872f2076191c0058eb908de10a41219031224e17ac8874285896200ec005827b050e10dc15e84b7094a11bc142904d207e0a96152842920690a962f58509281221744499794850b))))) (q (q (q (ReplayFast.packedGroup 6 0x57247978f5b20363f6c09e82c701c2044c3e6881b10a221b420690130066405ca3080e5202a0d0c90c40e988de1b540dd40a580ce004415e826d24260094467884f0faa169c2ad80a5012b04f404a40a58226311c75540958022000c04b97a9001623f47588e8722d207a475582c701c233ec760869123d211bc09a8eba80cf0c34bd4801100ce00deae68a7b03490056001958501d10046001826d002a013cbd494b10566169c372804f0dda52c498581fb048e0044b2d85830e7617f4177988a802b025cbd48037002a09b4bbb9196806f0af400a8003006e070a00ac00b00060af4bd4826d002a04fcb69827304ea57e463883ad02c202542bb857f0586522c133964f2271005600197a904da55ac040855f0a060ddc3ff815e800709b40ae800325de029479b80151ec5000e136815d2ad609b40ae950f2eee07dc0528f371fee412c7b1988301065ea486d82d520325b7c07a800307d90576005826d077d00be136802f2ad604fe0059680805f180c13692ef0112566413a802f2022402c248852f109622d4136860325de40440529751008255acc09900d200e191c8938ab7241d03a6052826d01d23cdc822901904e600bc977956b1f8a412c813971b208e517c2978fe31096192445a91271fee46142098eb881d309b4ab5804101d209b4975800b0aee0254b6940378c060ddc09f8377006e11bc24881a302ba05ec0d9810f028105ee1bb80370922068c215817a83475c6c79c810f04ea402a0bdc37708de180c223815d0826573c087900c82bb029479b8275033e40220a0c2d31d5d04fe05290192b32043e020813e806f043c01b8158821f09b40878fff230a0562087c0a51e7e09d4808904b027e043c0058ec0827f11bcac293c70a65043e04b8f6b022e02f609e8586814b0294136800b021e167cbd492eb0179043ebd496cc817b3a3c2088f5a814b023409f80a5021e03ec2728097057a037c051817b2f52025cb6f9555017904fe052810f01f613941368141027e453c1078035230a0af48e38da522d23b04139827502e63abc0f48eaa814b09b48a784e5021e005413694b12d990056136930b01f6025cbbb80152a1e0af40fb80df0146453c2c3815d02f6068c05e85792f7e0b1c05241a38aaa12fa0bdcaa10c122a720aec0150caa59fc4c889b30dae1b8c2508210821f09b48a7800b2dd903d604b80a30236037e4ff860913f502f659386090309025e2a6808d012e02dc13680f509ca037c05e94e302ba13e41ec40df81ea13942a6808d012e02dc136879b29c655c403b83d909f202dc09080f509ca153404b8ae700ae037a07ac0f5017b02dc04b8a9115da27ac05e80ad01aa0e0c1178ae481eb15340468097016e03d40d1850309fa0f6413680ad021e02ac06a86652c0213c4b5485cb1a0d03d602b8097011a153405e81a9016e048440081bb00ee0f6407a91e3015a2d5c06a40f5816e09b40bd8f1f1eb2552c2178741015a03d4bf541a9816e2dec05680d5070634320d1c0bd0a9a02dc1368f3703fe09b4a4640bd816e025c0d180bd04da023415e82750352281c056815d01aa2d5c1ec41a9834609b432181d7014602b40ae80d514ea0f640a4926e834727ac0518a90826b05fc6e340bd816e09b4046854d017a043e3cd8a94817b02dc090808d057a09d404b854d017a015c05680df02bd02f6005804f09ca025c03b83d9016e04841368643011a0af413a809b0a9a015c05680ab01aa49bcabb834b0b964a5c18a409784da453c04b80bd01f6020204bc0bd04da01dca58914f261652342d381fb002204d43a8874901a21d043a7844703520e6c0d881a3021e025a0d8c74f056506a6136822903461b2416386ba834748cc39d86550a2e541a09ac08d016e02f413694b1229e523415e8135073609b4b4083b52bf104d6136948d00ee02f405b920f2f0a0b4453a981b0629043e90c98672a0102f605b826d017a048497781be817b04d403b810f1eae02dc136948d0346085c87280bd07d20c520d1c26d026a169c0fd8011291a453c98594b1021e3d5c0bd96cb1eb20d643a887490452068c341975c83471d242d381fb002201dc98681a904d2596c1ca81db2261043e136810f034604d61368134834709b4087839b29f2453cae6417b857a0d9c13a83ab1f323c7a087c0b7009206fc090409d87f61cb4bda97e52ec501a605b8069013a043c0bd8a891b3635ac0d1801b1b0d068e18383290626094c69981a31b0d06ae2e481fd0595068e544806d03ba1b1c8c68d990f824494ac491bb305a33120bdc10f013a01a405b817b1ad229dc5aa89ab195234840da83070eda44942ac86c71ac506060ef8b4c82f702dc04e8895021e05ec5ab8a8682f7077c19683cb029313e41a5410f813a01a405b8b31162627fc58f8c6f003502769cd80b7021e0274593806d1505046e04682bc813b043c04e939b00d202dc08d8307066a05ec03684f5029229dc5438a6702120f4208dc10f00ce01a405b811b02f601b427a8a77150e3fdc0ef86670a02157c41e8a851ff21f6cab981a107e603ec24a83d305023ffa08dc10f013a01a405b811b16622c4c4ff8af106122bfc0c08acb06fa441c58f41818d5e53fc05b89ff00d22c4c0f08b31273607940b28add18ee49bc1b382f10e8e0d24b43411b80d202dc0368a77063e297a087d39b021e) (ReplayFast.packedGroup 6 0x4c01791f306ed00be0908543007d004e00794e31cbe139403d803503ce1e8c009802f006e05dc338811703364f7c01c83d5008602d41ce803f8006039a01bc00f29c6397c03d81e7006e0a5c3c28465033a15ecc384037801e538c72f9479217500be0d3887305be42ec52e80f10f0a0a640104013a9c6139403d800f024200bc439829708ce1194009857b22860dda017c121005e0a5c23393af08c900be0bb8443244e32dc4f14025801e14dcc4c854f024205343d180250abe474404e83770d5a56a40078cef0d2a195409b4025866e01ec2af843521f9003e2a6800e80330c841968aea802f00ac144400f811a003c04f802501ed003e007862106ce000c0078035232e005c21b874f016e200200bc0b7122600946278ac3145e01b40fc400f801e006400b807500c6015c87e401980ae003c00b80750476198a00bc00f0032005c1878057215e03fa00bc01900ee1e6c05b800f004a34c463e80ad2ec21c441b385650a021bcc88280571f0200846ce802f07fa005c38a402f90b607c498c4019801e00943cd80b7015a00642b288d701a21d54a6f885b0e2203bc13c829c8033003c056833d0f3602dc00c82e9049a062c0689570803300940078d31015a015c3cd85671b16071c19e8037245e1d54a6f802f060a44143dd801d003243cc1fe88a0806f009402b879b0ace072401b96632e66169c2fd403785420334a6f966d2d7d003e01280b7024200fc02b80250f36003c03b81890a0200ba007c0ad006e44c401f8057001e00943cd95890a0a00bc068969c807f02b401b80250c4e01dc13f83c6806f0d9c01280b7015a02ac0908573047e276c7ab83c30f2e054495c806700e605241a5848f1629003e01b800f007e09fc02b80ad00c60aac8989706807f01dc01f805f1eae1e6c3328367004a02dc28f80738156276c11f83c30f2e20f441f88d5117a019cb6185cb0ede1b32033d4ef07b1017e01b879b0a3e01dc898400f806e00943cd913700be01dc3a088f9103a086c00792bb015a0c6202fc79b0a3e00dc3cd87550e2231f402b805f0bc201ec166405f8f3602dc0c485c30aca05ba01bc0250f3600dc0e381390ace141403b84e70b86537c2cf84ca806f00dc18080d10f361d540e9802518fa563c02f80ad00f6015c18080d11f02036202fc037060203440128c7d2b1e02dc13f8057015a4bc428282ea809b17440254037a45e169c01b403f804a34c201bd22f0d5e1acc012869280671044845402580ae02b40128077001600cc01b8079009e43f201bd6e92da6603c8984033804a002c019939500ae02b403b833d006e0e6cb69403780c600dc27e82e8806f542c15d4033804a002c03b8057006600dc47c9755016e02b40128033006e0d5c03b88f90e82015c005879b0aca13f412b4033804a02340018077015a314c02b80b70a92002c237879b0e3e00fc06888f9074a241c0e2816923ee00ccb69403f857a000c02f8fed20023eec0248e93007d00de04680570a92059c63d870d0c1900963cd80b700ae009400e80370c4200ac8534037803a552c04690a6804b015c01b808d004900de02b879b016e06fc310961d2f96429a019c79b016e159427e872d0e2a0ff438890cc805f1d548828f80804b15243cd8c7d2a92131432c8988802b00ac0b897e122625272008c31b00070044bd4803b011a0af400180150abe00ba00ac0110076023415e97a90006005491b4011811a002c0198025002210e404080370d725b3cb9e8a7b0d7a3fbc7ff82bd0b2a2aa41f6884b087a22d4ba3856c806f025c019800b002210e4ae68159087a022cabb95f9011201a41374011857a002c0198025002201341f5803700ce5a040ac827504e657e403984132c9e36940f481731d5501ce15e82731c5244e40b980e480cf002c012826d2eee29ecb67404d80220af4012826d009a5ddcbd48fee809b025c00580332f5240740408eb10b0e0f6403685cb14b500ce046826d291a000c027914f29620094b7485a7012e09b4a4680110d1e19443298003009e09442b1864a804b02341838025016200ca01ece8f045a3d9a019c033001600941708025007a09b4c144033804a00f41369829004a0af4005803d04da05e40198e8f1d7a3ac421e8ebb06ca484c7604033804a0af41388179001600f4136804d1f9200cc03e404d804a0af41388179001600cc85c84131f7900ce05b95cd05a202f2012c025006601340018307010a04fa026c2bd0006002c1838275010a57e2019c02500220af4136950f14f6453cacc8141080e3cc413a9002804b09b48a780250006013c005806704da5944040804d2c9600ca026d16903d20292019c01105560af402695c903d200ca026c00314f6013c203804d1e6207a41398fbe809b101c53d8fdd19f65b62019c13d1e5e3f6c7d382e3009a1ed43e6807301461e92012c00b012a019c0018307004a050c01987a722e204547ea80a501c2091c209840d0d46404a070c26d03e902960528eb0812b002c033859f0b4e16a400880330f4e507c0ac4033806602548b481e90149025604a8307028638f401982bd002203848ff884f0faa044c209913901cb07a47f340e19e76507c79f40a59d5633ec7604033860e050c008901d2b9240840f486c5302e3f6a012c011000609b42d3921323d6453c2ad8013004a03a40528eb1203a)) (q (ReplayFast.packedGroup 6 0x341c4b795c4803f006400380d500260f64000801f004a2c2c5aa89ab0bde22646664025800e035400983d9003e172c000801917ae01bc00380d50026008e2f085c0803f001c06a8013003e5cfc2f088730b81007e00380d5232e0c1c8ea80030a8e538c27e84e500260f64000833108c6333c1c885cb0da6236c468887f10d2007c57289ab1995007e00380d500260f6400f878d0c5624cc20f8cdc803f001c06a801307b200040078d0f232e0c1c08c40198046007c00380d50026003c237869107b2006400f800701aa004c1ec800112de06d2011c01f000e035400983d90002000c8cb9741060e06d455e401f800e035400f80032e820c6a00fcb7f001e343c294800701aa004cae5846f0d220f64828855f09e6412a00dc69f09d2583a003c3c10002003c01180070036007c5729107070a00fa00fc05707b2006c29a80070002007c1c2836f004a1b1c61b935919b90096619935919b1007e02b83d90036274427280010046001c12583070f2e5a2403685350a9e4e6c01681e10782441c9d8815f17aa33d4665883d108204b435787db0f9203ac06b884501f6026c0128c748037001c02b83d900461e5c000802d001e02341e0805900da006c88393b117aa2de442091cd0f9230cc2ed8845017e06e463a8c8301260af42a3801f00160a1a00dc059000e015c1ec8001004600b41e0800f070e27245bc801b0d8e0edc115804680b3008c000800f15ca09948834007801e33f4000802300ae0f640078af100b201b43cb81e10782031c88386c70142001c68483f32c46098202cc001001e14d467e86c71a11015e35e800100460f040078b5715ca006c8839745060e44c41b3826505e22ba426c92f102720794ac484fd0cba016c9bc4047800233d45be8387220d00fe17893591579008e01183d915da000403683c122ba00fa011c00f1a1e1e4401680d307820004576806d00462dfc1c38057239a0c6c02c805f19a22bec09592cb09de011c683405f866a225a02cc3c1024252f40c2862309ea0964b15909d15f5015e0078d0f00462dfc1c3800115da01b43c881e118f2031494e402380022bb4036800f1a1e1e4401680d3078207949cd8057060e2bec44b86af18f253fc42287c7107e24149d8831b06ce232c3a38349015e008c020925080af2bb49cd818509ea0004036800f1a1e1e440c0402d80020784016832915da1e5c576800119c22b92016c001005a173c037803e805b0004037802d007f00040078d0f113633e2016c00100de07844a28797127a4ae408f8c750462108494d40018002004c06a89eb005a00fc50a832910e64a1201fc03f00ae000400980d5001e297c1c2836f14564d64527405794b60004529862b0a6a295c1fa89eb025a2744272939b14aa004c06a81df001e297c3c783c92dd620f442088390c1221ec434882d0e4a28ac26884cd300a11240dc93590ed21144406834f149d00fe000801301aa27ac0078a5f140e00fc52a91e3024214a43738a590a6e3d9201fc001002603544f581df001e4dc452d8a5f0f1e0f2441f88bd108221a441e887b140e00b4281803f14a629348cf85c92b2d00b61838001002603544f581df001e297c016939b0a06281cac0883d10821f6c41b8059142a0ce45a7805680b30c1c000801301aa003c52f802d2736281cac0883f117a2104434883d10f60cd4526803f800227ac52d800f14be151c29e8a53038e18aca738a2b007e295c17c804707e64b0c51b403f89de340a016c035060e000400980d513d6077c1d88a5b001e297c3c78a5509ea58ac503803f066a293429a802d0a9e295c52986a70c56340c440887b10861074b3c87270e461ca4889403f801e297c000801301aa27ac27a962b140e077c52d878f10e64b2429a8a56800327ac000803f0106003c52f80590e6a0af202cc0010a4200fca7180d507b2154401f80010a42538c53a83d90292296a01fc00107b2003c52f8a5b007e0164503852914aa13f452b8a5312de05f202cd74100bd00fe1ec8a5b0b96139488080d4800300fc8ea83d9000201cc01f800f14be000c4f58a2b2e820e445038a4f0e0e055402c806714a9015e02b8a5680cf01ec2a388731d7500060398067007e1e8c1ec8a5b001e297c3c791d52d42293403a8a370a3e000c18389eb14565d041c88a07149e1c1c0aa85cb09f25d5c00084c90ac2234203ac3d9007e5a8452686a123aa296c0078a5f0f1e18b400189eb14560e44527841f0a7d01cebb4803e80cf00fc02f9741140e075c4f5405f800628aa02bc00f14be023c8bd888714b100fe53a89eb01aa0f6452d81490ccd00de3168819118216c40d5863e805f096400b4025aa12551a00ccaf1023611bc09086bd0e3e009423781210d7a09dc301802f29da02ac8f195cb003200dc29483151ffd006623781210d7a09dc30191e32b96414429b802f29da00dc7ff8315021a006201bc30709e65cd2017c6bd08de1c7c0018379024209dc8cb91d5072200dc35e827708de478cae58367060e0af401f8a9100ae0cc44d5802e80af01ec4138ec0807f181430383b30d7a572c0818529057e24a4493905111da238c29b8837105a2bac9cb81872bde1a74350869b02b500de570810316e900beade8ade804b0f642e594bd04ee343a009c1e70f4646bc0078333066e62640a6802529c6397c28086e10de6) (q (ReplayFast.packedGroup 6 0x5ac4d28513047a598402c408b8a020334b694087946a2b2c0358bc280fb02040004079868217841858ffa80c30c8c000405f80c2017c03782f280c3021c045807b273602ac281854700be01842e7807907d6003c75d85c11d7243f4234976d08060af4bda85b9011e263c03e82870142354a045c093010e022c03d81cf00be01842e7807907d6274429a80950926124423c8097051a013cb6c40979d3a3c74a0c8f0a812702ac0468092812b29bc5858d550d8e3522049c08b00f6073c02f80610b9e01e41f5800f057a17040498eb9009e0a1c0ba8d5c8127100c2428a6f01423522045c53700be01842e7808700f20fac03d85c10abe43f4bda85b90d5a56a42ee408780f60d041958eac80fb29dc5388527141101e68f9807b1d6101860308d6514e6353c5878079030a023c03e407980f22c3c03d80611aca14dc539805f00de003c6b484f51e1e14a45cd89d10bc2428478840799a9e01e4043808b0a02428203cc50300f1022e5878a731a9e017c037800f1ad2061404385011ace1e3403b4087961e29cc03ec6c71abd0186030818514e6017c037800f1ad201ec6338b0f00f24e6c2818b9b0a4e055c1d784ef1abe151c88c8d4f038e031c8c6858929b61f041f9844f089901e65878a7318ce01ec02f806f001e35a46b395390bc242843c684f911ce3c4427e8d5e80c329cc02f806f001e35a4291807b161e13d40308d672a721784850878d0cd23c5c0a781030a9e2e6a030cb0f14e601846af86c71a9d018658784f500f629cc02f806f00c101ce31594e5236e451a02fc05f00e62864069805f00f22fe4556885317e901e6069805f0d7a42842f08793155a120c03d8f1109fa2fdc03bc92b000101ce27c8aac80bf286455681dd04a6034c02f853509062fd4b8180a080cf03043d4405f94322ab402f8beb00ce300459d954502aa01cc5fb8103123e1f9c3f487db0f8e01d60ee87af01d501ce1298a19155a07740698483271e2fd405081c707e60be4b81406784a6054450c405f80be2ab41298003177201cc59d806709de13d45fc808f17ed01ce3cf939b133e1404197406780f6120c02f871b02da094c0338eb90a02157c2b290cb0e2a147414d96d280cf094c3cf80031772286402f871b155a108c000810100ce0ac45c08129025a0c1c3b38bf903c6140426d40679432031c5fa405f80be2cec00193591771017e5fd805f17ee2ab40078c010e0a094c241807b09ea1d945fc80618a023ae202fcaad04a628640698bf5018e003c9cd850318022cec3c785270a8e120c03d85db25463c3a02dd637158100ce75680331fed013635e804c807f00fc1f340599026000202bce9507ce0b1c11b404783ca17fa01fd05f1d2900b66608cc3192e5f7c644401b8d220de2003c01b13c6001c4fc815713f600b44f880ab0f2e00fc4fa800f13fe1c1402b403f808e00b44f883b1003602ac01f800713f2278c4fd800106fe003c3cf850313fe27cc315927d1746018496c404793f600b44f887970036278c00389f913fa000453a962f10821fac2f180a7008d00b601f801b005a27d400789ff0026097a02bc9b1000100fe00389f90036278c2938046805b000c4f381af13de00b44ff89fb0f1e004c2a389fd29c627cc27e862b00ae27da016c00313ce006c4f1839f0aa600041b9900a800f00fc000800f13fe001c01681e700261e8c4fe83d7235e0e4419889ef2fbe27b2016c01b13c6003c4ff838d13f600b44f4862d0a0e23fc48089f101564b64958894b108220e4303860510d246ec416853713e6032497992f70832021c95092dd13de0aa49cb40078036003c4ff89fb005a27a44f2800713e202ac18e850e800f006c4f1838d13f6004c4fe88fb0b9a19ac19288bb000e235429081910da100b60168047801e27fa016c9fb13e618ac29b801b13c6011c00989f1070e4a4c2e485cf13ca00b40478ee51c0227d4024852923c63d92023c9f30a6e006c4f189fb13fa5d1402389f680af1a7c1d987070836103c433887f1265011e04789f50e3e00040908691244d00b600989f10f3e27ec4f9862b0a6e006c4f189f702ca27b4016884105b65602016c12f0d4e0fd443f88691a06134c22484e5089e106405c85668037006c009800f000227fc4fe866b00ae27ec2e587f52e82279a00dc00f13fe00044fd89f10702006c4fa939b13fa29d4a40883f117a04ec4f9401b801e27fc00089f10702015c023801b0ce200b44fc8523078a0c1c53a8ba505b500b629d800f13fe006c547802c80af003c4ff8707008e27ba016c9fd0036011c4f7870700025f7c4f6802d08de007e23080bb003d00b64f889fb13ce18244d4401f82c6079409c81d50a7608f42958e6329661fcc067401b808e27bc38389f1076227ec3c789f7003e27f434f89f314ea18ac5f9801a803f1c7c02b80df13ce27ec05d89f7008e27bc383802d08de27c43c789f307ea18ac000867111ea27b402c89f92626007c11e84190892218c45b8f9d13ca0594020819680b3148c23588de80af015c338800080af011c4f78707005a27ec3c7873711d622f431e89f2808f4d6401fc00313cd00b64f880258702000200fc23d0a762e4a00cd4e309fa1394007806d00de2cc455c8b2d06622bfc5778b1e800f19ac0ca40018032007c0c2800701aa004c1ec80010a8e33e457694e309fa) (ReplayFast.packedGroup 6 0x274a013cad90e3e0f042f7804b198219a42f78cc109ee0004348802702123dac00490bc809717bc04c8b6d15b2027400081090ce2012c4e8409d95b21c7c1e08001004e0c7c7f6409995b2026464483132b0220f43ed812b148e00040368f8a81332b64523809900da000418f820e81332b640118045066a3304000964d0fda248410585ee80e3172c335832100e101864e7800080a70254029800f0046011456e801315b6465c19880012fbe2b3a029c0530026003c6628a4b1986008c0229197066226ac6464053812a014c0098cc10f1a026400840538046011404a801300c229240ee800318565d045b79197000205541988c8b02562e2c029883480c31e3c04a80610c12026404dca29004601144d596a11849026601180452e82465c0008307066219acbef8a3916c6077408087ed1216509464385ef011e3212030c78f0046011404a809b0e0e0184ba0919700020c1c198866b2fbe1cdc51c8b6311d20404037c7db2d31018604c85ef2aae02642f7878f09fa000c51480611852172c036806f11cd026604a809b0e0e026204dc3750001026627b86690f1e1cdc47588bd11d223542e58638812b026c5b280992e82025204cc09919322b4451d8b57191d026e5688a3b0136323c04c8b571931026e51d81d9013232640078c9b192e1e4c011804515a2465c00083270662040433587ed18fe509464a8efd1926023c2f74067827a03f408380db01ae030c03340999476003c0098c9b01322d94568853519261b1c6484099991e325c51d8387220e324204ac003184d01ce0018aba80df0c9c000404b8dda00247b54023844a008c02c80448047008c037804b008a0e74000801300f601cc2a394e30bc200242e08e8f01235af408089dc80e72d0c113406fa3aa012a011c0450046000c0378a2880c328a40ee8aba8047000c18d8061185601142e6802280c3000c514804b008a01ec0938abb066601ac0308eac8097011402580730b9e017c00381df06521a2451f407380e6012c022805f0f2e078467085cf00de2b5403d85c1044617840c689d080e7012c022805f0f2e078467085cf00de01ec2e0803b16d22b5419482230cde0bfc0c680fb02065d3c2f7404b80be003c6618791008a291c0378ad90652240c656404580e6017c0258b37001e2f340228a1301a64d645e28bc701070dbc883407380962cdcba080448097003c5e68a1300e6017c3d181e70096148429485670bde13f45e38aa50d8e2f2a025c07300be004c129800f179a1784025904d0002151c21a866b0d2206da039ca1303b2034c0078bcd0f1e4b6495c8bc680a33fdc0048f56808b000c5db4043810200ee0228fd1232e024402293f30086128c8a7802b012a47cc11086e30dae1a044c885f7013216742988fd1096a020c93282890076447c2e480511eae00347fa4051a7e601440fb807281330264a6d407395f60b6c1b3939b07520edc38c862525262c4c5848b0d07ea01ca04bd03b001a3d8a04ac0431632003c92a4043a29e00ec0218279008a3f4443b8000808700ec04880451fa24fcc298859d012a127c8a7802b0002466c04b85c5008610a440440978002175402181ad2666508421285f881070244041409580761b04048d6a7009e00ecc1f8515217e00040488043012716dc1e785ba81231674b53983f0002013c01d887700860d542b1877a80870b2408b403b8b3a2f7cab592d50076167456b9145223e010c28a90bf2fa616dc04891332966566c1cb862881232b5cc0694e322620ad47f8840b1d59010e188859d15ae451498a95630312000404194e3273a4e6c4c1826b08521c641d481d0807717142dc83110266010c9cd811c804f330c1c08ca4802b292c1c08a3c8013002c00a8009006a0af40248b070abe5b4cabb81590e5e01a40908e390fdd0026583803b001600242af8015001e465c01392472da655dcb7481592d021b1404895f928ea0af4397980f0fa502460078733030601a45da4027960e002c00a80932da5002600580151d7a157c8268e290006139407d803b160e3cec80e802701220c1c01a8049135e0af4871819920aa000481f8533119e0bec8c78647108e212c2f485e710da22d4a36879309ba18fc34f88bb2796115c411800917920b62048cb07008200547fd96d3012212cc988925d00023f9c12382c5000a574c8064091802a2c1c7fd855f209a407401d8f3b000641542488857109e212c42487bf116a22b404a82bd0332024400791972a46025a04acebd00763cec013800f28ea25041ff94b91f9102462af8015209a38a4001846f093a12cc81f905511c2191ca3689550bd2179c22a4015802a12b4b5a96a7009e067c0e88000802b023400585652d4e465c2cf803b0a6245141ea80950122140c27f90bf2fa6005417a947b03825b3a00ad197001e4bac13c9673301a00541578192812300ec8a283d5083202542b296a7232e003c2cf80410a62013c2e492eb012e022413c86a51cc62e7c0484097830a35745418d750f2e0cea04ac00b0ac615942cf803b008214c4027914508de14cc07683030a2217dcb7885b50c6a5854c2880392282043c9be40938a06398c870408b8dd63aba038c21501f101660378071000d00e600780130f3e1404281855f0116023436e85d50bae1bcc02780cd02ca00ac29881ef088e10c4389803916b2)))) (q (q (ReplayFast.packedGroup 6 0x760058022802300440058ead003a009c07d8051082200ec7f74027803a00ec008800b1d5a009c7fb84111fdd009e00e803b0002013c040401d8022002c756801d1fee10547fd401d83de007400f8011001617d200ed3f3031e5f42008d60700be17542eb8037013e00040468017003a004402c8983001601dc3cf802713a210cc1b581210c46042c3784027807600e200ec0370002023400b8249013e017c2e4823903de007416d8afb005e474c3168026803b1e7c04680170bae1abc4c096ef04120074034403780be175c01d8037001609e411c81ef00ee01bc16d8151075200e44e84037800202341b3805f0bae1724136800f04f20a0c11c81ef00c20b6c57d802f057a0314316878f0c0e451c01b88b711861f2443491bb1086176c148828f27622bcc025820505ca4bdc447841f0e06245a030c79f0d5e44f4b779421026217dc03987ba80bf007c02f800100163804924801527e6140c14a4015802a0024477405f803e002c13c807500da017c03f93f32fa201e4030898e80ff00e447740758016007c700924900ea4e6c9f996d280eb007c70092490f3e003c0f8808d075201fc9f997d10a0610a4bf481470e3201d203fc00b2da500be017831f306100be589830915fd007e165801e802300bc00840398072004203cc0f3002101de2ae801080eb0a2c2fd407385165c02038d24b002101be15c801080db146c0084069851625fa033c28b2cdd0196150801080c318c4008405f8426004202cc25d0021015612d801080a7093c02f404b96120c2457a4047965e04045d840458a9e54240ce8065008d00ce0049754805b01640034027a376032a012c03b00fd008e75684150065007e0108007800e004c10e4007800e000c02f801f004600940b8939b004e00b44e884e51b3a034c0ef926f10821f2441e87db220e01d4125895912ae019a016c05f004e0dbc01281e50046007c001800713a214d4016935902c230fc508402d97de1b1c5f6402780d2009600789c90046017c0698025220e2cf2012c0d300be001c0ef926f10821f2441e87db004600b40004023803e001c02f8023273628740128535143e26740004025801e017c0128a268047001c02f800f144e423450080d303be49bc42087eb0002034c3cb831f0202243c9d38a21143a023c4e08a1e803f001c02f800f04a6007c51384f9009a018200fc253000e2d5c02f40078046007c009800680474754003c0d3000e017c0119107155d008e02f8023001e2ae41c380548047000c551401f82960cac03c4015b0060f9a008c01100a606bc039801100a606bc00980030636026c61540118022003c6548a3d0046011401385ef15a6007c650808f194600549cd8b67193a08ac0ab85270002031c640838d08b500560088ca7147a2b4c00a8ca5001e32a43c780010e1219ac03685cb2341007e0088a3d002a2b4c277812d003e077403695c6804f00446528027194e172c0078ca90f1e28f4569806d00ed009e013846f0022012c0918ca08097004451e806f15a6077400a804a80df004403740278022009c037c4f515a5009e008800f19520004338801504ee32943c78a3d004e27445b381d90a520e344988f970a6e328a013c00f002a00446548277147a14046508ad3025a0774013404b825a009e075801f8fae32740638724802b007c00a85ef0212000200fc01115a500560088ad3002a329c00f8307004e0c1c0088a3d03ba32940078ca90f1e172c27c806d1356239c6408ca1269e00041f9841716d5009e0088a3d03ba32940078ca90f1e13f465085cb00da239a00fc011002a329c51e8ad303ba32940078ca90f1e007c27e8ca10b9601b438488e6803f004400a8ca715a61c24156401580224e6c30d4011802a012c0138011140a2d5c5b74011801e012c00a8003002201bc615897312ea33149ac801f012901be0088b57009500460078015009658040088667107a23540008a4b149213e45b5402780020dfc00a8011004e29248838cae804f003c025800102020054b0080110cce20f43ed80272d32292a013c04b0002248408087ed2c9a17bc013801500965804008866700de20f2025c001002a00440038adb001e2b740f08070803f01b40b881e100061c1c1b78879107a210441c87db0f9220b42ed80d7018606e40de80c1069a000418f82a7020a051200ac04b002a007c008809900e64d6456a808301290266025939b0bde004400a879700da13d40c0831f0001012e0088015001e00045b8804b220e2da2025c011002a0784007800116e249bc42087c9107a1f6c8838ad5005b01b42ed81bd1f150056000801f0782003c00a800703be0c7c9bd883d0fb600b4502939b0a6a17bc5218109034100b69bd88410fd60c7c00887970202243c52293a70bde023c4e08a42804f290c0478a44803f003c00f80111496441c658401f87820d9c04f8add0152292c29a8cbd0d8e32c2008c011001e330a008ca4703c20f040088023008a2b6404c8b6d004e0d9c1cb809500021c1c18f937b107a1f6c41188d5005a17bc084867103420b74a74971f19760a8c6448523230e32fc19a801e805b1c7c000839715b2008c022939b198200b44dc8cbb09fa4ea411a82e8804f02645b681e515b21c7c00880272736152c660800126f620f446a89b9197613f49ac80bb261e00b4894824d1236) (q (ReplayFast.packedGroup 5 0x24c1a29132801b0054046801703e2001400480410022009498a8049024a506c165800d2d7d009600a81f1006200140048039046a00a44cc8ad727e6023400b8249001609b414a82bd011200941f9842900ba163401b802f082a0444743914b1d6900a600580288073002c002800902865d5200ac00b002a00140048039007643f201cc005001600540048294802b005400280090022012451286910596129c17e827900d9005600280090022023415e800b006209e453d9881002a00a49f98999004a10a401b841504da3a8c1438eb71d6a26ec75d4037a096090c79b40298066001200ac01114f607c4005800500122b5cbaa400d85fa492402a8b38800b00549f9800d094612d400280310076002c0254015801e001400681f100221a442a38b20800b0054002800d03e200c4013c00b009e3e54afc800f23aa023400b8011154e53644e69495088d00560068f95009e002c00283a103de08d400881f10ab609e403896d30022003c2b1941b00ce22ca002c00d1f2a013c000800b048e00140318014803357e4ae682d12dd10016006804f0016091c7ca800103e2004413c855b000a015a006c019001a000404680310016086443b94050482022a00cc001001a006411a8241006201f4046800b086a00949f98c49057a045c13c8011004e00a4167803717ce0e641cb8039082a1b0c75d828702fe2ed201cd027208a05fc05940379fc6105475540279d1e10547b140198086050c040400d8062000400c808d04323d640408e832b3e10a40069006803309e401b82352d4e000404681ef03e200c4005801100320e442b1808127e610a42b284fd067a5414af6946b174e246401340198002023415e8117006e5a9c018800b002201f49f98e832b3e10a40718039073e0cc400c872f1eca003481e40198032037201cc07d0852567c74193f3006e08d40f780310016003c2b1856509fa0ea4c1c8909008900de01b8043000100de04280010016091c031803e805f5b04032401f807a3d5a008c02f0022007c01d864f2eda013c2cd858b0b7216aa00fc02f0022002c8f996d32eaa018c376801e805f00440178009006e01ec96a83b8806f00bc00480410022498437d402f800200441014023809e010a008c011048200bc0118037052a4d7499e939b1cc500de0118011005e012401b402f80220904011800b052a002c017802300624fcc01c88af096a012e9f9846f04da10a404b804b082a054c79d404b9d1e003475b4039804600debb1879f1dca1cb2017c02300165d52011d83f0045009eacf8e8302f2002401a82bd303e038c214800d0e2d008e008800900020cd419b93db0101) (ReplayFast.packedGroup 4 0x6a014c005010d009e0028200804b001418d4023800a13b200fc005139500760028b3480330014bbb4017800a4c2a00ac0052a5100460028a34801b0014564400b800a0034bbb80050022002c1df4011800a002400680350002453c008800f0abe020472f83a1291a169ca0d848729160a7c28b92e28023002400680010dda0202006c0010022005401d800d1fee3fbc00582ec801b00140008011002a00ec0018c53001a1abca7f800b04725624b0140158012008a008c0010596005c0028015229e004200ac005002a3fdc005914f09f5005600286fb25de005200bc0050006005c629800b229e5ba200bc00500120b2c000800b229e5ba400ac005229e002c001800d003217c404096d304aa2f8a008c0050006314c00e8ff6801b001402d95950ee1001600280110bc20034005802d1d79003600b8015000a00048f9800d24ba169c015800b002217842a0804d2b9a5d54023802728a22b1200bc015000a00441a04015802200142f080150002003492e800b003e005cbf08090802f000400291f3001600442f080532dd100560028006801b004400285e1001a47cc0198001000a080a006c07b000b003c0028009002200540058001001a00ec53d98590f56005c76989e105cd005e00881f1001a1764c2c90bf002a023400b80050082))) (q (ReplayFast.packedGroup 2 0x3c010800109ca002400e80230cd6045c45986252c89007600b800f0006004c0048e5f003a045a011c013000613f40114025860e005a010c7a30015005e8cb800a8027004c0054015802a19ac00b81168033005401383470032008200dc003004900162a785470009002e0058001002e00541014005800a) (q (ReplayFast.packedGroup 1 0x5c000800900f6001c00c806b005200540064009802e002c19880090026000c007801e8013002c002c00929c6003c00980030009002600d80250026) (ReplayFast.packedGroup 0 0xf0006002c00080050021000600780030026)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33649 : (runProg 6 (evenMask 217) (s33649,get4 s33649 0) p33649).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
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
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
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
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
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
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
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
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4221 := (m.poolC true [19, 38] [16] 0 0 (by decide))
  have Z4223 := (m.poolC true [19, 38] [32] 0 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4361 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4363 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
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
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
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
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5899 := (m.poolC false [23] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5973 := (m.poolC false [3, 23] [30] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6045 := (m.poolC false [5, 23] [30] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6295 := (m.poolC false [20, 23] [46] 0 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6365 := (m.poolC false [23, 34] [30] 0 0 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6389 := (m.poolC false [23, 51] [30] 0 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6419 := (m.poolC false [24, 36] [46] 0 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6705 := (m.poolC false [51, 57] [30] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [20, 23, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [23, 24, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [23, 24, 36] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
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
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h36 h76 h82 h88 h90 h100 h102 h104 h112
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u103 := (R u112 (R u104 (R u102 Z2058 102) 104) 112)
  have u120 := (R u112 (R u104 (R u102 Z2070 102) 104) 112)
  have u72 := (R u112 (R u104 (R u102 Z2071 102) 104) 112)
  have u48 := (R u112 Z2454 112)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have good : Claims4 f s33649 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3510,(R (R Z7512 u24 24) u88 88),(R u1 Z4 1)⟩,⟨Z925,(R Z4751 u72 72),Z925,Z925⟩,⟨(R Z1817 u103 103),Z5267,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2750,Z6306,Z2750,Z2750⟩⟩,⟨⟨(R u1 Z195 1),Z3724,Z7642,(R u1 Z195 1)⟩,⟨Z1111,(R Z4887 u72 72),Z1111,Z1111⟩,⟨Z2145,Z5432,Z2145,Z2145⟩,⟨Z2994,Z6703,Z2994,Z2994⟩⟩,⟨⟨Z471,(R (R Z3975 u72 72) u76 76),Z7836,Z471⟩,⟨Z1390,(R Z4991 u76 76),Z1390,Z1390⟩,⟨(R u112 Z2274 112),(R (R Z5569 u90 90) u120 120),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3124,Z6854,Z3124,Z3124⟩⟩,⟨⟨Z690,(R (R Z4392 u90 90) u103 103),Z690,Z690⟩,⟨Z1513,(R Z5113 u90 90),Z1513,Z1513⟩,⟨(R u113 Z2531 113),(R Z5830 u103 103),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3256 127),Z7131,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3563,(R (R Z7530 u24 24) u88 88),(R u65 Z32 65)⟩,⟨(R Z967 u81 81),(R Z4779 u72 72),(R Z967 u81 81),(R Z967 u81 81)⟩,⟨(R Z1896 u38 38),(R Z5311 u120 120),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u102 Z2799 102),(R (R Z6378 u24 24) u88 88),(R u102 Z2799 102),(R u102 Z2799 102)⟩⟩,⟨⟨Z259,Z3769,Z7679,Z259⟩,⟨(R Z1180 u88 88),(R Z4920 u76 76),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2168,Z5458,Z2168,Z2168⟩,⟨(R u63 Z3025 63),(R (R Z6765 u24 24) u88 88),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R Z4052 u76 76),(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨Z1407,(R Z5036 u76 76),Z1407,Z1407⟩,⟨Z2348,Z5607,Z2348,Z2348⟩,⟨Z3182,Z6889,Z3182,Z3182⟩⟩,⟨⟨Z717,Z4468,Z717,Z717⟩,⟨Z1542,(R Z5165 u103 103),Z1542,Z1542⟩,⟨(R u113 Z2572 113),Z5955,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u127 Z3297 127),(R (R Z7307 u24 24) u88 88),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3618,(R (R Z7555 u24 24) u88 88),(R u82 (R u65 Z69 65) 82)⟩,⟨(R u82 Z1011 82),(R Z4806 u72 72),(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨(R u102 Z1968 102),Z5341,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R (R Z2885 u24 24) u40 40),Z6495,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R u15 Z302 15),Z3831,Z7733,(R u15 Z302 15)⟩,⟨(R (R Z1286 u81 81) u90 90),(R Z4941 u76 76),(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨Z2185,(R Z5506 u120 120),Z2185,Z2185⟩,⟨Z3084,(R (R Z6805 u24 24) u88 88),Z3084,Z3084⟩⟩,⟨⟨Z581,(R Z4120 u76 76),Z581,Z581⟩,⟨(R (R Z1446 u76 76) u90 90),Z5067,(R (R Z1446 u76 76) u90 90),(R (R Z1446 u76 76) u90 90)⟩,⟨(R u102 Z2382 102),(R Z5690 u120 120),(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨Z3210,Z6971,Z3210,Z3210⟩⟩,⟨⟨(R u15 Z739 15),(R Z4644 u103 103),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1606,Z5206,Z1606,Z1606⟩,⟨(R u113 Z2634 113),Z6051,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3392,(R (R Z7403 u24 24) u88 88),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3670,Z7588,(R u65 Z129 65)⟩,⟨Z1058,(R Z4827 u72 72),Z1058,Z1058⟩,⟨Z2121,Z5401,Z2121,Z2121⟩,⟨(R u113 Z2958 113),Z6563,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u1 Z414 1),Z3868,Z7765,(R u1 Z414 1)⟩,⟨Z1341,(R (R Z4967 u76 76) u90 90),Z1341,Z1341⟩,⟨(R Z2240 u111 111),(R Z5530 u90 90),(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3107,Z6830,Z3107,Z3107⟩⟩,⟨⟨(R u79 Z647 79),Z4308,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1496,(R Z5088 u90 90),Z1496,Z1496⟩,⟨(R u112 (R u104 Z2495 104) 112),Z5741,(R u112 (R u104 Z2495 104) 112),(R u112 (R u104 Z2495 104) 112)⟩,⟨(R u63 Z3232 63),(R (R Z7089 u24 24) u88 88),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 Z766 15),Z4732,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5234 u90 90),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R Z2698 u100 100) u120 120),(R (R Z6115 u24 24) u88 88),(R (R Z2698 u100 100) u120 120),(R (R Z2698 u100 100) u120 120)⟩,⟨Z3439,(R (R Z7495 u24 24) u88 88),Z3439,Z3439⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3519,(R (R Z7517 u24 24) u88 88),(R u1 Z12 1)⟩,⟨Z938,(R Z4757 u72 72),Z938,Z938⟩,⟨(R u36 Z1826 36),(R (R Z5289 u103 103) u120 120),(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨Z2768,Z6326,Z2768,Z2768⟩⟩,⟨⟨(R u65 Z221 65),Z3739,Z7648,(R u65 Z221 65)⟩,⟨(R Z1126 u88 88),(R Z4903 u72 72),(R Z1126 u88 88),(R Z1126 u88 88)⟩,⟨Z2149,(R Z5440 u120 120),Z2149,Z2149⟩,⟨Z3005,Z6721,Z3005,Z3005⟩⟩,⟨⟨Z475,(R Z3988 u72 72),Z7843,Z475⟩,⟨Z1395,(R (R Z5004 u76 76) u103 103),Z1395,Z1395⟩,⟨Z2300,(R Z5576 u90 90),Z2300,Z2300⟩,⟨(R u63 Z3140 63),Z6870,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z695,(R (R Z4412 u90 90) u120 120),Z695,Z695⟩,⟨Z1517,Z5121,Z1517,Z1517⟩,⟨(R u113 Z2537 113),(R Z5840 u120 120),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 (R Z3263 u111 111) 127),Z7136,(R u127 (R Z3263 u111 111) 127),(R u127 (R Z3263 u111 111) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3578,(R (R Z7535 u24 24) u88 88),(R u1 Z37 1)⟩,⟨Z979,(R Z4784 u72 72),Z979,Z979⟩,⟨(R u104 (R u102 Z1951 102) 104),Z5321,(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨(R u63 Z2811 63),(R (R Z6389 u24 24) u88 88),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R Z271 u38 38),Z3793,Z7685,(R Z271 u38 38)⟩,⟨Z1242,(R Z4924 u76 76),Z1242,Z1242⟩,⟨Z2173,Z5463,Z2173,Z2173⟩,⟨(R u127 Z3045 127),Z6790,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z512,(R (R Z4067 u76 76) u90 90),Z512,Z512⟩,⟨Z1411,(R (R Z5044 u76 76) u120 120),Z1411,Z1411⟩,⟨Z2367,(R Z5635 u120 120),Z2367,Z2367⟩,⟨Z3187,(R (R Z6946 u24 24) u88 88),Z3187,Z3187⟩⟩,⟨⟨Z721,(R Z4504 u120 120),Z721,Z721⟩,⟨(R Z1549 u90 90),Z5173,(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u113 (R u82 Z2577 82) 113),Z5986,(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩,⟨Z3321,(R (R Z7311 u24 24) u88 88),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3635,(R (R Z7559 u24 24) u88 88),(R u1 Z89 1)⟩,⟨Z1023,(R Z4811 u72 72),Z1023,Z1023⟩,⟨(R Z1998 u40 40),Z5352,(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u49 Z2921 49),Z6519,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u15 Z320 15),Z3847,Z7738,(R u15 Z320 15)⟩,⟨Z1292,(R Z4950 u76 76),Z1292,Z1292⟩,⟨Z2189,(R Z5510 u90 90),Z2189,Z2189⟩,⟨Z3091,Z6812,Z3091,Z3091⟩⟩,⟨⟨Z588,(R Z4160 u103 103),Z588,Z588⟩,⟨Z1465,Z5072,Z1465,Z1465⟩,⟨(R u112 Z2386 112),(R Z5725 u103 103),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3216,Z6992,Z3216,Z3216⟩⟩,⟨⟨(R u79 Z744 79),(R Z4664 u120 120),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1630 u24 24),Z5215,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨Z2647,Z6063,Z2647,Z2647⟩,⟨Z3397,(R (R Z7408 u24 24) u88 88),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u36 Z157 36),Z3686,Z7618,(R u36 Z157 36)⟩,⟨(R Z1074 u81 81),(R Z4842 u72 72),(R Z1074 u81 81),(R Z1074 u81 81)⟩,⟨Z2133,(R Z5409 u120 120),Z2133,Z2133⟩,⟨Z2977,Z6607,Z2977,Z2977⟩⟩,⟨⟨(R u65 Z437 65),Z3876,Z7773,(R u65 Z437 65)⟩,⟨Z1362,(R (R Z4973 u76 76) u90 90),Z1362,Z1362⟩,⟨Z2245,(R Z5536 u90 90),Z2245,Z2245⟩,⟨Z3111,Z6839,Z3111,Z3111⟩⟩,⟨⟨(R u79 Z658 79),Z4324,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1501,(R Z5094 u103 103),Z1501,Z1501⟩,⟨(R u49 Z2509 49),(R Z5751 u120 120),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3237 63),(R (R Z7093 u24 24) u88 88),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z4736 u72 72) u76 76),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5246,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2705 49),Z6139,(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3455,(R (R Z7499 u24 24) u88 88),Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3528,(R (R Z7521 u24 24) u88 88),(R u65 Z20 65)⟩,⟨Z949,(R Z4768 u72 72),Z949,Z949⟩,⟨(R u36 Z1833 36),Z5296,(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R Z2778 u38 38),(R (R Z6354 u24 24) u88 88),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u65 Z233 65),Z3745,Z7654,(R u65 Z233 65)⟩,⟨(R Z1154 u24 24),(R (R Z4907 u76 76) u90 90),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2153,(R Z5446 u103 103),Z2153,Z2153⟩,⟨(R Z3014 u90 90),Z6736,(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨Z482,(R Z4008 u72 72),Z7850,Z482⟩,⟨Z1399,(R Z5010 u76 76),Z1399,Z1399⟩,⟨Z2338,(R Z5586 u90 90),Z2338,Z2338⟩,⟨(R u127 Z3154 127),Z6875,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z703,Z4424,Z703,Z703⟩,⟨Z1528,(R Z5135 u120 120),Z1528,Z1528⟩,⟨(R u49 Z2544 49),(R Z5851 u120 120),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u63 Z3268 63),Z7158,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3593,(R (R Z7541 u24 24) u88 88),(R u1 Z44 1)⟩,⟨(R Z995 u24 24),(R (R Z4796 u72 72) u120 120),(R Z995 u24 24),(R Z995 u24 24)⟩,⟨(R u102 Z1956 102),(R Z5329 u90 90),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u127 Z2847 127),(R (R Z6395 u24 24) u88 88),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u102 Z282 102),Z3816,Z7693,(R u102 Z282 102)⟩,⟨Z1260,(R Z4930 u76 76),Z1260,Z1260⟩,⟨Z2177,(R Z5487 u103 103),Z2177,Z2177⟩,⟨(R u127 Z3056 127),(R (R Z6796 u24 24) u88 88),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4080 u76 76),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1425,(R (R Z5055 u76 76) u120 120),Z1425,Z1425⟩,⟨(R Z2373 u38 38),(R Z5650 u120 120),(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨Z3195,(R (R Z6950 u24 24) u88 88),Z3195,Z3195⟩⟩,⟨⟨(R u15 Z727 15),Z4532,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5190 u120 120),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2609 49),Z6018,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3327,(R (R Z7317 u24 24) u88 88),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3642,(R (R Z7563 u24 24) u88 88),(R u1 Z104 1)⟩,⟨Z1044,(R (R Z4815 u72 72) u90 90),Z1044,Z1044⟩,⟨Z2084,(R Z5370 u120 120),Z2084,Z2084⟩,⟨(R u113 Z2940 113),Z6530,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z364,Z3858,Z7755,Z364⟩,⟨Z1300,(R Z4954 u76 76),Z1300,Z1300⟩,⟨Z2214,(R (R Z5518 u90 90) u120 120),Z2214,Z2214⟩,⟨Z3095,Z6818,Z3095,Z3095⟩⟩,⟨⟨Z618,Z4184,Z618,Z618⟩,⟨Z1478,Z5076,Z1478,Z1478⟩,⟨(R u112 Z2390 112),(R Z5730 u103 103),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3222,(R (R Z7054 u24 24) u88 88),Z3222,Z3222⟩⟩,⟨⟨(R u79 Z749 79),(R Z4684 u120 120),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1653 u88 88),(R Z5223 u90 90),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u36 Z2667 36),Z6083,(R u36 Z2667 36),(R u36 Z2667 36)⟩,⟨Z3417,Z7444,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3703,Z7624,(R u36 Z161 36)⟩,⟨Z1085,(R Z4854 u72 72),Z1085,Z1085⟩,⟨Z2137,(R Z5418 u90 90),Z2137,Z2137⟩,⟨Z2984,Z6623,Z2984,Z2984⟩⟩,⟨⟨(R u65 Z447 65),Z3880,Z7789,(R u65 Z447 65)⟩,⟨Z1370,(R (R Z4978 u76 76) u90 90),Z1370,Z1370⟩,⟨Z2252,(R Z5541 u90 90),Z2252,Z2252⟩,⟨Z3115,Z6845,Z3115,Z3115⟩⟩,⟨⟨Z671,(R Z4360 u120 120),Z671,Z671⟩,⟨Z1505,Z5101,Z1505,Z1505⟩,⟨(R u49 Z2515 49),(R (R Z5820 u103 103) u120 120),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3244 63),Z7107,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u82 Z903 82),(R (R Z4740 u72 72) u76 76),(R u82 Z903 82),(R u82 Z903 82)⟩,⟨(R Z1762 u100 100),(R Z5255 u120 120),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u113 Z2727 113),Z6159,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3462,(R (R Z7503 u24 24) u88 88),Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3542,(R (R Z7526 u24 24) u88 88),(R u65 Z25 65)⟩,⟨Z953,(R Z4773 u72 72),Z953,Z953⟩,⟨Z1871,Z5302,Z1871,Z1871⟩,⟨(R u102 Z2789 102),(R (R Z6365 u24 24) u88 88),(R u102 Z2789 102),(R u102 Z2789 102)⟩⟩,⟨⟨Z244,Z3756,Z7664,Z244⟩,⟨Z1174,(R Z4914 u76 76),Z1174,Z1174⟩,⟨Z2164,Z5452,Z2164,Z2164⟩,⟨Z3018,Z6742,Z3018,Z3018⟩⟩,⟨⟨Z492,(R Z4032 u72 72),Z492,Z492⟩,⟨Z1403,(R (R Z5031 u76 76) u103 103),Z1403,Z1403⟩,⟨(R Z2343 u111 111),Z5601,(R Z2343 u111 111),(R Z2343 u111 111)⟩,⟨(R u127 Z3165 127),Z6880,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z711,Z4448,Z711,Z711⟩,⟨Z1535,Z5142,Z1535,Z1535⟩,⟨(R u113 Z2568 113),Z5862,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u127 Z3291 127),Z7166,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3614,(R (R Z7545 u24 24) u88 88),(R u65 Z65 65)⟩,⟨(R u82 Z1000 82),(R Z4800 u72 72),(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨(R u104 (R u102 Z1963 102) 104),(R (R Z5337 u90 90) u120 120),(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨(R Z2880 u40 40),Z6410,(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R u102 Z292 102),Z3827,Z7702,(R u102 Z292 102)⟩,⟨Z1280,(R Z4936 u76 76),Z1280,Z1280⟩,⟨Z2181,Z5493,Z2181,Z2181⟩,⟨(R u127 Z3063 127),(R (R Z6801 u24 24) u88 88),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4100 u76 76),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R (R Z1441 u76 76) u90 90),(R Z5059 u90 90),(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,⟨(R u112 Z2377 112),(R Z5660 u120 120),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3200,(R (R Z6955 u24 24) u88 88),Z3200,Z3200⟩⟩,⟨⟨(R u15 Z732 15),(R Z4628 u103 103),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5197,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2623 113),Z6043,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3375,(R (R Z7399 u24 24) u88 88),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3661,Z7567,(R u65 Z118 65)⟩,⟨Z1051,(R (R Z4821 u72 72) u90 90),Z1051,Z1051⟩,⟨Z2108,(R (R Z5394 u103 103) u120 120),Z2108,Z2108⟩,⟨(R u113 Z2952 113),Z6551,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z3862,Z7760,(R (R Z377 u24 24) u40 40)⟩,⟨(R Z1309 u18 18),(R (R Z4963 u76 76) u120 120),(R Z1309 u18 18),(R Z1309 u18 18)⟩,⟨Z2224,(R (R Z5524 u90 90) u103 103),Z2224,Z2224⟩,⟨Z3100,Z6824,Z3100,Z3100⟩⟩,⟨⟨(R u15 Z630 15),(R Z4223 u103 103),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1482,Z5082,Z1482,Z1482⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z5735 u120 120),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3226,(R (R Z7084 u24 24) u88 88),Z3226,Z3226⟩⟩,⟨⟨(R u15 Z760 15),Z4704,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1657 u88 88),(R Z5229 u90 90),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R (R Z2694 u100 100) u120 120),Z6095,(R (R Z2694 u100 100) u120 120),(R (R Z2694 u100 100) u120 120)⟩,⟨Z3433,(R (R Z7490 u24 24) u88 88),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u100 100),Z3718,Z7638,(R (R Z190 u72 72) u100 100)⟩,⟨(R u82 Z1107 82),(R (R Z4876 u72 72) u103 103),(R u82 Z1107 82),(R u82 Z1107 82)⟩,⟨Z2141,(R (R Z5428 u90 90) u120 120),Z2141,Z2141⟩,⟨Z2989,Z6675,Z2989,Z2989⟩⟩,⟨⟨Z455,Z3884,Z7795,Z455⟩,⟨Z1381,(R Z4985 u76 76),Z1381,Z1381⟩,⟨(R u36 Z2262 36),(R (R (R Z5563 u90 90) u103 103) u120 120),(R u36 Z2262 36),(R u36 Z2262 36)⟩,⟨Z3120,Z6850,Z3120,Z3120⟩⟩,⟨⟨Z682,Z4368,Z682,Z682⟩,⟨Z1509,(R (R Z5107 u90 90) u103 103),Z1509,Z1509⟩,⟨(R u113 Z2526 113),(R (R Z5825 u103 103) u120 120),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3250 127),Z7118,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R (R u82 (R Z914 u81 81) 82) u90 90),(R (R Z4746 u72 72) u76 76),(R (R u82 (R Z914 u81 81) 82) u90 90),(R (R u82 (R Z914 u81 81) 82) u90 90)⟩,⟨Z1811,Z5262,Z1811,Z1811⟩,⟨(R u113 Z2739 113),Z6279,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3467,(R (R Z7508 u24 24) u88 88),Z3467,Z3467⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3512,(R (R Z7513 u24 24) u88 88),(R u1 Z5 1)⟩,⟨Z926,(R Z4752 u72 72),Z926,Z926⟩,⟨(R u36 Z1820 36),(R Z5285 u103 103),(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨Z2753,Z6310,Z2753,Z2753⟩⟩,⟨⟨(R u1 Z200 1),Z3726,Z7643,(R u1 Z200 1)⟩,⟨(R u82 Z1119 82),(R Z4888 u72 72),(R u82 Z1119 82),(R u82 Z1119 82)⟩,⟨Z2146,Z5436,Z2146,Z2146⟩,⟨Z2997,Z6705,Z2997,Z2997⟩⟩,⟨⟨Z472,(R (R Z3976 u72 72) u76 76),Z7837,Z472⟩,⟨Z1392,(R Z4995 u76 76),Z1392,Z1392⟩,⟨(R u112 Z2280 112),(R Z5570 u90 90),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R u63 Z3125 63),Z6855,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z691,(R Z4396 u90 90),Z691,Z691⟩,⟨Z1514,(R Z5114 u90 90),Z1514,Z1514⟩,⟨(R u113 Z2532 113),(R Z5831 u103 103),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3257 127),Z7132,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3566,(R (R Z7531 u24 24) u88 88),(R (R u65 Z34 65) u81 81)⟩,⟨(R Z969 u81 81),(R (R Z4781 u72 72) u120 120),(R Z969 u81 81),(R Z969 u81 81)⟩,⟨Z1897,Z5312,Z1897,Z1897⟩,⟨(R Z2801 u120 120),(R (R Z6382 u24 24) u88 88),(R Z2801 u120 120),(R Z2801 u120 120)⟩⟩,⟨⟨Z261,Z3771,Z7680,Z261⟩,⟨Z1235,(R Z4921 u76 76),Z1235,Z1235⟩,⟨Z2170,Z5459,Z2170,Z2170⟩,⟨(R u63 Z3031 63),(R (R Z6779 u24 24) u88 88),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R Z4060 u76 76),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z1408,(R (R Z5039 u76 76) u120 120),Z1408,Z1408⟩,⟨Z2354,(R Z5625 u103 103),Z2354,Z2354⟩,⟨Z3184,Z6898,Z3184,Z3184⟩⟩,⟨⟨Z718,(R Z4484 u103 103),Z718,Z718⟩,⟨Z1546,(R Z5166 u103 103),Z1546,Z1546⟩,⟨(R u113 (R u82 Z2574 82) 113),Z5959,(R u113 (R u82 Z2574 82) 113),(R u113 (R u82 Z2574 82) 113)⟩,⟨(R u127 (R u112 Z3300 112) 127),(R (R Z7308 u24 24) u88 88),(R u127 (R u112 Z3300 112) 127),(R u127 (R u112 Z3300 112) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3619,(R (R Z7556 u24 24) u88 88),(R u65 Z70 65)⟩,⟨(R u82 Z1012 82),(R Z4807 u72 72),(R u82 Z1012 82),(R u82 Z1012 82)⟩,⟨(R u102 Z1969 102),Z5345,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨Z2912,Z6503,Z2912,Z2912⟩⟩,⟨⟨(R u15 Z305 15),Z3832,Z7735,(R u15 Z305 15)⟩,⟨(R Z1287 u81 81),(R Z4945 u76 76),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2186,(R Z5507 u120 120),Z2186,Z2186⟩,⟨Z3085,Z6806,Z3085,Z3085⟩⟩,⟨⟨Z585,(R Z4136 u90 90),Z585,Z585⟩,⟨Z1447,Z5068,Z1447,Z1447⟩,⟨(R u102 Z2383 102),Z5692,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨Z3212,Z6974,Z3212,Z3212⟩⟩,⟨⟨(R u15 Z741 15),(R Z4648 u103 103),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1627 u24 24),Z5207,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2635 113),Z6054,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3393,(R (R Z7405 u24 24) u88 88),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3680,Z7594,(R u65 Z130 65)⟩,⟨(R Z1070 u81 81),(R Z4831 u72 72),(R Z1070 u81 81),(R Z1070 u81 81)⟩,⟨Z2128,Z5402,Z2128,Z2128⟩,⟨Z2961,Z6566,Z2961,Z2961⟩⟩,⟨⟨(R u1 Z415 1),Z3873,Z7766,(R u1 Z415 1)⟩,⟨Z1343,(R (R Z4968 u76 76) u90 90),Z1343,Z1343⟩,⟨(R Z2241 u111 111),(R Z5531 u90 90),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3108,Z6834,Z3108,Z3108⟩⟩,⟨⟨(R u79 Z648 79),Z4312,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1497,Z5089,Z1497,Z1497⟩,⟨(R u112 (R u104 Z2497 104) 112),Z5742,(R u112 (R u104 Z2497 104) 112),(R u112 (R u104 Z2497 104) 112)⟩,⟨(R u63 Z3233 63),(R (R Z7090 u24 24) u88 88),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z787 79),(R (R Z4733 u72 72) u76 76),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5236,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R (R Z2699 u100 100) u120 120),Z6127,(R (R Z2699 u100 100) u120 120),(R (R Z2699 u100 100) u120 120)⟩,⟨Z3451,(R (R Z7496 u24 24) u88 88),Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3521,(R (R Z7518 u24 24) u88 88),(R u1 Z15 1)⟩,⟨Z941,(R Z4761 u72 72),Z941,Z941⟩,⟨(R u36 Z1827 36),(R Z5290 u103 103),(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R Z2774 u38 38),Z6335,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u65 Z225 65),Z3741,Z7649,(R u65 Z225 65)⟩,⟨Z1129,(R Z4904 u76 76),Z1129,Z1129⟩,⟨Z2150,Z5441,Z2150,Z2150⟩,⟨Z3008,Z6722,Z3008,Z3008⟩⟩,⟨⟨Z478,(R (R Z3996 u72 72) u90 90),Z7845,Z478⟩,⟨Z1396,(R Z5005 u76 76),Z1396,Z1396⟩,⟨Z2318,(R Z5579 u90 90),Z2318,Z2318⟩,⟨(R u127 Z3151 127),Z6871,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z696,(R Z4416 u90 90),Z696,Z696⟩,⟨Z1518,Z5126,Z1518,Z1518⟩,⟨(R u113 (R Z2540 u81 81) 113),Z5841,(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,⟨Z3264,Z7139,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3579,(R (R Z7536 u24 24) u88 88),(R u1 Z39 1)⟩,⟨Z980,(R (R Z4785 u72 72) u90 90),Z980,Z980⟩,⟨(R u104 (R u102 Z1952 102) 104),Z5325,(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨(R u63 Z2814 63),(R (R Z6390 u24 24) u88 88),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R Z272 u38 38),Z3810,Z7687,(R Z272 u38 38)⟩,⟨Z1256,(R Z4925 u76 76),Z1256,Z1256⟩,⟨Z2174,(R Z5481 u103 103),Z2174,Z2174⟩,⟨(R u127 Z3049 127),(R (R Z6793 u24 24) u88 88),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z4068 u76 76) u90 90),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1412,(R Z5045 u76 76),Z1412,Z1412⟩,⟨(R (R Z2369 u38 38) u48 48),Z5636,(R (R Z2369 u38 38) u48 48),(R (R Z2369 u38 38) u48 48)⟩,⟨Z3188,(R (R Z6947 u24 24) u88 88),Z3188,Z3188⟩⟩,⟨⟨Z722,Z4508,Z722,Z722⟩,⟨(R Z1551 u90 90),(R Z5175 u120 120),(R Z1551 u90 90),(R Z1551 u90 90)⟩,⟨Z2594,Z5991,Z2594,Z2594⟩,⟨Z3324,(R (R Z7314 u24 24) u88 88),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3637,(R (R Z7560 u24 24) u88 88),(R u1 Z90 1)⟩,⟨Z1025,(R Z4812 u72 72),Z1025,Z1025⟩,⟨(R Z2001 u40 40),Z5356,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u49 Z2927 49),Z6522,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u79 Z340 79),Z3848,Z7739,(R u79 Z340 79)⟩,⟨Z1294,(R Z4951 u76 76),Z1294,Z1294⟩,⟨Z2191,(R (R Z5513 u90 90) u103 103),Z2191,Z2191⟩,⟨Z3092,Z6813,Z3092,Z3092⟩⟩,⟨⟨Z589,Z4164,Z589,Z589⟩,⟨Z1469,Z5073,Z1469,Z1469⟩,⟨(R u112 Z2387 112),(R Z5726 u103 103),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3218,Z6996,Z3218,Z3218⟩⟩,⟨⟨(R u79 Z745 79),Z4668,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1631 u24 24),Z5216,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u36 Z2664 36),Z6067,(R u36 Z2664 36),(R u36 Z2664 36)⟩,⟨Z3399,(R (R Z7409 u24 24) u88 88),Z3399,Z3399⟩⟩⟩,⟨⟨⟨Z158,Z3688,Z7619,Z158⟩,⟨(R Z1075 u81 81),(R Z4848 u72 72),(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨Z2134,(R Z5415 u120 120),Z2134,Z2134⟩,⟨Z2978,Z6611,Z2978,Z2978⟩⟩,⟨⟨(R u65 Z440 65),Z3877,Z7783,(R u65 Z440 65)⟩,⟨Z1364,(R (R Z4974 u76 76) u90 90),Z1364,Z1364⟩,⟨Z2246,(R Z5537 u90 90),Z2246,Z2246⟩,⟨Z3112,Z6842,Z3112,Z3112⟩⟩,⟨⟨(R u79 Z659 79),(R Z4340 u103 103),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1502,Z5095,Z1502,Z1502⟩,⟨(R u49 Z2510 49),Z5752,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3238 63),(R (R Z7094 u24 24) u88 88),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R (R Z4737 u72 72) u76 76) u90 90),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1712,Z5247,Z1712,Z1712⟩,⟨(R u49 Z2706 49),Z6147,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3456,(R (R Z7500 u24 24) u88 88),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3531,(R (R Z7522 u24 24) u88 88),(R u65 Z21 65)⟩,⟨Z950,(R Z4769 u72 72),Z950,Z950⟩,⟨(R u36 Z1834 36),Z5297,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R Z2779 u38 38),(R (R Z6358 u24 24) u88 88),(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R u65 Z237 65),Z3746,Z7655,(R u65 Z237 65)⟩,⟨Z1167,(R Z4908 u76 76),Z1167,Z1167⟩,⟨Z2154,Z5448,Z2154,Z2154⟩,⟨(R Z3015 u90 90),Z6737,(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨Z483,(R (R Z4020 u72 72) u103 103),Z7851,Z483⟩,⟨Z1400,(R Z5011 u76 76),Z1400,Z1400⟩,⟨Z2339,Z5587,Z2339,Z2339⟩,⟨(R u127 Z3162 127),Z6876,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z705,Z4428,Z705,Z705⟩,⟨Z1529,Z5137,Z1529,Z1529⟩,⟨(R u49 Z2546 49),Z5852,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u63 Z3269 63),Z7159,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3594,(R (R Z7542 u24 24) u88 88),(R u65 Z62 65)⟩,⟨(R (R Z996 u18 18) u24 24),(R Z4797 u72 72),(R (R Z996 u18 18) u24 24),(R (R Z996 u18 18) u24 24)⟩,⟨(R u102 Z1959 102),(R (R Z5332 u90 90) u103 103),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u127 Z2850 127),(R (R Z6398 u24 24) u88 88),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u102 Z283 102),Z3817,Z7694,(R u102 Z283 102)⟩,⟨Z1273,(R Z4931 u76 76),Z1273,Z1273⟩,⟨Z2178,Z5488,Z2178,Z2178⟩,⟨(R u127 Z3057 127),(R (R Z6797 u24 24) u88 88),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4092 u76 76) u103 103),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1427,(R Z5056 u76 76),Z1427,Z1427⟩,⟨(R (R Z2374 u38 38) u48 48),Z5652,(R (R Z2374 u38 38) u48 48),(R (R Z2374 u38 38) u48 48)⟩,⟨Z3196,(R (R Z6951 u24 24) u88 88),Z3196,Z3196⟩⟩,⟨⟨(R u15 Z728 15),(R Z4544 u120 120),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5191 u120 120),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2610 49),Z6023,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3328,(R (R Z7318 u24 24) u88 88),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3652,(R (R Z7564 u24 24) u88 88),(R u65 Z115 65)⟩,⟨Z1046,(R (R (R Z4818 u72 72) u90 90) u103 103),Z1046,Z1046⟩,⟨Z2104,Z5371,Z2104,Z2104⟩,⟨(R u113 Z2943 113),Z6535,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R Z374 u24 24),Z3859,Z7756,(R Z374 u24 24)⟩,⟨Z1301,(R Z4955 u76 76),Z1301,Z1301⟩,⟨Z2215,(R Z5519 u90 90),Z2215,Z2215⟩,⟨Z3096,Z6819,Z3096,Z3096⟩⟩,⟨⟨(R u15 Z619 15),Z4188,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1479,Z5077,Z1479,Z1479⟩,⟨(R u102 Z2391 102),(R Z5731 u103 103),(R u102 Z2391 102),(R u102 Z2391 102)⟩,⟨Z3223,(R (R Z7068 u24 24) u88 88),Z3223,Z3223⟩⟩,⟨⟨(R u79 Z751 79),Z4688,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1654 u88 88),(R Z5224 u90 90),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2669,Z6087,Z2669,Z2669⟩,⟨Z3418,Z7450,Z3418,Z3418⟩⟩⟩,⟨⟨⟨Z162,Z3704,Z7633,Z162⟩,⟨Z1086,(R (R Z4856 u72 72) u120 120),Z1086,Z1086⟩,⟨Z2138,(R Z5420 u90 90),Z2138,Z2138⟩,⟨Z2986,Z6655,Z2986,Z2986⟩⟩,⟨⟨(R u65 Z449 65),Z3881,Z7791,(R u65 Z449 65)⟩,⟨Z1371,(R Z4980 u76 76),Z1371,Z1371⟩,⟨(R u36 Z2256 36),(R (R Z5559 u90 90) u103 103),(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨Z3117,Z6846,Z3117,Z3117⟩⟩,⟨⟨Z676,Z4361,Z676,Z676⟩,⟨Z1506,(R Z5102 u90 90),Z1506,Z1506⟩,⟨(R u49 Z2518 49),(R Z5821 u103 103),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3247 63),Z7108,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R (R u82 (R Z911 u81 81) 82) u90 90),(R (R (R Z4743 u72 72) u76 76) u103 103),(R (R u82 (R Z911 u81 81) 82) u90 90),(R (R u82 (R Z911 u81 81) 82) u90 90)⟩,⟨Z1765,Z5256,Z1765,Z1765⟩,⟨(R u113 Z2731 113),Z6163,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3463,(R (R Z7504 u24 24) u88 88),Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3553,(R (R Z7527 u24 24) u88 88),(R u65 Z27 65)⟩,⟨(R Z964 u81 81),(R (R Z4776 u72 72) u103 103),(R Z964 u81 81),(R Z964 u81 81)⟩,⟨(R Z1892 u38 38),(R Z5304 u120 120),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u102 Z2796 102),(R (R Z6366 u24 24) u88 88),(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨Z247,Z3763,Z7665,Z247⟩,⟨(R Z1176 u88 88),(R Z4915 u76 76),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2165,Z5453,Z2165,Z2165⟩,⟨(R u63 Z3019 63),Z6744,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨Z503,(R (R Z4040 u72 72) u120 120),Z503,Z503⟩,⟨Z1404,(R (R (R Z5033 u76 76) u103 103) u120 120),Z1404,Z1404⟩,⟨(R Z2344 u111 111),Z5602,(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨(R u127 Z3166 127),Z6881,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z714,Z4452,Z714,Z714⟩,⟨Z1536,(R Z5145 u120 120),Z1536,Z1536⟩,⟨(R u113 Z2569 113),(R Z5872 u120 120),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u127 (R u112 Z3293 112) 127),Z7167,(R u127 (R u112 Z3293 112) 127),(R u127 (R u112 Z3293 112) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3615,(R (R Z7552 u24 24) u88 88),(R u65 Z66 65)⟩,⟨Z1005,(R Z4801 u72 72),Z1005,Z1005⟩,⟨(R u104 (R u102 Z1964 102) 104),(R Z5338 u90 90),(R u104 (R u102 Z1964 102) 104),(R u104 (R u102 Z1964 102) 104)⟩,⟨(R (R Z2882 u24 24) u40 40),Z6419,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R u102 Z293 102),Z3828,Z7724,(R u102 Z293 102)⟩,⟨(R (R Z1282 u81 81) u90 90),(R Z4937 u76 76),(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨Z2182,(R Z5496 u120 120),Z2182,Z2182⟩,⟨Z3068,(R (R Z6802 u24 24) u88 88),Z3068,Z3068⟩⟩,⟨⟨Z577,(R Z4104 u76 76),Z577,Z577⟩,⟨(R Z1442 u90 90),Z5062,(R Z1442 u90 90),(R Z1442 u90 90)⟩,⟨(R u112 Z2378 112),Z5662,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3201,(R (R Z6956 u24 24) u88 88),Z3201,Z3201⟩⟩,⟨⟨(R u15 Z734 15),(R Z4632 u103 103),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5200 u103 103),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2624 113),(R (R Z6045 u24 24) u88 88),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3376,(R (R Z7400 u24 24) u88 88),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3665,Z7576,(R u65 Z126 65)⟩,⟨Z1052,(R (R (R Z4823 u72 72) u90 90) u120 120),Z1052,Z1052⟩,⟨Z2110,(R Z5395 u103 103),Z2110,Z2110⟩,⟨(R u113 Z2953 113),Z6555,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z3863,Z7761,(R (R Z378 u24 24) u40 40)⟩,⟨(R Z1310 u18 18),(R Z4964 u76 76),(R Z1310 u18 18),(R Z1310 u18 18)⟩,⟨(R Z2236 u111 111),(R Z5525 u90 90),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨Z3101,Z6826,Z3101,Z3101⟩⟩,⟨⟨(R u15 Z634 15),(R Z4260 u90 90),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1492,(R Z5085 u120 120),Z1492,Z1492⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5736,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3227,(R (R Z7085 u24 24) u88 88),Z3227,Z3227⟩⟩,⟨⟨(R u15 Z761 15),Z4708,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5230 u90 90),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2695 u120 120),Z6098,(R Z2695 u120 120),(R Z2695 u120 120)⟩,⟨Z3434,(R (R Z7491 u24 24) u88 88),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R (R (R Z192 u72 72) u76 76) u100 100),Z3719,Z7639,(R (R (R Z192 u72 72) u76 76) u100 100)⟩,⟨(R u82 Z1108 82),(R (R Z4877 u72 72) u103 103),(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨Z2142,(R Z5429 u90 90),Z2142,Z2142⟩,⟨Z2990,Z6683,Z2990,Z2990⟩⟩,⟨⟨Z459,Z3885,Z7816,Z459⟩,⟨Z1382,(R (R Z4988 u76 76) u120 120),Z1382,Z1382⟩,⟨(R Z2265 u48 48),(R (R Z5564 u90 90) u103 103),(R Z2265 u48 48),(R Z2265 u48 48)⟩,⟨Z3121,Z6851,Z3121,Z3121⟩⟩,⟨⟨Z684,(R Z4372 u90 90),Z684,Z684⟩,⟨Z1510,(R Z5108 u90 90),Z1510,Z1510⟩,⟨(R u113 Z2527 113),(R Z5826 u103 103),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3252 127),Z7124,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R (R u82 (R Z915 u81 81) 82) u90 90),(R (R (R Z4748 u72 72) u76 76) u120 120),(R (R u82 (R Z915 u81 81) 82) u90 90),(R (R u82 (R Z915 u81 81) 82) u90 90)⟩,⟨(R (R Z1812 u100 100) u103 103),Z5263,(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨(R u113 Z2743 113),Z6287,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3498,(R (R Z7509 u24 24) u88 88),Z3498,Z3498⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3514,(R (R Z7514 u24 24) u88 88),(R u1 Z8 1)⟩,⟨Z935,(R Z4753 u72 72),Z935,Z935⟩,⟨(R u36 Z1821 36),(R Z5286 u103 103),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨Z2755,Z6311,Z2755,Z2755⟩⟩,⟨⟨(R u1 Z201 1),Z3733,Z7646,(R u1 Z201 1)⟩,⟨(R u82 Z1120 82),(R Z4893 u72 72),(R u82 Z1120 82),(R u82 Z1120 82)⟩,⟨Z2147,Z5437,Z2147,Z2147⟩,⟨Z3002,Z6710,Z3002,Z3002⟩⟩,⟨⟨Z473,(R Z3980 u72 72),Z7839,Z473⟩,⟨Z1393,(R (R Z4999 u76 76) u120 120),Z1393,Z1393⟩,⟨(R (R Z2292 u76 76) u100 100),(R Z5571 u90 90),(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,⟨(R u63 Z3127 63),Z6860,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z692,(R Z4400 u90 90),Z692,Z692⟩,⟨Z1515,Z5116,Z1515,Z1515⟩,⟨(R u113 Z2534 113),(R (R Z5836 u103 103) u120 120),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3259 127),Z7133,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨Z35,Z3572,(R (R Z7533 u24 24) u88 88),Z35⟩,⟨Z970,(R Z4782 u72 72),Z970,Z970⟩,⟨(R u102 Z1907 102),Z5314,(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨Z2806,(R (R Z6386 u24 24) u88 88),Z2806,Z2806⟩⟩,⟨⟨(R Z269 u38 38),Z3773,Z7683,(R Z269 u38 38)⟩,⟨Z1236,(R Z4922 u76 76),Z1236,Z1236⟩,⟨Z2171,(R Z5461 u120 120),Z2171,Z2171⟩,⟨(R u63 Z3036 63),Z6783,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R Z510 u90 90),(R Z4064 u76 76),(R Z510 u90 90),(R Z510 u90 90)⟩,⟨Z1409,(R Z5040 u76 76),Z1409,Z1409⟩,⟨Z2355,(R Z5627 u103 103),Z2355,Z2355⟩,⟨Z3185,(R (R Z6918 u24 24) u88 88),Z3185,Z3185⟩⟩,⟨⟨Z719,Z4488,Z719,Z719⟩,⟨(R Z1547 u90 90),(R Z5167 u103 103),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R u113 Z2575 113),(R (R Z5973 u24 24) u88 88),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3317,(R (R Z7309 u24 24) u88 88),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3620,(R (R Z7557 u24 24) u88 88),(R u82 (R u65 Z71 65) 82)⟩,⟨Z1016,(R Z4808 u72 72),Z1016,Z1016⟩,⟨(R u102 Z1970 102),(R Z5349 u120 120),(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u49 Z2917 49),Z6515,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u15 Z308 15),Z3842,Z7736,(R u15 Z308 15)⟩,⟨Z1289,(R Z4946 u76 76),Z1289,Z1289⟩,⟨Z2187,Z5508,Z2187,Z2187⟩,⟨Z3086,Z6808,Z3086,Z3086⟩⟩,⟨⟨Z586,Z4140,Z586,Z586⟩,⟨Z1452,(R Z5070 u120 120),Z1452,Z1452⟩,⟨Z2384,(R Z5705 u120 120),Z2384,Z2384⟩,⟨Z3214,Z6978,Z3214,Z3214⟩⟩,⟨⟨(R u79 Z742 79),Z4652,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1628 u24 24),Z5210,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2636 113),Z6059,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3394,(R (R Z7406 u24 24) u88 88),Z3394,Z3394⟩⟩⟩,⟨⟨⟨Z139,Z3683,Z7601,Z139⟩,⟨(R Z1071 u81 81),(R Z4836 u72 72),(R Z1071 u81 81),(R Z1071 u81 81)⟩,⟨Z2130,(R Z5405 u120 120),Z2130,Z2130⟩,⟨Z2965,Z6587,Z2965,Z2965⟩⟩,⟨⟨(R u1 Z426 1),Z3874,Z7767,(R u1 Z426 1)⟩,⟨Z1350,(R (R (R Z4971 u76 76) u90 90) u103 103),Z1350,Z1350⟩,⟨Z2242,(R (R Z5534 u90 90) u103 103),Z2242,Z2242⟩,⟨Z3109,Z6836,Z3109,Z3109⟩⟩,⟨⟨(R u79 Z656 79),(R Z4316 u90 90),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1499,Z5090,Z1499,Z1499⟩,⟨(R u112 (R u104 Z2498 104) 112),(R Z5744 u120 120),(R u112 (R u104 Z2498 104) 112),(R u112 (R u104 Z2498 104) 112)⟩,⟨(R u63 Z3234 63),(R (R Z7091 u24 24) u88 88),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u112 (R u79 Z788 79) 112),(R (R Z4734 u72 72) u76 76),(R u112 (R u79 Z788 79) 112),(R u112 (R u79 Z788 79) 112)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5244 u120 120),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2700,Z6131,Z2700,Z2700⟩,⟨Z3452,(R (R Z7497 u24 24) u88 88),Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3524,(R (R Z7519 u24 24) u88 88),(R u1 Z18 1)⟩,⟨Z943,(R (R Z4765 u72 72) u120 120),Z943,Z943⟩,⟨(R u36 Z1828 36),(R Z5291 u103 103),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R Z2776 u38 38),Z6343,(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R u65 Z226 65),Z3742,Z7651,(R u65 Z226 65)⟩,⟨Z1142,(R Z4905 u76 76),Z1142,Z1142⟩,⟨Z2151,Z5442,Z2151,Z2151⟩,⟨Z3012,Z6728,Z3012,Z3012⟩⟩,⟨⟨Z480,(R Z4000 u72 72),Z7847,Z480⟩,⟨Z1397,(R Z5006 u76 76),Z1397,Z1397⟩,⟨Z2319,(R (R Z5584 u90 90) u120 120),Z2319,Z2319⟩,⟨(R u127 Z3152 127),Z6873,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z697,(R Z4419 u90 90),Z697,Z697⟩,⟨Z1519,Z5127,Z1519,Z1519⟩,⟨(R u49 Z2542 49),Z5842,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u63 Z3265 63),Z7141,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3589,(R (R Z7537 u24 24) u88 88),(R u1 Z40 1)⟩,⟨Z990,(R Z4788 u72 72),Z990,Z990⟩,⟨(R u104 (R u102 Z1953 102) 104),(R Z5327 u90 90),(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨(R u63 Z2815 63),(R (R Z6391 u24 24) u88 88),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R Z273 u38 38),Z3813,Z7688,(R Z273 u38 38)⟩,⟨Z1257,(R Z4926 u76 76),Z1257,Z1257⟩,⟨Z2175,(R (R Z5485 u103 103) u120 120),Z2175,Z2175⟩,⟨(R u127 Z3050 127),(R (R Z6794 u24 24) u88 88),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4072 u76 76),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1413,(R Z5046 u76 76),Z1413,Z1413⟩,⟨(R (R Z2370 u38 38) u48 48),Z5637,(R (R Z2370 u38 38) u48 48),(R (R Z2370 u38 38) u48 48)⟩,⟨Z3191,(R (R Z6948 u24 24) u88 88),Z3191,Z3191⟩⟩,⟨⟨Z723,Z4512,Z723,Z723⟩,⟨(R Z1552 u90 90),Z5176,(R Z1552 u90 90),(R Z1552 u90 90)⟩,⟨(R u49 Z2597 49),Z5999,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3325,(R (R Z7315 u24 24) u88 88),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3639,(R (R Z7561 u24 24) u88 88),(R u1 Z91 1)⟩,⟨Z1031,(R (R Z4813 u72 72) u90 90),Z1031,Z1031⟩,⟨(R Z2002 u40 40),Z5362,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u49 Z2929 49),Z6526,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u79 Z343 79),Z3849,Z7740,(R u79 Z343 79)⟩,⟨Z1295,(R (R Z4952 u76 76) u90 90),Z1295,Z1295⟩,⟨Z2211,(R Z5514 u90 90),Z2211,Z2211⟩,⟨Z3093,Z6814,Z3093,Z3093⟩⟩,⟨⟨Z590,Z4168,Z590,Z590⟩,⟨Z1470,(R Z5074 u90 90),Z1470,Z1470⟩,⟨(R u112 (R u102 Z2388 102) 112),(R Z5727 u103 103),(R u112 (R u102 Z2388 102) 112),(R u112 (R u102 Z2388 102) 112)⟩,⟨Z3220,Z6998,Z3220,Z3220⟩⟩,⟨⟨(R u79 Z747 79),Z4672,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1644,Z5221,Z1644,Z1644⟩,⟨Z2665,Z6071,Z2665,Z2665⟩,⟨Z3412,(R (R Z7410 u24 24) u88 88),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3697,Z7620,(R u36 Z159 36)⟩,⟨Z1076,(R (R Z4851 u72 72) u103 103),Z1076,Z1076⟩,⟨Z2135,(R Z5416 u120 120),Z2135,Z2135⟩,⟨Z2981,Z6615,Z2981,Z2981⟩⟩,⟨⟨(R u65 Z441 65),Z3878,Z7784,(R u65 Z441 65)⟩,⟨Z1366,(R (R (R Z4976 u76 76) u90 90) u120 120),Z1366,Z1366⟩,⟨(R u36 Z2250 36),(R (R Z5539 u90 90) u120 120),(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨Z3113,Z6843,Z3113,Z3113⟩⟩,⟨⟨(R u79 Z660 79),Z4344,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1503,(R Z5099 u120 120),Z1503,Z1503⟩,⟨(R u49 Z2511 49),(R Z5817 u103 103),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3239 63),Z7095,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z4738 u72 72) u76 76),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1737 u38 38),(R Z5250 u103 103),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u49 Z2707 49),Z6151,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3458,(R (R Z7501 u24 24) u88 88),Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3536,(R (R Z7523 u24 24) u88 88),(R u65 Z23 65)⟩,⟨Z951,(R (R Z4770 u72 72) u90 90),Z951,Z951⟩,⟨(R u36 Z1838 36),(R Z5300 u120 120),(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨(R u102 Z2787 102),(R (R Z6362 u24 24) u88 88),(R u102 Z2787 102),(R u102 Z2787 102)⟩⟩,⟨⟨(R u65 Z238 65),Z3747,Z7657,(R u65 Z238 65)⟩,⟨Z1168,(R Z4909 u76 76),Z1168,Z1168⟩,⟨Z2155,Z5449,Z2155,Z2155⟩,⟨(R Z3016 u90 90),Z6738,(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨Z484,(R Z4024 u72 72),Z7852,Z484⟩,⟨Z1401,(R (R Z5029 u76 76) u103 103),Z1401,Z1401⟩,⟨Z2341,Z5592,Z2341,Z2341⟩,⟨(R u127 Z3163 127),Z6877,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z708,(R Z4440 u103 103),Z708,Z708⟩,⟨Z1530,(R Z5140 u103 103),Z1530,Z1530⟩,⟨(R u49 Z2547 49),(R Z5860 u120 120),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u63 Z3271 63),Z7162,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3595,(R (R Z7543 u24 24) u88 88),(R u65 Z63 65)⟩,⟨(R u82 Z998 82),(R Z4798 u72 72),(R u82 Z998 82),(R u82 Z998 82)⟩,⟨(R u104 (R u102 Z1961 102) 104),(R Z5333 u90 90),(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨(R (R Z2855 u103 103) u120 120),(R (R Z6399 u24 24) u88 88),(R (R Z2855 u103 103) u120 120),(R (R Z2855 u103 103) u120 120)⟩⟩,⟨⟨Z290,Z3823,Z7696,Z290⟩,⟨Z1274,(R (R Z4934 u76 76) u120 120),Z1274,Z1274⟩,⟨Z2179,(R Z5491 u120 120),Z2179,Z2179⟩,⟨(R u127 Z3061 127),(R (R Z6798 u24 24) u88 88),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4095 u76 76),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1429,Z5057,Z1429,Z1429⟩,⟨(R u112 Z2375 112),Z5656,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3197,(R (R Z6953 u24 24) u88 88),Z3197,Z3197⟩⟩,⟨⟨(R u15 Z730 15),Z4548,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5192,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2621 113),Z6031,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3351,(R (R Z7319 u24 24) u88 88),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3656,(R (R Z7565 u24 24) u88 88),(R u65 Z116 65)⟩,⟨Z1048,(R (R Z4819 u72 72) u90 90),Z1048,Z1048⟩,⟨Z2105,Z5372,Z2105,Z2105⟩,⟨(R u113 Z2946 113),Z6539,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R Z375 u40 40),Z3860,Z7758,(R Z375 u40 40)⟩,⟨Z1304,(R (R Z4958 u76 76) u103 103),Z1304,Z1304⟩,⟨Z2217,(R Z5520 u90 90),Z2217,Z2217⟩,⟨Z3097,Z6820,Z3097,Z3097⟩⟩,⟨⟨(R u15 Z621 15),(R Z4200 u90 90),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1480,(R Z5080 u103 103),Z1480,Z1480⟩,⟨(R u102 Z2392 102),Z5732,(R u102 Z2392 102),(R u102 Z2392 102)⟩,⟨Z3224,(R (R Z7082 u24 24) u88 88),Z3224,Z3224⟩⟩,⟨⟨(R (R u79 Z757 79) u111 111),Z4692,(R (R u79 Z757 79) u111 111),(R (R u79 Z757 79) u111 111)⟩,⟨Z1655,(R (R Z5227 u90 90) u103 103),Z1655,Z1655⟩,⟨Z2682,Z6090,Z2682,Z2682⟩,⟨Z3420,Z7458,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u76 76),Z3706,Z7634,(R (R Z188 u72 72) u76 76)⟩,⟨Z1096,(R Z4857 u72 72),Z1096,Z1096⟩,⟨Z2139,(R (R Z5423 u90 90) u103 103),Z2139,Z2139⟩,⟨Z2987,Z6659,Z2987,Z2987⟩⟩,⟨⟨(R u65 Z450 65),Z3882,Z7793,(R u65 Z450 65)⟩,⟨Z1375,(R (R Z4983 u76 76) u103 103),Z1375,Z1375⟩,⟨(R u36 Z2257 36),(R (R Z5560 u90 90) u103 103),(R u36 Z2257 36),(R u36 Z2257 36)⟩,⟨Z3118,Z6847,Z3118,Z3118⟩⟩,⟨⟨Z678,Z4363,Z678,Z678⟩,⟨Z1507,(R Z5103 u90 90),Z1507,Z1507⟩,⟨(R u49 Z2524 49),(R Z5822 u103 103),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3248 127),Z7114,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R (R u82 (R Z912 u81 81) 82) u90 90),(R (R Z4744 u72 72) u76 76),(R (R u82 (R Z912 u81 81) 82) u90 90),(R (R u82 (R Z912 u81 81) 82) u90 90)⟩,⟨(R u36 Z1770 36),(R Z5260 u103 103),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u113 Z2733 113),(R (R Z6238 u24 24) u88 88),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3464,(R (R Z7506 u24 24) u88 88),Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3557,(R (R Z7528 u24 24) u88 88),(R u65 Z28 65)⟩,⟨(R Z965 u81 81),(R Z4777 u72 72),(R Z965 u81 81),(R Z965 u81 81)⟩,⟨(R Z1893 u38 38),Z5306,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2797,(R (R Z6370 u24 24) u88 88),Z2797,Z2797⟩⟩,⟨⟨Z249,Z3765,Z7674,Z249⟩,⟨(R Z1177 u88 88),(R (R Z4918 u76 76) u120 120),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2166,(R Z5456 u103 103),Z2166,Z2166⟩,⟨(R u63 Z3023 63),Z6745,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R Z4044 u72 72),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨Z1405,(R (R Z5034 u76 76) u103 103),Z1405,Z1405⟩,⟨(R Z2345 u111 111),(R Z5605 u120 120),(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨Z3175,Z6882,Z3175,Z3175⟩⟩,⟨⟨Z715,(R Z4460 u120 120),Z715,Z715⟩,⟨Z1540,Z5146,Z1540,Z1540⟩,⟨(R u113 Z2570 113),(R (R Z5899 u24 24) u88 88),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨(R u127 Z3294 127),Z7169,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3616,(R (R Z7553 u24 24) u88 88),(R u82 (R u65 Z67 65) 82)⟩,⟨Z1006,(R Z4802 u72 72),Z1006,Z1006⟩,⟨(R u104 (R u102 Z1965 102) 104),(R Z5339 u90 90),(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨(R (R Z2883 u24 24) u40 40),Z6450,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R Z294 u72 72),Z3829,Z7726,(R Z294 u72 72)⟩,⟨(R (R Z1283 u81 81) u90 90),(R (R Z4938 u76 76) u90 90),(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨Z2183,Z5498,Z2183,Z2183⟩,⟨Z3071,(R (R Z6803 u24 24) u88 88),Z3071,Z3071⟩⟩,⟨⟨Z579,(R (R Z4112 u76 76) u120 120),Z579,Z579⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z5065 u103 103),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨Z2380,(R Z5680 u103 103),Z2380,Z2380⟩,⟨Z3208,(R (R Z6957 u24 24) u88 88),Z3208,Z3208⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z4640 u103 103) u120 120),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5202,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2632 113),(R (R Z6046 u24 24) u88 88),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3378,(R (R Z7401 u24 24) u88 88),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3666,Z7577,(R u65 Z127 65)⟩,⟨Z1053,(R (R Z4824 u72 72) u90 90),Z1053,Z1053⟩,⟨Z2112,Z5397,Z2112,Z2112⟩,⟨(R u113 Z2955 113),Z6559,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z3864,Z7762,(R (R Z379 u24 24) u40 40)⟩,⟨Z1311,(R Z4965 u76 76),Z1311,Z1311⟩,⟨(R Z2237 u111 111),(R Z5526 u90 90),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z3105,Z6828,Z3105,Z3105⟩⟩,⟨⟨(R u79 Z645 79),Z4288,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1494,Z5086,Z1494,Z1494⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5737,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3228,(R (R Z7086 u24 24) u88 88),Z3228,Z3228⟩⟩,⟨⟨(R u15 Z763 15),(R Z4724 u120 120),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5232 u90 90) u120 120),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R Z2696 u100 100) u120 120),Z6107,(R (R Z2696 u100 100) u120 120),(R (R Z2696 u100 100) u120 120)⟩,⟨Z3436,(R (R Z7492 u24 24) u88 88),Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R (R (R Z193 u72 72) u76 76) u100 100),Z3721,Z7640,(R (R (R Z193 u72 72) u76 76) u100 100)⟩,⟨(R u82 Z1109 82),(R (R Z4878 u72 72) u103 103),(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨Z2143,(R Z5430 u90 90),Z2143,Z2143⟩,⟨Z2991,Z6691,Z2991,Z2991⟩⟩,⟨⟨Z463,Z3886,Z7833,Z463⟩,⟨Z1388,(R Z4989 u76 76),Z1388,Z1388⟩,⟨(R u112 Z2269 112),(R (R Z5565 u90 90) u103 103),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3122,Z6852,Z3122,Z3122⟩⟩,⟨⟨Z688,(R Z4376 u90 90),Z688,Z688⟩,⟨Z1511,(R Z5109 u90 90),Z1511,Z1511⟩,⟨(R u113 Z2528 113),(R Z5827 u103 103),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3253 127),Z7127,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z917,(R (R Z4749 u72 72) u76 76),Z917,Z917⟩,⟨(R (R Z1813 u100 100) u103 103),(R Z5265 u120 120),(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R u113 Z2744 113),(R (R Z6294 u24 24) u88 88),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3500,(R (R Z7510 u24 24) u88 88),Z3500,Z3500⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3517,(R (R Z7516 u24 24) u88 88),(R u1 Z9 1)⟩,⟨Z937,(R (R Z4754 u72 72) u90 90),Z937,Z937⟩,⟨(R u36 Z1822 36),(R Z5287 u103 103),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨Z2764,Z6319,Z2764,Z2764⟩⟩,⟨⟨(R u1 Z213 1),Z3735,Z7647,(R u1 Z213 1)⟩,⟨(R u82 Z1121 82),(R (R Z4902 u72 72) u120 120),(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨Z2148,Z5438,Z2148,Z2148⟩,⟨Z3003,(R (R Z6717 u24 24) u88 88),Z3003,Z3003⟩⟩,⟨⟨Z474,(R Z3984 u72 72),Z7841,Z474⟩,⟨Z1394,(R Z5001 u76 76),Z1394,Z1394⟩,⟨Z2295,(R (R Z5574 u90 90) u120 120),Z2295,Z2295⟩,⟨(R u63 Z3128 63),Z6869,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z694,(R Z4404 u90 90),Z694,Z694⟩,⟨Z1516,Z5120,Z1516,Z1516⟩,⟨(R u113 Z2535 113),(R Z5837 u103 103),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3261 127),Z7134,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3575,(R (R Z7534 u24 24) u88 88),(R u1 Z36 1)⟩,⟨Z978,(R Z4783 u72 72),Z978,Z978⟩,⟨(R Z1923 u103 103),Z5315,(R Z1923 u103 103),(R Z1923 u103 103)⟩,⟨(R u63 Z2808 63),(R (R Z6387 u24 24) u88 88),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R Z270 u38 38),Z3774,Z7684,(R Z270 u38 38)⟩,⟨Z1241,(R (R Z4923 u76 76) u90 90),Z1241,Z1241⟩,⟨Z2172,Z5462,Z2172,Z2172⟩,⟨(R u63 Z3037 63),Z6784,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R (R Z4065 u76 76) u90 90),(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨Z1410,(R Z5041 u76 76),Z1410,Z1410⟩,⟨Z2358,(R Z5630 u103 103),Z2358,Z2358⟩,⟨Z3186,(R (R Z6932 u24 24) u88 88),Z3186,Z3186⟩⟩,⟨⟨Z720,Z4496,Z720,Z720⟩,⟨(R Z1548 u90 90),(R Z5171 u103 103),(R Z1548 u90 90),(R Z1548 u90 90)⟩,⟨(R u113 (R u82 Z2576 82) 113),(R (R Z5974 u24 24) u88 88),(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩,⟨Z3318,(R (R Z7310 u24 24) u88 88),Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z88,Z3632,(R (R Z7558 u24 24) u88 88),Z88⟩,⟨(R Z1021 u88 88),(R (R Z4810 u72 72) u120 120),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨(R u102 Z1975 102),Z5351,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u49 Z2920 49),Z6518,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u15 Z309 15),Z3845,Z7737,(R u15 Z309 15)⟩,⟨Z1291,(R (R Z4949 u76 76) u120 120),Z1291,Z1291⟩,⟨Z2188,(R Z5509 u90 90),Z2188,Z2188⟩,⟨Z3087,Z6809,Z3087,Z3087⟩⟩,⟨⟨Z587,Z4144,Z587,Z587⟩,⟨Z1464,Z5071,Z1464,Z1464⟩,⟨(R u112 (R u102 Z2385 102) 112),(R Z5706 u120 120),(R u112 (R u102 Z2385 102) 112),(R u112 (R u102 Z2385 102) 112)⟩,⟨Z3215,Z6980,Z3215,Z3215⟩⟩,⟨⟨(R u79 Z743 79),Z4656,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1629,(R Z5214 u103 103),Z1629,Z1629⟩,⟨Z2645,Z6062,Z2645,Z2645⟩,⟨Z3395,(R (R Z7407 u24 24) u88 88),Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z141,Z3684,Z7602,Z141⟩,⟨(R Z1072 u81 81),(R Z4837 u72 72),(R Z1072 u81 81),(R Z1072 u81 81)⟩,⟨Z2131,Z5406,Z2131,Z2131⟩,⟨Z2972,Z6595,Z2972,Z2972⟩⟩,⟨⟨(R u65 Z434 65),Z3875,Z7768,(R u65 Z434 65)⟩,⟨Z1356,(R (R Z4972 u76 76) u90 90),Z1356,Z1356⟩,⟨(R u36 Z2244 36),(R Z5535 u90 90),(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨Z3110,Z6838,Z3110,Z3110⟩⟩,⟨⟨(R u79 Z657 79),Z4320,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1500,Z5091,Z1500,Z1500⟩,⟨(R u112 (R Z2503 u111 111) 112),(R Z5750 u120 120),(R u112 (R Z2503 u111 111) 112),(R u112 (R Z2503 u111 111) 112)⟩,⟨(R u63 Z3235 63),(R (R Z7092 u24 24) u88 88),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u112 (R u79 Z794 79) 112),(R (R Z4735 u72 72) u76 76),(R u112 (R u79 Z794 79) 112),(R u112 (R u79 Z794 79) 112)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5245,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2701 49),Z6135,(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3454,(R (R Z7498 u24 24) u88 88),Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3525,(R (R Z7520 u24 24) u88 88),(R u65 Z19 65)⟩,⟨Z948,(R Z4767 u72 72),Z948,Z948⟩,⟨(R u36 Z1832 36),(R Z5295 u120 120),(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨(R Z2777 u38 38),(R (R Z6350 u24 24) u88 88),(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R u65 Z232 65),Z3743,Z7652,(R u65 Z232 65)⟩,⟨(R Z1153 u24 24),(R Z4906 u76 76),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2152,Z5443,Z2152,Z2152⟩,⟨(R Z3013 u90 90),(R (R Z6734 u24 24) u88 88),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨Z481,(R Z4004 u72 72),Z7848,Z481⟩,⟨Z1398,(R (R Z5009 u76 76) u120 120),Z1398,Z1398⟩,⟨Z2327,(R (R Z5585 u90 90) u120 120),Z2327,Z2327⟩,⟨(R u127 Z3153 127),Z6874,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z702,(R Z4420 u90 90),Z702,Z702⟩,⟨Z1520,Z5131,Z1520,Z1520⟩,⟨(R u49 Z2543 49),(R Z5850 u120 120),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u63 Z3266 63),Z7142,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3591,(R (R Z7538 u24 24) u88 88),(R u1 Z42 1)⟩,⟨(R (R Z992 u18 18) u24 24),(R Z4792 u72 72),(R (R Z992 u18 18) u24 24),(R (R Z992 u18 18) u24 24)⟩,⟨(R u104 (R u102 Z1954 102) 104),(R Z5328 u90 90),(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨(R u63 Z2826 63),(R (R Z6394 u24 24) u88 88),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z281,Z3814,Z7692,Z281⟩,⟨Z1259,(R (R Z4929 u76 76) u103 103),Z1259,Z1259⟩,⟨Z2176,(R Z5486 u103 103),Z2176,Z2176⟩,⟨(R u127 Z3051 127),(R (R Z6795 u24 24) u88 88),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4076 u76 76),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1414,(R (R Z5054 u76 76) u120 120),Z1414,Z1414⟩,⟨(R (R Z2372 u38 38) u48 48),(R Z5640 u120 120),(R (R Z2372 u38 38) u48 48),(R (R Z2372 u38 38) u48 48)⟩,⟨Z3194,(R (R Z6949 u24 24) u88 88),Z3194,Z3194⟩⟩,⟨⟨(R u15 Z726 15),(R Z4524 u103 103),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1553,Z5177,Z1553,Z1553⟩,⟨(R u49 Z2598 49),Z6015,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3326,(R (R Z7316 u24 24) u88 88),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3641,(R (R Z7562 u24 24) u88 88),(R u1 Z92 1)⟩,⟨Z1032,(R (R Z4814 u72 72) u90 90),Z1032,Z1032⟩,⟨Z2083,Z5366,Z2083,Z2083⟩,⟨(R u49 Z2932 49),Z6527,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3854,Z7754,(R (R Z349 u72 72) u103 103)⟩,⟨Z1298,(R Z4953 u76 76),Z1298,Z1298⟩,⟨Z2212,(R Z5515 u90 90),Z2212,Z2212⟩,⟨Z3094,Z6815,Z3094,Z3094⟩⟩,⟨⟨Z591,(R Z4180 u120 120),Z591,Z591⟩,⟨Z1471,Z5075,Z1471,Z1471⟩,⟨(R u112 (R u102 Z2389 102) 112),(R (R Z5729 u103 103) u120 120),(R u112 (R u102 Z2389 102) 112),(R u112 (R u102 Z2389 102) 112)⟩,⟨Z3221,Z7006,Z3221,Z3221⟩⟩,⟨⟨(R u79 Z748 79),Z4676,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1645,(R Z5222 u90 90),Z1645,Z1645⟩,⟨(R u36 Z2666 36),Z6079,(R u36 Z2666 36),(R u36 Z2666 36)⟩,⟨Z3415,Z7426,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3701,Z7623,(R u36 Z160 36)⟩,⟨Z1084,(R Z4852 u72 72),Z1084,Z1084⟩,⟨Z2136,Z5417,Z2136,Z2136⟩,⟨Z2983,Z6619,Z2983,Z2983⟩⟩,⟨⟨(R u65 Z446 65),Z3879,Z7788,(R u65 Z446 65)⟩,⟨Z1369,(R (R Z4977 u76 76) u90 90),Z1369,Z1369⟩,⟨(R u36 Z2251 36),(R Z5540 u90 90),(R u36 Z2251 36),(R u36 Z2251 36)⟩,⟨Z3114,Z6844,Z3114,Z3114⟩⟩,⟨⟨Z669,Z4348,Z669,Z669⟩,⟨Z1504,Z5100,Z1504,Z1504⟩,⟨(R u49 Z2514 49),(R Z5818 u103 103),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3241 63),Z7096,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u82 Z902 82),(R (R Z4739 u72 72) u76 76),(R u82 Z902 82),(R u82 Z902 82)⟩,⟨(R u102 Z1756 102),Z5252,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u49 Z2719 49),Z6155,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3460,(R (R Z7502 u24 24) u88 88),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3540,(R (R Z7525 u24 24) u88 88),(R u65 Z24 65)⟩,⟨Z952,(R Z4772 u72 72),Z952,Z952⟩,⟨(R (R u36 Z1843 36) u40 40),Z5301,(R (R u36 Z1843 36) u40 40),(R (R u36 Z1843 36) u40 40)⟩,⟨Z2788,(R (R Z6363 u24 24) u88 88),Z2788,Z2788⟩⟩,⟨⟨(R u65 Z239 65),Z3749,Z7662,(R u65 Z239 65)⟩,⟨Z1171,(R Z4910 u76 76),Z1171,Z1171⟩,⟨Z2156,(R Z5451 u120 120),Z2156,Z2156⟩,⟨(R Z3017 u90 90),Z6739,(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨Z485,(R Z4028 u72 72),Z485,Z485⟩,⟨Z1402,(R (R Z5030 u76 76) u103 103),Z1402,Z1402⟩,⟨(R Z2342 u111 111),(R Z5600 u103 103),(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨(R u127 Z3164 127),Z6878,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z709,Z4444,Z709,Z709⟩,⟨Z1534,Z5141,Z1534,Z1534⟩,⟨(R u49 Z2549 49),(R Z5861 u120 120),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u63 Z3273 63),Z7163,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3613,(R (R Z7544 u24 24) u88 88),(R u82 (R u65 Z64 65) 82)⟩,⟨(R u82 Z999 82),(R (R Z4799 u72 72) u90 90),(R u82 Z999 82),(R u82 Z999 82)⟩,⟨(R u104 (R u102 Z1962 102) 104),(R Z5334 u90 90),(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,⟨Z2860,Z6406,Z2860,Z2860⟩⟩,⟨⟨(R u102 Z291 102),Z3826,Z7700,(R u102 Z291 102)⟩,⟨Z1277,(R Z4935 u76 76),Z1277,Z1277⟩,⟨Z2180,Z5492,Z2180,Z2180⟩,⟨(R u127 Z3062 127),(R (R Z6800 u24 24) u88 88),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4096 u76 76),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1438,Z5058,Z1438,Z1438⟩,⟨(R u112 (R u102 Z2376 102) 112),Z5657,(R u112 (R u102 Z2376 102) 112),(R u112 (R u102 Z2376 102) 112)⟩,⟨Z3199,(R (R Z6954 u24 24) u88 88),Z3199,Z3199⟩⟩,⟨⟨(R u15 Z731 15),(R Z4624 u103 103),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5193,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2622 113),Z6039,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3372,(R (R Z7398 u24 24) u88 88),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3660,(R (R Z7566 u24 24) u88 88),(R u65 Z117 65)⟩,⟨Z1049,(R (R Z4820 u72 72) u90 90),Z1049,Z1049⟩,⟨Z2107,(R Z5390 u103 103),Z2107,Z2107⟩,⟨(R u113 Z2947 113),Z6547,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z3861,Z7759,(R (R Z376 u24 24) u40 40)⟩,⟨Z1307,(R Z4959 u76 76),Z1307,Z1307⟩,⟨Z2218,(R Z5521 u90 90),Z2218,Z2218⟩,⟨Z3099,Z6823,Z3099,Z3099⟩⟩,⟨⟨(R u15 Z622 15),(R Z4221 u103 103),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1481,Z5081,Z1481,Z1481⟩,⟨(R u102 Z2394 102),Z5733,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨Z3225,(R (R Z7083 u24 24) u88 88),Z3225,Z3225⟩⟩,⟨⟨(R u15 Z759 15),(R Z4700 u120 120),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z1656 u88 88),(R Z5228 u90 90),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨Z2688,Z6091,Z2688,Z2688⟩,⟨Z3432,(R (R Z7489 u24 24) u88 88),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u72 72) u76 76) u100 100),Z3716,Z7635,(R (R (R Z189 u72 72) u76 76) u100 100)⟩,⟨(R (R Z1098 u18 18) u24 24),(R Z4858 u72 72),(R (R Z1098 u18 18) u24 24),(R (R Z1098 u18 18) u24 24)⟩,⟨Z2140,(R Z5424 u90 90),Z2140,Z2140⟩,⟨Z2988,Z6667,Z2988,Z2988⟩⟩,⟨⟨(R u65 Z452 65),Z3883,Z7794,(R u65 Z452 65)⟩,⟨Z1376,(R Z4984 u76 76),Z1376,Z1376⟩,⟨Z2258,(R (R Z5561 u90 90) u103 103),Z2258,Z2258⟩,⟨Z3119,Z6848,Z3119,Z3119⟩⟩,⟨⟨Z680,Z4364,Z680,Z680⟩,⟨Z1508,(R Z5104 u90 90),Z1508,Z1508⟩,⟨(R u113 Z2525 113),(R Z5823 u103 103),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3249 127),Z7117,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u82 (R Z913 u81 81) 82),(R (R Z4745 u72 72) u76 76),(R u82 (R Z913 u81 81) 82),(R u82 (R Z913 u81 81) 82)⟩,⟨Z1791,Z5261,Z1791,Z1791⟩,⟨(R u113 Z2738 113),Z6255,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3465,(R (R Z7507 u24 24) u88 88),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3561,(R (R Z7529 u24 24) u88 88),(R u65 Z30 65)⟩,⟨(R Z966 u81 81),(R Z4778 u72 72),(R Z966 u81 81),(R Z966 u81 81)⟩,⟨(R Z1894 u38 38),(R Z5310 u120 120),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u102 Z2798 102),(R (R Z6371 u24 24) u88 88),(R u102 Z2798 102),(R u102 Z2798 102)⟩⟩,⟨⟨Z258,Z3767,Z7677,Z258⟩,⟨(R Z1179 u88 88),(R Z4919 u76 76),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2167,Z5457,Z2167,Z2167⟩,⟨(R u63 Z3024 63),Z6747,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R Z507 u76 76),(R Z4048 u72 72),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1406,(R (R Z5035 u76 76) u103 103),Z1406,Z1406⟩,⟨(R Z2347 u111 111),Z5606,(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨Z3177,(R (R Z6887 u24 24) u88 88),Z3177,Z3177⟩⟩,⟨⟨Z716,Z4464,Z716,Z716⟩,⟨Z1541,Z5147,Z1541,Z1541⟩,⟨(R u113 (R u82 Z2571 82) 113),Z5954,(R u113 (R u82 Z2571 82) 113),(R u113 (R u82 Z2571 82) 113)⟩,⟨(R u127 (R u112 Z3296 112) 127),Z7171,(R u127 (R u112 Z3296 112) 127),(R u127 (R u112 Z3296 112) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3617,(R (R Z7554 u24 24) u88 88),(R u65 Z68 65)⟩,⟨(R u82 Z1010 82),(R (R Z4805 u72 72) u103 103),(R u82 Z1010 82),(R u82 Z1010 82)⟩,⟨(R u104 (R u102 Z1966 102) 104),Z5340,(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨(R (R Z2884 u24 24) u40 40),Z6463,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨Z300,Z3830,Z7729,Z300⟩,⟨(R (R Z1285 u81 81) u90 90),(R Z4939 u76 76),(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨Z2184,(R Z5500 u120 120),Z2184,Z2184⟩,⟨Z3075,(R (R Z6804 u24 24) u88 88),Z3075,Z3075⟩⟩,⟨⟨Z580,(R Z4116 u76 76),Z580,Z580⟩,⟨(R (R Z1444 u76 76) u90 90),Z5066,(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨Z2381,(R Z5681 u103 103),Z2381,Z2381⟩,⟨Z3209,(R (R Z6958 u24 24) u88 88),Z3209,Z3209⟩⟩,⟨⟨(R u15 Z737 15),(R Z4643 u103 103),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5205 u120 120),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2633 113),(R (R Z6047 u24 24) u88 88),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3380,(R (R Z7402 u24 24) u88 88),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3668,Z7587,(R u65 Z128 65)⟩,⟨Z1057,(R (R Z4825 u72 72) u90 90),Z1057,Z1057⟩,⟨Z2113,(R Z5400 u120 120),Z2113,Z2113⟩,⟨(R u113 Z2956 113),Z6562,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z406,Z3866,Z7763,Z406⟩,⟨(R Z1314 u18 18),(R (R Z4966 u76 76) u90 90),(R Z1314 u18 18),(R Z1314 u18 18)⟩,⟨(R Z2238 u111 111),(R (R Z5529 u90 90) u120 120),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3106,Z6829,Z3106,Z3106⟩⟩,⟨⟨(R u79 Z646 79),Z4296,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1495,Z5087,Z1495,Z1495⟩,⟨(R u112 (R u104 Z2491 104) 112),(R Z5740 u120 120),(R u112 (R u104 Z2491 104) 112),(R u112 (R u104 Z2491 104) 112)⟩,⟨Z3229,(R (R Z7087 u24 24) u88 88),Z3229,Z3229⟩⟩,⟨⟨(R u15 Z764 15),(R Z4728 u120 120),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5233 u90 90),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2697 u100 100),(R (R Z6114 u24 24) u88 88),(R Z2697 u100 100),(R Z2697 u100 100)⟩,⟨Z3437,(R (R Z7493 u24 24) u88 88),Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z194,Z3722,Z7641,Z194⟩,⟨Z1110,(R (R Z4886 u72 72) u120 120),Z1110,Z1110⟩,⟨Z2144,Z5431,Z2144,Z2144⟩,⟨Z2992,Z6695,Z2992,Z2992⟩⟩,⟨⟨Z465,(R (R Z3973 u72 72) u76 76),Z7834,Z465⟩,⟨Z1389,(R Z4990 u76 76),Z1389,Z1389⟩,⟨Z2271,(R Z5567 u90 90),Z2271,Z2271⟩,⟨Z3123,Z6853,Z3123,Z3123⟩⟩,⟨⟨Z689,(R Z4380 u90 90),Z689,Z689⟩,⟨Z1512,(R (R Z5112 u90 90) u120 120),Z1512,Z1512⟩,⟨(R u113 Z2530 113),(R (R Z5829 u103 103) u120 120),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3254 127),Z7128,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z924,(R (R Z4750 u72 72) u76 76),Z924,Z924⟩,⟨(R (R Z1814 u100 100) u103 103),Z5266,(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u113 Z2745 113),(R (R Z6295 u24 24) u88 88),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3506,(R (R Z7511 u24 24) u88 88),Z3506,Z3506⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33649 ok33649)
