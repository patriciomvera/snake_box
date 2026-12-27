import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1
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
private def s28082 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3211631) (lf 57349) (lf 57349)) (node (lf 1826959) (lf 100060658843688) (lf 1826959) (lf 1826959)) (node (lf 14832787653) (lf 1004411579695415334) (lf 14832787653) (lf 14832787653)) (node (lf 16443662547) (lf 8707664934791293583398) (lf 16443662547) (lf 16443662547))) (node (node (lf 79791760605869319544422404) (lf 702640711807500304) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 1466419) (lf 1008923970718318636) (lf 1466419) (lf 1466419)) (node (lf 9224371956933029675210) (lf 1098986069003329604) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 8255135803) (lf 120952453791800) (lf 8255135803) (lf 8255135803))) (node (node (lf 1224996691971784716) (lf 1080947480969183256) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 516151) (lf 9150666034429723279432) (lf 516151) (lf 516151)) (node (lf 7047258181) (lf 8707493781512778776584) (lf 7047258181) (lf 7047258181)) (lf 3326221)) (node (node (lf 48930482233365) (lf 819740897712635932) (lf 48930482233365) (lf 48930482233365)) (node (lf 99739700883462732043010058) (lf 1004413776705437704) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16846250187) (lf 1062926485121597452) (lf 16846250187) (lf 16846250187)) (lf 3293509))) (node (node (node (lf 1204359) (lf 3449251) (lf 1204359) (lf 1204359)) (node (lf 15302295684) (lf 131948912148520) (lf 15302295684) (lf 15302295684)) (node (lf 1761367) (lf 122606955724842) (lf 1761367) (lf 1761367)) (node (lf 16712114419) (lf 1098971775351849002) (lf 16712114419) (lf 16712114419))) (node (node (lf 2885804043) (lf 7896107262643771342864) (lf 2885804043) (lf 2885804043)) (node (lf 12148170901) (lf 7896107282434980642868) (lf 12148170901) (lf 12148170901)) (node (lf 12839366271999406604316) (lf 945866978798223434) (lf 12839366271999406604316) (lf 12839366271999406604316)) (node (lf 139105067180253) (lf 1062957271447437380) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 10134659219) (lf 819738700165857304) (lf 10134659219) (lf 10134659219)) (node (lf 13490495621) (lf 1080987063388209228) (lf 13490495621) (lf 13490495621)) (node (lf 7986815079) (lf 7748434226463977652232) (lf 7986815079) (lf 7986815079)) (lf 3473689)) (node (node (lf 1269787) (lf 837755297698627612) (lf 1269787) (lf 1269787)) (node (lf 51132458688525) (lf 765688908842614796) (lf 51132458688525) (lf 51132458688525)) (node (lf 139104396091621) (lf 1044912086343942156) (lf 139104396091621) (lf 139104396091621)) (lf 3359055))) (node (node (node (lf 1155205) (lf 3539327) (lf 1155205) (lf 1155205)) (node (lf 10920940896786378440712) (lf 1135039055815114792) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 53332287348809) (lf 1099000916571226162) (lf 53332287348809) (lf 53332287348809)) (node (lf 16712130791) (lf 8117450195821876772914) (lf 16712130791) (lf 16712130791))) (node (node (lf 24740152582155) (lf 702645107438092312) (lf 24740152582155) (lf 24740152582155)) (node (lf 135252212596886) (lf 8855446060660679245876) (lf 135252212596886) (lf 135252212596886)) (node (lf 778319) (lf 1044950569250971730) (lf 778319) (lf 778319)) (node (lf 115457138689183988937637950) (lf 9003074068540780544074) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 10182836931262867980292) (lf 963853888912982040) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 7896134315035445444742) (lf 9150593984532266614870) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 66528037642341) (lf 8707754990291166740488) (lf 66528037642341) (lf 66528037642341)) (lf 3375401)) (node (node (lf 15944730714125) (lf 8265069172313467502620) (lf 15944730714125) (lf 15944730714125)) (node (lf 13893165199) (lf 1004423672578670604) (lf 13893165199) (lf 13893165199)) (node (lf 16175194319) (lf 801722103438393364) (lf 16175194319) (lf 16175194319)) (lf 3277145))) (node (node (node (lf 11208302727) (lf 1008926169741606947) (lf 11208302727) (lf 11208302727)) (node (lf 25841409253391) (lf 963880277192015916) (lf 25841409253391) (lf 25841409253391)) (node (lf 51133398278219) (lf 134148203995192) (lf 51133398278219) (lf 51133398278219)) (node (lf 70926621024345) (lf 990889780731117618) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 85771571798148) (lf 927825091356852248) (lf 85771571798148) (lf 85771571798148)) (node (lf 12550824107) (lf 963880277192048712) (lf 12550824107) (lf 12550824107)) (node (lf 876647) (lf 1062972122370768988) (lf 876647) (lf 876647)) (lf 3195139)) (node (node (lf 5838675991) (lf 9150566928849641881624) (lf 5838675991) (lf 5838675991)) (node (lf 13490512069) (lf 122609640030271) (lf 13490512069) (lf 13490512069)) (node (lf 1080992019110461640) (lf 9002677717688710758412) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3408183)) (node (node (lf 990878240020267148) (lf 119852807585832) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 131956429357200) (lf 1004413777510744084) (lf 131956429357200) (lf 131956429357200)) (node (lf 16175194349) (lf 9002893894868871446548) (lf 16175194349) (lf 16175194349)) (lf 3490145)))) (node (node (node (node (lf 548869) (lf 3441009) (lf 548869) (lf 548869)) (node (lf 6509830173) (lf 1116994970222805032) (lf 6509830173) (lf 6509830173)) (node (lf 14161584277) (lf 990883183862710310) (lf 14161584277) (lf 14161584277)) (node (lf 16846315731) (lf 1062940778772758566) (lf 16846315731) (lf 16846315731))) (node (node (lf 110511187370117) (lf 79169937801232) (lf 110511187370117) (lf 110511187370117)) (node (lf 92487031319405306755432466) (lf 1080987063388209196) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1810525) (lf 945864779774967878) (lf 1810525) (lf 1810525)) (node (lf 16980598971) (lf 1062970465587003448) (lf 16980598971) (lf 16980598971))) (node (node (lf 9731940489) (lf 7379481339386699038744) (lf 9731940489) (lf 9731940489)) (node (lf 614467) (lf 1008919572671742028) (lf 614467) (lf 614467)) (node (lf 15906709733) (lf 8559955857719852957704) (lf 15906709733) (lf 15906709733)) (lf 3457297)) (node (node (lf 48930482233353) (lf 927827290380140572) (lf 48930482233353) (lf 48930482233353)) (node (lf 129207314800843) (lf 122604674023432) (lf 129207314800843) (lf 129207314800843)) (node (lf 1941613) (lf 882782498684698636) (lf 1941613) (lf 1941613)) (lf 3227975))) (node (node (node (lf 1089541) (lf 3187075) (lf 1089541) (lf 1089541)) (node (lf 88859811084653856798556166) (lf 1117005965339246632) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 47834326425623) (lf 1062972119015325738) (lf 47834326425623) (lf 47834326425623)) (node (lf 139104933028021) (lf 8560181056392919564330) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 9597722763) (lf 981863889644388368) (lf 9597722763) (lf 9597722763)) (node (lf 1482901) (lf 963869282075770932) (lf 1482901) (lf 1482901)) (node (lf 16980353243) (lf 990902975072010314) (lf 16980353243) (lf 16980353243)) (node (lf 16980549869) (lf 9003056050843736145988) (lf 16980549869) (lf 16980549869))) (node (node (lf 14161207443) (lf 9297978751853001097240) (lf 14161207443) (lf 14161207443)) (node (lf 47833655336967) (lf 1135039055815114828) (lf 47833655336967) (lf 47833655336967)) (node (lf 16040927463) (lf 9002812823478508863496) (lf 16040927463) (lf 16040927463)) (lf 3473693)) (node (node (lf 3959644179) (lf 8265042150715703230492) (lf 3959644179) (lf 3959644179)) (node (lf 59928551661581) (lf 122604942196748) (lf 59928551661581) (lf 59928551661581)) (node (lf 138554573168874) (lf 9003074034455920082956) (lf 138554573168874) (lf 138554573168874)) (lf 3539279))) (node (node (node (lf 1613957) (lf 85766403620892) (lf 1613957) (lf 1613957)) (node (lf 90068884478223274941366282) (lf 819754091852234796) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 48934106505241) (lf 122608834625592) (lf 48934106505241) (lf 48934106505241)) (node (lf 16577880247) (lf 891810588660383794) (lf 16577880247) (lf 16577880247))) (node (node (lf 42333143965709) (lf 8043483061248158040088) (lf 42333143965709) (lf 42333143965709)) (node (lf 31339772813337) (lf 8043681236124437119030) (lf 31339772813337) (lf 31339772813337)) (node (lf 1827023) (lf 1099000918718709842) (lf 1827023) (lf 1827023)) (node (lf 2023663) (lf 9003074078436385194076) (lf 2023663) (lf 2023663))) (node (node (lf 10268876947) (lf 1116976278525280280) (lf 10268876947) (lf 10268876947)) (node (lf 1646665) (lf 9150593986731289870426) (lf 1646665) (lf 1646665)) (node (lf 66527500509225) (lf 1044909887320686600) (lf 66527500509225) (lf 66527500509225)) (lf 3195179)) (node (node (lf 85837127537679366701088780) (lf 9150548916650155622428) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 13893181585) (lf 1062972117002059788) (lf 13893181585) (lf 13893181585)) (node (lf 16040911023) (lf 882786895388934164) (lf 16040911023) (lf 16040911023)) (lf 3440987))) (node (node (node (lf 11208417415) (lf 684626310882066448) (lf 11208417415) (lf 11208417415)) (node (lf 11142328850567594819598) (lf 1117002666804314156) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 67626072694859) (lf 909834883244310596) (lf 67626072694859) (lf 67626072694859)) (node (lf 113643749955258445950812216) (lf 8560280139982768406578) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 5301723147) (lf 1080947480969150488) (lf 5301723147) (lf 5301723147)) (node (lf 16845856939) (lf 1117002666804346952) (lf 16845856939) (lf 16845856939)) (node (lf 106994141370981130044981282) (lf 1099005860212703327) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3293443)) (node (node (lf 12282175639) (lf 9298167903037351002136) (lf 12282175639) (lf 12282175639)) (node (lf 13490512009) (lf 630578720997998600) (lf 13490512009) (lf 13490512009)) (node (lf 1925227) (lf 7453232280287582666764) (lf 1925227) (lf 1925227)) (lf 3522871)) (node (node (lf 516129) (lf 138546786959400) (lf 516129) (lf 516129)) (node (lf 63227757748243) (lf 990873288258060308) (lf 63227757748243) (lf 63227757748243)) (node (lf 1974509) (lf 9002920916466635718676) (lf 1974509) (lf 1974509)) (lf 3195235)))) (node (node (node (node (lf 155659) (lf 3539313) (lf 155659) (lf 155659)) (node (lf 319523) (lf 981894675969933352) (lf 319523) (lf 319523)) (node (lf 16443482261) (lf 1098969576328912934) (lf 16443482261) (lf 16443482261)) (node (lf 68727597867123) (lf 1098969576328855590) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 900799099506311300) (lf 1116971880478474256) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1482805) (lf 1135043453861691436) (lf 1482805) (lf 1482805)) (node (lf 68725718605901) (lf 990900776048754758) (lf 68725718605901) (lf 68725718605901)) (node (lf 68727732084845) (lf 891820484265033796) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 1204243) (lf 810731500911099928) (lf 1204243) (lf 1204243)) (node (lf 1663171) (lf 1008923970718318668) (lf 1663171) (lf 1663171)) (node (lf 16443613413) (lf 7231889363602151653384) (lf 16443613413) (lf 16443613413)) (lf 3178773)) (node (node (lf 84628054252200188107210760) (lf 1080949679992438812) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 981897982089117834) (lf 1044957718224109576) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 68727060930637) (lf 9002893890470824935436) (lf 68727060930637) (lf 68727060930637)) (lf 3375433))) (node (node (node (lf 1409392645) (lf 3416479) (lf 1409392645) (lf 1409392645)) (node (lf 126456052433063) (lf 1117010363385823272) (lf 126456052433063) (lf 126456052433063)) (node (lf 118211661586583) (lf 882803388063408178) (lf 118211661586583) (lf 118211661586583)) (node (lf 16980549861) (lf 97862440910898) (lf 16980549861) (lf 16980549861))) (node (node (lf 11476787339) (lf 8043744265628499492880) (lf 11476787339) (lf 11476787339)) (node (lf 31339772796967) (lf 1135006070465986612) (lf 31339772796967) (lf 31339772796967)) (node (lf 15101304989) (lf 1062960569982378058) (lf 15101304989) (lf 15101304989)) (node (lf 1056891) (lf 8707908146763358076998) (lf 1056891) (lf 1056891))) (node (node (lf 1220629) (lf 7600959361861928157208) (lf 1220629) (lf 1220629)) (node (lf 98530627489893313900199942) (lf 9150548944137946316878) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16040911047) (lf 74772696727560) (lf 16040911047) (lf 16040911047)) (lf 3408159)) (node (node (lf 12550643867) (lf 963856087936237596) (lf 12550643867) (lf 12550643867)) (node (lf 61028197556295) (lf 1004411577950584844) (lf 61028197556295) (lf 61028197556295)) (node (lf 7584211051) (lf 765693304271880212) (lf 7584211051) (lf 7584211051)) (lf 3277139))) (node (node (node (lf 4764803079) (lf 963880277192015907) (lf 4764803079) (lf 4764803079)) (node (lf 102266259726474) (lf 1116991671687872556) (lf 102266259726474) (lf 102266259726474)) (node (lf 66526963769369) (lf 5906096184) (lf 66526963769369) (lf 66526963769369)) (node (lf 9150697582724241866934) (lf 7748542335944778924082) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 81000833945388945089052676) (lf 9297861658262689251352) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 66524279136281) (lf 9150566945342316298294) (lf 66524279136281) (lf 66524279136281)) (node (lf 12987084341976450695256) (lf 127558314950744) (lf 12987084341976450695256) (lf 12987084341976450695256)) (lf 8658067577)) (node (node (lf 10268876933) (lf 9150512885654113337368) (lf 10268876933) (lf 10268876933)) (node (lf 57730333745223) (lf 9298240000213807661152) (lf 57730333745223) (lf 57730333745223)) (node (lf 108807751488355205353373736) (lf 9003056017858387312648) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3359023)) (node (node (lf 10478164982626875768844) (lf 95660598984744) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 15101141137) (lf 1004396185324437524) (lf 15101141137) (lf 15101141137)) (node (lf 62129856946281) (lf 81369766494228) (lf 62129856946281) (lf 62129856946281)) (lf 3178845))) (node (node (node (lf 22541666164743) (lf 684626313297985552) (lf 22541666164743) (lf 22541666164743)) (node (lf 11745419407) (lf 119852807847980) (lf 11745419407) (lf 11745419407)) (node (lf 104576584825608357357961242) (lf 107758515585092) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 136905708437736) (lf 1044942872669356088) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 11745222791) (lf 819738698689380376) (lf 11745222791) (lf 11745222791)) (node (lf 1532061) (lf 9150512912042392404040) (lf 1532061) (lf 1532061)) (node (lf 1876163) (lf 5460866824533992112136) (lf 1876163) (lf 1876163)) (lf 3424519)) (node (node (lf 12282159239) (lf 85764860084252) (lf 12282159239) (lf 12282159239)) (node (lf 15638012041) (lf 1004393985495842824) (lf 15638012041) (lf 15638012041)) (node (lf 8255266891) (lf 765688906225369100) (lf 8255266891) (lf 8255266891)) (lf 3506491)) (node (node (lf 188431) (lf 837768490630152232) (lf 188431) (lf 188431)) (node (lf 12470512451469747699730) (lf 1062930883168428052) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 8255348851) (lf 8707908119275567382548) (lf 8255348851) (lf 8255348851)) (lf 3178857)))) (node (node (node (node (lf 1138821) (lf 3309941) (lf 1138821) (lf 1138821)) (node (lf 1474692) (lf 1135017065582231592) (lf 1474692) (lf 1474692)) (node (lf 134155184259220) (lf 1004410480452206634) (lf 134155184259220) (lf 134155184259220)) (node (lf 13724936103172250681396) (lf 882798990016839722) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 1138699) (lf 1008885487811002384) (lf 1138699) (lf 1138699)) (node (lf 1387139475112869908) (lf 1116988373153185838) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 53332555702301) (lf 1062958370959122502) (lf 53332555702301) (lf 53332555702301)) (node (lf 14020102025499227553884) (lf 8560199085085080240196) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 5570207763) (lf 8855247886883911794712) (lf 5570207763) (lf 5570207763)) (node (lf 11953832472922519257092) (lf 1008926169741606988) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 2007269) (lf 801715504221143048) (lf 2007269) (lf 2007269)) (lf 3326229)) (node (node (lf 10268885140) (lf 810733699934355484) (lf 10268885140) (lf 10268885140)) (node (lf 51132458688581) (lf 666609717040283660) (lf 51132458688581) (lf 51132458688581)) (node (lf 110016824881924623630630988) (lf 8560199054298754662412) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (lf 3244363))) (node (node (node (lf 10000343173) (lf 3383707) (lf 10000343173) (lf 10000343173)) (node (lf 31338833174537) (lf 1080987063388209192) (lf 31338833174537) (lf 31338833174537)) (node (lf 999917328870719638) (lf 122607492595762) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 8121147479) (lf 7305793456577180106802) (lf 8121147479) (lf 8121147479))) (node (node (lf 13624500363) (lf 8855419019271705673744) (lf 13624500363) (lf 13624500363)) (node (lf 135801968418983) (lf 8043744285419708792884) (lf 135801968418983) (lf 135801968418983)) (node (lf 1826911) (lf 115455096979538) (lf 1826911) (lf 1826911)) (node (lf 1007727) (lf 8560280153176907939914) (lf 1007727) (lf 1007727))) (node (node (lf 29139004497941) (lf 8855337958876459368472) (lf 29139004497941) (lf 29139004497941)) (node (lf 118211393167559) (lf 8855419057754612645974) (lf 118211393167559) (lf 118211393167559)) (node (lf 15503777959) (lf 7453367386077380771848) (lf 15503777959) (lf 15503777959)) (lf 3522847)) (node (node (lf 14698111115) (lf 1116978477548535836) (lf 14698111115) (lf 14698111115)) (node (lf 13893198023) (lf 1004418175020449804) (lf 13893198023) (lf 13893198023)) (node (lf 7449731119) (lf 7231925398996240449556) (lf 7449731119) (lf 7449731119)) (lf 3424599))) (node (node (node (lf 4765048839) (lf 136347495530563) (lf 4765048839) (lf 4765048839)) (node (lf 59926403964941) (lf 1116992771199516716) (lf 59926403964941) (lf 59926403964941)) (node (lf 12691900407449987498008) (lf 122610311200824) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 70926621122665) (lf 9002920932959310135346) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 702640716170477700) (lf 819738698689347608) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 66524279021593) (lf 981886979388571706) (lf 66524279021593) (lf 66524279021593)) (node (lf 12987084341976450662432) (lf 134155384815704) (lf 12987084341976450662432) (lf 12987084341976450662432)) (lf 8658034785)) (node (node (lf 12147925125) (lf 8855401009271242670104) (lf 12147925125) (lf 12147925125)) (node (lf 48933166948361) (lf 122605479125012) (lf 48933166948361) (lf 48933166948361)) (node (lf 136904835899593) (lf 7453151215494289850380) (lf 136904835899593) (lf 136904835899593)) (lf 3375413)) (node (node (lf 10537312397) (lf 109955994976296) (lf 10537312397) (lf 10537312397)) (node (lf 123159128375440) (lf 1004410478975811604) (lf 123159128375440) (lf 123159128375440)) (node (lf 1657386792662171752) (lf 1098959680723943444) (lf 1657386792662171752) (lf 1657386792662171752)) (lf 3375457))) (node (node (node (lf 40134926016521) (lf 9150269686876188377104) (lf 40134926016521) (lf 40134926016521)) (node (lf 1433745) (lf 138546787221548) (lf 1433745) (lf 1433745)) (node (lf 121510733439131) (lf 1044942872669577284) (lf 121510733439131) (lf 121510733439131)) (node (lf 2056315) (lf 111056580591672) (lf 2056315) (lf 2056315))) (node (node (lf 9346855575561) (lf 927825091356885016) (lf 9346855575561) (lf 9346855575561)) (node (lf 2072733) (lf 9150566955237920948296) (lf 2072733) (lf 2072733)) (node (lf 1089999768121016514) (lf 7305541231908302716936) (lf 1089999768121016514) (lf 1089999768121016514)) (lf 3293449)) (node (node (lf 1253401) (lf 1008892084880736284) (lf 1253401) (lf 1253401)) (node (lf 43435877294091) (lf 1004410478170505224) (lf 43435877294091) (lf 43435877294091)) (node (lf 15906726091) (lf 891789696731381772) (lf 15906726091) (lf 15906726091)) (lf 3178821)) (node (node (lf 1269903) (lf 1008905279020367912) (lf 1269903) (lf 1269903)) (node (lf 14430134419) (lf 1004400584578973734) (lf 14430134419) (lf 14430134419)) (node (lf 8255332403) (lf 765703202024013862) (lf 8255332403) (lf 8255332403)) (lf 3178861))))) (node (node (node (node (node (lf 90117) (lf 3285391) (lf 90117) (lf 90117)) (node (lf 122056126677134) (lf 1008906378532012072) (lf 122056126677134) (lf 122056126677134)) (node (lf 16443482323) (lf 1004413778718703654) (lf 16443482323) (lf 16443482323)) (node (lf 16443662515) (lf 882796790993584166) (lf 16443662515) (lf 16443662515))) (node (node (lf 79791760605869320014209030) (lf 9150287701274697891856) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 32439284441139) (lf 1117010363385823276) (lf 32439284441139) (lf 32439284441139)) (node (lf 9224371956933029675162) (lf 1099000917779185732) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16980599027) (lf 127550328864824) (lf 16980599027) (lf 16980599027))) (node (node (lf 1224996691971784712) (lf 1116976278525018136) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 516143) (lf 9298239987019668127816) (lf 516143) (lf 516143)) (node (lf 7852630117) (lf 6272559592575707807752) (lf 7852630117) (lf 7852630117)) (lf 3375377)) (node (node (lf 31337759285257) (lf 837755296490553372) (lf 31337759285257) (lf 31337759285257)) (node (lf 99740291179273090748661770) (lf 945830694914506760) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16846250155) (lf 1098955282677432332) (lf 16846250155) (lf 16846250155)) (lf 3342661))) (node (node (node (lf 1204363) (lf 3473785) (lf 1204363) (lf 1204363)) (node (lf 1368103) (lf 136347495530536) (lf 1368103) (lf 1368103)) (node (lf 48934106587207) (lf 1004423674591936554) (lf 48934106587207) (lf 48934106587207)) (node (lf 136905641320629) (lf 7305793452179133595690) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 2885902347) (lf 8265042144118633463824) (lf 2885902347) (lf 2885902347)) (node (lf 12148170901) (lf 8265042163909842763828) (lf 12148170901) (lf 12148170901)) (node (lf 15101305051) (lf 1004418179181199434) (lf 15101305051) (lf 15101305051)) (node (lf 16980599021) (lf 8560280149878373056580) (lf 16980599021) (lf 16980599021))) (node (node (lf 10403094675) (lf 8264961083723387158552) (lf 10403094675) (lf 10403094675)) (node (lf 1026930679425286276) (lf 1117015860944044108) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7047274567) (lf 801715506368626696) (lf 7047274567) (lf 7047274567)) (lf 3490073)) (node (node (lf 1946378259) (lf 900805692481929244) (lf 1946378259) (lf 1946378259)) (node (lf 59928551710733) (lf 1004396184787566604) (lf 59928551710733) (lf 59928551710733)) (node (lf 1135039063399416036) (lf 1062926485121859596) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3440975))) (node (node (node (lf 13221601413) (lf 900803493189935128) (lf 13221601413) (lf 13221601413)) (node (lf 1400875) (lf 1135043453861691432) (lf 1400875) (lf 1400875)) (node (lf 66526963769431) (lf 107758515421240) (lf 66526963769431) (lf 66526963769431)) (node (lf 16712130775) (lf 8560172053591711318066) (lf 16712130775) (lf 16712130775))) (node (node (lf 24740957888523) (lf 702645107706527768) (lf 24740957888523) (lf 24740957888523)) (node (lf 135252212498582) (lf 9150593965840568942644) (lf 135252212498582) (lf 135252212498582)) (node (lf 1843423) (lf 1044957723190165586) (lf 1843423) (lf 1843423)) (node (lf 2056439) (lf 1062977062656868440) (lf 2056439) (lf 2056439))) (node (node (lf 10182836931263069331460) (lf 981868287690899480) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 8486430125394151096454) (lf 9298167937122211463254) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 66528037642313) (lf 909801897425715208) (lf 66528037642313) (lf 66528037642313)) (lf 3424553)) (node (node (lf 18143888187405) (lf 9150512887853136592924) (lf 18143888187405) (lf 18143888187405)) (node (lf 8781650092016033906830) (lf 1044912086343999500) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16040943823) (lf 8117369114535909539860) (lf 16040943823) (lf 16040943823)) (lf 3293529))) (node (node (node (lf 13355786375) (lf 1117012567442522202) (lf 13355786375) (lf 13355786375)) (node (lf 61026049810471) (lf 981894675969933356) (lf 61026049810471) (lf 61026049810471)) (node (lf 67626206978131) (lf 134155384815672) (lf 67626206978131) (lf 67626206978131)) (node (lf 66527500640313) (lf 1044932977064869938) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 1171471) (lf 963853888912687128) (lf 1171471) (lf 1171471)) (node (lf 12550824091) (lf 981894675969966152) (lf 12550824091) (lf 12550824091)) (node (lf 942183) (lf 1099000919389798492) (lf 942183) (lf 942183)) (lf 3219847)) (node (node (lf 5838921751) (lf 9298140881439586730008) (lf 5838921751) (lf 5838921751)) (node (lf 128106595147973) (lf 14965997631) (lf 128106595147973) (lf 128106595147973)) (node (lf 1117020816129425608) (lf 6567788564747913576460) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3424567)) (node (node (lf 270363) (lf 123151745122344) (lf 270363) (lf 270363)) (node (lf 1728595) (lf 1004418175557320724) (lf 1728595) (lf 1728595)) (node (lf 1974511) (lf 9002902902068126203924) (lf 1974511) (lf 1974511)) (lf 3514795)))) (node (node (node (node (lf 90119) (lf 3457393) (lf 90119) (lf 90119)) (node (lf 2214797329) (lf 109956263641128) (lf 2214797329) (lf 2214797329)) (node (lf 16443400341) (lf 1004423674323501094) (lf 16443400341) (lf 16443400341)) (node (lf 16846315699) (lf 882796792335859750) (lf 16846315699) (lf 16846315699))) (node (node (lf 110511187435657) (lf 963849490866176016) (lf 110511187435657) (lf 110511187435657)) (node (lf 1089973376620331187) (lf 1117015860944044076) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 53332555817037) (lf 1004418178912763974) (lf 53332555817037) (lf 53332555817037)) (node (lf 16846119099) (lf 1062977062656868408) (lf 16846119099) (lf 16846119099))) (node (node (lf 9731940489) (lf 783709903146827800) (lf 9731940489) (lf 9731940489)) (node (lf 680003) (lf 1117005965339246668) (lf 680003) (lf 680003)) (node (lf 16443580645) (lf 8707529810309797806088) (lf 16443580645) (lf 16443580645)) (lf 3490065)) (node (node (lf 48932092846089) (lf 963856087935975452) (lf 48932092846089) (lf 48932092846089)) (node (lf 120410416439435) (lf 990866691188293640) (lf 120410416439435) (lf 120410416439435)) (node (lf 68727060930667) (lf 8117450174931155845132) (lf 68727060930667) (lf 68727060930667)) (lf 3260743))) (node (node (node (lf 872488965) (lf 3219847) (lf 872488965) (lf 872488965)) (node (lf 88859811120682653817520134) (lf 981902372551442472) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 103367511432038939215151126) (lf 1098971775352168490) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16712114405) (lf 1044928579018358826) (lf 16712114405) (lf 16712114405))) (node (node (lf 10403029131) (lf 1008885487811264528) (lf 10403029131) (lf 10403029131)) (node (lf 2007221) (lf 981883680853688372) (lf 2007221) (lf 2007221)) (node (lf 14832853149) (lf 1004423676739420234) (lf 14832853149) (lf 14832853149)) (node (lf 16980549853) (lf 9003074065242245660740) (lf 16980549853) (lf 16980549853))) (node (node (lf 12013756563) (lf 8264979098121896673304) (lf 12013756563) (lf 12013756563)) (node (lf 56630687948871) (lf 1135043453861691468) (lf 56630687948871) (lf 56630687948871)) (node (lf 16577798375) (lf 882780298319167496) (lf 16577798375) (lf 16577798375)) (lf 3490077)) (node (node (lf 6107389979) (lf 9150485866255372320796) (lf 6107389979) (lf 6107389979)) (node (lf 59929625468941) (lf 882782499154460684) (lf 59929625468941) (lf 59929625468941)) (node (lf 138554371817700) (lf 747678905762365460) (lf 138554371817700) (lf 138554371817700)) (lf 3162451))) (node (node (node (lf 1105927) (lf 85767007526940) (lf 1105927) (lf 1105927)) (node (lf 90068884532266470469812234) (lf 900818886352863276) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 66526426882073) (lf 111057050353720) (lf 66526426882073) (lf 66526426882073)) (node (lf 16577781975) (lf 8117459203021131530290) (lf 16577781975) (lf 16577781975))) (node (node (lf 42334217707533) (lf 8264843990133075312664) (lf 42334217707533) (lf 42334217707533)) (node (lf 66524279136309) (lf 9150485880549023481910) (lf 66524279136309) (lf 66524279136309)) (node (lf 1843297) (lf 120952655151192) (lf 1843297) (lf 1843297)) (node (lf 2023647) (lf 9003074085033454960744) (lf 2023647) (lf 2023647))) (node (node (lf 86321931657349) (lf 1134990677303197720) (lf 86321931657349) (lf 86321931657349)) (node (lf 48933166964805) (lf 9298167939321234718810) (lf 48933166964805) (lf 48933166964805)) (node (lf 108807751488355205487820872) (lf 1062924286098604040) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3309867)) (node (node (lf 10478164982626875818004) (lf 9298122869240100470812) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 16175079631) (lf 1098955282677751820) (lf 16175079631) (lf 16175079631)) (node (lf 16040714415) (lf 891794094777892884) (lf 16040714415) (lf 16040714415)) (lf 3473755))) (node (node (node (lf 13355901063) (lf 684626311150501904) (lf 13355901063) (lf 13355901063)) (node (lf 11745452199) (lf 1135017065582231596) (lf 11745452199) (lf 11745452199)) (node (lf 50033349713947) (lf 1004413780731969604) (lf 50033349713947) (lf 50033349713947)) (node (lf 113643749955258445145505848) (lf 9003001997752602951730) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 5301723143) (lf 1116976278524985368) (lf 5301723143) (lf 5301723143)) (node (lf 16845856923) (lf 1135017065582264392) (lf 16845856923) (lf 16845856923)) (node (lf 1892581) (lf 1099005867393450088) (lf 1892581) (lf 1892581)) (lf 3326211)) (node (node (lf 14429659287) (lf 9150666008041444212760) (lf 14429659287) (lf 14429659287)) (node (lf 128106595147913) (lf 1004379691844468744) (lf 128106595147913) (lf 128106595147913)) (node (lf 7449976939) (lf 747674509863337996) (lf 7449976939) (lf 7449976939)) (lf 3359035)) (node (node (lf 778273) (lf 810743593928343592) (lf 778273) (lf 778273)) (node (lf 63228026183699) (lf 1004423673115541524) (lf 63228026183699) (lf 63228026183699)) (node (lf 1974505) (lf 1044916484390453268) (lf 1974505) (lf 1974505)) (lf 3260771)))) (node (node (node (node (lf 286739) (lf 3178869) (lf 286739) (lf 286739)) (node (lf 352291) (lf 1008916274136809512) (lf 352291) (lf 352291)) (node (lf 16443285653) (lf 1099000915765919782) (lf 16443285653) (lf 16443285653)) (node (lf 66528306159669) (lf 8707908129171172032550) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 900803497552822404) (lf 1134986279256391696) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 31339638579221) (lf 9150395804158429397038) (lf 31339638579221) (lf 31339638579221)) (node (lf 51133398229021) (lf 1004423676470984774) (lf 51133398229021) (lf 51133398229021)) (node (lf 70926889558125) (lf 8707755023276515573828) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 1543675923) (lf 7896017195049270280216) (lf 1543675923) (lf 1543675923)) (node (lf 1728707) (lf 1080981565829988428) (lf 1728707) (lf 1728707)) (node (lf 15906676933) (lf 7305676339897124077576) (lf 15906676933) (lf 15906676933)) (lf 3195157)) (node (node (lf 84122774184073) (lf 1116978477548273692) (lf 84122774184073) (lf 84122774184073)) (node (lf 1053955576127045770) (lf 1062924286098661384) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 68727060930605) (lf 8560181039900245147660) (lf 68727060930605) (lf 68727060930605)) (lf 3424585))) (node (node (node (lf 4630618117) (lf 3506557) (lf 4630618117) (lf 4630618117)) (node (lf 126455515504774) (lf 1135024762163740712) (lf 126455515504774) (lf 126455515504774)) (node (lf 135804116164759) (lf 882803389875388466) (lf 135804116164759) (lf 135804116164759)) (node (lf 16980549813) (lf 990889780730855474) (lf 16980549813) (lf 16980549813))) (node (node (lf 13624270987) (lf 8265105194513416765456) (lf 13624270987) (lf 13624270987)) (node (lf 93696104730989123407855638) (lf 7896134304032744914996) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 139103322218653) (lf 1062972121162809418) (lf 139103322218653) (lf 139103322218653)) (node (lf 1056887) (lf 8560235117180634153034) (lf 1056887) (lf 1056887))) (node (node (lf 15944596496403) (lf 7896107267041817853976) (lf 15944596496403) (lf 15944596496403)) (node (lf 98531217785703672605851654) (lf 8265123242996786741326) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16040911015) (lf 1044909887320424456) (lf 16040911015) (lf 16040911015)) (lf 3440927)) (node (node (lf 14698127515) (lf 981870486714155036) (lf 14698127515) (lf 14698127515)) (node (lf 43435743043599) (lf 909804096918732812) (lf 43435743043599) (lf 43435743043599)) (node (lf 7584211047) (lf 765693306419363860) (lf 7584211047) (lf 7584211047)) (lf 3293523))) (node (node (node (lf 2617368583) (lf 113254932774947) (lf 2617368583) (lf 2617368583)) (node (lf 128655344124075) (lf 100060658843692) (lf 128655344124075) (lf 128655344124075)) (node (lf 66526426767385) (lf 6376063032) (lf 66526426767385) (lf 66526426767385)) (node (lf 2039929) (lf 909824987169898546) (lf 2039929) (lf 2039929))) (node (node (lf 81000834017446539126980612) (lf 83565836828696) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 31339638497305) (lf 9150593966940080570422) (lf 31339638497305) (lf 31339638497305)) (node (lf 12986944728738600517664) (lf 129749620613208) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 8658067569)) (node (node (lf 12147957909) (lf 9298086838244058185752) (lf 12147957909) (lf 12147957909)) (node (lf 48933166964745) (lf 9298276029010826690656) (lf 48933166964745) (lf 48933166964745)) (node (lf 136905372803303) (lf 9003074032256896827400) (lf 136905372803303) (lf 136905372803303)) (lf 3506479)) (node (node (lf 10537361549) (lf 98959536521256) (lf 10537361549) (lf 10537361549)) (node (lf 16174882961) (lf 1004400583371014164) (lf 16174882961) (lf 16174882961)) (node (lf 70926084186217) (lf 990873288056438804) (lf 70926084186217) (lf 70926084186217)) (lf 3244381))) (node (node (node (lf 22541666164741) (lf 7895891089861657165840) (lf 22541666164741) (lf 22541666164741)) (node (lf 16040452263) (lf 123151745384492) (lf 16040452263) (lf 16040452263)) (node (lf 104576584825608357357895706) (lf 122608700555332) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16712122612) (lf 1062957271447273528) (lf 16712122612) (lf 16712122612))) (node (node (lf 13892968591) (lf 837753097467297816) (lf 13892968591) (lf 13892968591)) (node (lf 2072763) (lf 8043744296414825070664) (lf 2072763) (lf 2072763)) (node (lf 1925351) (lf 6124949611188743929864) (lf 1925351) (lf 1925351)) (lf 3178761)) (node (node (lf 14429642887) (lf 810733698323644444) (lf 14429642887) (lf 14429642887)) (node (lf 1044945627757707400) (lf 1004400582565707784) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 7181262891) (lf 801717703244398604) (lf 7181262891) (lf 7181262891)) (lf 3522875)) (node (node (lf 778255) (lf 900818886352863272) (lf 778255) (lf 778255)) (node (lf 12470512453668770955282) (lf 1062972117538930708) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 7852679251) (lf 9003056024455457079316) (lf 7852679251) (lf 7852679251)) (lf 3211625)))) (node (node (node (node (lf 1204357) (lf 3252619) (lf 1204357) (lf 1204357)) (node (lf 1867956) (lf 117653516156968) (lf 1867956) (lf 1867956)) (node (lf 134154513055892) (lf 891806191083634730) (lf 134154513055892) (lf 134154513055892)) (node (lf 13724918087124272316468) (lf 93464394399786) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 1006739467) (lf 1116971880478507024) (lf 1006739467) (lf 1006739467)) (node (lf 1387172460663054386) (lf 9150404814656219037748) (lf 1387172460663054386) (lf 1387172460663054386)) (node (lf 68725987057693) (lf 1062972120894373958) (lf 68725987057693) (lf 68725987057693)) (node (lf 14020088513050675347548) (lf 8707773037675025088580) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 5570256915) (lf 9150395792063801491480) (lf 5570256915) (lf 5570256915)) (node (lf 97926681079912863791333380) (lf 1080983764853276748) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1876165) (lf 7231925392399170682888) (lf 1876165) (lf 1876165)) (lf 3375385)) (node (node (lf 84122707067016) (lf 7896017197248293535772) (lf 84122707067016) (lf 84122707067016)) (node (lf 59928551710789) (lf 1004384090159480844) (lf 59928551710789) (lf 59928551710789)) (node (lf 110016382146554406048989228) (lf 8707773006888699510796) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3260747))) (node (node (node (lf 1122437) (lf 3408255) (lf 1122437) (lf 1122437)) (node (lf 57728185999399) (lf 1117015860944044072) (lf 57728185999399) (lf 57728185999399)) (node (lf 1108007568553951382) (lf 1004423675128807474) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 8121147447) (lf 7453367409167124955186) (lf 8121147447) (lf 8121147447))) (node (node (lf 7453250302387237781643) (lf 9150566924451595370512) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 135801968320663) (lf 8265105214304626065460) (lf 135801968320663) (lf 135801968320663)) (node (lf 794719) (lf 122609640079442) (lf 794719) (lf 794719)) (node (lf 1007679) (lf 8707854105766852788298) (lf 1007679) (lf 1007679))) (node (node (lf 10182728842672787832836) (lf 9150485864056349065240) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 127008023060679) (lf 9150566962934502342742) (lf 127008023060679) (lf 127008023060679)) (node (lf 1908841) (lf 882780299661443080) (lf 1908841) (lf 1908841)) (lf 3162407)) (node (node (lf 14698373275) (lf 1134992876326453276) (lf 14698373275) (lf 14698373275)) (node (lf 16040714443) (lf 76972190007308) (lf 16040714443) (lf 16040714443)) (node (lf 110620845065368920025317422) (lf 7305712375291212873748) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 3490135))) (node (node (node (lf 79187223900077411688054791) (lf 138546787221539) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 1351139264859291660) (lf 1135007169977434156) (lf 1351139264859291660) (lf 1351139264859291660)) (node (lf 12691900403601495359512) (lf 127558314950712) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 66528306077785) (lf 945853784188928050) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 79174300680324) (lf 837753097467265048) (lf 79174300680324) (lf 79174300680324)) (node (lf 1531963) (lf 1008908577555447866) (lf 1531963) (lf 1531963)) (node (lf 15101313244) (lf 1044956066809110620) (lf 15101313244) (lf 15101313244)) (lf 8657969249)) (node (node (lf 6641530511650192507012) (lf 9150548914451132366872) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 57729259970569) (lf 122606687084582) (lf 57729259970569) (lf 57729259970569)) (node (lf 136905372803273) (lf 666609716570521612) (lf 136905372803273) (lf 136905372803273)) (lf 3391797)) (node (node (lf 121506572181645) (lf 5100634152) (lf 121506572181645) (lf 121506572181645)) (node (lf 131955221397648) (lf 891794096455729172) (lf 131955221397648) (lf 131955221397648)) (node (lf 1657395039200723052) (lf 7453367392674450538516) (lf 1657395039200723052) (lf 1657395039200723052)) (lf 3408225))) (node (node (node (lf 40134926082057) (lf 702640709391581200) (lf 40134926082057) (lf 40134926082057)) (node (lf 1974447) (lf 981897974504865836) (lf 1974447) (lf 1974447)) (node (lf 138003542139083) (lf 1044957722250641476) (lf 138003542139083) (lf 138003542139083)) (node (lf 8389615707) (lf 1062960569982206008) (lf 8389615707) (lf 8389615707))) (node (node (lf 18143082815497) (lf 963853888912719896) (lf 18143082815497) (lf 18143082815497)) (node (lf 16980025501) (lf 8855446071655795523656) (lf 16980025501) (lf 16980025501)) (node (lf 1876069) (lf 7453115184498247565320) (lf 1876069) (lf 1876069)) (lf 3326217)) (node (node (lf 13745439023113) (lf 1116978477548240924) (lf 13745439023113) (lf 13745439023113)) (node (lf 58829979639883) (lf 891787499385962504) (lf 58829979639883) (lf 58829979639883)) (node (lf 15906726059) (lf 909804095509299212) (lf 15906726059) (lf 15906726059)) (lf 3195205)) (node (node (lf 1826971) (lf 1080962874132037672) (lf 1826971) (lf 1826971)) (node (lf 16309248211) (lf 122606687027238) (lf 16309248211) (lf 16309248211)) (node (lf 7718199347) (lf 801731996895559718) (lf 7718199347) (lf 7718199347)) (lf 3244397))))) (node (node (node (node (node (lf 155653) (lf 3375473) (lf 155653) (lf 155653)) (node (lf 2214830105) (lf 1116992771199516712) (lf 2214830105) (lf 2214830105)) (node (lf 14832787605) (lf 1004418176765280294) (lf 14832787605) (lf 14832787605)) (node (lf 16577880275) (lf 91265371144230) (lf 16577880275) (lf 16577880275))) (node (node (lf 79791760605869320014209028) (lf 79167790317584) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 30240126951443) (lf 1008926169741606956) (lf 30240126951443) (lf 30240126951443)) (node (lf 9224371956933029609626) (lf 909835982755938374) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16980599019) (lf 129749620555832) (lf 16980599019) (lf 16980599019))) (node (node (lf 1224996691971768328) (lf 1134990677302935576) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 565315) (lf 963883575726948428) (lf 565315) (lf 565315)) (node (lf 7315693637) (lf 666607515399782408) (lf 7315693637) (lf 7315693637)) (lf 3408145)) (node (node (lf 48929945329673) (lf 900805692213264412) (lf 48929945329673) (lf 48929945329673)) (node (lf 99740291233316286277107722) (lf 1004418174752014344) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 15772246187) (lf 7305793435686459179020) (lf 15772246187) (lf 15772246187)) (lf 3162439))) (node (node (node (lf 1597579) (lf 3506553) (lf 1597579) (lf 1597579)) (node (lf 30239724216359) (lf 138546787221544) (lf 30239724216359) (lf 30239724216359)) (node (lf 65426915254343) (lf 1044928579018416170) (lf 65426915254343) (lf 65426915254343)) (node (lf 16980549875) (lf 882798991359115306) (lf 16980549875) (lf 16980549875))) (node (node (lf 5033385995) (lf 9150485859658302554128) (lf 5033385995) (lf 5033385995)) (node (lf 16443154611) (lf 8855337974269622157364) (lf 16443154611) (lf 16443154611)) (node (lf 139103322218715) (lf 111057050468426) (lf 139103322218715) (lf 139103322218715)) (node (lf 16980599005) (lf 8707854102468317904964) (lf 16980599005) (lf 16980599005))) (node (node (lf 12013707411) (lf 8855256894083166552088) (lf 12013707411) (lf 12013707411)) (node (lf 1630279) (lf 1135030259721961548) (lf 1630279) (lf 1630279)) (node (lf 7047274535) (lf 8117369107938839773192) (lf 7047274535) (lf 7047274535)) (lf 3391773)) (node (node (lf 3959660571) (lf 7896107269240841109532) (lf 3959660571) (lf 3959660571)) (node (lf 59929625468997) (lf 1004400582834143244) (lf 59929625468997) (lf 59929625468997)) (node (lf 1135039063399416036) (lf 8707854071681992327180) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3457359))) (node (node (node (lf 1220741) (lf 1116999920173121560) (lf 1220741) (lf 1220741)) (node (lf 32438747504683) (lf 95662612267052) (lf 32438747504683) (lf 32438747504683)) (node (lf 53332287348761) (lf 122608700391480) (lf 53332287348761) (lf 53332287348761)) (node (lf 16712130743) (lf 9002893911361545863218) (lf 16712130743) (lf 16712130743))) (node (node (lf 42332338626565) (lf 702645109854011416) (lf 42332338626565) (lf 42332338626565)) (node (lf 1107986125593821334) (lf 9150666023434607001652) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1827035) (lf 1062964968028889170) (lf 1827035) (lf 1827035)) (node (lf 2056431) (lf 1099005860212703320) (lf 2056431) (lf 2056431))) (node (node (lf 86321931657363) (lf 1008889885857775640) (lf 86321931657363) (lf 86321931657363)) (node (lf 8486466154191170060422) (lf 9150666042126304673878) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 66528037642281) (lf 8560199052099731406856) (lf 66528037642281) (lf 66528037642281)) (lf 3522857)) (node (node (lf 51129237020685) (lf 8043744272225569259548) (lf 51129237020685) (lf 51129237020685)) (node (lf 15101190345) (lf 1044957718492545036) (lf 15101190345) (lf 15101190345)) (node (lf 16040943791) (lf 8560090972305744085012) (lf 16040943791) (lf 16040943791)) (lf 3359067))) (node (node (node (lf 11208351879) (lf 1117015860944044067) (lf 11208351879) (lf 11208351879)) (node (lf 61026049777679) (lf 1008916274136809516) (lf 61026049777679) (lf 61026049777679)) (node (lf 67626206978123) (lf 891820484734795844) (lf 67626206978123) (lf 67626206978123)) (node (lf 113643749955258445950943320) (lf 1062947375842787378) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 3154255887) (lf 981868287690604568) (lf 3154255887) (lf 3154255887)) (node (lf 16845856947) (lf 1008916274136842312) (lf 16845856947) (lf 16845856947)) (node (lf 942187) (lf 1062977062656868447) (lf 942187) (lf 942187)) (lf 3252619)) (node (node (lf 10268893331) (lf 8855446045267516456984) (lf 10268893331) (lf 10268893331)) (node (lf 110514274869385) (lf 122610311200831) (lf 110514274869385) (lf 110514274869385)) (node (lf 1117024664621465800) (lf 747674507715854348) (lf 1117024664621465800) (lf 1117024664621465800)) (lf 3473719)) (node (node (lf 270359) (lf 131948911886376) (lf 270359) (lf 270359)) (node (lf 63228026216531) (lf 81370236518420) (lf 63228026216531) (lf 63228026216531)) (node (lf 16175177961) (lf 8560199058696801173524) (lf 16175177961) (lf 16175177961)) (lf 3539297)))) (node (node (node (node (lf 155655) (lf 3482023) (lf 155655) (lf 155655)) (node (lf 6509830169) (lf 927851479636181032) (lf 6509830169) (lf 6509830169)) (node (lf 16443482309) (lf 1044957720237375526) (lf 16443482309) (lf 16443482309)) (node (lf 16309182643) (lf 1044926379995103270) (lf 16309182643) (lf 16309182643))) (node (node (lf 684626317392527492) (lf 1008885487810969616) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 1089971177462849682) (lf 1135030259721961516) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 68725987057755) (lf 108858027212870) (lf 68725987057755) (lf 68725987057755)) (node (lf 9298289549712696230074) (lf 1099005860212703288) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1187981) (lf 6715425574329711493144) (lf 1187981) (lf 1187981)) (node (lf 1614019) (lf 1135020364117164108) (lf 1614019) (lf 1614019)) (node (lf 15638241477) (lf 747672310840082440) (lf 15638241477) (lf 15638241477)) (lf 3522833)) (node (node (lf 84626873552489231146975240) (lf 981870486713892892) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 129207314768011) (lf 1004423672310235144) (lf 129207314768011) (lf 129207314768011)) (node (lf 68726792478797) (lf 8560172032700990390284) (lf 68726792478797) (lf 68726792478797)) (lf 3293511))) (node (node (node (lf 1409359877) (lf 3375485) (lf 1409359877) (lf 1409359877)) (node (lf 100617059360903) (lf 1008923970718318632) (lf 100617059360903) (lf 100617059360903)) (node (lf 103367511432038939215052822) (lf 1099000916034355242) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 136905641205941) (lf 9003056036550084984874) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 11476770955) (lf 1116971880478769168) (lf 11476770955) (lf 11476770955)) (node (lf 16443154581) (lf 1008905279020564532) (lf 16443154581) (lf 16443154581)) (node (lf 139103053766813) (lf 1044946171204460618) (lf 139103053766813) (lf 139103053766813)) (node (lf 16980484317) (lf 8560199086184591867974) (lf 16980484317) (lf 16980484317))) (node (node (lf 14161240211) (lf 8855274908481676066840) (lf 14161240211) (lf 14161240211)) (node (lf 47834057990151) (lf 8043744299713359953998) (lf 47834057990151) (lf 47834057990151)) (node (lf 15638257863) (lf 891787497708126216) (lf 15638257863) (lf 15638257863)) (lf 3522845)) (node (node (lf 10537361555) (lf 9298059818845317169180) (lf 10537361555) (lf 10537361555)) (node (lf 12249124504285601153036) (lf 1004410478438940684) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 138554573168868) (lf 747678907909849108) (lf 138554573168868) (lf 138554573168868)) (lf 3195219))) (node (node (node (lf 1006706695) (lf 5100601379) (lf 1006706695) (lf 1006706695)) (node (lf 102816082649227) (lf 98961147199532) (lf 102816082649227) (lf 102816082649227)) (node (lf 66526963769417) (lf 122609103093816) (lf 66526963769417) (lf 66526963769417)) (node (lf 16577781943) (lf 8560181060790966075442) (lf 16577781943) (lf 16577781943))) (node (node (lf 42334217805837) (lf 8855139800492854706200) (lf 42334217805837) (lf 42334217805837)) (node (lf 31339772715033) (lf 1008906378532192310) (lf 31339772715033) (lf 31339772715033)) (node (lf 70925010313305) (lf 122610311200856) (lf 70925010313305) (lf 70925010313305)) (lf 1958111)) (node (node (lf 10537345173) (lf 7896134288639582126104) (lf 10537345173) (lf 10537345173)) (node (lf 57729259987013) (lf 9298276025712291807322) (lf 57729259987013) (lf 57729259987013)) (node (lf 108807456308923179341512744) (lf 1098953083654438920) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3326251)) (node (node (lf 10478164982626875817996) (lf 9150566931048665137180) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 15101190289) (lf 1099000914021089292) (lf 15101190289) (lf 15101190289)) (node (lf 8855513644349823500462) (lf 909808493555810324) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3490139))) (node (node (node (lf 13356032135) (lf 6641512492847125954576) (lf 13356032135) (lf 13356032135)) (node (lf 11745452175) (lf 113254932774956) (lf 11745452175) (lf 11745452175)) (node (lf 104576584825608357357961290) (lf 945863680263340100) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 136905775554793) (lf 909834881834975288) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 5301985295) (lf 1134990677302902808) (lf 5301985295) (lf 5301985295)) (node (lf 1126002723126591642) (lf 7896134315027861192776) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1925349) (lf 1099008059235991647) (lf 1925349) (lf 1925349)) (lf 3350935)) (node (node (lf 12282159251) (lf 9298239960631389061144) (lf 12282159251) (lf 12282159251)) (node (lf 15638012101) (lf 666607518017028104) (lf 15638012101) (lf 15638012101)) (node (lf 7315742795) (lf 8560036924712169029644) (lf 7315742795) (lf 7315742795)) (lf 3391803)) (node (node (lf 221207) (lf 1116988373152940072) (lf 221207) (lf 221207)) (node (lf 12470512453668972421186) (lf 1044916484390510612) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 1990771) (lf 1062930883168370708) (lf 1990771) (lf 1990771)) (lf 3309923)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3195253) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 417827) (lf 1080973869248479272) (lf 417827) (lf 417827)) (node (lf 134155184259268) (lf 93462716678186) (lf 134155184259268) (lf 134155184259268)) (node (lf 68727597867061) (lf 801734195918815274) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 900803498022609030) (lf 900799095143497744) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 64324987412501) (lf 8043681231726390607918) (lf 64324987412501) (lf 64324987412501)) (node (lf 68725718605853) (lf 1044943972181205062) (lf 68725718605853) (lf 68725718605853)) (node (lf 68727329366109) (lf 909834882774548548) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1812111379) (lf 8043591147639215128600) (lf 1812111379) (lf 1812111379)) (node (lf 1613893) (lf 1117010363385823308) (lf 1613893) (lf 1613893)) (node (lf 1941733) (lf 765686709349597192) (lf 1941733) (lf 1941733)) (lf 3277077)) (node (node (lf 84122707067016) (lf 1134992876326191132) (lf 84122707067016) (lf 84122707067016)) (node (lf 1053962173196812426) (lf 1098953083654496264) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 62129722466349) (lf 909804096448970764) (lf 62129722466349) (lf 62129722466349)) (lf 3162443))) (node (node (node (lf 4630683653) (lf 3539325) (lf 4630683653) (lf 4630683653)) (node (lf 126456052375686) (lf 1117012562409111592) (lf 126456052375686) (lf 126456052375686)) (node (lf 135804116066455) (lf 1004410480989077554) (lf 135804116066455) (lf 135804116066455)) (node (lf 9298276040563618513076) (lf 1044932977064607794) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 11476885643) (lf 9150548910053085855760) (lf 11476885643) (lf 11476885643)) (node (lf 93696104730989123407757334) (lf 8265069185507607035956) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 16980353181) (lf 1098989367538212938) (lf 16980353181) (lf 16980353181)) (node (lf 1056879) (lf 1044946171204403274) (lf 1056879) (lf 1056879))) (node (node (lf 29138736029715) (lf 8043681219631762702360) (lf 29138736029715) (lf 29138736029715)) (node (lf 98531217821732469624815622) (lf 9150593980134220103758) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16577781959) (lf 1062924286098341896) (lf 16577781959) (lf 16577781959)) (lf 3473695)) (node (node (lf 14698111123) (lf 1008892084881031196) (lf 14698111123) (lf 14698111123)) (node (lf 12322920488879339945998) (lf 1004413776973873164) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 7584211023) (lf 9002776801278559600660) (lf 7584211023) (lf 7584211023)) (lf 3342675))) (node (node (node (lf 4764852231) (lf 123151745384483) (lf 4764852231) (lf 4764852231)) (node (lf 128654538793098) (lf 963870381587218476) (lf 128654538793098) (lf 128654538793098)) (node (lf 12691900407449987498056) (lf 14965997624) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 66528440393833) (lf 8117477217419641045042) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 81000834017453136196747268) (lf 783709901133512728) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 66524279119913) (lf 9150666024534118629430) (lf 66524279119913) (lf 66524279119913)) (node (lf 106390194929471084095537184) (lf 129757338239064) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (lf 8658067553)) (node (node (lf 10537312389) (lf 8043744270026546003992) (lf 10537312389) (lf 10537312389)) (node (lf 57729259986953) (lf 9298276037806919712880) (lf 57729259986953) (lf 57729259986953)) (node (lf 136904835915977) (lf 666609714423037964) (lf 136904835915977) (lf 136904835915977)) (lf 3162419)) (node (node (lf 121506572230797) (lf 100059182366760) (lf 121506572230797) (lf 121506572230797)) (node (lf 16175079569) (lf 122605479067668) (lf 16175079569) (lf 16175079569)) (node (lf 13577380161132323242088) (lf 1044916484390191124) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3277149))) (node (node (node (lf 22541666230281) (lf 8043465042451602014224) (lf 22541666230281) (lf 22541666230281)) (node (lf 96218744414351) (lf 131948912148524) (lf 96218744414351) (lf 96218744414351)) (node (lf 121510733439179) (lf 990899676537126980) (lf 121510733439179) (lf 121510733439179)) (node (lf 16712122600) (lf 108857557303352) (lf 16712122600) (lf 16712122600))) (node (node (lf 7600842263877932630150) (lf 900803493190008856) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1482909) (lf 8265105225299742343240) (lf 1482909) (lf 1482909)) (node (lf 1990887) (lf 630578718380752904) (lf 1990887) (lf 1990887)) (lf 3211529)) (node (node (lf 14429905047) (lf 85767007567900) (lf 14429905047) (lf 14429905047)) (node (lf 1663051) (lf 122604673761288) (lf 1663051) (lf 1663051)) (node (lf 16040960235) (lf 8707664920497642422284) (lf 16040960235) (lf 16040960235)) (lf 3350935)) (node (node (lf 86441664369572614215221262) (lf 98961147199528) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 14698602707) (lf 1099000914557960212) (lf 14698602707) (lf 14698602707)) (node (lf 7852679219) (lf 9003074038853966594068) (lf 7852679219) (lf 7852679219)) (lf 3260777)))) (node (node (node (node (lf 1597573) (lf 3375481) (lf 1597573) (lf 1597573)) (node (lf 1867908) (lf 119852807847976) (lf 1867908) (lf 1867908)) (node (lf 1098999269451923604) (lf 1004418177033715754) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 13724936101522781798452) (lf 1044928579018096682) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 2885787659) (lf 9150395787665754980368) (lf 2885787659) (lf 2885787659)) (node (lf 11363716797751741530132) (lf 9150422829054728552500) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 68725718491165) (lf 1098987168514957382) (lf 68725718491165) (lf 68725718491165)) (node (lf 14020102025498824900700) (lf 9002920942854914785348) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 5570453523) (lf 9297969744653746339864) (lf 5570453523) (lf 5570453523)) (node (lf 11953940559313576148996) (lf 1117012562409111628) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1892455) (lf 7305712368694143107080) (lf 1892455) (lf 1892455)) (lf 3408153)) (node (node (lf 10268885128) (lf 9150395794262824747036) (lf 10268885128) (lf 10268885128)) (node (lf 42336231399437) (lf 747674510333100044) (lf 42336231399437) (lf 42336231399437)) (node (lf 110016824868412175078228012) (lf 9002920912068589207564) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (lf 3391821))) (node (node (node (lf 13221568645) (lf 3441023) (lf 13221568645) (lf 13221568645)) (node (lf 57727112241161) (lf 1135030259721961512) (lf 57727112241161) (lf 57727112241161)) (node (lf 1108007568553853078) (lf 1044957721042681906) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 7986667575) (lf 7748515314347014651954) (lf 7986667575) (lf 7986667575))) (node (node (lf 1155085) (lf 9298140877041540218896) (lf 1155085) (lf 1155085)) (node (lf 100617260679318) (lf 8265123228703135580212) (lf 100617260679318) (lf 100617260679318)) (node (lf 778331) (lf 990907373118521426) (lf 778331) (lf 778331)) (node (lf 974959) (lf 8707908148962381332554) (lf 974959) (lf 974959))) (node (node (lf 10182836931263069331474) (lf 9298059816646293913624) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 118210990497927) (lf 9298140915524447191126) (lf 118210990497927) (lf 118210990497927)) (node (lf 66528037642343) (lf 8707745983091911983112) (lf 66528037642343) (lf 66528037642343)) (lf 3309863)) (node (node (lf 8043618171440365453450) (lf 7896134290838605381660) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 13893197967) (lf 122604942458892) (lf 13893197967) (lf 13893197967)) (node (lf 16175194347) (lf 7453286327881157722132) (lf 16175194347) (lf 16175194347)) (lf 3178841))) (node (node (node (lf 9597689991) (lf 138551552344140) (lf 9597689991) (lf 9597689991)) (node (lf 164933992292364) (lf 1116994970222805036) (lf 164933992292364) (lf 164933992292364)) (node (lf 12691900407449987383320) (lf 129749620351032) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 66528306077753) (lf 8117513246216660074546) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 85771571798154) (lf 900803493189976088) (lf 85771571798154) (lf 85771571798154)) (node (lf 11585104751532957909018) (lf 1116994970222952506) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 843877) (lf 1044957723861254236) (lf 843877) (lf 843877)) (lf 3162371)) (node (node (lf 1237015) (lf 9298122867041077215256) (lf 1237015) (lf 1237015)) (node (lf 57730333745161) (lf 14965792824) (lf 57730333745161) (lf 57730333745161)) (node (lf 9150666052579048063176) (lf 8559955859918876213260) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3424565)) (node (node (lf 14832345237) (lf 113254932512808) (lf 14832345237) (lf 14832345237)) (node (lf 131956429406352) (lf 1004411578487455764) (lf 131956429406352) (lf 131956429406352)) (node (lf 1657395039200723048) (lf 882786896731209748) (lf 1657395039200723048) (lf 1657395039200723048)) (lf 3440993))) (node (node (node (lf 79791760533807327459983364) (lf 702640709660016656) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1974417) (lf 1008919572671741996) (lf 1974417) (lf 1974417)) (node (lf 121510733373595) (lf 1062957271447494724) (lf 121510733373595) (lf 121510733373595)) (node (lf 8389615675) (lf 115454627168312) (lf 8389615675) (lf 8389615675))) (node (node (lf 10035172900632860393480) (lf 981868287690637336) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 138550948823196) (lf 9150593976835685220424) (lf 138550948823196) (lf 138550948823196)) (node (lf 7315726437) (lf 630578720528236552) (lf 7315726437) (lf 7315726437)) (lf 3178765)) (node (node (lf 48929945346069) (lf 783712100156801052) (lf 48929945346069) (lf 48929945346069)) (node (lf 50033081278475) (lf 1004411577682149384) (lf 50033081278475) (lf 50033081278475)) (node (lf 16040943819) (lf 76971719983116) (lf 16040943819) (lf 16040943819)) (lf 3227973)) (node (node (lf 1237135) (lf 1116991671687872552) (lf 1237135) (lf 1237135)) (node (lf 14698569875) (lf 882796792805621798) (lf 14698569875) (lf 14698569875)) (node (lf 16577896691) (lf 7231925408891845099558) (lf 16577896691) (lf 16577896691)) (lf 3260781))))) (node (node (node (node (node (lf 286725) (lf 3408241) (lf 286725) (lf 286725)) (node (lf 2214830097) (lf 1008908577555300392) (lf 2214830097) (lf 2214830097)) (node (lf 16443400389) (lf 122606687289382) (lf 16443400389) (lf 16443400389)) (node (lf 16577880243) (lf 1044926379994841126) (lf 16577880243) (lf 16577880243))) (node (node (lf 110511187370119) (lf 810727101253877776) (lf 110511187370119) (lf 110511187370119)) (node (lf 92487031301390908245950482) (lf 1135026961187029036) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 9224371956382669815962) (lf 1004413780866187334) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16980599003) (lf 134148203937848) (lf 16980599003) (lf 16980599003))) (node (node (lf 1187983) (lf 6641611576436974796824) (lf 1187983) (lf 1187983)) (node (lf 581699) (lf 981897974504865868) (lf 581699) (lf 581699)) (node (lf 7852564549) (lf 666607517547266056) (lf 7852564549) (lf 7852564549)) (lf 3440913)) (node (node (lf 48932092846101) (lf 85767007600668) (lf 48932092846101) (lf 48932092846101)) (node (lf 99740291233317385788735498) (lf 74773166751752) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 9224444023324234301610) (lf 7453367388276404027404) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3211591))) (node (node (node (lf 873778601320824964) (lf 3539321) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 56628540137479) (lf 1008919572671741992) (lf 56628540137479) (lf 56628540137479)) (node (lf 48934106488855) (lf 1044957720505810986) (lf 48934106488855) (lf 48934106488855)) (node (lf 16980582645) (lf 8560172049193664806954) (lf 16980582645) (lf 16980582645))) (node (node (lf 5033517067) (lf 963849490866470928) (lf 5033517067) (lf 5033517067)) (node (lf 134702322573461) (lf 9150485879449511854132) (lf 134702322573461) (lf 134702322573461)) (node (lf 123709890977949) (lf 122609103208522) (lf 123709890977949) (lf 123709890977949)) (node (lf 139104664527069) (lf 8707908145663846449220) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 14161191059) (lf 9150404799263056248856) (lf 14161191059) (lf 14161191059)) (node (lf 47834058006599) (lf 1117024657037197388) (lf 47834058006599) (lf 47834058006599)) (node (lf 6912794663) (lf 8560090965708674318344) (lf 6912794663) (lf 6912794663)) (lf 3440925)) (node (node (lf 6107144219) (lf 8043681221830785957916) (lf 6107144219) (lf 6107144219)) (node (lf 51132458639373) (lf 76972189745164) (lf 51132458639373) (lf 51132458639373)) (node (lf 131957302051044) (lf 8707908114877520871436) (lf 131957302051044) (lf 131957302051044)) (lf 3490127))) (node (node (node (lf 13221666949) (lf 85764860043292) (lf 13221666949) (lf 13221666949)) (node (lf 58827831877675) (lf 1116988373152940076) (lf 58827831877675) (lf 58827831877675)) (node (lf 66526426882121) (lf 108858027065400) (lf 66526426882121) (lf 66526426882121)) (node (lf 16577880279) (lf 7748524321546269409330) (lf 16577880279) (lf 16577880279))) (node (node (lf 24740957921293) (lf 7895909108658213191704) (lf 24740957921293) (lf 24740957921293)) (node (lf 31339772813353) (lf 9298276004821570879540) (lf 31339772813353) (lf 31339772813353)) (node (lf 1827031) (lf 1062972121699680338) (lf 1827031) (lf 1827031)) (node (lf 2056415) (lf 1099008059235991640) (lf 2056415) (lf 2056415))) (node (node (lf 99516071190675) (lf 1080947480969445400) (lf 99516071190675) (lf 99516071190675)) (node (lf 8486466157489704943750) (lf 8855446081551400173658) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 62129453998121) (lf 8707773004689676255240) (lf 62129453998121) (lf 62129453998121)) (lf 3162411)) (node (node (lf 10477894764999764770828) (lf 8265105201110486532124) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 16174932169) (lf 1062926485121916940) (lf 16174932169) (lf 16174932169)) (node (lf 16040911055) (lf 9002812830075578630164) (lf 16040911055) (lf 16040911055)) (lf 3391835))) (node (node (node (lf 13355835527) (lf 1135043453861691459) (lf 13355835527) (lf 13355835527)) (node (lf 11142328850567594852366) (lf 1080973869248479276) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 51133398212635) (lf 1004411581708681284) (lf 51133398212635) (lf 51133398212635)) (node (lf 113643749955258445950943288) (lf 1098976173398622258) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 5301739535) (lf 1008889885857480728) (lf 5301739535) (lf 5301739535)) (node (lf 12550758555) (lf 1080973869248512072) (lf 12550758555) (lf 12550758555)) (node (lf 942115) (lf 1062977070374420584) (lf 942115) (lf 942115)) (lf 3285391)) (node (node (lf 10268893319) (lf 9150593950447406153752) (lf 10268893319) (lf 10268893319)) (node (lf 15638012103) (lf 127558314950719) (lf 15638012103) (lf 15638012103)) (node (lf 1117024664621449416) (lf 7231871351402665394188) (lf 1117024664621449416) (lf 1117024664621449416)) (lf 3506487)) (node (node (lf 270351) (lf 136347495268392) (lf 270351) (lf 270351)) (node (lf 50033618214931) (lf 122605479329812) (lf 50033618214931) (lf 50033618214931)) (node (lf 16175177961) (lf 8707773011286746021908) (lf 16175177961) (lf 16175177961)) (lf 3162467)))) (node (node (node (node (lf 286727) (lf 3506545) (lf 286727) (lf 286727)) (node (lf 6509830161) (lf 963880277192015912) (lf 6509830161) (lf 6509830161)) (node (lf 14832672917) (lf 1062972118746890278) (lf 14832672917) (lf 14832672917)) (node (lf 2007157) (lf 1062940778773020710) (lf 2007157) (lf 2007157))) (node (node (lf 7379382255801213173892) (lf 1080943082922639376) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1089973376486105234) (lf 1117024657037197356) (lf 1089973376486105234) (lf 1089973376486105234)) (node (lf 53332555816989) (lf 122608834773062) (lf 53332555816989) (lf 53332555816989)) (node (lf 2072701) (lf 1099008059235991608) (lf 2072701) (lf 2072701))) (node (node (lf 1187977) (lf 7379508360984463310872) (lf 1187977) (lf 1187977)) (node (lf 1630403) (lf 981902372551442508) (lf 1630403) (lf 1630403)) (node (lf 1908965) (lf 765686707202113544) (lf 1908965) (lf 1908965)) (lf 3424531)) (node (node (lf 84628054252200188107210772) (lf 1008892084880769052) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 1053962173398212802) (lf 1044909887320743944) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 68727060930661) (lf 8707745985290935238668) (lf 68727060930661) (lf 68727060930661)) (lf 3342663))) (node (node (node (lf 4630585349) (lf 3391869) (lf 4630585349) (lf 4630585349)) (node (lf 100067236438150) (lf 1080981565829988392) (lf 100067236438150) (lf 100067236438150)) (node (lf 135804116164807) (lf 122607492333618) (lf 135804116164807) (lf 135804116164807)) (node (lf 16712114357) (lf 882803388063350834) (lf 16712114357) (lf 16712114357))) (node (node (lf 13624254603) (lf 8265069165716397735952) (lf 13624254603) (lf 13624254603)) (node (lf 1499191) (lf 1116991671688069172) (lf 1499191) (lf 1499191)) (node (lf 16980386013) (lf 1044957722653294666) (lf 16980386013) (lf 16980386013)) (node (lf 1139548161054703836) (lf 1044943972181147718) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 14161436819) (lf 900803493458673688) (lf 14161436819) (lf 14161436819)) (node (lf 98531217821735768226848834) (lf 8265105228598277226574) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 15638257831) (lf 909801896486043656) (lf 15638257831) (lf 15638257831)) (lf 3359007)) (node (node (lf 10537361547) (lf 927827290380402716) (lf 10537361547) (lf 10537361547)) (node (lf 1695823) (lf 891789698409218060) (lf 1695823) (lf 1695823)) (node (lf 1957999) (lf 9002758786880050085908) (lf 1957999) (lf 1957999)) (lf 3227987))) (node (node (node (lf 2617319431) (lf 98961147199523) (lf 2617319431) (lf 2617319431)) (node (lf 129204361715851) (lf 1008905279020367916) (lf 129204361715851) (lf 129204361715851)) (node (lf 53332287234073) (lf 122609640030264) (lf 53332287234073) (lf 53332287234073)) (node (lf 16577650871) (lf 9002902918560800620594) (lf 16577650871) (lf 16577650871))) (node (node (lf 80999653353768227677749252) (lf 9150287705672744402968) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 66524279136297) (lf 1116992771199696950) (lf 66524279136297) (lf 66524279136297)) (node (lf 53332555800609) (lf 127550328922200) (lf 53332555800609) (lf 53332555800609)) (lf 137455464202462)) (node (node (lf 99516071190661) (lf 8265069170114444247064) (lf 99516071190661) (lf 99516071190661)) (node (lf 40136939708425) (lf 9150666047623862812768) (lf 40136939708425) (lf 40136939708425)) (node (lf 108807751456828358694338600) (lf 8707908112678497615880) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3391789)) (node (node (lf 10478164980977407000588) (lf 9298275991627431346204) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 16175079625) (lf 1004393986301149204) (lf 16175079625) (lf 16175079625)) (node (lf 1974385) (lf 945837291111645204) (lf 1974385) (lf 1974385)) (lf 3539291))) (node (node (node (lf 1122313) (lf 7379382255796850196496) (lf 1122313) (lf 1122313)) (node (lf 16040452267) (lf 117653516156972) (lf 16040452267) (lf 16040452267)) (node (lf 104575551798932480008470554) (lf 1004418178778546244) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 136905708437736) (lf 107758045659192) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 11745222795) (lf 810731499300421656) (lf 11745222795) (lf 11745222795)) (node (lf 1532085) (lf 8043708267617806041160) (lf 1532085) (lf 1532085)) (node (lf 1990885) (lf 1099008066416705644) (lf 1990885) (lf 1990885)) (lf 3383707)) (node (node (lf 14429642899) (lf 9298275989428408090648) (lf 14429642899) (lf 14429642899)) (node (lf 13490495625) (lf 1004384089891045384) (lf 13490495625) (lf 13490495625)) (node (lf 7315742763) (lf 8707610877302113878028) (lf 7315742763) (lf 7315742763)) (lf 3440955)) (node (node (lf 221199) (lf 819754091852234792) (lf 221199) (lf 221199)) (node (lf 12470404365078690807826) (lf 1044957719029415956) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 7986913395) (lf 1098959680724205588) (lf 7986913395) (lf 7986913395)) (lf 3342691)))) (node (node (node (node (lf 1106053) (lf 3277173) (lf 1106053) (lf 1106053)) (node (lf 15369412741) (lf 1117002666804314152) (lf 15369412741) (lf 15369412741)) (node (lf 120960373522580) (lf 882798991828877354) (lf 120960373522580) (lf 120960373522580)) (node (lf 13724936103172250681444) (lf 7231925411090868355114) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 900803498022609028) (lf 79169937834000) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 64325255864341) (lf 9150485876150976970798) (lf 64325255864341) (lf 64325255864341)) (node (lf 68725987057741) (lf 1044957722384859206) (lf 68725987057741) (lf 68725987057741)) (node (lf 14020102025499227619420) (lf 8117477227315245695044) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 3422724115) (lf 8264952076524132401176) (lf 3422724115) (lf 3422724115)) (node (lf 11953940561512800755778) (lf 1135024762163740748) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 16443547845) (lf 8560054936911655288840) (lf 16443547845) (lf 16443547845)) (lf 3293461)) (node (node (lf 84122707067016) (lf 783712102170083356) (lf 84122707067016) (lf 84122707067016)) (node (lf 8634058124478159274122) (lf 1099000913752653832) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 68726792233005) (lf 8117477196528920117260) (lf 68726792233005) (lf 68726792233005)) (lf 3195211))) (node (node (node (lf 9463472261) (lf 3359103) (lf 9463472261) (lf 9463472261)) (node (lf 1035927981531652230) (lf 1135026961187029032) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1108007568553951430) (lf 1004411580500721714) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 8121147507) (lf 1062947375842525234) (lf 8121147507) (lf 8121147507))) (node (node (lf 13624369291) (lf 8265123208911926280208) (lf 13624369291) (lf 13624369291)) (node (lf 100617327796375) (lf 9150512901047276126260) (lf 100617327796375) (lf 100617327796375)) (node (lf 1135030266232520860) (lf 1099000918181838922) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 1056863) (lf 1062960569982320714) (lf 1056863) (lf 1056863))) (node (node (lf 29139004465171) (lf 8265042148516679974936) (lf 29139004465171) (lf 29139004465171)) (node (lf 98531217821735768159698950) (lf 8265123247394833252438) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16577781927) (lf 1098953083654176776) (lf 16577781927) (lf 16577781927)) (lf 3490079)) (node (node (lf 12550627467) (lf 1080949679992700956) (lf 12550627467) (lf 12550627467)) (node (lf 12322920488879339913230) (lf 945832893937762316) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 7584210991) (lf 801722101290909716) (lf 7584210991) (lf 7584210991)) (lf 3359063))) (node (node (node (lf 4764917767) (lf 136347495530531) (lf 4764917767) (lf 4764917767)) (node (lf 128655344099466) (lf 1008906378532012076) (lf 128655344099466) (lf 128655344099466)) (node (lf 12691792317210438467608) (lf 120952655151160) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 66528440295513) (lf 8560199075189475590194) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 702640716170477700) (lf 810731499300388888) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 66524279119897) (lf 8265042167208377647162) (lf 66524279119897) (lf 66524279119897)) (node (lf 12987084341976450695200) (lf 134148203995224) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 8658034801)) (node (node (lf 12147990677) (lf 8265105198911463276568) (lf 12147990677) (lf 12147990677)) (node (lf 57730333745221) (lf 122604942254092) (lf 57730333745221) (lf 57730333745221)) (node (lf 136905372803301) (lf 7231790286609372577804) (lf 136905372803301) (lf 136905372803301)) (lf 3309875)) (node (node (lf 14832345243) (lf 102258474057768) (lf 14832345243) (lf 14832345243)) (node (lf 131956429406408) (lf 882786897200971796) (lf 131956429406408) (lf 131956429406408)) (node (lf 13577380161132323242088) (lf 1062930883168108564) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3318163))) (node (node (node (lf 40133852274697) (lf 8264825971336519286800) (lf 40133852274697) (lf 40133852274697)) (node (lf 1071952929991475342) (lf 136347495530540) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 138003542139091) (lf 1004423676336767044) (lf 138003542139091) (lf 138003542139091)) (node (lf 16712106216) (lf 1062958370958917688) (lf 16712106216) (lf 16712106216))) (node (node (lf 1187857) (lf 83567984345112) (lf 1187857) (lf 1187857)) (node (lf 2072757) (lf 9150548940839411433544) (lf 2072757) (lf 2072757)) (node (lf 1990891) (lf 7231754255613330292744) (lf 1990891) (lf 1990891)) (lf 3227913)) (node (node (lf 7896026202252887867526) (lf 963856087935942684) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 50033081294923) (lf 882780300131205128) (lf 50033081294923) (lf 50033081294923)) (node (lf 16846266603) (lf 882782497342423052) (lf 16846266603) (lf 16846266603)) (lf 3547567)) (node (node (lf 1269911) (lf 927840484519739432) (lf 1269911) (lf 1269911)) (node (lf 16309215443) (lf 1004396186532397094) (lf 16309215443) (lf 16309215443)) (node (lf 7986896979) (lf 765703199876530214) (lf 7986896979) (lf 7986896979)) (lf 3309929)))) (node (node (node (node (lf 1138823) (lf 3424633) (lf 1138823) (lf 1138823)) (node (lf 15302295684) (lf 123151745384488) (lf 15302295684) (lf 15302295684)) (node (lf 134155184144532) (lf 93464864423978) (lf 134155184144532) (lf 134155184144532)) (node (lf 13724936103172250566708) (lf 1062942977796014122) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 5033271307) (lf 900799095412162576) (lf 5033271307) (lf 5033271307)) (node (lf 1482931) (lf 900818886621462580) (lf 1482931) (lf 1482931)) (node (lf 12839492374438441861196) (lf 1099000917913403462) (lf 12839492374438441861196) (lf 12839492374438441861196)) (node (lf 16980599029) (lf 1044942872669519940) (lf 16980599029) (lf 16980599029))) (node (node (lf 82814444134824463330082835) (lf 7379517368183718068248) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 11953940561512599404548) (lf 1135026961187029068) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 7449944167) (lf 7453286321284087955464) (lf 7449944167) (lf 7449944167)) (lf 3424537)) (node (node (lf 10268868744) (lf 819740899189112860) (lf 10268868744) (lf 10268868744)) (node (lf 59929625469003) (lf 1004393985764278284) (lf 59929625469003) (lf 59929625469003)) (node (lf 139104396091627) (lf 8560235083095773691916) (lf 139104396091627) (lf 139104396091627)) (lf 3490125))) (node (node (node (lf 10000375941) (lf 3506559) (lf 10000375941) (lf 10000375941)) (node (lf 57728185999369) (lf 1117024657037197352) (lf 57728185999369) (lf 57728185999369)) (node (lf 9076798001593970114710) (lf 1062972119552196658) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16712130803) (lf 882803389405626418) (lf 16712130803) (lf 16712130803))) (node (node (lf 15944059559947) (lf 9150593946049359642640) (lf 15944059559947) (lf 15944059559947)) (node (lf 135252212596902) (lf 9150566944242804670516) (lf 135252212596902) (lf 135252212596902)) (node (lf 778327) (lf 1004423677276291154) (lf 778327) (lf 778327)) (node (lf 909407) (lf 9003056054142271029322) (lf 909407) (lf 909407))) (node (node (lf 10182836929063844724740) (lf 927825091357147160) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 8486466157489772093634) (lf 8855446079352376918102) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 62129454243881) (lf 891787498916200456) (lf 62129454243881) (lf 62129454243881)) (lf 3326247)) (node (node (lf 1286173) (lf 8043708243428550230044) (lf 1286173) (lf 1286173)) (node (lf 16040714439) (lf 990868890211549196) (lf 16040714439) (lf 16040714439)) (node (lf 16175194343) (lf 7748434233061047418900) (lf 16175194343) (lf 16175194343)) (lf 3211609))) (node (node (node (lf 10134560903) (lf 1117010363385823267) (lf 10134560903) (lf 10134560903)) (node (lf 1433647) (lf 109956263641132) (lf 1433647) (lf 1433647)) (node (lf 1794139) (lf 129757338239032) (lf 1794139) (lf 1794139)) (node (lf 66528305946681) (lf 8560235103986494619698) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 85771370446980) (lf 83567984312344) (lf 85771370446980) (lf 85771370446980)) (node (lf 11585104751532957843482) (lf 9150566947541339553850) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 942181) (lf 1062970465587028060) (lf 942181) (lf 942181)) (lf 3187075)) (node (node (lf 3691192343) (lf 8265123213309972791320) (lf 3691192343) (lf 3691192343)) (node (lf 12101532535098123534344) (lf 122608700391487) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 1117024664621465828) (lf 8707529812508821061644) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3359031)) (node (node (lf 14832345229) (lf 117653515894824) (lf 14832345229) (lf 14832345229)) (node (lf 1080987069697294480) (lf 909808494965243924) (lf 1080987069697294480) (lf 1080987069697294480)) (node (lf 1657395039200706664) (lf 8707745989688981749780) (lf 1657395039200706664) (lf 1657395039200706664)) (lf 3473761))) (node (node (node (lf 79791760605864921497911300) (lf 7379400270195359711248) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 16107552912) (lf 1117005965339246636) (lf 16107552912) (lf 16107552912)) (node (lf 120410684874907) (lf 1062972120760156228) (lf 120410684874907) (lf 120410684874907)) (node (lf 8255332443) (lf 1062964968028782648) (lf 8255332443) (lf 8255332443))) (node (node (lf 1224988445433233416) (lf 1008889885857513496) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 516155) (lf 9298167929425630068808) (lf 516155) (lf 516155)) (node (lf 7852597349) (lf 8559919828922833928200) (lf 7852597349) (lf 7852597349)) (lf 3244301)) (node (node (lf 18143619751945) (lf 810733698323677212) (lf 18143619751945) (lf 18143619751945)) (node (lf 99740291233317385855918146) (lf 909801897895477256) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 16040943787) (lf 1044912086343680012) (lf 16040943787) (lf 16040943787)) (lf 3260741)) (node (node (lf 1826967) (lf 1135006070465789992) (lf 1826967) (lf 1826967)) (node (lf 8929206034056095482002) (lf 1004410480183771174) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16846332147) (lf 801731999043043366) (lf 16846332147) (lf 16846332147)) (lf 3309933))))))
set_option maxRecDepth 524288 in
private def p28082 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x13ec18d87790dbe1e5410b809907060ebc00f80190efe1b9c40b877d0dca1fec3f385191d0e14ec27884eb18a2314c2cc85d30ba20ae432a85450a7a21347a68a0b043228942f885f306e63cb43608e7d068e107c41b8431096a12bc377819b12ea287c3ec88df040a136215cc21709f6009469887850e8e39e4184851b1cde0d6c28a8e8507360c6c00c877f0dce205c28c8e8704320a4430f4217804a34c428d8e6f06b61e143a38e79061213ec28a8e8507360c6c3be86e50ff61dec37187f30ef21b7c3f3856d0a76146433b8e8709e213bc2758c550aa208f4702853f0c2216642a2885715d22cac7a683730bea3d2c0368ed31c62009c10b823305720a3c13986890d9d1846308854b0b2629da308c6110c2a3d3410a884f053e38c229fc0251a62154411e8e050a3639bc1ad87850e8e39e418484fb0a2a3a141cd831b0efa1b943fd856d0a323a1c27585230a7e39d42cc859b00da1a541198e8104d6386c7938d7d0082077c06f4551804a34c428d8e6f06b61e143a38e79061213ec28a8e8507360c6c3be86e50ff61dec37187f30ada14647438c5118a615447988f330a7a3bba799c0250a3634c43c287471cf214547428e6f07360d6c28c8e87061213ec18d877b0dc61fcc42687790dbe1f9c7a6854f0bea184c718829f13e93bbe27d80251a621e143a38e790612146c737835b0a2a3a141cd831b0efe1b9c40b877b0dc61fcc28c8eef1d0d3cc628a8e8518a6314428c8e87004a34c428d8e6f06b61e143a38e79073615b418484fb06361dec37187f30efa1b943fd85510b26276a2a8c4fb0a9a15442cc85210a3e196434a86910d8220dc37787d909a2288450583cf143d1e160178f388e8f1d1c27884ed0f0a0c1c73a83b907251e163c28f389e5b0a44151861d0bea38c2792c7b710721c6a3c2c747004a34c41ad8f250ef21b7c3c284f109da3cc41c94f2589f60c723a3c0251a6213ec0578d7d0056146c737830506b60c7479287790dbe1f9c3c28747004a34c428d8e6f06b60c140578d7d0172386c79382130132008c28c8e870ade3ccc7188f311e593d4634a83ab0b39074e7808778804b146474380250bea38c40e98019053e0862799c4ef04960b6c14f828e9e5317a4790c6ad0b51009679281d3013213ec28d8e6f060a3ccc79083170ef21df436f86e50fce3ca437f8e79017202bc70d8d7d042615bc019825901a613a407b8523004a0da473a4317860a0c5a794c56d03a6146c7378f33060a0264011801f09f61e543f38383075e3d4473a85231e5213a27a8c4f109d60da41a14f29842608547948e1a9e9f1fe441487e69e9b0c242b684e89e9717cc2fa8e7d025e38c27a4c6950c393d1e1ce8e789e6f00dc79b4f45860a0c7a7a1c179027d074e0e984f10076009c0878219011a051c0b2819883a7005c0e9851b1cde00d47768dd083a7017c02e801709da31540e98e1b1e8635f412b82030362042404b4f4383a6386c0308e050a3639bc28a8e8500c639d41a68523060e012c01084fb07520c6c3bc86df0f0a0ccc1d785151d0a0ea410885191d0e13c42768f430ada0e4c73c4f4389f60c6c3bc86df0fce13a42fa8f299e5238c27a0c31b1e7f167479ec77d1e77206c3fd41d380c2381428d8e6f0a2a3a142b780631cea0d34108830709f63cec0e98d7d0752027418d87790efa1b7c37287470dfe1fec12480d30b36097c07b85cf04fd074e02f805d002e31540e94f3b80be017400b8c5504b235f40e9c10901ae074c1014f398a3639ba79bc10901b53cd627682549e430d247904f3387360ea473c80af1af93cc61d783b91cea148c02883329e5f1b9c40b861c9e5b0a0410a84fb09e213ac2fa84e90a46149473a8e0500da0d1c11a8f2b8c9e05d41604f2989de0a7c170828e9e4f0964792c5151d093c867908f238a1e3a0a790c01f00320d6c6988f1f821e024278ec79510521de2012c50f1d06146c73784eb004a007c52f834d1cea0d0c1dc851b1cde0c1473c831f0ef21b7c3ca80990ae60e0c1d7877d0dca1fec28a8e850b36173c1ed41938326080a78dc507006a0c7a78cc64f02ea10ea78bc30b0be604641f9471590061c523e3c1f50f8e20c43984f158cda1b3a789c04306451c8e33587230fc62092788c68709053c3e287821a812f02b406b4095812e005c04a4f0d8622161405c83929df70aac6ec412385560a7c6e3412182460484101473b9df61cea785c51504393b3e26485cb07850a9e1538ece9dd71fc42a740098012000c775473f82d20652376c6ed0e7d3c2639e878d8fae1e32783c83910093c1641487949e0714641104f018dbe1e1277fc007000214941144efd8f0a3bee41487f09df320a43a34ef782d6080a3d8c6e70f613bd629183329de7146c10e4ef18dc61fca777c54f09c6185a776c2a904313b9e2868ee68f0f1b8c3c34eeb8ada0e0a774c50f04393b9e186836d06453b962f585609dc70c341b083229dc320a439d4edf8a1e146c74c4edd820a3b6e3ef8709901a1c222d6c16f02e6009a2d4c5ad09da16a276cc17102da009a0b2c16702ca009a76bc0e502053b562cb80cb07593b4e03682349da31dac41c882c84eb09d41284ecf824a180c1464e7b92922c8c2228b149cdb3b3c73d83a91cd93b3e1d1839d1ce53b3627f865d0c2d34fe1a6835b06ae34fa18cc3050631) (q (ReplayFast.packedGroup 6 0xfb618583ec87df0c2c1f7446f897a11ba239c4bd08e50ed626083b488db12f4236470f8eee1c3a3b9c7770ee51da63bb87688e8b1ddc3a2470d8eee1c320fac7e303e91cae3f1872a8f3f1f8c3cf47a78fc61e9a3bac7e30f991c2e3f1870a802b1dd400a47018eea1c0237dc7750df51ba63eb86e88f871f5c3e147b38fae1eca401c80d10151e9640687a4823f208408f405b9042016a3aec8210eb91ee641087b88f2720843c94801906220ba3cec8310f391db6418876c8eb720c43ad474f90621d3a39cc8390e711bae41c86ea8f8b20e43e247b790721eda3d0c8390f411dae41c876a8ebf20e43af47ed9006205a3eac8030fa91f0640187c08fa7206c3e9479990361e6237fc81b0dfd16ee41585ba8f7f20ac3df473590521cd236ec8290db91eae41487aa8d83210436047eb90761b023f4c83f0d811f9e41e86c08e7320dc36045bb900216ea274c7eb09d11cde3f484e88e6b1f9c27447338fda13a20fac73703e91cbe39a81f48e1f1ce40fa46f18e6607d2375c72f03e9047e387811e80b71bc402d40158dd60052374c6e900291b8637080148dbb1b7400a42dd85fe0b7216fc2ff05bd11c625e8470885712fc215442d897e10b21dbc4c1076d0e061848380870b0c241c2437f86120dfa1f9c30b07e5135625d84d489a312ec26844d38976134a788c4c51e213d9e2638f669f93083c7994c5186223142740c60d1d013c6e1828f1a83570bfc0d54551860e1542023c30d008d3c4e1868f12878713241e14323861a0c8a240c4c509010e5e188839687230c441c8438f86220e3a13ac0b104e90ffe18983fe868b0c3c1a2443f898e10fa21ec4c7087910ee263843a868f0c3c1a34343861e0d0a19fc30f067d0d06187834087270c441c9439586220e5221bc4c7086d10e62638438890f13142434483898a120a242c4c5090913c618784f09f8f145437a4f318a323cc278cc4c71e313f160218ee69f871f7438fc8210e3d3f0676982350a5e0dca7dfcd651f7b382412c8df68e631cc40fa4fbb89d6143c7d582329f7300d418e4fb782323e6a3a1c8210e853ed63b387bb8fc61eea3b1c8210ec53ece30d831d1f631e0440c4faf822e3e6a3a0c84f0e813eb638b88189f570184036837289e301b429c834681e303c40778026863b0c1418e401d803a13c410e4fa98c8a05a416044db895e136a7cbc16b1f2d3e9e2978ee9002e08d27d2c5090ac51cb63bb872c9f47022c0ca44d9897613627d0c5bf0b7a13e27cfc7dd103f208440f4f9d8a5e157a6cec39b075236727a9c51b1ea53e6e1828035027e3d5418e4f9986260c3420d4f97898e192c19d843c9f2b131c7698f870c9610f27c9c93b00ea22927c8c37307720d1a7c7c4c309b53e3601d806101191fbe2b7809d09d209243f7874d8eea1d327c5cf851f0d3e26010808c9f0f018411a4f858a6e14cc3674287842a0a1a7c1c52300a2153c04087f70df31f5c37c4f078a5e08c23a8c0e5060216dc36d87e10bba3c1c3a84f8181ca09a27bfc5850172095a7bec6d10c2a1a5a7bdc519054a08827bcc5010a9d3dd6211845a9ee3084c04e824a9d5f0dcc1df8346913f227c4d180c714bd3a467578e9f06aa3a42437c86f1ee23dd42298ae11142032c5304f71889611244d58a69019a2ba2437cf4b1ee2111c497886f019623d2757c35b069e3aba7bbc45315e93dd64e48a83018e22d27b9c44b088a112457e4f71918e21cc06388fa9e97233c43c80c7120536966d2818b030a35526d2cd7d0306356a6c5cac5157e3d2c5634d879b0e365c6c5839b1b49365e6c38d970732363a6cdc35b0a020c726cbc39f1b0f366c6cb83a51b0d3dbe6878db1030a386a7b6c04502b53dae361867496532c6c594848d16413da636986969ecf05ac21d4ea587420e747524f6580660c7e282831e8f031f5c3c04f6383ee067210fc51b0092087a7b0c5190c691c5e3eb87169ebf010410c4f5d85b2186a7adc04104413d6628886a90c693d5e18283a7038a3c6c2f88f558f061c663ba87189ea7012410e4f4f89e613d43464f4d89da13bc3464ed38a723b4a7a5c6d30cf6164424886990bb63ce64178831100d3cce25d86db09ad3cc61568eee9e5b0c3c26484c7068d3c9e0c2813e9e4709dc05980f307251d564148754951b2a342c9859516492a36539859115193bbe022821e9d0304bc1ff42b386020aca73ec02f063601f473cc53f0ef5314e017831a98a302bc1c8484f90721d420e4c4bb09ae0724426c7db0e4b20c4392468582d60672341c6db097616d41db85dd1e0e1e82070c6850d0613e206ec0dd003203823fdc1ef02011fce2db85dc8fc316dc11282688f2b14242bc85a68f0b1f8c3f047478a1e1bd6020821c8ddf05a40ce41ab8d0206ac16e46e7898612c426d46e5898a1a2c3674047808e0c8a371c21f00921b7e022841e8c231834097828c8b3b13a47a7859c8be30a5408b81408aa3149c02c83348a7f20ac37a42b982160dc40484025804a3c8a10bc10d01b5066e07b827e804b0094698851b1cde0d6c3c287471cf20c2427d85151d0a0e6c18d877b0dc61fcc3bc86df0fce1e542b6853b0a3219dc74384f109d6085c00c801f01320e0c1d7819b1e6208f47028611046a148c10c8e75053e3cac1a3419b804a34c43c287471cf20c2428a8e850a3639bc1cd856d06b6) (ReplayFast.packedGroup 6 0x19a631c86689d77057c81b4e979b0e206c74b83a91d7541762288e7a825304b409482029d6f3adc6d1839d1d41416e2ca859115210d7e2a3835ea0b30fd421b50578b223b0a82ac3710ac940de36c820d08a22b0a0d8c1b10405404603b90109083058c81b47fb85463bba2b3c49d0b221b4c1048fd5108227f22b2c56509d6159a395c2070e161cac3fd505381ce081c828cfd51db604020a4c14902a2009a397c72f0201413e10784bb02061c0c38486eb0fbe05f426c504d87ea10ea825c04f045541262c18256a08f08247ea50458cf61a62821c591094d1e963d287dea0830a0c0d5503f901e176a81ec175087940ee0b5843c8d2f3f4c34b49fd8daa27f281cc1f1020540de31e82b2a06b1f6426b50338042056a38ec71d038d2afe38787a8831b2afc0c6419582d2065403781029fcb3f940814adf8cfa19ec56f503187aa0732817c72b0ee1129e0d2867d094e0732816c5930ddd21063ef86b9108140ae14082c0a0530fd478c41a38e021e0a09bc1370345409e778877aa04b3e0404650239fa61352810c3e30835407e0b48198a03b146410d4f358432086c00c8f34a03700ec28a8220a0333b6c7f95017841601d4081501581ce0402809c7d909b106b60d681af004d40460af8190856f080c15b82768e5f1c24397500f829a0662806c377201716e41da46078c0e1b3a804c5b904cd40162fa8734a0031e1426c4ff58f260d7a7f9c0e502013f5624d86d509ad1fce3ef88030e121f6442780e50b6e1fcc405823d02053f0e0d2867d05bd3bde2638ef69ea3052c0a280269e4f091416f4ed58f4e1fa2563cff30bb52b0e26c8fc303212afe38f8706955f213c3814a9d81da0eda549c49b107d294634584868347068c0e5483f8412031c7e4883f0fbe07bc3848100933b0fd4243489d8b6a400241ac03f01b11ca62c886d3093a069c33d83770d322a6c23944a78d320f56396883484b70f5417c8aaf07aa096c56184a7133a082424c82f304fa09ec5288a9d113a2a4c06681a501ca07343948100956f05a41614aa780c208ca1eac25b15862b1c55b889d041e0f544ce82f114a22a7433e8aaf0daa125c2cb89fd9faa135a1eac25b1586083c36a849b09ae1f6c3ef87250e123d4212dc25b05f226741798a9d034a294425389fd07aa0f3c557889d154e03341038079020a1c143928ff50399096e12d8ac6956f09f4253425b93fa129c55783d5113a0f3c55383cb156e039c55f899d00f20bc45288a9d0b2e032c07f87050e9e096c1228f26957f01e424e8207019203f438287250f3a07340d081a7034a2afc54e868b14a23b541ba84a309093fee28a821a9ff306cc2424d8b8a720d12562c67b08e52a6e3ba8832907f0824802479f829a0782377c6d320123f222efc1bb0d161212253c6ef094e2a6c4fe8ac5154e151c5578a510b2a03342ec880f0e16177c44e82071ff1177e52882f3153a27f45628aaf0b2a2a9c2a385d9100e1d3c12d8245201517662ef86b50bb1129e4fe8ac50dde2a9c2a38aaf158e1b4c2c885df101e201c3c2879f100220fc4ce84a71586125c34c867d05e22a72253caaf0dde2a9c4fe8ac50a8e2b1c2c886d30bbe203c3c2879f100e200441f899d1fea1a6435c8d8b094e3e3a41fcac5158e1644369849d0d3219e435c867d1b162a740dd8a51019a0eb41ba848509462b0c416c20909ad1bbe5578ac513fa20fc56186db0dde2b1c4168a9b85f22672416c2090932135c3ed87251ff51bbe36d8591092e402426b8fc903ce07a41068209113a246c4ce808b05e21bbc54e8a9b0cfa1a64416884f0fc2402e13c8a92a0131f6c3ef88011006402241fc4db107d402634c86b90bb512ce2598f8ea00f00ec11050059f92400e42681cca003039c1da4fff8e12040a7fec6db0b6a3fcc2ee4ffb85e6294454e80cd034a07327fcc07902093fde36e87789feb12247c74fcb80763f2a38ec7250e393fce7f484d89fe30c9c1af4fef9f0202427f6c5b50bb93fae26b8fe98f0a203a7f3cef502053f963d087029023043c04a47458e8a20427f1c1031fc33bd42ee47298e121ca27efc7b10efd3f7633d84709fb700ec022819e9fb307f40ce4fd789aa3f5634c8fd390021f6a7e8cfc91f9f3b6c0814fcd8f021cca7e5c50f04413e4639c87d89f0701d406381049dbb083c0658edd09ad3e0602e805f04053d9637487329eaf14242af4f5194a2031c3fdc7fb03993d2676e8fc89e8307d43f44f2784f62a4a791c1010bb63bd638688109d4b007c0464e7d8a0e3eca6cdc0e70205365e01d821898a7126c26a48419006176a41fcf8f09460f141e78ab7155e2b142da8d8a8fcb1dcc3f2412f825e1834147483d86223e423f7c2130fdd20ee1828f4090730d547c141c98412072241bc3051cf920c61888f22905f12246cb482b805a3c9a414c5031e9120862818f5089b7130c26d481b87463a9240bc3a91ec920360178d9a90170c0c7c0431f860a0c7a3f1c30518a51f5e01a8f568f9b0c1c77a45f1806a17c215cc0370571048e154812284cf0c0c133424b8426092a124c21304910e1e184838689af12ec26b432f860e0cba19ac30706690ad618082b4845708441154229842208a2134c30304d10e0e184838285130854144431b860a0c6a3bbc03506310fc618583f086630c1c1984333860e0cca19bc307066d))) (q (q (ReplayFast.packedGroup 6 0x256a0e4c1ff201e266c8ba8c7b0912130c26284b70d1e1ab479f8caf0986131c26284c919ce15b4282839b16222c3c582916f178a07242cc87ff021a1e041ec8349062d07260ff84c30992173c36d83d707ba07247d1516f873614142b683050066205c3c1877d0e023cec8b785989e7f13142648c51071e3c341c89145178a15a42798c27003e339c7968259192e0c1c28289bd1e7e205a8bac1ff081e06628b9c1ff011606728b7c09f0b6a45ba804c0ed201144f626384c509862cdc2648b2f1622314489e499b83fe266c0cc5171898e1314587848d162d28ae26184c907b1272e01d8f7a9337337462d84c7098a05340a991711396266c8b68ceb0c4e45cc2478b3b05aa28aa8b9c9c905aa25da8b6c6c70c1e45324cdc4c7098a2ae4247899a939745b426384c5139545c60a98c5b0986131c8b88abaa29b453435751718986131c365867516820b54516516fa2ba1b6c068820922b6135a4e5cb3d091e272a8b6c4c7098a123424d89c4a2d73d5409d516988ae459e3df877aa2cb459465785e919ce0e8c0868bc4a2cb1314264838f072226f4276801918f60f4c191516383b603724dec4c5099231448a28bc50752339a0e4c4c9098a314465789bd06ee02f409884c719ba076c0e489b0937b02f409884c709922c142458cdd03b626f40e4c1a70391457636d8fc922b73fa42ee51178346445a83bc68120ee41028a9c1e509b144f61bb8cae9eef194c26184c708a23dda80dcbc5177a456c8ae901b22a62f148a08501211e1fdc3c08317228a44f42088bc0a2a7454c5e2514b821e023280dd15d177a2f148a08501179a196c80d829122c2452c7d95161898e13142f685f31772457e09383fea0370c148a9908f0fee1e04406901b16d545765e28b9b006a4504280831d0ef63bc48ae908f22a7454c5d4515d977a456e3318ba8a2b3112c55d5157898e13140888119022e2ee45d2860d07fd45561898e80a2a708fc5b5915180763c2a8a7cbb109e22e7a8a6c5151ddd452e01a8b9b229314548a3c2a91ddd451626284c9228715e41c75141898e13241a4835b069a2dac5d8913f80c60d02847c501098e13248478bb109e22e7c292854f06920d6c1a0806316d544f61cc83a7176944ee36a869c8bf317e433e82889b1701b46c548d1919223444655139a04e153289bc3570a0244d6331823b0a9d42e685c90b6a26713fc851513180b208a2897c5e90b51439e04f83a121cd44b62968342a2570fc4894c00d0669449e85f83eca24b196c22a51238af616aa890c57b0b4d447e2f485a6a23b185c2c8854aa237196c2a551198b0a0e5288bc09f0746034a88ac2910c35442e04f856d2215444e291835500a20cca7b8c56f04b23dc2888c5252095443e29183550a9d443685f83eea2170e8c1c151098f6a441e38c813ea20b0d2c881c3a9063510fe327843ea20313b427583b90686007c1c950ff821a037208ec11d0bf60fca87ec1850101014e10880a100a6005287dc6ed0f0543e600d8023042d43de0c1835b1f3543d600d802301b543ce00f80daa16300dc85840d7837e035a878c4ef09ee16aa877c5eb0ab943b632e861aa1d7006c011810d01b143a62b78820a1cf11841c250e58cc6153a871c51b0de94386291854ca1bf00bc18e8e7900fd43763bc831ca1b708fc01787830ef61bec778808105a23de286cc6fb0101435e27985aa846f094c11b82508de31d8c37850d5869a0c72869c0510101434627b8634a19f01440c18080a19b15bc39a50cb8cb62ba2864d0c7162241744a050c7884239ec221844b128943162798392a00340043b350c388a22cda85ac4ff052a42d2860c33507e242fe3d8878aa17b25842458966a17711145a450b98896114445950b7916a21e422288bea16b17d485150b38ab619ba11bc4f3003e08da023c50d06da011a858c08f003e0362857c18b010142b61dc8f0ca157148c19750a980c60d12853c5e70b51429601e836f0645428e32d861aa14300f4191509f8a32087284ec25304a23eb6276801904393d767d6813e8eaf17d408b909d050e1d5c3aa871710263d7409f509d859a0b3c84dc13f1f5a186a84cc51b1eb5425e28a8f5aa12b027406a4f03808a3c0a849c359063942461aa852300a20cd2847c34d0a463de2846c5fb023a0fc2773c03d1dcd422e2fa861a9f6b3ed4216508980763c0a83cc15303311ce622590788c170bfc33e87388c0f182c30350878cfa1a62842c0c9040e0732805c0ed20153f563d884e89bbb0ea46ee4697891a19ec36a82090d2e3f52841c04f005e020473c8318a10308340c7871f0fba136283fc1bb0d16120a83ec6270ce540561079014a0f7083c26c41638c7a058c15a507982c218e421550778eda1faa83acfd30d3941ce2da85da96a334d40c28dd6951b2d445468a88a007400c26a4ebb85a23aea838c2d102be18ec15a4b51951a2d442cb8b20a0df100c243506da0da3a2c32f8ecaa0db196c3318e8ea0c73ddc4b38937088e255a7bbcf731eee2d0282fca8b14ca114c47f4825a0be418a3ddc6390cd220943c287bb09b207942154a87a0d62a1c2478994a0d7123424d898c9fdb15147f6505f889e417a834c5930d3910fe0ba843e9587083456148d1891a2342833c67b13f941961068190a0c7418457b84511265418622184451275417e226844112b5) (ReplayFast.packedGroup 6 0x100c61e82a719d50f960e484c70992108c64b8369227d001e3fc8caf023a15b40048c7b07361c543bc8f05070a141418487ff0392054c0a88405198633441f383e50846303464b8007005e1cd45c8851d0eef018c7964715823a002463d85050ff232bc1cd8777062d00260048cc3230633ac08e85890ff232bc0e486c709861b2c2628cd10cde1c542078cdd0d5e118434a8b4d08862d2a38ac00919861ffc0e481ff19a2065c2118319192d002608e918319d6140c18687f9195e15b418487ff039207fc26384c51d02102461e8bef042a17d408b8295080233740cb839f10520c644098819192e3c1439a87170656002409f4319898e13248c0411d8ffe07240ff8ce7023a2f1418c85110e2a31ec78984070826330c6688197084645ea38ac7150eef2344668471599a20c5418c811d178a339c3fc8caf0ffe07240ff84c7098a1c545f78197006a254c1898e81080630f466e811707321ddc3c18719133204fa4a9c5111986105c21186a7192e018c86b8f2c8e2b04745e28ce70e2a1ffa18cc11d178a339c26184c5063233744a981db0d5a12da797cf2f0efd254e675831919ba254c63d8507023a2f1467384c7098a2fbc4cc909706263a0461e8cd1022e3e6c468c8d10696325a84bc31919ba254c20d49998522425a4a9cce7081e10048508cc2863304745e28ce70ffe07fc18c8c7b0a263c4c4a9836f032d254e673831918f6144c08e8bc51e2633440e484091986108c1b08c968633122408e8bc519ce1fe465787ff062a0e6418c871582a6425a194caad1332123c555431998f633ac26384c517de107401a8f1b06263a043c18c3d0e320a9e08b8295027d04764a9918318f600cc3fc8caf22fe33741d0809f0612072426384c5023a330c1898e81081630f45f78cd1042a045c0e2813b0e221c5436e877f063223441948c96823b45fc8c18c7b00661fe46578cdd074207240ff84c70d961324230918519a2108c64b84f111a20c643bc87ab023a30f416182a6a30b0f8c20b51838ffe07240ff84c70992101c2098cc319a2065c2118c972303018c1b28340a2ff10443ff910783fe06624a9cce7220e254c66e5165873a3d124a9c95319d61fe4657809f0ffe072436584c502a60544207840518f6330c668866f073a00cc2838f450ef230341f38b1d098613142218b18981b132426381c90846325c2788c0d04221fe465783090dba012c79684eb0441254e67584c7098a2fbc018916522fe0c4c740840112a630f463d8117106e3c6a8bfcceb17de45940188cc30232428463d8f1b0f061c6409f82911ff542863ff81c903fe144c6688197084642848bdc365192d45963fc8caf0ffe07fc1ce8c7b0a2642940cb5107a20e00c40198bef22ca31ea883cceb0ffe131c262910722ca45ec661917d824e054c1ff84ef1ddd45ee244917987c610528b2c7f9195e0e840e484091986118426186cb098a33443378b19098a110c58e510797de441c7a98c7aa20f07143fc8caf07421f5c78d8c3d0f0645b438c8cc3023204ea3fcc7f91e7e330a874c25921d13cfe26384c509920e441c780231e0713dc1ff4837a20e1e0a3fcc4c509921fe46288bc4904303dc41b47f9a2ee1ffc8b28bef228a339c79f8cdd1e06309c0a6815304b215bc7988ceb10421fe477c8f7105b60bf2781d16517de451479f86c71e053cfe8b28bef03ba45e4347840f1e7e31ea8bcc4c3098a12da8bbc4c5099202e42c28396a2eb180c147516582621ffc0e481ff19a2065c2118c9706d2403a4a9c4c7098a3a042028c3d052a2fba468c4c709920d241ac834100c62e423ffc9530d1e1ffc0e484c3098a12dc0df88d1128a33448ba8441081a10442018c7b17de330c01a8777023245aa468ccd1098a1ffc26189530d1e12dc8b29145195e23442068c7b073a077c5e24915898613144af83771229257e26184c912bd23460e484c30d96132446851658ffe0724673917718f610046618423192e3b8e024851b1dc5254e3ff81c9098613244a98ce722f245dc63d840119a2330c2118c9706c20f5c8b283d8a2f31ffc4a581c90d5645d28bbc9bd073632ba35ac3b70d6a135a074c0e901d61b724a9c4c509924514657917712c6254c1bb894aa2ef451465787ff0d4e072426186cb099245dc66888d18cde23441bb895f929e110c4a848d1898613144af81c90d96334433788d0a2ef07248bac4c30d96334433790c6a2df14647ad516d898e13148aa500f898e1314264833f068213cc00f83969f47123c4a14f039e621aba4cdc3a71e8924564af88d188862582467c8cb119e23223ffc8d105ee1ffa467c48b11891ffe3ff88d119d6316c66e84c3119e0a5c8b68bee91a3337426188d1122a25a42488944922b1234245894a91a3337426184c512be258c24b89428fff337426184c50ffe24544cd863311a23c0c4af849b12c53c0e247849512d1266e3ff82f5122b337426188cf898a245c48a848b12211ffe66e87ff119e0a4428c899b05223c0a467c2910986131446885191eb62f140e28eef17dd1ffe66e82f918b60a4428c8f5b178a3c0c5f781c50c4e233c16a88c08393130c26384c5039225544ab87ff19ba123c24688c705f225724cdc1fb1eb607823ffc7ff18f6132426381c9129a13144aa894106ee26f465747ff8392316c26386cb081a33ac3388cd10cbe)) (q (ReplayFast.packedGroup 6 0x2c8a270c9ab091e2bf2093c8210dc6049c270895f07421024365866f157e130c2638ad11cf62c8c0a6848f13712b462628b1c957f0e842628cbb08c22c724afc8210006218e62d8c0d19b113860018cb710c6138432d8ca690c71b2c33744e18006329c2048ca309c2218c1ae835117020c6464348638986131c2628af915fa2bdc830848f029a26aa270c4c3098e13141b08c8708462cec5a0848b1629133626384c90a4a148c60184f1190d119e55f83b488cb1394270912a882b0f9c19686dc858b131c26485250a460a165ff84f118cd049e371882100061b2c337812718d6320c639865b050a11945ff846717fe07fc26386cb098a218c20a8e81186a0b1456882b11889119e29282110cb613fc184846118de2e444af85ed09de119a232cc8318e6196c27f8309098e131426484f118ce148c232846118de0c4c7408b91186a257c2f684ef042a119e39a88130c360a44803446583fe131c36584c510c610547408b9109ea0b047c344258986131c25c84c509921092142c003190631cc32d809f06122d7c365866f0986131c25c84c509922de4015835d050a2ffc2788c6706e610965788afd15f22bdc1d983b1099e13342338465084e10947a0428598e60d74641865b09fe131c26282110a4a08f4027854f0fe21fd477086dd0fda444420a83131d022e4461a85ed050a186a093c6cb104219bc3718003184e049c62dc65d0cb63152093cb31024d30f626384c9180e13c46474c278006309c29285230fed309e0018cd90d9619bc0938c0d8cc6318a598c50109c6149429187f70066131c264899b0efe1fb430b8695166213c48a48c9a9663452460747f7898e132460984f1193d049e1d380330a020c1426384c5024e32dc66c899b0ef23c143fb841506263a0462082150e6a2c744afc4c3098e13241bd8b351662123c22289c3029a257a5c8c4c7098a457a3fbc4c7098a13942f690e722be3322093c0330a02266c3bf87ed082a140426384c5024e0ffc2f684ef0c360a4477746e39042000c26384c51956338c04f84ff17221fdc63b8c0d197e0c4c7408127187633341ff85f506ae196c2778fb305221b8a606ccab1042027c0018ce317221fdc8bc4bef808a08623fbc00319c613fc3658409197e19bc666865b0fee0d741a88b8d0632324a3fbcb670612130c26384c509922f142118c9309e20c646058b8d0422013c11e854f0fe21fdc36e86f907ce42ec0404bc5898e13142648b3b16620ddc58a4b9196ce00040028033005631dc5c68409063232fc6668c930be6108c1a890c096cf131c26485250a462d3660584f119252d2e02584c7099213c41a08c0b06d2013c5c649bd8af616924ccc0fb0e1d254e225854e90433cc45f082ab17d620845f9851104352346778854a9043131c262882117c618041ff801b213d20862b6830921ce3c143bc881717b217e628b82a780920aac110400986ae3332001c009054e000c2fc8cd08fff006c7c447f9898a132462847e7903e1f9a3e4cf010f560fc41f784e306ee0cba38ac6a7096d17e60c38c5a83b7042c046405380b2149c1994009800600245c885f90e2a31ec0048b91005e014c4de8caf073a2f141cc8cdd19d6141c00184c3098a10140ed8cd1198612dc46885f30d1e0c743bf87ed0c2e112c228913c80131c5463d8053137a32bc1ce8bc50732337408591630e2a31ec02989bd195e1324261839d178a042c1ec8009069233ac283800316ce131c25c84c517de106c7cc803507c63a0418e8c3d0ef21e0c3bf87550fda004238ac0530986131426487f9178a314465787c919ce0e7c66e87151722042c1b783d88f93132402984c50ff22f146288caf0a2642945c887c90e2a33723fcc7ff195e0e8c1d08ce719ba144c85287f88fff13142649145071e339c27683ab214a33743fcc71517211f3e2288b30823b05e426184c702391f260018cd1001206142308bef0812330a38ac003081e17e6668818517dd0726098841a812f3e7c3354053812e014a08ed05d1621025e00184c3098e334422584511621014e00181790986131c3658cd10cde39ea008c5f50e32141c18282950be2045c30e861b040a069c2fc8289050e1254238815f0f921f3c3b187730e1e41c40298fc28013000c26184c70d961314668866f000e42ec59d40078986131c262844b2185000e3fc8caf023a15b40048c7b0736001c66e80971986118400181c919d617cc1f98011000a0e1478e831e80070e6c2b687af0f621e643bf838500060c7a0e4c1c9054f3cc45f741c9801231ec0038cdd012e330c3fc8caf08c204741cd856d006a046418f87790f063c143d5871921ce0fcc09f8bc50be60a440e44097800e337408e87f9195e002463d839b098e13141898e81187a025c5f78035022e0c7c3c18719027604fc0e28291052a2f140e4d16f19d5025e26384c522fa1ffa003c007198610141538bee800f1fe46578007013e2f1404c800b023a002463d850507361ffc0e4809717de05340a88cd111a2108c64b830f0292018c5c8882101b1025e003801100061c543c18719027606fc04b43e589da095a04bc1310ff232bc0538c27013e2f143ff81c903fe131c2648cd1032e108c01b8c9700c60d040458096800f1ffc0ff800717de0a9c6618cd107ca065a153c00918f600d438a87830e32131c26283131d02) (ReplayFast.packedGroup 6 0x2f45cd81258082427a075c0bd22923f1c5cd40d382ae037205ec0eb228a034c5f380d30d4e03ac00186c70d9602f45fa866f0cb604945f586af07561a54595412597ea196c8bb8bd10ade084c4af84fd062204942008be3061617cc39a8813222a087a092c4c7098a2f6420d8305102e3a043bc863717a502f607580d300061a9c05e917717a215bc12c809d09fa10345ec803307521b8c0d140bd81a6146435380eb22ee2f442b7800312be13f426384c5017a2f8c30083ff080e006c5ec8305102e1de42b88220817b1a9c0698beb075602f40fd81e10a320f8c20b80490986131c262832306c22f742118b0f1622123c4d840d380061a9c27e80eb22ee13142648b590ff61014578812501a630641628c6f042609642b7830b0e6e1fbc3c3825f07220e3c00f84f31e5a319c1a884230aa208cc5ff40d3800603ac3538b590ff6049457880d322ee104416d8c2c8a43162c2a542db89fa00cc1d4835706361dfc3f684c3098a196c30b868f03ba12da069c0030d4e13f401983a901d62d643fd8af106ae0c6c3be8f3b0f061c043bc8ef9060a049424484b90d961314109809d04b215bc208853d1ee2034c41d90950b361cd433782ff05b62b7c0d282070ba2174c29081cb0e5a1b02092caf1080a13f48bb84e50bda2be401983a906ae0c6c3bc8ef9166217cc2fd8411188230b409282a31ee20b6c1474b3189fa00cc1d49177183a027412c81a390761a3c0d14af1880a2bc465d85f30822336257cc40518de17cc2088c8295e331cc8bb8c21060a13f4109856f102e1de439a8abf8a4a148c61e4867a04e3de23fdcb59000645dc55f8867184230640198c23075613f41ab831b0efe1fb43fd8ad11e6230b2568c6950c2d1fee2f68b91183a3cc42f987fa90cf2d64001917710ce17b45c88ad11e621fee66c87fb19c5219e55f8b59000613f436386cb1e621abc337886715e22cc45b348678ade096410984fd058a31dc64183ab0d2a219c2ce4af1860a15bc1098af895a315bc10984fd15e20c145688b67197e17cc57ccfcd102d2bc62b78259042613f463782c515e231da55fcb59157d2bc618583ab0d2a17cc2ce4abfa2ee000c55f865b184231cc6668ad1860a43a479e8816957f45dc0018abf184231cc66c825900660ea41568ad106920d348078c8e95a315bc32984fd107614f434785ed1ec12afe001866318b2000c8bb8f310ff514f62b7821309fa0c1418d87790efa1cd479d853d0b351fee1d584fd190630b40198357063609642b7878310761c0484a81bf157d1a9e0018bf30d4e140427f8af918fd1a9e00180eb17e62bc4663917718522b4435384c509920e3c2b484ed16b231fc01990dd0616084c39a85fb0ff630fa5acc2a9043d2be62098cee95e301145688409172231fc2058cd50bda13bc280803319de196c7d9829104411a9e26384c90a4a148c3534ad18692403c64d835119a91b8e371834d17b92afe26184c5092a41ac54241a38986131425b81bf1e8a068c06a48d191a21dea4d5c10f07b920861ad87e28e2b1494027823d04511a9e64d84f1181d19661ad90da81d703ac32bc0451dd90c6608783d8824f0e741ab831a81d7049c5f0831901d518de10a87350bf617d45f1840317e915c614f82ab17a62fd410a9004870700ec17a821886332f9c18c8bd90066000c280839d069a0c6c3bc8f01064a257c5ac84c3098e12e426284c90706194c32d86570cc22fd42018be308462c3c19a8b0516220474570846b08d2015402b83b112820dcc3f4808b03ea083c453438397b200cc001850106361dec778895f098613242a585cf07ae0f7408783728633000c365840d17ea2f9c337865b08022f142118be281d72f740758ee317b103ae0018bdd0dc62f841ce80330a02049c18c84c9098e13c45e7895f1e8a1dec77880eb0d1e0e0c5f986a70cb22fd42a7865b17cd0e0e3be8f3b0ef23c143c08bdd0dc60e7428084c9098e13c45e782110612257c2b6910b0b321ccc33f863681d72f841ce8033000614047a2877b1de21de4782878117ba1b8c09383190992131c2788bcf0422027c184895f16b212e42b88733070619fc32c854f0a9a1b5c2da80ea8dc7131c264834906b60d040318b6e8c6f13242638bdd09e22f3c4af8b59097217442e9865901d71dec77887791dc2153c31b87e90f4e0edc07580ed0451196611d8bd48ae30e7401980030a023d143c187010632027c26184c50ada15c41bd84b70912130c26481bf01a22c243718b0c86332f7404f84890006130c2628659037e0c645ec850100660e7425a8f4516322c7c3bc87831e0a1c041c280d10ada15c4371c20f13f90c6618c800303fe130c26386cb098a10345fa866f17ce065c371465997ba000c0ff84c3098e1b2c2628be70cb22f6418c8197081a2fd433786e38cb62d2459d844512c119660018be7013e130c262850100660e741ab831b0ef23c141c2856d17e6196438a8bf48cb30e740018be706ae13242638bdd09e22f3c4af8b5909721b2c262860f0cb2196c3378b6f06d22be232cc4ff009e08f4015809f06b60c6c3bc877b1dc23c14778822b04520e141c0854f0a9a18ec07685b70ae2196476a83b6824f02f40fd8821024e2fac5f081e10dc5257e26384c90a4a148c5e784f117b91b8e1d08bf50006130c3658be70cde196c56889b9091e)))) (q (q (q (ReplayFast.packedGroup 6 0xe74192837316b6130c26489ab0986131c58882c50972173c1e9854b114e19841078f4080170a1421184cd17fe140429d81a318060d44162800b10761de418e8385806a037a005c285064a14ec26683730216108c5ff85010346300c1a88b5b060e0b1426184c70972132418b87790ef63c047828ef1066a0cbc232800f0016015c02a83b10e6a0e142fb867f08d60f744538b110b9e083c2a581f50cc21fa22fccbf9216a304a266c1a318060a14365853b099a17e460544cd8346300c14286cb0a760dbc2fd84090826301433784cd08462f122fdcb71050a07fc26384c50a76037c0cb81850bf6101c602842308c225522fdc4c3098e1b2c262853b0cde133485e8e7a8bf3103433784cd080217e45e241a3850a0d4418382c50a7645dc5fb82130ff22e7c05e85fb228a303c27e856f034610342008c13180a046421185f31faa0fc20d1d17717ee4514607856f0ff22e7c12c809d017a00c45ff83a9034517ee29d87f9173e02f409887130bf6107a389c285064a14ec2fd8b5906e517ee0988c0b03fe130c0fd84c50ff22e7c0f081c506de2dc40cb84e1830a233a212c28506a204c426184c703f61b2c262853b0bf6302c2128c030ff22e7c0f081c5134a26a44d38443091a13844d686978c4e19ba2fdc28506a2131c365853b081a19bc2668af7080217e62118c04884b0a141a88b5b0262131c0fd8c0b084a304c2fc8407173e078460281c508462692212c3510d9614ec307865b0cde10922fcc7f91806131c262840d18160dbc2038c050846118457944cd9826196c60342a7805a433a142c4cd09fe1fdc280828509f60a9a266cc3d099a0c342fc87f712c214ec06f8b410e262bc4016813103fe1b2c0c2865b032e19bc2fd8291166117ee48a891a8bf317e4266c71315e214ec06f802d098e1324142830506b620343c187190d2e13c42668af90bf614642018c3d181606144af45fb899a2be414283050e262bc4406877f0fda2d7c3fb44cd850a0c143898af1101a1dfc3f6853b01be2d045b384cd16fa1fdc85a85fa96fb0a143898af106b614ec06f8b41187a06147cd829120392d9e5b382a520392d9e1f1853b0392037a34bc285060a1c4c578880d0efe1fb429d80df02621a5c3fb8b5f083517ee182880d0ef21eac3aa835b052a43dc7cd817b0bf52d7e29d80df098e13141898e81099a42d461e495f96823e6c09d8291038a3d6c4af46978c1e0a14182871315e220343c1871906b614ec06f8b41005a04c40ff84c3098e131461e819706e606144998937126a18f609d90610c4e1a5c49e4285898e132414245fb8bf60a1c1f881630c7a3ed25a0c119022e2d0457c860d099928ae0878a2a96b30aac8444b41898e1314088811907fe2be255fc6a90b491cb61b4872c906b076441a4961898e13142f985f515f23a0426647138e2613ac38bc03b04391c4e29d87771802018438984cd22da2be456f80df0076272c3fb82970cba1c5c7a98c668e2f17cc08c8501006a3ecc30d83491032024c38b8f428e271ddc600806103fe1b2c14082c104690b1629d80df0a4a148c3898af1058a0a4484487f7122b0a5c56f484587fe106a389c5250a461c4c2668adf058a14ec14980de8e272afc1ae806f058a0a4429185250a3a07fc26184c70d961314264853b15be067433a818b0e26198c49d87f70c06211427883731292103485e8b66908b07fc3658c0105863cb4010828c899b131c26484cc8e270b1429d829701bd14fe01a831d0ef21d5408b828720e23e6a26ec53f0e250b1629d80df0a4a148c56f8c3d0cc61b2c29d867503fe131c26284c90262061c0cc8845058a046408b8af91d02133661b84f117f10b160ff81310332148c2928c3d15be061c365853b0cea198c2618967098e256c22084c512c2137427184c91f360b148638915091613345b38c51081a257c3fb803116633d748514af9898e132460284f119152bc626384c916fa13c45b84adf898e132462484f117f5257e26384c9229d22d677086f290bf17a413f485d815a09522f7c58b0bdd20ee3e487fb9e0244a2396c4c7099244fa393c6fb0f1d1b8e26184c70d4f1a9c8ac89168d4f110c22889128bdf406c5d6458b898613242f4842a81bf162c09280de885704341ee40eb97c645545e940df800618dc2c580eb017a1b2c3388bf517aa197427f895f0082122426184c7098a13246288be106123f1c5f981df01ba037c0568bd11ea62f64371839b162a26e45748b23062e08240e891730ef21c9c73d89490ae21ee40b085f30bde10aa31bc53d0b15174e1a8834d18e5162e07580bd1736000c2c58bc909fa10145dc830b1752174c5cf82110a4a08ec2088bcd0cba45842078bad211e1fc439a85710ada2e8c8bb8bb48ba72ea42028bb90912000c26184c70d9613242788bb11e6219c45e6865d0ba6103c5d68bbd2282108c57b8b4114620dcc11f810f116a083c7a445d39e622f348b080030cba132426384f11762162c5e484fd0a4610145dc830b098e103c5d68bbd2282108c2a5885f0fe23c043d584650e69162e80d840f175915c610984fd219903ae32b80ea8a7b0aa47af42db851a0bb2075c0eb017a000c36384c7098a13245cd895f17e62fac27e82db17ea1abc34a8c5117c20c242b6839f10b6217458f846117c63a045e985f509d21fb47668bd485b7) (ReplayFast.packedGroup 6 0x105437e437d88c20e844d940558016101c02a837d081a32fa1bec285084614ec16282850016001c1a880550a2e07fc26381fb081a104c06f81e1070a0df48528197171a0614463438581be07fc26390a5032e2e340c2894086fb2f0401880c906fa42945c6437d80a2061419a872700f904760c2895680ab0a14003800b0986131c0fd84c509120154211841303c2034406b8b1109262cda06bc4c7098a0e12068c4c3098e13144d889c50916271a02ac489000e002c203851703f614ec5dc80bd0262078409881c503fe130c26290a5032e13845c240078016145c852853b0016145c2038055050a103420980d1000e035c06f81ff098613140cb8b85030a04744a190c7128a189c0d1c48d1295047629d800b050a101c20680550826001c28b80d10ff2328c1cf858b198d035e06f81ff0986131c26290a5032e035c5c240078a2e101c206841301a2037c3fc8423214a104c0ff84c3098e13140cb80071702035e0c2894112aa122c4ab40078986131c2628461166e2c3c4aa8497000e2cf43138bc481a3037c3fc81ff098e13142648cbf1956108c8528197171a06144a0895506ee253202ac00b080e32ec29d841301be1034666851700aa162c66a40558ff2329c23081ff098a0e7c85281971712068c4a1400b8a76002c06f400f88464232005c00b001e035c0688501050a174c02a8c39022e04747cd40559396035a005c00f0016035c030806f01a20a142e98501006a0c743bf87c10f061c643bc8f010262043c1be842300aa117433181ff0332313c046801b03b501560688035050a174c280831d0f061c6406b800f08460ec4213844300a90ec60a1811d8522422202ac0d1050a174c2808035063a1dec77882c50a961b6c00780d70ef23c04098800b098a082408e81ef00aa1f341d980e70762126c24788bd0c4e22ea1d8c4d707621f643e2846e823b082403781310972047426b87d90fbe1f1438481030762069c23886bb0dd50ec60ff84c5033221d208ec13103fe122420b81db0036066408e437d82620a1416284c7098a0cd422d8457001a0154330813b04120df41c2c499091e2c3a1bec1ff098e135c3ef87090206066443941db898e13140c0c60107fd003e00580d7098e13140bc800f0c020ffc00d811d80c2452a007c0d1050a174c2808035063a1dec778800f023a0b142a5854d05b2315208ec5cf023a035a007c0d701a20a142e98501006a0c743bd8ef1058a003c225854b0b9e047626184c91355003e0ed818702f2002c06b806101a20a142e98501006a0c743bf87c10ef23c0416284c3098e1314264832f001e2cdc57a8455023a2cfc1e98b11011a0ddc00c83911899047626184c70a8a28b2007c5d30a0200d418e877b1de206043bc8f01058a0cbc19a8055001a003c228854b0b6a1b6c26b87d90fb61e8440083b50b9e1eac18384c7098a0df4085811d161e0fbc1ce8bb8823b183c263837b06ee1cd433f811d0c4e3da458b437d898613241ee41db8262122420b40d781ae076c196c187030a2dd20edcb890347060c62a40d7826207fc0cb8285064a14ec1b980d10ba6140401a831d0f061bec38c87790986131c36584c5099224cc49a8931126e210c06b81a303b6046465d867520c1076e1968307097204ec07486dd0412069c1be81db16c62e2465d807d085202fc39741db8972109c2118b610f8e11ba0d1c13103fe065c2618937098a24d42638933006a0c743c187190c1e100c30083ff199a044431e40d78262131c2628489091e105c09d860102220ffa068c2850ba60c940ff84c3098e131429d8c7301a204c45ac8b7906e6065c0c28933126a24dc211906118de189c201893d091a31da068c53b01bd024e28c82ab0435015e01b806103b5002e603828503fe130c26386cb0a760d44005805717fe037c098842516e2065c0c289371266108c8308c05080e19ba02bc53b01be14ec1c2850100160a141a88b5b060e0b1426184c70972132418e87790f061dfc3bd8f010f561c643f687c11de2024c60580d70346301421183ef10a22bb457a833501d2015c068835102763dd433081a704121bac81a41a3898e13141898e81080617e206bc4c7098a046408b8c0522aa2fe2068c00b050a0d4416284c309923ddc2a585cf07ad024e14283510016130c26384c501262bcc57a848b15c1024e244853b070a0a141a88501063a1e0c38c8131062a002c26184c7098a108c60283131d022fe420f81170c020ffc00d802101a2024c06b8f9b052245ba06bc4451ee604e43178aa28127045c09d8179030a024c5b840d1891204c426181fb173e07840e289a9088a04ea005c28506a20c9426384c50a76068c60184cd17fe0dcc280800b06263a045fc8385063a1e0c3bf87190e021fb406f90b51826100c3008c0b07fe0e6400d81170042035c5cf809f038a034409d80f70761035e262800b098e0c4c7408bf9050a0d442668bff0a0214ec1c2831d0efe1fb406f90b5182618041ff8021022e0c941b9802300361e0c38c810b0762035c09d43b182f20232005c4cd17fe14041428351058a3014211800b0f5a1ec43c3877f066a049e000831c80170a1460284230a76068c601800b173e02f408c83f107de17dc33f846b050a068c60182c506a213345ff85010a7602f401881270ef23c0419783b1066a015402b877b1de2)) (q (ReplayFast.packedGroup 6 0x3eee51d8a2d0896239a7dac33908dd3ece24f8f9f8fa61df27ccc0b708fe06f27b0cf5d1ec13e464f188d308a2279a7c4c63b0ccd176e36d8feb0bb528c651888eb0886238a518c451146122ee36d88bb09ad3e0e287856099e733fc11d8cf29c2708fc11c8e129efb143c6574f7780f6064267cccf9069a33fa7b2c0591ec9286e50d844511bd210e01788428a6714cc13982329eeb00bc73e4875847a21d2143c209050d3da67028e83047a34c27b0ca171426114446e4f5d9eba113422788ea9ebb239c2298a3a9e9315242a38b269e8713f42828e9e9e8300d473e4f258db6456a788ca7708a223da563c6db041a2b1a76dcc0b0a86456a76ac5430bb93b467f485d89d830d3c6c94eb18db62b1a314c6290ce13abe31486729d37240c2278a689337417c228899a861f0c3c186837298f719f40d28c7b0d311f9682387e51f85337682684b6917b110c31c8cdc81ab1b6422188bd01a93a5e0fb81fd017605923b4c57d07760e3a159c2ff0c760b2c14186c10ed21dcc0f6c2b303da0b726c3c4a90d5d206e6c38e9710360eac1d38e9a8d77114c35d422b80b208aa629c6d108a2314a749c4a31f1d3a4674484111bad339e6738fc281fb03f426b40978db218e422180969d0312943574bd180b22f4273dc037011d2d061078b409cf31b4c8214ddf82f242e25a2ce8b1afe0ea47384959968a377c4ac89649bbf11442258b3e92b3110c4ac4ddd8a620d1a6d4c39d1bbd369e23788249af7008c1474825904a418a189c6030625300e757853106e525863018f6081570c9c1db87a30f421ee43ec915312c102a605580a9040503d600b801901e910b631c8327180610b2420c2831081356e05a820286270c4c20d4d3f86b633f2675c01904a9339e7689086839719ec24a81a7039533767c884d89557125c2468aaa99a315fc1294163844a058a4d5c6c92165173629889aa8a5314a42b043d589ea13dc2e641cb83960f547be47399e4a1ce221dc2c1057e05c411943f787ee10ea661c6390c15056e0fb8f10807f00fc0ad4cb78aea1692657c5290abd328e2ba85a691fb3a1473783a91af91ca639488fc8c1b10ec21b817306850c4e189860d09f1327e2a1854913c9325e1fb8f66991737b46ee8d5a990f0fdc21b44d18daa125c2684287850e134a212c15f084931ee1ea81ca980303346004c5b8daa2b0a256c4ad1ff1308625e8c20839f165c24e81cf07aa1a7261fc6d90b2e185424b869c987b1b6426c4c3781922612616c023004203d2614c2050da2126c22890232275117636c861509361172613c6c90cdd30861809076983b0834105888c850f21341434a31888a28c2393c05121221c9c03f4b8585e60bdc147473d8e7a2e12578caf115f6114c5a74c19895e107a607c15f0565303631c842c98171b6c26c4c058db6134238ec2050e3a063a601c1f1076d2bde7488af6980304e40e74bf7824205da5f0c63b05a219aa541c44915052f767368d811aee0e6c6bd4bd39a9e35141d18cfe97a3149c19b4bc587360c7a5d1c17505852e7e6a78ea7069e3ac207ecedb01f92e1629391309397272c4d84b7d8ebe0ad25b8cebd1b4e0e74753412b82562bd20f1cec31b420ea474f41d1834e40c482241cf839e078c0e846eb8936411c7e986ea96cf0bbc12b4b619ef2409c18b4b45969e25ac2228b4496bf01a411a4b5b9d1634d41ad8e7296831b6449e4b318b26165457542ed83760bb2580c06d04652be62c9859514491c8e31d87230d752bde6a48d3f1a752bd6171828e95e3113c2288b008e77153439d822a951311445444ae18c76057c7a04ad18db2083422884d8957f23fc22188fa94830b5c4e949cb88a2112c54049b192062a2c2228a82935b113c561473d8e7a1e342a849ab877e01b41a147b79fea1e8a3c8c3271fe210b43db8790934f0b9c12b49a585a20b644ea499b889a23d24b0c3270859257e0ef80dc92af0d541ad8e9292971974763494182520ffa49ec44d012f025c26c493788a2263a49ac9e311a611144ef49318c7619aa467c02f119d246e1b58063225924561b88094919f01fc73c87e2917b3e7c26c48bb8fbe22d640185d4815b02b406d48a79d563b041ce8da890eb00bc1ad804f0e2a22d403f485193ca28842cb8a40908717d473e483b82c22b0a410c06306850a262fa81170511205e89c831a901b133487d87148fef045c02a4757852e1d5a3ddc4430f751fbe1038f828fc309643f747c789fe43b2212c44f08491f162818ad08f4b00cc8824713891a419a375c6d320d11aee10590108cff146c7dd46618a222afa31ec03322c9002e280800a8c6f149489b46018066266a2fdc0ed20190c0e18187e08493096412445f9847a44422fbc305102d174e182880c8a2f00ec77444e1826218da266c5011041092604e856f0491124e283909288e311d41ca446f8c9e40f2235c5290a561b3a159c63b0565119626b87a5076d117683a9046884b01ec1669064868301ac1a044158a620d0a033c0670405101e303828e81ab110c06a43b181ce16d41db4385816e11f41ca437d8c5e19da143c2090399035636c866880ab17d4143400b869a3ee2003c285060e07ec26284c90a76002c203800700aa2ef465d80bd006204c420681e1199a0714068837d194e45dc1c891451842026466a821304b20eac06a89b3135e) (ReplayFast.packedGroup 6 0xeac65580511cb217cc6ad8e531c420e541c9852308be0ebc19990bf0eb1356e08c84231ab60fc485f909099571cbc1b0836d081a00c47268e4f1c9213f432d8185218632aa72cc0511cb2399c1ca839308460d4c22f83af1cc742241f74ce399c61eb272bc7190df604ec064807c9c430db47314d5b86920db41b08e691cae39342388393072a014472f83af08be0464211908907e5338e3c3832e99c3142c2868e448de3057c3788c0283a312540e848cf8c4e1aba113c35b119d01563aa82110bea045c39a86dd044e0152666c4f509de158a4fec49713f932fe20f8471083532ae2f981192135324e1388232820b10d41a340ff81fe079c082470f8602057c3874c7781ce3f941d84c5981ce1a0a12ec0cd0b2e097261dced11f91308e12c8e20816309440588d5a8fdf191433a418d85a601d41058139031a1fba5fbc44f09b127d65fb825b05b227d25fbc2d305ae288a5f5c54504812f065fb8202971b164c58d4b7d8a0a14042838eca96cb14245a685a296ab416c547859716a92d3627984ed0abd2d2e2758344927b13cc276855c92633c64769481d88de2afc58047f98c8a2ada397c0490a360c8a156c3b912350796292854c827f113436c8549059e0894498893d103a07945be40a5808a3ba2004cf5318ee04fc00180091ea631dc09f80df006a000c1628501060a0c7405287790e5e04f46719095055a32ac8bb9145184615c4670472f9ea631dc26284c90ff202641c88cab055b0e741cd90a0814b3d4c63b813f0006140406f803506361dfc3f680a5171a1cbc5e080df00060494156472f9ea631dc09f80030a02037c01a831b0ef21cbc65584e1013e1fe409e841e8ff33d4c63b813f01be00d465f830504221b745a5805919251cbe7a98c77027e000c162830522ee45146118ce10ae242545ac8ce2814b3d4c63b813f0006140406f803506361de465f8305169a029465591770ff2308c5e0817f8426027436e40a5969a3d4c63b813f0006140406f803506361de47708cbf058a0c145b284b917d604f4108823d210608a436e88cf02f605fc072809f014a1cba5f5cce3027e037c7a984e117d60a548514beb99c642543bf87ed027e42aa156cce318b242543e3413f9e1e3d4c63b90c7055a32ac3fc8bc1228a33841d4813f05522faa156cf5318ee431c148874717820e7409f8beb055a338c62c8507212a18f43bf87ed0c36197c666413f852232fc1558ce30a0e425478d87790f061dfc3aa87190fda04fc30d829f187631641688054a18f143c7a98c7700661bd45e04f6584223d92861c291043d430626184c908550f7e26184c902160dc41ef4b4d898e13240278051169942ee2119090a173043c13f43df8bd60f7a855c00322663332851cc3b22da1072850cbc10b16338284bc5090bce169265fc119022e32fa84ac5f50be632fe61d916d197d1d662f983f28e7b09ec1ed429b9c7238f41a9873c83db0b2c141867d0c2a07b43ac829a83db1d7c3b581eca1272afc079806ca007190c21b46218c56188427c4ba38412400a0dac1b9036a009a243c3f51746416421c86c30c9607dc2d684f9071a121a391c2d10e4529460dd8a50a11f0fd458c46018a0e1802844d0bf06613f7e2838fdea10b14ac32384f8a0cb4194834507787ea2c1a2b9c03307023c7418d40a7898212f40538573070d1f1e14b87c6a0930dfc8249066a0eb02bc79b5071897e12ec8924835815e20d206dc0af01b50e0626084bd070141ae124825f04fd3f7e18e8fdf20d10fb62f983eca0d317cc25e84bf07d9419e25e84bb20d10c7e25e84bf0be6419c18f50698d2a127a833cfdf07d941963d587bca0c71f043c5437f898212f42b6837ea0c3061422b505d898212fc855504b8f82115a1c0c09f070112860e284a0a0933c143e8503d80a20cc2125c7471795028e77c80a3049606a436e46598a4a013c3bc86591dc2412a0a1c0ed028540d601d8061012140c632286ce8e47114c3914e2788a62f82711c0b9223101b603690309a23388c71383551a2130de0658c36a06314e41a1502f80f601e443650278c9610f2811c2e92091406e303828a8e7b108c39e5011834a3f0c81790848c0b182430286ce8bff14bc11a45fd8bfe17f436741cd840e031c0e64c5598aa080a807c6410c7e13e2806c6430cdd30360b0844b181903862aa80e0a00f1b6c83d40e18ab203827a8c64302d640ec342819900720da47fa46658dae41ec3ee87df103e200c33281af8d7a1772042c6430879020e04280010105052e29a86ce828b052c0a280f1040606bc7a850058a8627ea76acf7f04ed060620f8181082d09a636b8ed4828716e4805814304d13fe62da86d70a861774404880f0f721e9c2164ff580c602427f5c581071d3b6e2bb85a48cf71b5c76d45578aae154c07041438f4e1d4a09ec007000500160a1800502791756296836b0ac111ce1bb85b50da61644248867b0baa203c3ba87a708e63c960f783b4992f046408b8e3c990f151c2ec4c0f805a424a3d2c5050f490fde32383f692c30a944b04c0385a2303a5d1c647190d2a762dc8a9c892700bc24944ad8d0e12b2593c647192d2c063278ba2957f14e458044678982119a187c30f1805272e7928c0a882b054c20f43bf877e10524d8c9b113962afa4a3cb27164211444a34fd588620ffa7e9c4790379))) (q (q (ReplayFast.packedGroup 6 0x1241d4811307d2346c04c823f1c5d026602483a907d2346c1d18e3b064238e40288e3f02260d7401581a909fa02643a587490f1a1be4778909112a6020204cc3a90092044c1d18e3b018a02e470b8e3f07d2346c1908e3900a20c1c111835d005602dc0598c35040606a42b782130046007c04c84fd0e6224cc1dd9113141a08bc27a878f0f0e0e2c0ba83ff002a32ac39b43e980920ea41d18e3b018a02dc61a801907e10a6e1dc8340835314942918dfd064238e2062c0490752031468d81131c7e0d741f48dfd047a0e8c71d83ab1c821c5470b825913b103ee1d480491c7a0c2c1ae823d009e00ac04e821109fa30c46198e390536424439382610f1e3c0407d874d0dda1bec00a87f11ee217e486981a90de2443a062c04907520eac72083a31c76043c062839109460f62062c3a90092043c1d18e3b0756390408983e91bfa1c5470b809d0a4a08441d783b91c7201646718a630f9a0e8c1d480491c760eac720847d03ee38f41f48dfd1c72016418381130e2a385c2b7809d0a4a084427e87870e6e38fc21c835108462bcc45083eb018a1b82671c30708ea11c427b84051b7200c467187bd0f9a1e3c00a811107fe100c2108e3f1c8a0d4432d845b02f20252671c3071e021b7419b811115db10841ff4a6380920ea41f48dfd074638ec1dc8e3900b20ef41d7810f0756390408987151c2e02741088095060e30d40c98db90062325c37087870f9b1f341a88e3e8e2b13f42c28f0d215a11c41d78e39022a38f412f87151a3638fc1a8813b16b2391238ad1131e121c521f4c04907520e8c71d83ab1c820ccc61a8f85022601241d483a31c760c8471c822314c61d2c1f48d1b021e40d21f4c78d0a460c1c27e83ab0752012472083a31c7600ac028911321220ebc0a18f0d0722385c23a8213013a1f8471e83e90dd1298e11183a30752012471d8933046608c4553804b0042346c3988a63022a385a531c04907520e8c71d83211c72044c889878700560d54291830709fa0eac7208213013a15bc37087370bda298c5768cab08de0ffa655ce3d087e0fa41f58af295db17b41888475071238f427c85f30a323912531c39108ea38f421f83e915d91cc61d183a9009238ec1d781431e1a1cc2499c0490752097c13587318492385a089c3a90092390c0898dfd0a5e17ac7c143bb87460ea40248e3b003e02e41198e1704be0922199c58108f60e52190c3b900d9044e02483a9074638ec08983bd1956041c1ed411380920ea41908db9075639041d18e3b126638e4293805919c60ebc0898e170b0a02e4711847108be325c71e8e3f0846443419b41158172161412a41138752012472185eb075201241d18e3b19c60eec111824304ee0ebc4998e3900b2149c089874b0f1a0452089c3a900920eac7208e43064236e401889331c72338c1d7809d074638ec1dd8223048609dc19982591ee20924130811286670164293830704221b843c38115866642e408a8d1a82270eec61a8111192e11d4089810f012a15947a8860507fd044e64b8111075e01642938c351a36044c1f084cb1c7e18140c2835307fe0ccc21086fda0961e2a089cd1b075e0164293803101ee044c06786fd1e020ccc08ac3531c7d044e0898115186230cc0e187310eda38fc0d5835314c5338e02483a9126638e402c8527060e08441908db9006230c41d18e3b1e1a385c12c809d0ade38fc65583db01ee043c68d818506a601f437986f71df23c0405186dd0dfe09241998113019e098413181c308cd32ae02483a90bd6390a499c0490752390c61a83ab1c820e8c71d83b9225a007c035839108fa080a290c0b3077a0e42190c3a900920c8472144e788f63faa1fdc5eb0ac90c861d48049186a0eac72083a31c760c8468d803909ce3b9427683fa89cf01241d483a31c7630d41d58e4109e60fee1c283f1821e3fba190c3a900920eac7208405074638ec28783211c720ee4296833f0c1a190c877432187560ea40248e41080a1044722850f1c7a38fc192842306a6011471f822102a638bc0c5865f1266400c49d40498e5e0db41a4832100920eac1f88dc51b86370427e83fb1b7e04ec2068dc687f701241d584011b850fc61b6834906420eac209840f1cd639a473085030276102472e413b8846148c183865b0be604ec009800d066a1e2c78087870fda1fc439b85210c2d0c8602483a307560c841b083f086430c8418683f19b76103c72543219caa103c6de430da2020ee41918017003243141a1404980920064779413b8be6148c28184230cb60fc43d687ab1de2204c88e40498e5e01242768321043902fe0c28119061600c4028835308460c3427384e3066a1e3c38c86fb002a04ec05f807c861b061408c803100a2108c1f88e570f6901261d5851b195642940248d2508023482024c3a31956146c018830d0802396c728818507260ebc1dc8e4700a20d4c397804906da397c6719112861b0eac1d18cab0a36395472e839507260fec1d783b91cc2392c0288353030a00c4186804909f214741998ce38f1e1c6437d822100fa0a4406480049957146c1d183ab023232ac72a83950726429422f83af077234947258e6100a20d4c2118e629957046428d83a3081a1cbc1a48cab214a0db41b08d291a46347c6938d1d0be60e4c2918423075e338c1f84cab8e5e0d2420681190746) (ReplayFast.packedGroup 6 0x1260248053110a01ec435405380f201dc469404993b2225403a88f480570d6c43384cc802b3a3c6118d82802702641a483a900920e8c71d80531c86004c68d83691c7e38e429180151c7a108c0158059066a0cbc00683af071e117c03e87b507dd01f604c834900920ea40098d1b06d238e40298e430a4638fc00a8e3d0846016419780cf0e9a1cc202cc0490752033c6fe8059186a0e8c71d807d0166080c00c80131a363e043c7874d021e24cc0468169045d033e1d480490132004c68d83691c7238fc00a8e3d08460d2408d407d805601241d480990026346c1b48e391c7e005471e842300a6390c2918349074638ec1c983af065e3c043f8807d019e37f203ec099069201241d480131a360da471c80531c86148c71f80151c7a108c1d18e3b00560e4c1d7832f0f1e1d341e483c700f900ae02483a901320d240098d1b1c7e014c72183691c72005471e84230a460e8c71d84f30b0a385c015845f01f637f4553825f04921d2c3c687b3066a00341f740fb87460ea40248e3b00560e341c480990692004c68d8e3f00a6390c1b48e390756390408784a3022500ae1d183a9009238ec27980131a3630d402c8f8101320da471c8e3f002a38f421183490a42080c0158391003203ec6fe811b8aa23bf406740fb9f0e05a48a540cf875201240098d1b00a6390c04c83691c72148c71f84fd069244d4717402b80920ea41d18e3b0b0a385c0098d1b01320da471c8e3f002a38f421180531c86148c1a4802a80b301241d480990692004c68d8e3f00a6390c1b48e39002a38f42118523075639041d18e3b08fa02dc71183911c2e00ae1d783c70792047c1974015875201240298e430132004c68d83691c72148c1838e3f09fa0d246188c35075639041d18e3b08ea388c2908e170252084c12c809d0806391432d802b034207dc05b8385072213dc1d7840507fe36e4210846f00620cbc7ca878f0f163c046fe874d0e021f043f880590492115422d854b002a098436d8133209e033a015c04907520e8c71d83ab1c8230d423a85210252100c7228e231c2e014c72180990026346c1b48e390a460c1c1018f8100560e541c78019079202340b5819307fe36e471785ed0ae2204c3e3402b8752012461a83a31c760eac72084750a42080c094876909ee16041ff84330d9d004e02980990752012461a83ab1c820e8c71d806f002638f423a852102520dcc1dc8391071e02dc27b8fd50405004e024805300de02641b980490752004c722830b07c600ac0298e4301320d241d58e41074638ec85683b91c7e385c05c8213013a37f411e804f01f61b7464b84111b7103ee3798081030a3cc46dc401386160f8c1d4804900a6390c27e809906920e8c71d85f3002638e485683b91c7e385c32d80b91bfa149411e85711dd502e649884f0802717cc1d4804900a6390c00980510a460c2c01584fd07460ea40248e3b08be388c70b8213013a15bc39b87330f0e1ba41f39090802701241d480531c86014429185f3061600ac27e8099069230c461983a31c76028c214801322260ebc7868e17042602742b785710fc21ccc379814304c2402c374823d0f52046c4cc807e802717cc18584fd0f161e343f687b107e6004c399858d1d9a38ba051d1272121014e04c8349075201241d58e41074638ec1b883671a3638fc71c805100a6161405c8f0d1c4611c41d7845f1c7a108c198878b0f620fb402483a901320dc468d8e3f06ce38e41d18e3b075639040298585017211c471e80bf1b723cc4722405380920ea404c83671c720c1c1b88d1b00a200ac71f8349186a0eac72083a31c76385c109856f014637f4293805308ea148409484031c8a140c71780fb0de63c0439a85510bda2bb2029c049075202641b38e391c2e028c6fe852700a603dc2f583711a36014471f83491c7a108c19a811f8f1e1d3483540a3875201242f5809d042602641b38e39060e0dc468d8051005638fc61a83ab1c820e8c71d80a30e961e343d986e90222047c13981a908be11d423d8e3d02ba108c1f641a98a5e17ac1b38e3906e2346c0288e3f069206a47e08b5f003e0e441ca83af09ee2d34198808508460ffc71e41a9986a17ac08f82730a5e0d9c116846f0a1e157c0d480191dd106a61888333072a009c78a84f7008a211208fc52f1e0e08cc00f806900ca0ccc101847d070a1da48188b4c8147014c07b85eb00fb24cc13f40538ade027412c821300920ea404c83671c720c1c1b88d1b00a200ac71f834918620eac72083a31c7601f437986f71df23c0405186dd0dfe092408880cf04be014c6fe87310a5e3c1c198846f0876108c32481a91c79014e029855104c2098c80584270846119c3d181c3023d01f61d4804901320d9c71c83711a3601440158e3f069201f40c58e2e835311d41ff415d986a39146708f151f39044e1ee83910b9e11d471e84fd0846154478087f121c208ec71740fb847242ba062cc371129026602483a9074638ec06280b3016e007c61a83ab1c82080c04c8e3907720efc14d8343086a13cc1c7847b0d9d026602483a9013237f41f48d1b074638ec06280b7016630d4101815d1c7e02e470b811318620eac72083250352196c72284031c7a108c07d41a9860e08f4027802b0ade096410984fd1072443c0c487f11df23c0405182492226098413184668133)) (q (ReplayFast.packedGroup 6 0x1fc26184c509922c644da81c50bde450c3548bb5179a11845dc916d174a0a54379c2f7155917be2c5848903f643040f0807f098626d42e386c703fe13243578633065204e44a283dd021e065a2e3c07f098613142e38b25163212544da45c787a626ec24689b28b1712240fd90c103c201fc26184c50b1616a45948bf3151a0c241e985931375162e06f848900fe07fc26184c709920f5c1b8836d17ce065c20f8627219110ae06f86c70d5e18cc78743d3891e126c58f437980fe130c2628a0d15610ca603f84c3098a0ca2184ca71091a29e208ec4f709de169a056c07f098613142648b071612123c4d7407f861204741e9807f06da02b426184c907ad0c2605684c309920f5c1cc839f07420c2463f858b17590c261b6807f823a171c1d0842b0bde10ac08e85c7074202b403f84c309920f5c1b0858b176101fe215811d0b8e0e8405684c3099201fc1eb836f0b162daa03fc42b023a171c1d08003015a232409e80df005a08f4108835500a20c2426184c907ba03dc03f86f31e02444c1bc86dd0b16455a464c0df085604742e383a1015a23242c58bbc919300b4098800306aa01440378309091207fc26184c70d9613140c2866f032e256485e84190cb615148b6814b18821bcc10a81171e021b741bc9112885710ac08ec4c50992451408e838e8b8f171c1e9c3d318d632cc1d3858b1769171e05684c309920f5c215848903fe130c0fd84c506de2e04653858b176a02f40e28131030a065c0f088cb09162322215c0ad0986132421585c6815b131426480ad071e28c42f485c71966438c1e94a318bd2132426280ad071e0e641cf85c721c631fa366ca3d0c2a28ea056c5e901591a662f985f518de45b461a40ad8d9a1b1c08e85870b8e02b41e98cb3073231fa1e9c3a5073e31aa056c04309da3c4c1e980ac8b8f171c5e483a11965171e1d5839f1769047627684f3098a132479f8c510722171c00c801f06463cb41a4811d0d320eac5d88bcd1772140c1b6800302762ef234cc5c709122f241b680bd0262106208ec5c7091207ec20981e1023a33545f98cc71792326c21181c501a1047624481fb03c207fc26184c707562ec45de8b9b17724294211819716d6035c08e45c78b8e31fc1d58bac8b8f0e941d38bc881af035c06845c38d92171c2e186230ce518b636985930d31188e316862309f125363e78951088625323e7c4450f9d191e323816f087128365558aad09222af2133c2670d723c9a4fec597041e27f24cec0c720a1266e321867293331b6c2ee418186de06020e6c7250399019e0358066905b1b6c416472b81921caa4a9c4971e65056e1fa904d0952056a4a5c20f1fa1191e21b846f0c8e0a32374c4910b6a1ba2499c6d30b224112067c209019d0fbe24b83ee8a63082c03b8fe704d1052e01690fc828b14c40a5401d803a0512310c01d0c41121e00e84869263007484241b5803a06d20d6c01d0359155e00e8556923b007480748bb803a3a5a0a4c01d0291229e00e8fa08ec3007476c4165803a05922d6c01d0b59009e00e802689f3007427c475b8ec21d6c14c48a18d4e096a304c60908ee0ffa02dc05b0ef1225632188678c5e19ca422c55b0c8619d241cc65313350c4e27783128fd308345fb4573873a15ca32cc2390cb11f863438d86820b14d4082430d86c20c32078c01d01e1004625e80108f9b0c0457040fd841e03f2189c4f5062510b6223842c839f03340e747bb8db21eea3e3c20518a51aee16886ba8e83032c2ca8f2280b31b4c02c904486070894181874104811ac640186b08f6f05ac04247b38c4e19da3c6c6db0b6a3f8480a46b18a76177222fc6d308bd1a762e282768d371a74358869a8eeb00d4283875681c3007431386c301c219ba3a5c9190b2624723a4c03522d60c7239bc03d01211cc62938f648d33126c34c45a38a12168a393c50706391c8e1ad8e288e2b19141614701914e367474e83a31b211bfe36b85430e451be6107807d0196406237bc5010016148c7e646f185a60b6412d46e98f4e1dd41bb8f251589058e16381628dc307dc0cc46b5896a16aa089c6db0b6a044c3f446a18b6a22ea33dc0e71ffd044e3c281128c93191433945db8c8a0afa2ebcf050ef218f22baceb70aea3a541d18d888aeb0e6c2ba458d873a36822bbcd43073a33f22bac3a91b29105e20d86ab082d15c628390de8a671b0c339422b8a4e08aa23dc20f0201119e36b80e70b6a15147f1445f8b26421a22dc0c720a510ee3ef8709202910d6226867a885305ac21c40ff901e1c2c07f4427a02a2abc80443f381e63b3a1f8c64505820afc0ff81710a661b3a1f7c5910bb50fb60b5819887d71a8436743e987d2114c226891687d32a8c228890e81eb0f0407a43e78f6e2a721dfc2251c0d04fe31d813e8777069424c80cd17450ebe4ce84b6871b14d432190a8871315d42bb86ce870b03b42dc846486bf03240e843358c8a41f2199c26111d10c867888a72862313b4868429b8d9219d2131c94b1d85098651f82d713f508b65448900828b05140cc41a994623eea0d0ca1f11be1144511415d896e11d420d4133806a0c6a08fc45111d1046e01985010a4a205a02dc05b0db9044e104848f09ad03ee2978052819f165424c85da8133039c35a408d98161f743c9835e80fb083c61e40599e72175a029c16916bd) (ReplayFast.packedGroup 6 0x1034004408180fe00242068c72800f08cc148821b01561b2c338808118c6001c617815500fe00243568c5f0d1e13b400184c5098e455462780df0a3631140f0811909fe0b142f9830b16ba130c25c84c509920e3c626856d07363c6c3bc877d0f561cd479d875910a6212c42b88550b3211a432a811283c301fc25a800882ab13b403f80090a2a146c0aa81df01022ea46228c5f0156318c00184ff058a1b2c33884c5098e001c6179155189e17cc18584c9071e2f74626863d0ada1e04399885b0c2a215a0aac4c500fe002426184b6815702040038c2f0c060a4436581ff046604f411182c303c1001e055829505020204148820103fe07ec36582c118c61464003800318aa05545fd85ff002e08820aac08105223f2c5ba807f0012100c62780d718920d4c0aa4007810201fc004829518c6100c627820103fe07ec003830918920bfc62a4309810204945d480310a32001c29d808100fe00243558131052208040ff84c3098e07ec36584c90332315433a8635081a209427a8c4506921ddc1a38501063a2dd4196804b0f0608f486c42ff86a20552159c87710e6110c43c40ab810202ac5ea42a7802e40ca040c08104670a4478741db802e08ca040c2910006138406f8297054e04f4142821f19060d3400587830df6365c0ed8081172d0a9e06f829700060a44153821f1906365c1048b96854f1b2c06f829300060a4403f80090cea10343558d9712c22dcc61a82098cb2174a0f4c6ad214d079e4128c5483c30a3400d8f7a837f0a547d74081847e00b404082a7037d076e6318bf503062e5a0ecc1d9006a00bc5b741d997b200b45bc41c7830e3e6a007c7ab001d0716087891482ab108c0aa90bf211902b610081ff03f602b20d5c52f0ac10606162911a82ab108c2a840d7898e13242968367067d034678d8035106d02b662a8b8903062f9a055c2a901ad01fe06880ad098601fc05586f281a302b4261807f01562ab417a85c681570a4424480d10156087c20e80d79dde143c27040ab81561b1c24480d10d5e171c14881fb01ae078477784ef1721035e26384c51eb613bc87c83fe81a30a4424480d101560a4426184c500fe02b458c84c90b8e26d4318916f0442035c00c801b0722076c5da84611771035e24481c5085503460fd8f3122de0782055c0ab0b8e0a4406840ab81561684148821a815b05542e384c500fe02ac06b80ad030206ac1948489038e1b1c26281d90bd21aba0ecc60f0c4e232458e41c7898a01fc0aa80ab0b8e035c056818103560ca40b084890d8e123c13e85e9110225d4357807505a6189c81b89b88357055417b85c683033e8c462415585ea034624481aa815b06040688155015601fc05685b904f6265a0dfc04f050906ae0fd8f0f1ebe13840f040d183020342084c109032f00dc8798090830312240fd879f029a12240ff84c3098e13142648197021643d40c083d8831f28942468a1c81ab007c04840d182aa034403f85c7031e26e431c86d9098a26cc17b832901aa0bcc4d08c21133e365c39f418f8d9641f20aac4c500fe0f4c0ff82f7033203560a88218815701fc36584c5015604c406a81bf015a171c0aa81530652063c06b848f163629c483e81ab017a031c0ec88a88357082436584c520fa2c742218c0b0fb61c940e381a505e62b620c7c4c30d962c8483e8b23031e000c2a28a1e831f130c59086cb14e616d483e8b230dae131c5888639037e14ec0c781ab01ba07668b985648357130c2628b1903fe12e43658b5705e62b6c3408c210d822b343b9902b0355063e2618b210dae16d42638b11018e22ac2ee8809100a45cc3dc87a1085a2b920aac07f0986055406a81bf015a2c842da85c7015604c424486c705ee0ca40c786d71646189c8a6418f898625140ec84c70d96063c83e90c8831f081426384c3162205842628b19034e2c840c7871d0e421ac405e41d989860b4c50f415581aa06fc2e380ad015604c403f84890d8e131406b848f04122c6c4a185b50db611140f382f706520b5c7588b1d0b12233a06ac0d5098607a4055813105f216a4546815503b22f2477480bc83d301fc26284c9056607a4583848d05f22c32159c07f0986131417c8b2883d307a4055813100fe13142da86db05f245c418481a302ae1114106837903ce3ac41698af883d3053405541e782c242020d1c1a312850356055813100fe1b2c05685c701a226dc06a88c520fa26e426189b5088626dc2648ff9134645cc1ee40d580fe130c4da86db01a211140b0908100fe130c4da86db041a034422284d90fbe200c05685b50b8e1b2c17b832905ae26644dc853b0d2d02ae03f84890d8e07ec86081e1015a171c2f780d70b1626dc2da86db01aa1abc2c480ab118a111456340ab8b8e02b42da86db098a01fc4d980d709721b2c05582f313420bfc340907d117a26e2055c4c500fe26cc06b85c7015a12e436581e7041e133c44082f705e60ca44d08681015641f44dc40ab8c720acc055899f1346022c39f40d5898a01fc4d980d70b8e12e430786330c4e0ca44dc84430c72232c3dd80d50cd2118c0f487e691970b544ba48c9841a0b5c06a458b891207ec86081e10bde035c262807f0b8e162c24781c51192189c58e84431779232624481fb218207842c581c50b8e2f3417b8329052e2ea22f7c48903f643040f085c70b16))))) (q (q (q (ReplayFast.packedGroup 6 0x181a056c003025102ae00182b68117000c7c2408180063e2a03fc0031e2900460018120801f000c367400b8006080a004c0030c0a2502003c91d0ce5000e00183490155000e0458081001e001c10081ff03f602ac1b48371191e000c1628501002232ec0048fb700161de43bd8ee11de2037c09e8c5504763de4168822a8013003c03f800917ce02f45de810b22c50046055800f01160dc40018369191e2d8c040806f000e01fc00484c3098e13141f18403080a45b466c8be7187200d400580ad0bea1de43c1877f1e821d5438c87ed0cba00443fb85f11d76057c1028b370e72064206fc08102620c5481040ad810201fc004840322da336406b8c388117037c365807f0012020407e834b0116108c056840301d619cc040807f0012100c0078371000e130c26384c51ee6415466685e507fe04447cd85050a0e33ba075c08100fe00240568403080a06040038b9b17ea03ac01985f51cfa197c5ea40ad801e0dc40e38be300fe002436584110ce6001c26184c7104a054c05641c7801e0dc409881c7039217ac82a41c98c5e441c0ec41c781020c540e4418187be003a06fc00301fa022c2118081069601fc00480df00161dfc3bd87ed1de20604201813d0c6e313a0c0c08101be13840018501000e0604664916d1882045c0e38c628303020418a8501000e196c7a090b50bda106c0408007098e13148b683ff0222071c61740fd810203f400183570a020a140f380df006a06020f3c72d001d060618e877b1de218dc62440fd8992003c1b884c30631022e07e808b0302079c00180df0466061c62641e7899213141518391003e00648a5800e8303131c26181810546079c41242a3854607fc0cc80810696001c26381e702a62a82151c1790006037c119c0810a020b141a5800700163e6c3fd8778830302041a5800f000e131c36586730cea0dc43178aa082ab08940a140fd800e131c36584c91566219c26384c9000e2acc0ff90790301022e040834b0986131c1d9808b02aa03f486441bf9392114446340fd81fa001c2638aa882ab02041a583b30116001c263815501fa2aa20aac007098e2aa400786cb0c5e071433740fd83fe41e2045c081000e07fc26384c5073a0e6c1bb8af31572022c59d80fd20f2255207ec4c7098a130c59b8007157201fc365820d0c5e19bc859853b0d422ce2045c4c7098a130c59b800f00de01fc36c845101fa255404588b08103055404041818986131c2648181165d04ee1a8865b09fe108c09d8b1482ab003c26184c906de0c62040c08118e502ae515800e810302040078007098e1b2c26480ab069244fc63381bf02aa1134339825a837f02ac1a4808103fe130c26386cb0ce641e441240ab8102130c26386cb015606fc3398824844313d4277856083b3001c0ec41bf8102320c0df865f188906fe040800703fe1b2c3398220815702ac04086cb037e19cc00381ff044341e412d41bf8102320c007865b06e2000a055c0ab0102130c26386cb099206fc597894f089619cc59a41bf815602046418699001e001c26186cb098a13241b88369000619bc63384ff0cb621940df8b490ad20dec1c78c6a837f0c1c30d881310321cd43e1832b08a902ae040800f0d9602ac1b8866e8157003c1b880aa8303131c264894c815702046418699000e131c264800309fe196c30d88151de206040df80ab0f9e2542055c0811906000c32d800f0986131c055810f216d02ae007806f00fe02aa0dfc081190613fc32d8699000e186c40a8ef10302173c00784c30992022c1ee40ab81ce252a040c08100fe00240ff84110331020604080ab188a130c26381bf104a079c001813d047606a20f3c371001d06fe31780ab00fe00242018c6f001e001c26184c70d961324371825b0cea246c633842312262aec2278371037d0786277855e81d7131c26280ea83b3243c0dfc0070986131c5508445154502b6551844304b5003e0078093044202b40ec834918c601fc004820103fe07ec202916d08022f546178c55188a0cb406bc507037d003e0568b750442024c10081ff0986131c0fd86cb0ce631540d481e1001e2b7c624823d01ae000a007c6cb012602b46278673000e096c0fd820103fe31541108b7503b20d2403f8009098e108c007895b081e0cb45ea41e1812602b426384c3044207ec10081ff18aa2dd40ec8349000e218c353800301ae31241b6800f83f608040ff8c55189e318c622841b005e1c9c1518779001e30ba0ecc20103fe130c26381fb0d9619cc0f340ad83b2088404981e10a1e08cc17f914701590bfe11986cb03b2088400381ff05fe0b0c603823911b2235c14f82b118710bfe049822103b2078428786cb0ce60bfa119c233012608840ec81e10a1e1b2c33984c3098e197c0d4823905fe304a119c4c70986088436580930ce60c2441281d9000e096c154823311d608e40f0850f06da17ac20d8f9d22da304c5fc8bcf0eea2ffa184c1d904421b2c0498673000e096c154823311d608e40f0850f180e0bfe2f58f9c8467062c05641e18d9619cc00180df047e218c0c188ea83b3024c5cb8221000e130c26386cb0ce62e2432f882504b60d241198b730bea0aa47a981d903c108ce0038093172e197c14f825a844307fc0ce41e1800e2de473e8b9682ab001c26184c709922ad41938aba82270c4433040ab80fe) (q (ReplayFast.packedGroup 6 0x9f42b0852f04420b242ed82e502d91f9640e822f157e08c40b990268f9f1f3c1ae83591ea639c23e7cd331ea60d5c69547c39ec21c56012821a80f31c5437882d50f3e24ec03c88788f7730fc46f45c785ae171a3cfcd4d052e2fbc683457d8afa1bc448182d511dd1c56378827d0aca0b5449d896b0a8e3524365c23904f2076c70643f78e2a285a130c2610b262fbc252412f904a3d8419586cb0de20b1c16a89271b4e3cac0ba8f191602424c1fb812f0b9a1dde09580aa8ee714b42b0459791da165c46f474981fa1d24164c2c905a60b1c47842c991a60b244ea47619e1e19da3acc9250b2624a23a4c8ef13a60b3452445a183b21684745473f95f2214236fcf530dbe0862365c8251ec20cac40e86f105aa1b2a39cc5eb0ced1cce20d8475083d11e623c800a8b4b16945a14479883e11e420d47318c5e107a396c25b0d52096c4f782d111ad1c8e4d282cd14b11c764fa88de8d530b64354471593e60b5c46e46fba22e3d12225c44b0df62a0c48146fb888e114c47d46f393b229a42a28a6688c30e4c5ee42e785ce11841d183a91bb51a8637186a0885710ac1c746e38836107c65f84751e051b3e12d86cf13e6151455246cf8a9240122d0c5a11e9228842a18a2288f311e41ff46cb858e249a363c6f105922812360cef520e515f64f38a4111a510ae2be842a8d63286c50f46ab949a276c16988f68d530b3c48646a7894606f2225ca6111ea112c53440139ac6004c70046a5948e15144e846a39416288c22988de89e713cc276856089eb29dc47b844b14dd078627a81e08d430fcc1ee469988a225b449687e5119916865058ae90a8a2b9a2cfc41f0836128c1ff422d845a2a3a2c6ca7513b6151453b44f79d6a163474f449d8a02234418e400d86b20032046c44f0119080e01a820283f700d40fd4491892224ca189c49d2021041627b831280d701ac08242e1853e0b8427784ed1af6095a27cc5a10b3e13e234bc6d71fd9098637882608133083c04c468b80323a92340cec71cca035c6f646718836107c25583fe81ab006406a41cb953e2bac57489a3125e2b8c10281ca8cd726a424e8afe8cd312dc23c841a836b06d400545f1889e01ec69842db8bea17c20dbc023036e0b6a330cd2b075234d232aca03147a27e451d81ed140d169624e89c6875f229c2d241d783ae0ebc20f46478c8e33ec1cd8d008c8f0ea41ce8d468c7b2a5c1128aca8b93172420f4631816e0e42304c15d083d110630484410c6223fa31ac687001d18c62208449150118a6482849711ed11063048441089e23ea30dc4a3071d182647a8a65088a2982303c8391d36417a2dfc8f714de1114539455d8b7e1572142ce03047a34aa0fbc1f701761d820dac1b50509181636a8fd687f328cc47684451479075e20f841b03ae11e425b416f82de0fe2301c4eb09e633ac10e4011802202b420d41db8436086427581da804f05940138011033117f67398d7704b238622f8c3070e61130e50988dd088a283a1d9c4c3076609641e945ef808a054c10c45ed871e3eb41c845d59c363a1412c8d7c8ba727fc47682d714850b0614f82c08b93182420d446b83fa0662234c46b08d102d605a89a68b8f224403b8a168b7b143c28b9147033d16ae217800e8b4b161c27c459981be15821fcc3f908710ca61948b648b1714242d3432986523d5a2c0c6d70cd5048609081290835069e2c981a68ac71b2433943eb8a5a409a058c3eb016106c60d885a484a7160c12942ed8d160bb22aec5bd0c4226aa203c01f080d072e09c81ca8aa33cac6c5425385d2094a288c069045d1386352800e899f1b0c17282c08987130c67c835b1d810f9617b82f30432086c00c83e48993352c750835b1d85131e3228628807f43ac01f44c5811608d2261cd851b1a0d5467b44b98c22191a25ac3c709e112961968d0b030e352a24ac65f0e01098e836826288d73694678818719f911a66d28cf488c735f432d8d7e88c336a46f342e79aae357c1cd8d58849b0934173816500150ace6ef82b2885b17242e28621184d10ae2c0800e883b15ec27c4407804605da1f5c2e700150fa6351800e87bf217427686f487a72e7c4ab8d3d069a35021d9cd1107661c8c68943b3869a0d3c68b4389819a032c43f437b9b4234fc6c443798cb638720c8c1b1032216aa196c18b030637b20eac6c30ce1052e0ea800a801b061460787490f06003437d814a8633140440b416da2ea0a2c0b6831886570fa412d43298d46037a18cc715058614ac2ae4311a0c61152184c7c108a90bfe310800681d7188433940b3816e02cc07542c58882111446e40bd817a0a3215bcab70ff214ac2b142a38d0e06f2142c0b70729053e0b4800a811b083403d808c828f051c0a780f0834f069c3698495208a2a6c7ee42338bca14242ea412f85c204ba115c4a51f1d01a603480650015080e27f90d48403141c7dc41ff852a1fda0fdc5f11eaa1c9a0f3c6450ce107660ec8a6714be164453541d996622b9c2cb8b0280cf144435485e7212e3b6c65b807f1699000e00180668393000c8124145800605120e3c003203506c600183888327000c0d8419180060faa00ec003003906060018bc08163000c058413d8006101a054c003015104a600186048243000c2fe411180063fba07ec003206103ae001819281bf000c23540bd8006) (ReplayFast.packedGroup 6 0x64276851507ea0ce41cb8bdd128d00fe015876100f200fc37882d5058e259c4938f530432086c7878bef002e13ac1b9813710f201c4082896e826f09e41e4881d068d01c680e8137205900fe015876100f20d2438a803f1ea608647af901d04363c3c5f78019003613b428a811d00e204e41e48461129104e627782f91e9635546c18295170a35ca08ec5150a8a41b47388d7f1d1a375406b82591c6a0b8470e40719e1e01e47a9821b0a2a13bc10c801717de40743b0834912de164c7458d351bae39cc747823d01ae382471b81db1f8209ac13982710eed00fe0158071007e2fbc08e413789121b7a08ecf5300f2086c28a84ed1ebe11a410c80190ec2047413c83c91e6a0e4c1798f6f1cda2b741228a98823b01e47a98f0f06e6041610d851509de086400d901d1ea6106c3f083ff01870ce41ee403fa03a00ac01f80718a8a3c3c5f78174807f00fc5f782191ebe086c00c846905e213b428a82571ede09645a8403f807e00ac3b0807906922fbc10d84fb1ebe11a410c80291ea6111410686db0dbe106c24484d70fba1f6c3ae872500e206fc4e783f50b261c4c4e640718272030c09b8d051b920a640388305063a08547fb403f8ec22d4c2c9821b17de14545a8402b8ec200ac01f8333020a27e408e82f912e6235c4fc825b0db20bcc0f689f0823b235c19985d304b604744b98593041a0bc44f8867d0c0a125c4fa411d8b26083436c849b0f8e30a430287df0cba1ae445a41058ec200fc015811d11d6098480e88eb050e04c414b82931ea60864733810500362e12143c28717de37ba143c65d04323c3c0228dea84c3174c2c98615203a3fec763411d807e1d8401583bf023a0be436d82d712f60bcc50481ed877627d208ec5d30b52098201fc71500571d8403c81a9068a00ac16583bf1f6a20742379029023e0c9413c811d11d62384434866318b100ae3b08345035201e40158fb5103a11bc814832503523cac1408279007e047c36d811d11c2239443485b5041e039c232848d091e23b417c88c0823b1b6c1068451145228d444885b501ce1194246848f1486044e17c897a807f28ec4738a39144e16d436b888d183a0ec43d187a90f421d7438688051b3617740c2865b053900ae08e876100f200fc08f802b05f2189408988c10342033c24c85b5107e23841e4886882271d8408f834508a225ec09c81a10b2a12647ac8e9080571d8401f811f023a3c3c1a281a9022600ac47588ed11b2164c0f688db05e21174460402b88a2290c2c98e8b1a6a06146eb84110816104c74485371ce6125c7048525005500fe08e8761068a239c51c828705f218944bc8139034216540668f591bae00fc6c04287947228ec36b88e70c1e28f432a81130b2634d4178818512f2073c50f411d9e1e1d841a282c9023e0a1c17c83f708a2236446082f311b60a0c08e832b20d904763b086ad023a068414584991c650fde475897b041a068424c8f33109a3002143c11f0b520a1c4758a430b2634d40c28bef1bad0b2651d88e714060b2417c897902720bcc50382830eb6300a164c5a905910efe51d82d711cd0b2e1df88eb059623621dfc2d70d8d0d1612d89f908a2235a195c5950341047e08f8a3e850f114447488ed0c2a0a1a164ca390d9a28f4143c5931d1d071e0e38225050637ea0c6c40b1e3104f63b387650f0a200c7e485d909121624357412f9da62d7c042407980f2205c03c812f13a6278c09e89d911a6113c38a412f80f204bc4778a4f149617c480e82cd0a66158c07e8a48825f04bc03c8715027b407432482c8825f01e441b844080f31fec244876100f23d84097825b13f227cc46b86d9041a13543ef8709027a09f4429413d91ae27e410689f304b63d842b289fb0d9e352421a80770b6e1f9c443412f8ec201e47b0901d0ff61224097879f027a09f42e388eb11ce21a436c907b0fb61f7c40087090f76174c17c88c1018e0a1c0f7847a827b1d8409783f700f23d8480e8565027a23ac47485431d8a0a5c5f78dea827b1d842b2901d00f23d84097879f07ee0b5c2e386c71ea6086410d827915ee005c275881d068904be3b087c300f31d8403c832b04b61c541fb8549025e09f481787f8825f096c1fb8549065615946a486cb205d01e680e8761025e01e438a412f8ec204f40978f0f0f9d04f63b08825203a0fdc09e893b031a08647af821b1e1e005c275851504f63cd448480150cb6207411a83bf123d063649d83f70aca24e42a28f531ebe086c28a8b45125d04f63b083f7203a04f413e818d1a6e3d4c10c8f5f04363c3c02284690a2a34cc33090ca831b3e4c03a8451114504f63b083f70aca2bc410c8045027a2bf42a281759a6606146ea413d8ec2209410c80451ea6407420d8f5f08d204f40ba8da70c9e2c042e6800e82eb114410c80451ea6063209ec761104a086400d86c50c2205d479584cf0279184622887611ea6407410c804508363d7c234818d87ee2b2c308815f0c7a09e44528f93031a34dc6958d0503f6346231ec219002e086c27582350a2a3cd431e8fbc90a7221c13d80771dae27aa425c52d1dc920e6321800e906f190c80e86728ec340743b048178c0e15f438a43f787ee1bc449d82d5121d14de78c8ed3086e10e429b8b5e8ff7407436f47f98bd635223fbc5930bb11f9e13c89ea85cb3ce42ec416d8a16))) (q (q (ReplayFast.packedGroup 6 0x187c26f8618801b00ac3178005133616a4546862f0ca60034039c0e3094900362d48a8d069234d403981851bae055c00683630812103c73b8e7f1d12108c2d28b10801b3a3c1488e731cfa17d41508e36800b00ac03c8f610352047408f8105000a068404c85950932033c066882d0b6a16dc3ed88e1026a2352002c079020a23ac07f811d023e3d74015829111da164c0d085a9092e41b430786eb1182055c00686631876353c6f8808309ba0012006d06d1d1634d47448dd70a8210340068e72820b047403c811f03523d84015845102b2290c0898593034216a409c8105094905660d48f61034204e417d897a8273165424c80cf019a20b42da85b70fb628a44f681358f3a0ce41f983750759044e08e820d08a201e408f802b1486164c0d085a912a60fbc69a87db0d7206144008dd70c5a04160ab897a81ff01e408e802b022603fc17b88eb0cbe2d3429d811f03523d845b288ed0b2604140d084970dd63b2461d836d118221a425583c9021a0e3c380410591da2d34285855f126214b421b905907c6239417a81a7118103fe089853b00f2047408f8f5d1ec200ac09a8633065206842ca80ff06ce0db4082413580f2044c475853b023a047c36d81a91eba3d845b288ed0b26068424b87f718760d9c1b6880908de041440f88d90c1e3e22089c53b00f2047408f802b08a20834089818b030e0ca40d085951a1617640ab880f12f61e1424c8f328227047403c8113023d047603c81a91476239c08e81350cbe198c168818b030e3424501818d1aa104d601582f7023a28e403c8a3b0dae239c0158a3d0b2606842d4906d1a6a183c0c281cf1bae055c4bc411d91ce01e40d4802b05ee0472089c02b065206842ca8112823b28e451d8b65147a164c089865f05a2062c2528a03031a354a089cd35030a375c071c1591dd101e6015837d0056038c09a8079058a047401580e3026a01e4089413591d218bc22285330ac620e4517407980560bdc03c40ff9876126404cc2fb118101e62ac853b01c601e40158af90b521764407878501fe23b4823809881ff451c25240e380560df429d807911ce062c0158a1f01c60bdc51c8a1f0b2a16a40868d0105ea03344bc40e39472165444680cb01fe176203cc02b06fa00ac03c80e3058a044c08ec89511c5044e22788950985038e03c802b1426239c2248895145901e629d802b06ce0db408980f707ba170c071807911d2237c2ca8c3b0932125c46082fb11d901e62228079088a04742ca8c3b0916126424b81390c863abc82c8a36823b1ac43218eaf20b22be40c78c3a81c703dc29d88e71472287c60e80cb0b2a1764407870b0202038c1e182f50f2a03746c04113869200ac089811d079204d447488df11c216d40678098826b00ac2228135145e18bc3218eaf10a216a40824135888a083401581350b2a176440787851e66254c24c81390c863abc2d4862f020904e61fc82fb12ed04d644a86b0823b223c43488890b2a083422285d91116203c32187851d5e254c44941139472223450f859505ea0bdc4bc85a9021a03346c041059a6a39dc7398e8f00a215c204cc2f5118101e644a8a2e80e323fc03a889880571d84015857d0e2a1d84015857d06423d4c10c8f5f203a086c5f7801909da145465f8bdc80b7226c228886a805700ac13e805b00e201e438a809905aa09ec436891712221be4483407980e2016c015876100f2030647588e70db209f4434820f078e136446f810511c101c6015876100e2026413d80c105aa1aa440e88a0818306a41a2881d059502663b0805b005609f403c896710f20f1c4a489510196405438187090f421f7c2f58f5304323d7c10d8373003213b428a8325072620bc04c407180b600ac13e876100f20f1c03885eb01821b647a982191ebe407410d8bef06e600642768515064a0e4c5ee8871127e083c20f80e7091211942dc827b121503063b0802b04fa016c03c83c700e217ac43b894501963d7c80e84631b0501c64a48f5304323d7c10d801909da1454230405b805609f43b0807900b601c43788c1d078e27d406082d713f2221c4fb8ad1020b032c21d40c19476224451480cb202a1c243ef84d309a2126408985d280e31c5402dc02b0ec20414038802b00f2016c1e38f5304323d7c80e821b17de0dcc00b801909d6145423483470bc641b412c8f6f0836408c2d5405b80e200ac13e85cf0ec201e41a4825b023a3d4c10c8f5f04362fbc1b98019005213ec276851508d20c941e3839317ba2c8c4568b0b10b2215c10680750182039c69981031a563414383849d063a05f409a852500b504763b0802b04fa224451d8c1d035201e41e381a11452032c07381010e061e8413d89ed084e17ec8058245146a0dd450483f514a1041637881a9068a0b2c13d881c80e317ac015c76100f200ac2be8f5304323d7c80e821b1e1e2fbc38a8373003213b428a89b10672106c1fa8397007f2f74190402b8ec201e41a4802b007e096c03889191ea6086480e821b1e1e2fbc1b9801709d6145408e872d04c604dc082874a823b2fbc787821b203a3d7c7a9811d0e2901c63b0803f04b600ac37880711582114438a407180561d84378803f04b615147878bef02ea1c5201fc02b0ec200fc03886f105aa25aa038c03f0ec201e438a89591ea608647af901d04363c3c5f7841b06e6) (ReplayFast.packedGroup 6 0x17ac1be40c1800a00ac7a985eb02de030405885e9008a0aac154829f0baa05d408f81a70766154476941a78baa237449d823f04c606366d082591c55047e08f81b0818317a4060417d847608e46a4411b847e08e470640c182de17ac7a985cf000a00ac060811b046e0034022823905560aa40ba88eb11ba098c1bd82591c4a0d6c7154171834e0b3416c8aca823734c47418e6f06b6046a060c16f0bd63d4c2e7800500560d240b8800d008a0aa408d8239018205d66d2832d030609646d9411b91fa046a0b8c237005504e61688a00823734c47028e831afa39bc11e811a82273b0c11f8d4a820b3a842528680808b352c67e82591a2900366fc8e0f04b235aa002c045000a0034089882504f61f92039c2910bfa0054154829f02fa04140ba8073031a09641bc4113805600347a98139000a0dcc0d88ed3053e3caa006c139008a001413e802b02e206a47b0882501062c0408982f5001a0b6416681cf15a500367a582cf001a248a0d3c1a71e95044e00285e9027201140d481711ec200140158f530f9e08dc08941a982e204e4022800504fa096c0d482b32192032c041c08304c333cc11f82391ad9044e148808302260aac14f825900e5096e01582f5000a04e47a985e306e600ac15582a90836107c1fa842f09c212da11bc27b05de42720ebc2cd159d019e13e8066836312d41b941a7859e247a003c2f7000d05c6002816f84fa019c015414591ce21a446088ed08b6238209cc5eb000902661428e70808b00ac3178739000b0014155802a801b0b3c226891e800f0bbc17a81a6800b001c33b8045001a0014015816f1ea60aa414f809916020afc15e882512b219340b883730db6107c09b8f210912432415985951c263b7204cc16f008a001c015800505523d4c33b82f7001a02640a288250836073c0bb8139085e06c48368e131276353c1ab8d3c836314540d841398cee02640e78177027241b41e9893a839f113c22882cd159505160038f5306e619dc01582a905ea0bbc17b841b083e06f40a28431085e33720a2cf5306e60c3c09481450b9211dc00d8f4d0439051600781450ca106f600f80211fa6000a0b7c0070cee0114002802b1ea60aa414f841f05ee0bbc17a816f1e5620944ac83731f5616a429c883d026e43244af82b30b2a0b9c38080cb1aea1dd46c7416f883619dc7698373104a05bc1fa81a7834e007c0de8068834f08d47a784c4800f00ac155800682ef164c3ac82cf12dd026600b8451059a2b5200bc96b059e2492003c00700560bdc17780a51ea63ba4287801b0abe14ac29680df1e9e41642e440078056001c774801916ce001c2c2802b053e001c04c85db055614cc774801b002e0aa47a9841f05ea0bdc17781d70cd242740bb826d00150266058802a800f00ac155850f05523d4c04c80070ac614cc2c382f505ee18220d0c2ab0a660a7c1f88fa6831314042828e8a82fb00bc01a8d04808b00ac0d3804480cf0bd406e4045801a01140c48067000a1f3c01582ab1ea60a7c0be8291020a06847a982ab053e1f3c0e782430cee0bdc17782f5213a09e47a585450d3106862fe8033034107b649c85451275073e6ea8e711d1a035c71a417d9ea605f401541bf8056069e17a90fe80cf0624022800d00560a440338f531dd21d1c155829f003200a40d081a7169a2d9a0d3c02b0556158c7748291001a01140c480671ea61d1c14f80290342006c00b80b10bb60bbc20d867302524274321826d02ee11e20d0c5fd002a05d40c6844d01ae063e6eb8db104b235520c6c5f50a0e422c73e881906b21e0469a85f719e905d671b8e1504b235ca09ac57f0b0601fa097c46f025d044e70e8d0f047a37da082cd7f1b0633d46bb8d730cb6210a041cd7f19ea08f46b24045805606240228099019e0df4082800c808b06240158ee90e8e00640338045169a044a022c00d1ea606243a3806708d2033c12c8f6f00560aac04184450089019e0c4806702e90416228808316aa0412058c26b05de094c11b8cd104ea003c15d80b0820b251c2c98b2a808b0bbc3398f7f0c862f745898593162d0036002802b001a011404c8135055206344b382f7020a0aac836418d85b2033c5a7859305ee2d4a09ac099008a0034002818d12ca259c2a281351d15063604c8189019e020c5464189855200aa039d06d1a6a39cc0398e8e82fb0aac09c41759ea604e20acc0750416119a09ccf21083d047e1b98f2b1da5047617b85a881c71dfc32d8308808b0034002802b169a038c77487470a1e0064022855f1f3a14ac08e860f054a0afc09c811f12ce0b3c49141398a76044c4b2896712461b5c31d86671046200c2ec81358b2a251208ec00d1ea6143c2af852b1f3a3ba402280190e8e038c5a680050056047408f89670cbe32fc3808944823f0b641668ad3053e0afa08ec00d1ea63ba402280190e8e038c5a6802b02262d3420d841f08e22f744a2411388d2033c12c8b671edd04164b2859312d103fe086895e81c70ca4006c02b001a0df2067c4a516a10036041800d12d225942c9853b0056033c7a9873109121764403880108be0bbc49540cf81c600aa04cc0830b5101ce7ba85f51c6d0036002802b001a0bdc27985a3151a01cc69a807b0312061457d8ae515fe375c3698157135219ac63d82ef15ad020e17b802a801b00ac17b800c80f3)) (q (ReplayFast.packedGroup 6 0x24c32b841b183208240db81b104fa0f3c1e585e304f604a42f6822702e21f9407a86a30e02069c17341718836167c616800881eb3d4c041886f160205c41d9842f0862003c0de82ef05d6086407a800a837b06f47a78342844f3d4c3e78bdd00e6072a104c1b70412195c0498f53000a3e3c1f2823904f209b4137841b0946388c11683db0242002411383f2847342741778f34846f2f743e785a0845b0f441b9827f04de09b40908009044f10bc00782e90b061a32104c27b046e3cd20e7ca150b2628620dfc73f20da23aa0dbc0050bd62d340f0856507a20db41b3827f1e1e3ba4052850f05563df4177801900363e742af825704ee14ac0fe843d0b3d06c6002816f81fe3e3a036c06d02dd069e0c3865f11d50636328810482a3054c0a8824d05f9060e2b38a22829b09f41ec40fb9fb209fc2e5819d01f609da08ec6c30c7e0eba006c153029a00340a4410584a6003a02dc5630a1614a2027c16703fa0bfc0a485c50057093c13b4005800a00a62f7819e801b06dc17e4005805600a41be800d023a00a4002802b00b6278c46989e513ce12ec36d804f13b2150c3f48e831a921f644d2804905de0bdc13c89d713d2274440e85b71986277a027c00513c6234c106811d13ca1b6c25d800d0056013c4d282ef13ae041417b827913d2274440e85b713be18e430590128287172c1f9813781e63b52027c11d001a00a40158025020a03dc17b82791ea61bd41b98abf0b52013a082c11d000a279446989e3001a00a444290070fba1f643dc87a11ea60dcc1928c0d0762277c19c89dc80b7003408e8029000a047c7a9805b01f201c40828d49009209e40d341058a8e1bca07ccd311d0639bc1ad86f280b700a40068f53023e3eac1b985391f8204dc08e80050056016c03880c3030620f407c810505b201d453b85771a75041648188f70a8a13da07ccf530dea049487a80dd09de055c33840c390d60b6444d407192020b64547405b801a00a408f8f5306e614e47d5811d000a00947418e6f0dea35f4061883d1e8e1632006c02900560df4002811d045a3e444d88607005200ac7a9837306760cf419c805b05ee09e409b810d064216a43f28083001a2d145ee86610a8a1a941ba823d028629fa02dc9b10c0e0ce4192822d00b6060c0c68d3300e201d408288f901f21a0a0c1c3250672060c2a282d911fe316447c41a986c211ba0c6c5450307240c53f8075041631da08ec02b00520df408e827d0052001413d8183009234c40c6811f1ea6069e55f8af7034323d416c8a68831b01244f188d3110a30744f389d115a203947e7418380560bd413d811d04fa00a40028f5306e62afc08f89e311a630744f389d112e21b641b983c7064a27744ed849907090476014802b06fa04720becb4501060a1433083a9047a382208ec00500520c8413e805b1f2226c4015827b05ea1f9406e80830192264c49b88c2805300a401585e7023904be69888fd00ea225a014c0290bd613cc2b2802b0183143c48e8866805300ac7a98ee9014a006400d85eb06ce00a41e4827f01e60fcc2e580c1010a18bc35040c18a1e00ac7ce827705de3dfa014c5eb014a1d1c7a980290a760014015817d08d2030447e8c8b094a060c1d48d3a818329d45398a6d041a3ff2042c5550c86021409781fd018105f647f890111f21b6c2da85dd101e1e1460282f70c5104d653b82d911ed041647f890110d61e3447c405b80b62262014c005005600a422088950c0d00a61b68028818309fc3398623026a1a72014c0c11dd2006c00c80a50e8e17ac002853b005618bc3988489020a24d437185bf17ba0b9c0c3890111fe0bd401488c30bb23fa44164105912a00aa060cee90032143c3a385eb000a2d344d88f911f3a157c4988b010a5a10dc82c8321072a2f7440d87230806125448140298c5e158c29980fd005224042df859105ee2412014c2cd14ae111452a400d8e46240c16788f0800b3d4c01580c1023a0034015837d005600140d0800c800b0034015837d001a194c0608005005605f477480a50a1e0aac14f80290a6604141a48598820b04140c681a9047234ec6838d4d034e348a0d4ce0b1b5a38446ff81a78a0a1d5a0bec2911a623a14737850502fa1d1c47e87e30efe0aac14f87ed1d0e422c718417d804a0d241a785610a5a39d20b7cb01067e0d0429a82c2801b00ac060811d0019051606680cb10f500360068005005606fc0a2816f016201142ea82ab055205d4475817d04c505be0b780f70056001400681bf028a3d4c027817d1d86352c75082091c1d05f60158005001a06fc0a280c10319013e6988e831d0a23f47378e05009e3d0c113416f8056001400681bf028a030413f825f02de02c402285d505520bd417b817511d2239c43488c1152623b20b7cf5301820014015816f02fa063617b873e82fb13247618d4b1d42368c707850102fa032c43a417d8cb21f8a0b7cd311d0623f4737880d1c09051608f80b1008a1754089c23f031a044a08fcf69023705f408d8d0c801b030419480c10aca3d4c287855f1f3a3ba400c80a50e8e2d34002802b023e05141e483930aea09e43018045001a05d411c88de828b00ac00280c1169a1d1c77480190a1e047c7ce80a51efa09fc0b7804504ee00340ba82f505ee03cc11c814482df2d9c015411f96ce1752060c02b0182) (ReplayFast.packedGroup 6 0xae077802a80ab0a5402a40b9860e1bda05ac5cb026d02b62458962801b003415e40a9867610da052c50116c102665218a3b093625ea045c97b01922242042c5090ee5020e2a285d880ff04b47cc40738af20ef40da4071873a0ea475e4017802e166a036c23101161a24118822f0a22022c00f8021054501ae45580c71369016e107899c8093012444f4059944604e446f404987120312014c6410239005e79e831a801b07f40fb400793ea1c7448882d51291001605480d8800701cc7a98029000e00140b7804904f20f34042800300b6001c00b800d13b2234c4ed89e7193e114c0f1400d800a3e3c001805b000e005c006857d00b201c417a82f700da047c225881d0946041c391812111861ca447c400d8006016c003801701f2003422587e502fa02641ac8a5e8093001c02d8003000a05bc00b827f00920f6c00685cb00fe005c0038003009200340028f8f0912016c2be86e7095e128c177806b13ca221446989db13d227844b8820b0b221b4c1af406b810604d2027c547151d000e0028007078a0f441b9805b04fe3e3c02786851ec6067c7ec819d09e2000c0ee806b1bba13840a88276809f001c042800500b60f447c7848902de0f1400b8105009e15f417a82f705de020c4f2888511a6279c4b889e913ae082c36880c92085020e03880c301060b6403a899316aa03246804083918624144798207019239e2027c017000a001c1e8805b078a04140b7837317ba0dd4041817d13ca221446989dd113a082c07387a90e1a1b9c0274083817213c41fa842f0855016e014801704fa001400383cf009209ec0b785e3001a016c03fc6771ed618bc3a4405b800a0f3c13e80170afa0bd402c806d00b6221446989db13ce25c422980c906f501b600b8abf0fca112c57b405b802e030c041811b10de207408387230192230a02cc1a113b100366998d2b1a6233d41ab866114bd001e0068005014a03042de8059001a00142f580a500b613cc0b78f8f002e128c003827f079a0e3c03686730a1e2472036c62f082201fc355816d0aea0b9c0c388ee800f3e3c25186e70bd603d402d822109e601b433985330022190c32287490b3e001c05a827680db19b4310807f0a5e14b4067827680b316f4002806d079a09e407b800d0bd613cc0b78f8f002e14ec24484db09460e3c5ee8a5f13b629d447b8a4514f229c403d85b700b233d46958d2f0b1e00cc37d406d801a00142f580f51f1e09fc1ed80ad033e03ec0ee806c815b003405280050bd613cc0b78017009234c467a8d2b0cc2297c47b834b089234b4537852d0c8603aa052c3fb001b0db4006404f820203244b8400d800a00341e8855b0aaa156413f804f000a136c0068559002e00140498673123a158c29983d10ab60f140b7853b01be044c3a482f505de02940564121920a27a41668a5a815b158c29983d1015a0b9c2c38575030e090c435890511860c4c4794113802e14ec002800d07a2156c1e280df012605bc5ee80050ce6191432183c51f1e02b425185210c620e4400f8180815b19cc321863f1f1e128c29080ac81bf225c47b89db14ea29b453c8075041616d407386d31fc5003600283d1078a0f3c0f0827f1f1e05bc06f8f63033e3f640ce814f03ba059c2ff84db0019041e53b89db059e294a006cfd9033e09fc08382770d8a0032083cfd9033e01b400240df800a3e3c2448b4d002e037c2858105020e15f417a82ef02420bdc08941218c363e3a089c7010aea197c4818a8f11362a445aa899314ba082c0c386d318f5041e7c7861b17b9041644b88f714ee276c53a815914d9037e0028f8f169a005c2af8f9d195e14ac06f84e1020a09dc41881fd07d6044c083857c8227005c5ee88f713b613d409741059f1e0ba4082410785de04162518f4e80e701140024017802e01cc04240c18a1a17ac279891d0ce610347c7407380e6005c2f584f301823c3a05ac0b5001606042038b67054d02b6056841a81eb041c13f80f30e7902b6056859e819f0ba40828f7f04f20fcc39e4073802e01cc042c0930ced013e0ce8053009e067a039c0170ab600141e8836d06ce3c3c04986571dd2219c042801b0c7e167a00bc029002d01b626d8150802f001400b80459e523e3a00bc2090cae024c7a981b70362001400b85d5008a05d403688eb04c630642cb406d8226011200bc65701263d4c0db8005183203d400b81bf0e7e033a00bc005036206dc049865704123d4c60c8f8f0962128c07a812900e6106c00b82790e7a06f407985cb08d209840088121001205141d98ed3085e10c479582c115ea002a00bc005036206dc049865704123d4c60c8f8f0962128c07a812900e6106c13f83cd020e17b400880170fca167c1ea8008802f020c0d38145076601b400b818902ee151c7098bd2828b0764131893a80e73d4c3e7823700e607642f681cb1b023a2c5a883cd03da0512094c0f5000a3e3c25184b10cae024c7a98c19041206dc0d8834907a20f141b9827f0bda04a40de8469044e020c0df4227812609c41398ed309e200440908f2b053e0a3c17180aa837b069c7a5865f04c6198c12c8e2c834f033c0c3818b04b2340a0c4c94902e30b3c49041299ea6001426580150bfa2f740398189062e086410d877f003613bc3e0859f0842115422b906d08c609647b740f5800a3e3c25184b11ea6)))) (q (q (q (ReplayFast.packedGroup 6 0x3ea4140833501fa19e4267898305fa0b7415081ef0329013e03a8991009e263c03d8077932a05944c34075809e263c03d89950daa02344c98075131621144c287e90fbe1c2413e887d00ee083404b4075809e09f443e898f00f6265436a820d088a13643ef870912e201d404bc27b02c5023613e887d12e2013c4c7807b132a1b54228820d09b21f7c384807505b240e462d407b809e263c106897101c2261403d808d04fa21f404b89930db20b6456889ad0fbe07c47ff4097811a03ec31380971316190c8068557001d025e07d808d009e263c07089710c4e039c4c08097130a0834075871b0ebe0bcc4c1884105ee25fa073c0fd0aae079a04bc08d12e203ec16982cd12fe2604263855701f902364b880e1130a013c4c780e7041a264460587dd0e3e10944c0808d066a264a046c04f131e08344b880e701c2302c4c287dd0e3e10944c0808d064a025c237898a81c303844c9897105b2013c4c786d901ce083426c87dd103e03b44c885450b021af44e540ed809e263c07089930db2039c10684d90fbe1c244b882d904fa21f403a90391585025e4b882d9009e263c36c80e7041a025c41d854500ea0542070c0e712e2013c4c780fb01c203f44c0815f059a1ecc2ad899100061b6c0378ac281cf013c4c780fb08a211142278993131626140708838809f039c027887c81cf05e407b80ed028d013e1e8898512e2039c4be827d132216dc027898b089201ec2a383cd025a2622076c3cf01ee039c13f40eb82c211247bb40e782f2039c4c48279078a051a073c97104f62644073827910f9039e105807501ce040c381870b0f42203c44e898706ee263411589950da61644839404f81f6013c4c9864301d62644076898507a20f1443e898901ce003c07089950da6261c4b885910d82405a076c0eb1322053c43e83cd131225c42a3827900f625c44be80ed103a26041668302829f05e407b8349028d03ae02789930c8605e413e887d04160f3c4c28077029e03ac7c7414f81f6003a075c27d01ba261c1e580fb079e190c273814f0c1a13ac2a981910cde103404a80ea829f19e4244827d10fa0f2c4c4898707c611dc4c6837708da19ec3e5404f809e26140a783cf1321053e027898507a221f41e2898902b225c2027c04f029e05dc4c8827b12fa16e41e5898882ef21f403b83490ca605e42e7854312e202542b282d91a65053e13e89910b6e09e44be404f809e21f413e899104d220243a1881f04fa264436b85431c4e26044b8807b05b2053c5f5404f80ee082c02789810dfe1aec4c8872104f61c240b1ced712f9013e027814f84462c02027c0770692194c0a780e512fa09ec4c88971009e09a416c87450481053e10580770a62040c4c8870304f6213c0b140fb81f6178c08e83db0b9604742f1827e825b05840a787910f261acc40485dc81f705dc4c880fb0aba264a07dc12d023a05dc4c883cf131e03ec4c44177825a26242d785cf02ee1b5c0be898f1f1e261c26d84a3132a26342c886e9207d05f62e78177025a262408e80fb81f621f20bbc99302fa14ec4c8812d131205dc7c784db0946261c4ca8473131905f614d899282ef047443e80e7131e264436d85af02ee05f429d85dd0f1a203c3d383b50742261a0bec11d085a09fa0bbc971131e1b6c08e887d041e16bc799915d0fe614ec216897c825b17042e5819b023a21f207dc20f025a366c0ad80fb1185058e405897c82b7004c4c3412d81ce16bc36487030e121e843ef83b700fa2b441928443118640ec4c540fb80ea25c2009c11d02b62644009817d1329004e0ad899105ee03ec244848b131a04b413d8012825b03ec245898d02b6264408e887d041e1b64814898b088605dc26c401392fa25fc08e887d041e25c436c865309962604036812d044a004c4c584432002058a009c98112fe047406e8b2707ea3e5c83f84f913060a2c141801282b7047443e820f12e215140b2899505ee03ec4bf848909160b544c680970d0e262c1fa902902b641fc24184810a6e260436481f91efe1d4413b897c81f71b6408e887d041e135c3ef880312e203ec041899102ef1f7c384811d10fa083c0ba40fb8b120bdc4bf82d50db2047443e820f09ae1f7c40187d90ed60bcc0bb89831322151434b80fb0bba025c4c4860f0d7a262c5a087e1130a26347da9041130105de36c817682fb1b6424b887d02ef083c26b87df0e1205d613d897d01ca05be081816d80de000a0b3c69b210e260c30a82ef12fd05962c88497023a1bbc43e4151932209f443e414f88923fc20a3c095000503c60b2825704aa03c40c94145852a0a22058c26b01623cd2048c01b0042024209fc4b3018d04e62d484b307c104de5a5832281d7191c0754135a2123c5a097cb7d025e3aa42818ea6825f13f427f8eaa8227073c4ec404f82261bcc64f804e825b25f44b88985131e264c09f898080e301c41d18e9882531ccc1ff41218a0e3cba08fc1650292066208ec10f0005046e89f88210c963d9a082c4ff0209044e4f38c9f13b1041e08b82da820b196c30b410183aa121207dc7dd0fbe207c40181af0ccd03e629086311ded03d636a84d881df11fc1c840eb9a7a34e41d18cf681bf11bc25c40d98a020c5a067c5f50171031e1e785a8818b12ec25f84c1165d030e0fe81470331030648e86750aaa0bfa054c64b0151) (ReplayFast.packedGroup 6 0x17d408b83a9017e17dc06880bd0d261a443bc877f040a07043aa87ed03fe0514845815f1f8618ec3b787710eda1d8c0fa87eb056a026c2b5805481d300d407340a188ea388a026c1fb01ae08143aa8145034a07fc2fa8117042a00d4182882b01d20b7c2b78735009a03b428f87cc809b013405086dc81d318ec180815f022e085401a83050ede1dc43b68763103e07d43f5853f17c203a428f85d10ad609942dd40f3834a421c2538ce7106605fc02681f481e31d540a240ef823204d2076c70f104e2f82075c03b00c6452a073c1210e4d036e28a80d58af2447a05fc5030c3a3ec42fb40ad80c60d9478f40718a460d442a7404f80e20e6c1cf804f1ea63a8a027c04f00e20e6c1d180ff1b1901761548f6c809f01c41d180ff01590016085836f00ba10042148005009d02b639780a50802103c1a4836119fe367c6ae8da11b26046421187c90e22430c4154071815a36641d58eb90b1201c420780ad1b320eac75c858900e237940528d450e5e10041b08eb31d6a02fc75640ad821a03740568e99074a077c75c40ad815a14f46f240ad80860c5409890ff03be3ae43978edf014a0d846a28eb5030a049475f869501b6067c06a8f8f12d2110c056896f0366040206ac0d51f1e25a206dc2fb043d0356056848712b9025e087809680cb019464940b7816e03ba058c36b00ed02be13e808c81231a1c740408d808a448203dc62b0ab219da02fc50f0355005e00b8002807b04e487f4005821600f40318137011a0f040b58ef7035a0012029c0450b4d005e02f8df300763c2c6fa8017021e365c7a9827f1bc2097c03d836900a637bc6f18d610f4a1de43bd8ef91de209246da80b11b5e18dc77d407b9ea6378400b805f1be600ec7858df5021e365c7fa90351bc636bc17b8dd9069a08ec08940539ea600740298dae802f00ec7858df504fa3d4c6f0801707520e6c6b080db1bd1005e01d8f0b1bea017c6f984fd0b9e02441a48f531bc2005c6da80b11b5e14946ec823b0632079403d87f107be3b8412f8efe802f365c77d80af000200ec7858df500be37cc27e85cf01220d247a98de1002e00ec7858df500be37cc27e85cf01220d246cb812301aa00746d7823b05621cea06ac05f1be6035404840af80be37cc0488d971df602bc06ac52306d2378a057cf531bc202441a4805f1be600ec7858df509fa0c6c3bd8ef10b9e152c3318dee802f15bc6b0807b04b2005a048c03b04fa3fd46f180d50122025402f8df31e1637d43978de1069a1c5c79b84ed1ac20ea40248a5f01e209646da40a58a36429202fc05f1dce378202fc5eb20aa0dc4110810f122a024418a805f0f6e167c1f0405f8bd641541b8838d0ce5015e01b80da80a7043c01b80db1bd237846f78dd91dd23c2c6f98df50a4a08ec33183570736029200ec6f509d6043402b8061154e014c00e80dc808302bc020821680bb39ec858805d00be052a070c0dd02ae3d7a056c1a3092e02b2069c0d3043d03061ae84e309be08fc87240bd806a05047aa8f44816b0db4397409786de1cda047c29f1b2d02360318365011d020e087836b1fe902066cb800280ff00ec78f407da2a2000a03dc0350066358203ac4bf097a2c3a039cf9f1e89011608e80730bd201141f04073808a17a408e807d225e0f7403a83f305e602d403e85e9023a44bc1ee85cb0a120fa42898fab09d608d415d807506e60fcc079807b05e6002c039807f0072105a03ac075000501f608e885e80f717a417c85a880ef043c01d8ff480eb0da41f0406d8bca162a027c11b085100ae0a683d68027004c4c9804f131e3a4c4c6898712e200ac4c883cb04f617ac4c4897d06ee05543f789808057013c4c789871d26263426d8995005616441728490809f013c4618013132601d44bf811d10fa25c403b907d0c4e0cd417986c30c8619dc4c0806d1306262c29d82c7132204f44204077809e230c08e887d041e03ec009899300ea05b44ca86d505fa01dc4c8827b12fa039408187090fbe135c2448a8720fe1b942ef83fd0c8a045405e82ec80eb16f41be402b809e230c0098993023a173c13f800312e203ec29d85470cee1fbc7b589850c5602040448087018200ac08f40138ca625c400989850a9201d44c784db1f1e3a4c4ca8489131a261c368807b088e262c03e89910b22321c403880102cd01f64b883cb04f626244be837702aa20744c0407b930e26144b8816d00f60f2c13d898912fa0ddc1f38155064e260440e898a80f7261c4ca89910aca16a482b4013809e230c009899509b601ea009c04f1186004c1e7807b82b6263a009c9711322261c02788c3002616444c780831d26203c1e2898d0dd2262203ac44d023a21f4107807b132a03d43ef870900ea05d44c8407b80ea264408e887d041e03ec03d827b12fa0394046899300fa1f7c384816e811b03f434f80e680f70bdc03a899100db25c44c0897f058e03ec13d82f312fa01b40e3898280eb01ec34780751326013c461811d10fa083c60587df100621244238971010615144e5866500260bdc2d885b30a061674309897e80f7265403a8993023a21f41078c0b0fbe200c4b880830b22261a03ac11d10fa083c60587d90ed61f7c384807513021f743b180fb00ee0bdc179897f130641044c686350c86262c42082c712e101d602788c3023a21f410780fb02d2)) (q (ReplayFast.packedGroup 6 0x334c646806101f90116029804500660d2401e80010e4e1de4780806d0752339464c837101f62e4a036c4bf097601ac1e483c7078a01dc1fa8b1080d7130425e84bf20ee2c12029c045069200042838573006600f426084bd06ce1c9c035877f19ca32b43ea83a920ce0ee40298cda80d700042838573006600f426084bd0e4e012c3bf8cd3194a1f541d490670772332c029c475160d01161a4800100663f7c01e8cc501fa1de4780804519120d9c660804b197101161a4905d01f633041b88b82807b00047e3803d00a617a41a48ba7097e12ec022808d1776169c5d0865f0af211545d987bd1e0a029a029c03d00da014c26084bb04fa01ac1e383cf1612032c457406d8bd2000403f806d0a0e00f41a485730b521a3c04d86ad195101fe289803d06923f1c000836106da01fc06a80d880ff0db41b085130692130425e84bf097601fc6468baf192a027c32d84550f7a1efc7828815014e0e1c60d84e522461a3c082407f8a26429426084bf00fe417406dc33100a22e3a03fc78b0f121f043cc80a701b641c403f8c2481b701fc60f40d9897e12ec6568c85194a031632d808586224172036c03d0692130425f804500da0dc41b38b7718ca014419887890f3217948908795182e029c634406d98e23f1c5d5803d0002130463c865b00da0f1409f867714fe270c0668b0a80db12ec0368677151622fc0658b2280db00f426084bb079203148068b348093043c5b4403d80da00f43978fc70002011402480850a0e025c5dd8bbf073202bc5e185e501b2124c28b8b6881b312f425d87790efe3c143ea80a701fe127a057c4bf0976196c1ab845522ce0362042d14917ad01260008fc70e5e01b4022808501b6038c5d58c71009231c41a881e918f1012626084bf0976012460b80a70f361e5c3e0878708aa4174197865318f214747d24049815e15ec35a804881c7036c022850701c62eec1a580e7014e040c5d040e7898212fc3cb8f050f0e1de4093833081b731940718bae810b0114036803d0e5e3f1c00080e7080a021463690690f5e1e640538103182d021602280db00023f1c397803d00da039c20281910a6a038c5dd8bb720d202143d7868f0f3243c4053841d1741039e5eb80e31731036e2f08ca2810b00047e385f320d21ec43d5877f1026124c0828b6904662f0a036c72f01b63f1c0008bb318d200cc0368ca9194a012c0f48cac80db0e9c0428033008a32940258cad0bca1dca01ec72f01b63f1c000806d007a00c40738c69194a012e25f84bb0095039e0008fc701b61cbc03684ff007a025c073879b07020e8408040e7807a039c03641038bd24482073c4ff012e1f5407381019e5231d2073c4bd09760e84250403d80da2eac5d9803509fe00f43bf831d06ae2eea01ec5e90faa16a4347803d1e422efa036c4bf0976039c5d98bc30a1217940369121127a2e8432980a717762e9c3cd81870f82116207fcba10d1e26f2073c0e718d232b42f290a70d1e026c7908ca881cf038c04f8c790bca130425e90a700da1a3c2b4893d070e194c3cd8c430fda0a5c03c40e38a0e025a063c65b06ae115204dc4bd097618041d38fb2812f0e742eb8380810b12fc25d850700663d143bc877f1e0a1f041c08c4b194a321432f834b08a901860e9905c80970d5c0718726807b12f425d8399093d00060008ced009601845e585e9007901860308cb50002036c676407f8bd20232030c04b00c201fc5ca804b000233b41ce83810f2e3c142f487870ef203ec2668c9d010a33a203fc00122a233b2035c4c109760f3c1e38a7c809700046768515097617a47e380d51796012c1e283c90b5201dc256806b000233b428a80d5196a3f1c5e5839d1ea6320203bc6bf097a07ac0f986b709762c6454288b70e822d1a025c00119da3f1c5e5851501aa17a426084bd0096031c259807714f62c1c06689be80ef000467685e90a2a03547e38bcb009608ac063404b898212f425d8b3314fa2c242d480cd095a2702000c001009632d41868c8100822f2c1d483b9098242b4615825914d9018e031836900fd012e0258077190214142b9839b01ee2f2c3cc877d02660434070801680ef3b8c000404b80020d2404d8ce900962e541ae8cd680970d2403b8001993a00040258ce9069a0d5464080a51729012e1258c9d00020d240258b95069e01863978c80809732740008349098212fc01d8ee7021e3c7c64090350096304429383371e02039a000c0ff172a040c780877900023b9c080400180c23044674800104763182000c0ff172a040c78087f100c230442938ce909fa00043c786ed0452153412f85cf01a1018607f8b9502063c043bc8061012e0406640810119ae1e945e5400181fe2e540818f010ef2000402580971902040407e8bca820700ec26084bf066241740258ce906e23c7a080c0ff172a130425f810b01c2005c08087791e020cc482e804b057233a2080c0350a0a0c7207fc4c1097e0144198878b0f8212ec66b84570316318207ec505220503ee26084bf00a20d3c19840f787360dfa07ac0f505b205c207ac1d7129100f6086803c81db0dc400140e997de3fec6eb40e78ef217da035c06b14e5014e2bc805281a3047413f40bf8a363c4a05ec35b01d1026e287884a809b140c2fa802d01ce08047a086930d221de43c1877b0e32013202ac035060a) (ReplayFast.packedGroup 6 0xc403f803700560014200803d00020c340218b8b16fe00d45c940438056010c0564037805602945bd4031806200ac7e2803d000233945f68ccf19b600d4656830d192a00b483a8b8e805b12fc25d818506a61bf401b4005806200ac7e28001097a00140288bed199e33040168185009203ba028c02b000212f425f8051197217cc051804b19190146037802b1f8a00041ae805100970d8405f4005806210640158fc50002012c6608cb9170601fc1b790a5191213ac00290a8809700ac00090690f56204c025836f0211012e00085f300563f145c78b8722660126148909880630434018404587c60d74028400b897e12ec0054037898212fc81e403181a600aa017c409005700c4024802b008a00bc02e80e1006d0116000803d18fa00ac63a803518d200245d58049106a00de015841e806301240158009007a00040188bab18fa31d45bb803500ae31a201ac39f209100c602f8049005600dc5c5803101c22fa2018c03d0056337c02480350062015c654403780be00f40008061006a014c5c98037009633941b88cd300da0112025c001006a014c01e804b19a5018602f804900c203845f24061807a01840708bf080c3000428383a500d202bc3ea877f062e0d2c030806b01c22db2035c0e101622f6a030c0e117d9017e0008507009200ac004803d178e2efc5b483a520ce1f443ea8f011e0a1dfc07b831717660d2481a8b9d010a2eec5d780af055a2f0a024c05f021a0024024405f8056002402f806080a7141c029405f805e017a034c3a520cd01860868baa80bf043402ec0010a0e002401e8bc7177e014e1d2807320cd00ae08e805301ba00aa029c1df005501160418c988057002401e8001178e2eac0158b99006a00c45d98bbb00962f0c20d847501421da42908053008a2da2029c4bf0976124c0c2835922d101162878009097a0dc4058810f175e40d40e282b706962e7413b8ac91422089454a403181ee3c745e2402b801200042028bb720d21ec43bf802b16d2124c5dd402b80120aa40008fcb17862eec83487ad0f7e12fc25d80c68013000402280610a06002401983a9063e3d1404b877f0faa014c0158ca1197a12ec65c80af198217ac01884a315ca0f841ac810f170500c626084bd15c62c1c1a583b9191100ae004800100c2140c1d48097008a00ac018805d080a2f7a02ec4bd08ea01ac57183b9080a2f6c1a58be4806300cc28183a91e8a1dfc3ea80530f821de478084bf0976332c0578cdb0062315c5c5865f06b21152015c00100c20024019850307523d143bf87d500a61f043bc8f01008a01740008061008a002401583a900d6017c251808c80bf12f425d8b1914e20f2c5c6402b8066140c1d48f450efe1f5402987c10ef23c0425e84bb0056017423a8b1f095e2c6202ec4bf0976332c0578cdb00622e2c1ac9060806302c4087903519220214604402b8a06025c65280330a060ea47a280970efe1fb401580790cbe312a015c2971895002e32d835d08a9002603b809b000201842818045097a12fc25d8c69001231b418585f320d21ed43d687b10e9a1e1c018802b077231940428bfd0016388c4308b37182e10fc2b7824909d2097c28e82308017026c6348031008a0004030800918da00ac1dc83bd20d21ebc3e9805318ea11f41c584a918da41a43d787d300a631d425f84bb0956002c5888b43138e16440648b3f04fa22ca005cc6518da41a43d68787087e02145fe84bf00d2002c2ff85ad18f200ec8488b7680630004030800918da41a43d787d300a631d42518061000200246369069013631a429087af0fa6014c63a8031098212f425f841b096212bc008805d167a2cb44e2859107960f3404f405d80ba10a41dc80f88063130425e841b0962128c583852100ea0ee4008842900b9002604d8c6900c200f400084bf001231d434a83ab20ce1f543fe90e9182e0234711809107ea2c5a004c09b18d2018425e84bb08ea028460b8259150a026c63480a1182e0274030856f08ea1da429080010a0601146388009080a2f5c01880a707720f2c632807f18f202dc02f8c33020e2ff205bc29f01bd029e05b842b0866002a04fc0c91171026e000806107461304885879b0faa419c022872f18ea1ec48348c6d00d60e8c25e808d095e128c1e58b1f171a29c2046c4bd097e12ec8478b10810b130425f8bd080ff12fc25d83510189018601e806118fa01de022872e80c3011401e80010a0e00cc669804b012e3394658806d19320ab40308b93198a0d647ef406d807a000425f84bb06961c9c3bc877f1e021f0407d8457172605e44084061898212f4156852d07722e4c19f835907ea2bba029c3ab20cd014626084bf00a21e2c02980db1929014e25f84bb0cb6417422a90651911014625f84bb0f621f0483484550cb63302022c045007a01447a98c7c80a301141a48001098212fc029806100ee0db41b78c95171e0144198878b0f620db48348cc1080201b41d58cda80ef03b463c406186c20d9c63c405380c20d84000804500a6196c1a484c1097a12fc25d84550f7a3c143d5910b20d231a463683b9215a01b460b83ab04b231d423a8a7a80c3000402280530cb60d2425f84bb00c2319422a87bd0f5641a4644840100da0eac648406180a6196c1a484bf09760212029cf5318e101161a4803d000200cc02980450096))) (q (q (ReplayFast.packedGroup 5 0x25ec00984991445004e0098a3f001625ec08e883f1121004e13e88911446279c005897b09321cac3a9877104f627b4072802f05e62822005ca2313ce0bc417c8a09148619f44fe811d1121000603e800b00023d4c6bb4001801636046b8856f042600ac0008cf516b2018c0478657002a35e46b980cf002d00060188033001600ac1ad8d8104021de47708001002635ca000c295000100ae005802b1afd002e005803381260052005c00b1ea617f2005c00b053e00cc074803300160a7c7878315007a2d6c7458d3504021de47708013853e004a019c00b053e3c3c01e83a904b2343c70e84cd0ef23b84009c21b043213ac277801b02560a3415785f91f7e076c03282730155002e009803104b2385428382950015004e01e8e370056317469a83151d162d6c00980318cae063a009c5f500660c1414a87d7022e02f410081fb0062035c3bc81c30da205ec3aa8013028900f630785171b2e018c0478f53025e195c14885fd002e002c70f8e371cee084c2fa8e8b040602e43bc824701e1002e12c8c150016385201bcfdb023a067c3708110806b043c7c6402581660522002c0c9000900760b68d31004a1c5a00bc01d002e3ca46eb4017807a375400e80371b9210043978dd1081a0d8401a8016807b00dc05a8dc8806f00dc03e8dd6806f000c01b8d550216257c00e403782da00ac68280631b9600f46e8401d800601f46eb801d1aaa3d4c6e480330056375402280fd0efe1fb46e98b591b2e005c148803710510076021807d00061d1c00e8040808b0d6c1a68d0500c6372a021c10d02da065c68240419bae0dbc6e483691b96374401e8d551b5608446ea83691b96148c1b78dc90a020c141a480410dea373428c856d0736005c18b87790e6a00de2fa8036807b375428087a50efe1fb401d909f0432005c148865b211600de0478db6806b0dbc6828dcb0a76183c33b865b09fe373c09d8035015210e40d4823d02e608d46d54035a1763bf403840318bea0a547a0402f834a0914133402d8cae0662015c51700050006000804c80270004079400b80020152004c11d07c100060498000800b032c0094001801200140178b99007a2f1c015800100162edc2008bbb177e00d45d9830d175e01fc0168bc31dce2da2005c02b016a002c397402f801200f40028bc7005600040178bb70be6103c8348bbb177e1eac34a8813020a011c5e1400b801200145e1802b00020d841b78bbb008a2da2002c02b007a000400284010016334c665803500823292005c02b000a100401880370056012c000800b0f7e205432d87c10fea01fc01e8c9119321f140608c46806f000401580050802) (ReplayFast.packedGroup 4 0x7c00985e909da002c000801904a9002e13d84eb09de004c0448087023e195c23586e107da407c0c680ba800b09ec00e802306e20dbc1c1801700de007c00985e917ba00c440d84b7000a19d433b807b1ed600cc00a81b903760942002c0130bd215d4331800b000a08ec38b867f1ad235bc1cd8d66803f005c00e8f5301020bd401083c700061c5c5ac84ed0726007c00c80250829008601180028037006c010403197a60dbc0184005823a001201bc11d07b900ce83784848047008c408401d85ee0202000c01d000200fa015c5eb16b219da011c02b006d00860118021023d00c60278b708033007c00c914a805f03d402c4025804a0572015c0391dd900a60148fdb213e195c01b819f07da11ac1b7821d002213bc2cf4029823a3e3c0018d9700760e0c3ff868b05de1a9c0e4401784fa195c1e78003006e025200ac5e90051004e0338f5e800b001444d80cd1105002e0058a3b0026136c5214013802a004c51f40159446279c00b897b019a09f413d889113da081c7f987050e9e005412e8a42802f002c3738a3a802b002c26d8a3a80271b4c0058a3b0dce25ec08e8891040e3a4c5118a350b22022c0e8400b93ce002c26580130132290c4bd8015147e09f4448805b208e07bc0e687da802b004c521800b030625ea009c9e70016)) (q (ReplayFast.packedGroup 2 0x3a002c029000e365c01a80eb000a0bbc0a1400988d61b8420d802707da006c09480ba80030004004400780020342002c0370003000c13d8023003e004c002802b0002002c00c802f000e0bbc128803b0e2e19fc047800c801709ec11c80230112007c00988bb0059000638b802b0bc609ec011836f002e) (ReplayFast.packedGroup 1 0x29000600045ac8517000e00ec10e84ef09d6365c33b8f53000a021c0a980c3203e00441f685c90ce2194487f800904de))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28082 : (runProg 6 (evenMask 217) (s28082,get4 s28082 0) p28082).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.H4 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 30] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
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
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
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
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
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
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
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
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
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
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4125 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4217 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4385 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4605 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4613 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4617 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4685 := (m.poolC true [42, 59] [16] 0 0 (by decide))
  have Z4693 := (m.poolC true [44, 47] [16] 0 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4713 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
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
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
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
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [30, 46] 0 1 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5906 := (m.poolC false [27] [30, 46] 0 1 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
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
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6301 := (m.poolC false [20, 27] [30] 0 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6315 := (m.poolC false [20, 34] [46] 0 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6409 := (m.poolC false [24, 33] [30] 0 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6473 := (m.poolC false [27, 43] [30] 0 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6485 := (m.poolC false [27, 53] [30] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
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
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [18, 24, 43] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h82 h84 h86 h88 h94 h96 h102 h104 h106 h108
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u24 := (R u88 Z1182 88)
  have u30 := (R u94 Z1500 94)
  have u92 := (R u96 (R u94 (R u88 Z1643 88) 94) 96)
  have u80 := (R u96 (R u94 (R u88 Z1646 88) 94) 96)
  have u128 := (R u96 (R u94 (R u88 Z1647 88) 94) 96)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have good : Claims4 f s28082 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3820,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u79 Z755 79),(R (R Z5238 u84 84) u102 102),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u106 Z2167 106),Z6260,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u113 Z2946 113),Z7330,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z165,(R Z4759 u102 102),Z165,Z165⟩,⟨Z1235,(R Z5404 u86 86),Z1235,Z1235⟩,⟨Z2342,Z6567,Z2342,Z2342⟩,⟨(R u63 Z3140 63),(R (R Z7678 u92 92) u108 108),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R Z4949 u86 86),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5786,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2544 49),Z6729,(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3380⟩,⟨⟨Z578,(R Z5075 u86 86),Z578,Z578⟩,⟨Z1893,Z6000,Z1893,Z1893⟩,⟨(R u113 Z2743 113),(R Z6980 u92 92),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3861,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R u82 (R Z915 u81 81) 82) u86 86),(R (R Z5282 u84 84) u102 102),(R (R u82 (R Z915 u81 81) 82) u86 86),(R (R u82 (R Z915 u81 81) 82) u86 86)⟩,⟨Z2189,(R Z6332 u108 108),Z2189,Z2189⟩,⟨(R u106 Z2994 106),(R Z7433 u92 92),(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨(R u1 Z206 1),Z4862,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u94 Z1320 94),Z5545,(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨(R Z2370 u42 42),Z6607,(R Z2370 u42 42),(R Z2370 u42 42)⟩,⟨Z3211,(R Z7761 u108 108),Z3211,Z3211⟩⟩,⟨⟨(R u65 Z434 65),(R Z4982 u102 102),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u106 Z1753 106),(R Z5811 u102 102),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u49 Z2596 49),Z6812,(R u49 Z2596 49),(R u49 Z2596 49)⟩,Z3436⟩,⟨⟨Z618,(R Z5129 u102 102),Z618,Z618⟩,⟨Z1933,Z6043,Z1933,Z1933⟩,⟨Z2790,(R Z7028 u108 108),Z2790,Z2790⟩,Z3680⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3886,(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨(R Z995 u24 24),(R Z5311 u84 84),(R Z995 u24 24),(R Z995 u24 24)⟩,⟨Z2247,Z6448,Z2247,Z2247⟩,⟨(R u127 Z3049 127),Z7593,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z250,(R Z4904 u84 84),Z250,Z250⟩,⟨(R (R Z1390 u92 92) u95 95),Z5581,(R (R Z1390 u92 92) u95 95),(R (R Z1390 u92 92) u95 95)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6663,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3247 63),Z7817,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R Z484 u42 42),(R Z5023 u102 102),(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1813,Z5858,Z1813,Z1813⟩,⟨Z2658,Z6854,Z2658,Z2658⟩,Z3508⟩,⟨⟨Z676,Z5168,Z676,Z676⟩,⟨(R u104 Z2010 104),Z6088,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u127 Z2840 127),(R Z7102 u108 108),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3729⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4693,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1141,(R Z5376 u86 86),Z1141,Z1141⟩,⟨Z2300,(R Z6491 u92 92),Z2300,Z2300⟩,⟨Z3088,(R Z7623 u108 108),Z3088,Z3088⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),(R Z4929 u84 84),(R (R Z299 u86 86) u102 102),(R (R Z299 u86 86) u102 102)⟩,⟨(R u94 Z1478 94),(R Z5755 u102 102),(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R u49 Z2514 49),Z6696,(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3319⟩,⟨⟨(R u15 Z519 15),Z5049,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u104 Z1845 104),Z5930,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R Z2696 u84 84),Z6900,(R Z2696 u84 84),(R Z2696 u84 84)⟩,Z3574⟩,⟨⟨(R Z719 u80 80),(R (R Z5203 u84 84) u86 86),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u104 (R Z2082 u102 102) 104),Z6140,(R u104 (R Z2082 u102 102) 104),(R u104 (R Z2082 u102 102) 104)⟩,⟨(R u104 Z2888 104),Z7136,(R u104 Z2888 104),(R u104 Z2888 104)⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3828,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u15 Z762 15),(R Z5256 u84 84),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u106 Z2171 106),Z6279,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u113 Z2955 113),(R Z7341 u92 92),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z182,(R (R Z4775 u84 84) u102 102),Z182,Z182⟩,⟨Z1260,(R Z5412 u86 86),Z1260,Z1260⟩,⟨Z2348,Z6579,Z2348,Z2348⟩,⟨(R u127 Z3154 127),(R Z7683 u92 92),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u88 Z391 88),Z4956,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5792 u102 102),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2568 113),Z6745,(R u113 Z2568 113),(R u113 Z2568 113)⟩,Z3395⟩,⟨⟨Z583,(R Z5080 u86 86),Z583,Z583⟩,⟨Z1911,(R Z6012 u108 108),Z1911,Z1911⟩,⟨Z2753,(R Z6996 u108 108),Z2753,Z2753⟩,Z3645⟩⟩,⟨⟨⟨Z35,Z3866,Z35,Z35⟩,⟨Z940,(R Z5290 u84 84),Z940,Z940⟩,⟨Z2204,Z6344,Z2204,Z2204⟩,⟨Z3004,Z7458,Z3004,Z3004⟩⟩,⟨⟨(R u65 Z221 65),(R Z4871 u102 102),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u94 (R u82 Z1331 82) 94),(R Z5553 u102 102),(R u94 (R u82 Z1331 82) 94),(R u94 (R u82 Z1331 82) 94)⟩,⟨(R u106 Z2380 106),Z6615,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨(R u94 Z3221 94),Z7767,(R u94 Z3221 94),(R u94 Z3221 94)⟩⟩,⟨⟨(R u65 Z447 65),Z4990,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1774,(R Z5815 u102 102),Z1774,Z1774⟩,⟨(R u113 Z2621 113),Z6817,(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3455⟩,⟨⟨(R u15 Z630 15),Z5153,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1943,(R Z6056 u92 92),Z1943,Z1943⟩,⟨(R (R Z2803 u86 86) u102 102),Z7036,(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩,Z3688⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),(R Z4127 u86 86),(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨Z1046,(R Z5327 u86 86),Z1046,Z1046⟩,⟨Z2251,(R Z6460 u92 92),Z2251,Z2251⟩,⟨(R u127 Z3057 127),(R Z7600 u108 108),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z262,Z4916,Z262,Z262⟩,⟨Z1397,Z5612,Z1397,Z1397⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6672,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3257 127),Z7851,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u106 Z489 106),(R Z5027 u102 102),(R u106 Z489 106),(R u106 Z489 106)⟩,⟨Z1818,Z5864,Z1818,Z1818⟩,⟨Z2667,(R Z6875 u108 108),Z2667,Z2667⟩,Z3519⟩,⟨⟨Z693,Z5181,Z693,Z693⟩,⟨(R u104 Z2063 104),Z6096,(R u104 Z2063 104),(R u104 Z2063 104)⟩,⟨(R u127 Z2850 127),(R Z7108 u92 92),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3737⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4734 u84 84),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1154 u24 24),(R Z5380 u86 86),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2312,Z6539,Z2312,Z2312⟩,⟨Z3094,Z7627,Z3094,Z3094⟩⟩,⟨⟨(R u15 Z315 15),(R Z4934 u84 84),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R u94 Z1482 94),(R Z5759 u102 102),(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨(R u49 Z2524 49),Z6707,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3325⟩,⟨⟨(R u79 Z544 79),Z5053,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u104 Z1851 104),Z5955,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨Z2700,Z6924,Z2700,Z2700⟩,Z3579⟩,⟨⟨(R u15 Z729 15),(R (R Z5207 u84 84) u86 86),(R u15 Z729 15),(R u15 Z729 15)⟩,⟨Z2099,Z6155,Z2099,Z2099⟩,⟨(R u104 (R u88 Z2901 88) 104),Z7151,(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩,Z3767⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3832,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z5272 u84 84),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u106 Z2181 106),Z6291,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨Z2966,(R Z7391 u108 108),Z2966,Z2966⟩⟩,⟨⟨(R Z190 u84 84),(R Z4782 u84 84),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1288,(R Z5417 u86 86),Z1288,Z1288⟩,⟨Z2356,Z6587,Z2356,Z2356⟩,⟨Z3182,(R Z7736 u108 108),Z3182,Z3182⟩⟩,⟨⟨Z406,(R Z4970 u102 102),Z406,Z406⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5803 u102 102),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2572 113),Z6783,(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3412⟩,⟨⟨Z590,(R Z5085 u86 86),Z590,Z590⟩,⟨(R Z1919 u102 102),Z6020,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2767,Z7000,Z2767,Z2767⟩,Z3652⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3875,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z965 u81 81) u84 84),(R Z5301 u84 84),(R (R Z965 u81 81) u84 84),(R (R Z965 u81 81) u84 84)⟩,⟨Z2230,Z6409,Z2230,Z2230⟩,⟨(R u106 Z3008 106),(R (R Z7573 u92 92) u108 108),(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R u65 Z232 65),Z4889,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1343,(R Z5558 u102 102),Z1343,Z1343⟩,⟨(R u106 Z2387 106),Z6623,(R u106 Z2387 106),(R u106 Z2387 106)⟩,⟨(R u63 Z3232 63),Z7794,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z459,Z5013,Z459,Z459⟩,⟨Z1787,Z5826,Z1787,Z1787⟩,⟨(R u113 Z2632 113),(R (R Z6824 u92 92) u108 108),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3462⟩,⟨⟨(R u79 Z647 79),(R Z5159 u102 102),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1989,Z6068,Z1989,Z1989⟩,⟨(R u63 Z2808 63),(R Z7070 u92 92),(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3703⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4565,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R Z1070 u81 81) u86 86),(R Z5338 u86 86),(R (R Z1070 u81 81) u86 86),(R (R Z1070 u81 81) u86 86)⟩,⟨Z2261,(R (R Z6473 u92 92) u108 108),Z2261,Z2261⟩,⟨Z3068,Z7606,Z3068,Z3068⟩⟩,⟨⟨Z269,Z4920,Z269,Z269⟩,⟨Z1404,Z5645,Z1404,Z1404⟩,⟨(R Z2475 u40 40),(R Z6680 u108 108),(R Z2475 u40 40),(R Z2475 u40 40)⟩,(R u63 Z3265 63)⟩,⟨⟨(R u106 Z500 106),Z5034,(R u106 Z500 106),(R u106 Z500 106)⟩,⟨Z1826,Z5870,Z1826,Z1826⟩,⟨Z2673,Z6882,Z2673,Z2673⟩,Z3536⟩,⟨⟨(R Z697 u30 30),(R (R Z5193 u84 84) u86 86),(R Z697 u30 30),(R Z697 u30 30)⟩,⟨(R u104 Z2074 104),Z6112,(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨Z2860,(R (R Z7113 u92 92) u108 108),Z2860,Z2860⟩,Z3742⟩⟩,⟨⟨⟨Z149,(R Z4742 u102 102),Z149,Z149⟩,⟨(R u88 Z1161 88),(R (R Z5385 u86 86) u102 102),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2318,(R Z6551 u108 108),Z2318,Z2318⟩,⟨(R (R Z3119 u92 92) u128 128),(R Z7649 u92 92),(R (R Z3119 u92 92) u128 128),(R (R Z3119 u92 92) u128 128)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4939 u86 86),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u96 (R u94 Z1529 94) 96),Z5766,(R u96 (R u94 Z1529 94) 96),(R u96 (R u94 Z1529 94) 96)⟩,⟨(R u113 Z2528 113),Z6713,(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3343⟩,⟨⟨(R u79 Z555 79),(R (R Z5057 u84 84) u86 86),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u104 Z1863 104),Z5968,(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R u49 Z2717 49),(R Z6934 u92 92),(R u49 Z2717 49),(R u49 Z2717 49)⟩,Z3595⟩,⟨⟨(R u15 Z735 15),(R Z5223 u84 84),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z2107 u42 42),Z6163,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u49 Z2917 49),Z7170,(R u49 Z2917 49),(R u49 Z2917 49)⟩,Z3793⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3848,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R (R u82 (R Z911 u81 81) 82) u84 84) u86 86),(R Z5276 u84 84),(R (R (R u82 (R Z911 u81 81) 82) u84 84) u86 86),(R (R (R u82 (R Z911 u81 81) 82) u84 84) u86 86)⟩,⟨(R (R u106 Z2185 106) u108 108),Z6312,(R (R u106 Z2185 106) u108 108),(R (R u106 Z2185 106) u108 108)⟩,⟨(R Z2988 u42 42),(R Z7424 u92 92),(R Z2988 u42 42),(R Z2988 u42 42)⟩⟩,⟨⟨Z194,(R Z4795 u86 86),Z194,Z194⟩,⟨(R (R Z1309 u18 18) u30 30),(R Z5479 u102 102),(R (R Z1309 u18 18) u30 30),(R (R Z1309 u18 18) u30 30)⟩,⟨Z2363,Z6595,Z2363,Z2363⟩,⟨(R Z3201 u30 30),Z7745,(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨(R u1 Z415 1),Z4976,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R Z1734 u42 42),(R Z5807 u102 102),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u113 (R u82 Z2576 82) 113),(R Z6806 u92 92),(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩,Z3420⟩,⟨⟨(R (R (R Z614 u80 80) u92 92) u108 108),(R Z5106 u102 102),(R (R (R Z614 u80 80) u92 92) u108 108),(R (R (R Z614 u80 80) u92 92) u108 108)⟩,⟨Z1929,Z6031,Z1929,Z1929⟩,⟨Z2774,Z7013,Z2774,Z2774⟩,Z3665⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3881,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z978,(R Z5307 u84 84),Z978,Z978⟩,⟨(R Z2237 u108 108),(R Z6432 u108 108),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u63 Z3024 63),Z7588,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u65 Z239 65),Z4895,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1382,Z5572,Z1382,Z1382⟩,⟨Z2401,(R Z6655 u108 108),Z2401,Z2401⟩,⟨(R u63 Z3238 63),Z7812,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z471,Z5018,Z471,Z471⟩,⟨Z1796,Z5854,Z1796,Z1796⟩,⟨(R u113 Z2636 113),Z6840,(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3467⟩,⟨⟨(R u79 Z659 79),(R Z5163 u102 102),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u104 Z2004 104),Z6080,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u63 Z2826 63),Z7097,(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3719⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4615 u102 102),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1086,(R Z5350 u86 86),Z1086,Z1086⟩,⟨(R Z2265 u42 42),(R Z6480 u92 92),(R Z2265 u42 42),(R Z2265 u42 42)⟩,⟨Z3082,Z7611,Z3082,Z3082⟩⟩,⟨⟨(R Z295 u102 102),(R Z4924 u84 84),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1414,(R Z5675 u102 102),Z1414,Z1414⟩,⟨(R Z2479 u40 40),(R Z6688 u108 108),(R Z2479 u40 40),(R Z2479 u40 40)⟩,(R u63 Z3270 63)⟩,⟨⟨(R u106 Z505 106),Z5044,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨Z1833,Z5882,Z1833,Z1833⟩,⟨Z2687,Z6893,Z2687,Z2687⟩,Z3563⟩,⟨⟨(R u94 Z714 94),(R (R Z5198 u84 84) u86 86),(R u94 Z714 94),(R u94 Z714 94)⟩,⟨(R u104 (R Z2078 u102 102) 104),Z6132,(R u104 (R Z2078 u102 102) 104),(R u104 (R Z2078 u102 102) 104)⟩,⟨(R (R Z2882 u24 24) u40 40),(R Z7117 u92 92),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,Z3758⟩⟩,⟨⟨⟨Z160,Z4749,Z160,Z160⟩,⟨(R u96 (R u88 Z1216 88) 96),(R (R Z5389 u86 86) u102 102),(R u96 (R u88 Z1216 88) 96),(R u96 (R u88 Z1216 88) 96)⟩,⟨Z2328,Z6559,Z2328,Z2328⟩,⟨Z3124,(R (R Z7662 u92 92) u108 108),Z3124,Z3124⟩⟩,⟨⟨Z354,(R Z4944 u86 86),Z354,Z354⟩,⟨(R u96 (R u94 Z1542 94) 96),Z5781,(R u96 (R u94 Z1542 94) 96),(R u96 (R u94 Z1542 94) 96)⟩,⟨(R u113 (R Z2540 u81 81) 113),Z6722,(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,Z3357⟩,⟨⟨Z565,(R Z5069 u84 84),Z565,Z565⟩,⟨Z1875,Z5992,Z1875,Z1875⟩,⟨(R u113 Z2732 113),(R Z6973 u92 92),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3632⟩,⟨⟨(R u79 Z748 79),(R Z5231 u84 84),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u106 Z2113 106),Z6244,(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u49 Z2930 49),(R Z7302 u108 108),(R u49 Z2930 49),(R u49 Z2930 49)⟩,Z3810⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3823,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R (R u79 Z757 79) u80 80) u95 95),(R Z5243 u84 84),(R (R (R u79 Z757 79) u80 80) u95 95),(R (R (R u79 Z757 79) u80 80) u95 95)⟩,⟨(R u106 Z2168 106),Z6264,(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨(R u113 Z2947 113),(R Z7333 u92 92),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z166,Z4766,Z166,Z166⟩,⟨Z1236,(R Z5406 u86 86),Z1236,Z1236⟩,⟨Z2344,Z6568,Z2344,Z2344⟩,⟨(R u127 Z3151 127),(R (R Z7679 u92 92) u108 108),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R Z4950 u86 86),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5787,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2546 49),Z6733,(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3392⟩,⟨⟨Z579,(R Z5076 u86 86),Z579,Z579⟩,⟨Z1894,Z6007,Z1894,Z1894⟩,⟨(R u113 Z2744 113),(R Z6981 u92 92),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3862,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z917,(R (R Z5283 u84 84) u102 102),Z917,Z917⟩,⟨Z2191,Z6336,Z2191,Z2191⟩,⟨Z2995,Z7444,Z2995,Z2995⟩⟩,⟨⟨(R u1 Z211 1),Z4864,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R u82 Z1322 82),Z5547,(R u82 Z1322 82),(R u82 Z1322 82)⟩,⟨(R u106 Z2375 106),Z6608,(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨(R u94 Z3212 94),Z7763,(R u94 Z3212 94),(R u94 Z3212 94)⟩⟩,⟨⟨(R u65 Z437 65),Z4987,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1761 u102 102),(R Z5812 u102 102),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u49 Z2597 49),(R Z6813 u108 108),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3437⟩,⟨⟨(R u15 Z619 15),(R Z5148 u102 102),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1934,Z6044,Z1934,Z1934⟩,⟨(R Z2800 u102 102),(R Z7029 u108 108),(R Z2800 u102 102),(R Z2800 u102 102)⟩,Z3683⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4081,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1023,(R Z5312 u84 84),Z1023,Z1023⟩,⟨Z2248,(R Z6455 u92 92),Z2248,Z2248⟩,⟨(R u127 Z3050 127),Z7594,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z255,(R Z4905 u86 86),Z255,Z255⟩,⟨(R (R Z1392 u92 92) u95 95),Z5582,(R (R Z1392 u92 92) u95 95),(R (R Z1392 u92 92) u95 95)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6664,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3253 127),(R Z7846 u108 108),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R Z485 u42 42),(R Z5024 u102 102),(R Z485 u42 42),(R Z485 u42 42)⟩,⟨Z1814,Z5859,Z1814,Z1814⟩,⟨Z2664,(R Z6858 u108 108),Z2664,Z2664⟩,Z3510⟩,⟨⟨Z682,Z5170,Z682,Z682⟩,⟨Z2029,Z6091,Z2029,Z2029⟩,⟨(R u127 Z2846 127),Z7103,(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3730⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4704,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1142,(R Z5377 u86 86),Z1142,Z1142⟩,⟨Z2301,(R Z6492 u92 92),Z2301,Z2301⟩,⟨Z3091,(R Z7624 u108 108),Z3091,Z3091⟩⟩,⟨⟨Z300,(R Z4931 u84 84),Z300,Z300⟩,⟨(R u94 Z1479 94),(R Z5756 u102 102),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R u49 Z2515 49),Z6700,(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3320⟩,⟨⟨(R u15 Z531 15),Z5050,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1847,(R Z5934 u108 108),Z1847,Z1847⟩,⟨(R Z2697 u84 84),Z6919,(R Z2697 u84 84),(R Z2697 u84 84)⟩,Z3575⟩,⟨⟨(R u15 Z726 15),(R (R Z5204 u84 84) u86 86),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z2083,Z6148,Z2083,Z2083⟩,⟨(R u104 (R u88 Z2895 88) 104),Z7144,(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3829,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u15 Z763 15),(R (R Z5268 u84 84) u102 102),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u106 Z2172 106),Z6280,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u113 Z2956 113),(R Z7357 u108 108),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z185,(R Z4778 u84 84),Z185,Z185⟩,⟨(R Z1283 u81 81),(R Z5413 u86 86),(R Z1283 u81 81),(R Z1283 u81 81)⟩,⟨Z2350,Z6580,Z2350,Z2350⟩,⟨(R u127 Z3166 127),(R Z7685 u92 92),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u104 Z392 104),(R Z4957 u102 102),(R u104 Z392 104),(R u104 Z392 104)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5794 u102 102),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2569 113),Z6746,(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3397⟩,⟨⟨Z585,(R Z5082 u86 86),Z585,Z585⟩,⟨Z1912,Z6015,Z1912,Z1912⟩,⟨Z2755,Z6997,Z2755,Z2755⟩,Z3647⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3868,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z941,(R Z5298 u84 84),Z941,Z941⟩,⟨Z2212,Z6347,Z2212,Z2212⟩,⟨(R u106 Z3005 106),(R Z7480 u108 108),(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨(R u65 Z225 65),(R Z4872 u102 102),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u94 (R u82 Z1332 82) 94),(R Z5554 u102 102),(R u94 (R u82 Z1332 82) 94),(R u94 (R u82 Z1332 82) 94)⟩,⟨(R u106 Z2381 106),Z6616,(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨(R u94 Z3222 94),Z7768,(R u94 Z3222 94),(R u94 Z3222 94)⟩⟩,⟨⟨(R u65 Z449 65),Z4998,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1782,(R Z5816 u102 102),Z1782,Z1782⟩,⟨(R u113 Z2622 113),(R Z6819 u92 92),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3456⟩,⟨⟨(R u15 Z634 15),Z5155,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1944,Z6063,Z1944,Z1944⟩,⟨(R (R Z2804 u86 86) u102 102),(R Z7056 u92 92),(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩,Z3697⟩⟩,⟨⟨⟨Z88,(R Z4153 u102 102),Z88,Z88⟩,⟨Z1048,(R Z5330 u86 86),Z1048,Z1048⟩,⟨Z2252,(R Z6463 u92 92),Z2252,Z2252⟩,⟨(R u127 Z3061 127),Z7601,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z263,Z4917,Z263,Z263⟩,⟨Z1398,Z5615,Z1398,Z1398⟩,⟨Z2454,(R Z6675 u108 108),Z2454,Z2454⟩,⟨(R u127 Z3258 127),Z7852,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z496,(R Z5028 u102 102),Z496,Z496⟩,⟨Z1820,Z5865,Z1820,Z1820⟩,⟨Z2668,(R Z6876 u108 108),Z2668,Z2668⟩,Z3524⟩,⟨⟨(R Z694 u30 30),Z5182,(R Z694 u30 30),(R Z694 u30 30)⟩,⟨(R u104 Z2064 104),Z6099,(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u127 Z2852 127),(R Z7109 u92 92),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3738⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4735 u86 86),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u88 Z1156 88),(R Z5381 u86 86),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2313,Z6540,Z2313,Z2313⟩,⟨Z3096,Z7629,Z3096,Z3096⟩⟩,⟨⟨(R u15 Z318 15),(R Z4935 u84 84),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R u94 Z1483 94),(R Z5760 u102 102),(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨(R u113 Z2525 113),Z6708,(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3327⟩,⟨⟨(R u79 Z545 79),Z5054,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1854,Z5956,Z1854,Z1854⟩,⟨(R u49 Z2701 49),(R Z6927 u108 108),(R u49 Z2701 49),(R u49 Z2701 49)⟩,Z3589⟩,⟨⟨(R u15 Z730 15),(R Z5208 u84 84),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z2102,Z6156,Z2102,Z2102⟩,⟨(R u104 (R u88 Z2904 88) 104),(R Z7164 u108 108),(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩,Z3771⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3842,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z5273 u84 84),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u106 Z2182 106),Z6292,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨Z2969,Z7395,Z2969,Z2969⟩⟩,⟨⟨(R Z191 u84 84),(R Z4783 u84 84),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1291,Z5429,Z1291,Z1291⟩,⟨Z2357,Z6588,Z2357,Z2357⟩,⟨Z3188,Z7739,Z3188,Z3188⟩⟩,⟨⟨(R u1 Z408 1),Z4973,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5804 u102 102),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2573 113),Z6784,(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3413⟩,⟨⟨Z593,(R Z5086 u86 86),Z593,Z593⟩,⟨(R Z1920 u102 102),Z6023,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2768,Z7006,Z2768,Z2768⟩,Z3654⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3878,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z966 u81 81) u84 84),(R Z5302 u84 84),(R (R Z966 u81 81) u84 84),(R (R Z966 u81 81) u84 84)⟩,⟨Z2231,Z6411,Z2231,Z2231⟩,⟨(R u106 Z3010 106),(R Z7574 u92 92),(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨(R u65 Z233 65),Z4890,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1364,Z5560,Z1364,Z1364⟩,⟨Z2390,Z6624,Z2390,Z2390⟩,⟨(R u63 Z3233 63),Z7805,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z460,Z5015,Z460,Z460⟩,⟨Z1788,Z5828,Z1788,Z1788⟩,⟨(R u113 Z2633 113),(R Z6826 u92 92),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3463⟩,⟨⟨(R u79 Z648 79),(R Z5160 u102 102),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1990,Z6071,Z1990,Z1990⟩,⟨(R u63 Z2811 63),(R Z7077 u108 108),(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3704⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4589 u102 102),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R (R Z1071 u81 81) u86 86),(R (R Z5343 u86 86) u102 102),(R (R Z1071 u81 81) u86 86),(R (R Z1071 u81 81) u86 86)⟩,⟨Z2262,(R (R Z6475 u92 92) u108 108),Z2262,Z2262⟩,⟨Z3071,(R Z7607 u108 108),Z3071,Z3071⟩⟩,⟨⟨Z270,(R (R Z4921 u84 84) u86 86),Z270,Z270⟩,⟨Z1408,Z5648,Z1408,Z1408⟩,⟨(R Z2476 u40 40),(R Z6683 u108 108),(R Z2476 u40 40),(R Z2476 u40 40)⟩,(R u63 Z3266 63)⟩,⟨⟨(R u106 Z501 106),Z5035,(R u106 Z501 106),(R u106 Z501 106)⟩,⟨Z1827,Z5871,Z1827,Z1827⟩,⟨Z2678,Z6883,Z2678,Z2678⟩,Z3542⟩,⟨⟨(R u94 Z705 94),(R (R Z5194 u84 84) u86 86),(R u94 Z705 94),(R u94 Z705 94)⟩,⟨(R u104 Z2075 104),Z6120,(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨Z2870,(R Z7114 u92 92),Z2870,Z2870⟩,Z3745⟩⟩,⟨⟨⟨Z155,Z4745,Z155,Z155⟩,⟨(R u88 Z1162 88),(R (R Z5386 u86 86) u102 102),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2319,(R Z6552 u108 108),Z2319,Z2319⟩,⟨(R (R (R Z3120 u92 92) u108 108) u128 128),(R Z7650 u92 92),(R (R (R Z3120 u92 92) u108 108) u128 128),(R (R (R Z3120 u92 92) u108 108) u128 128)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4940 u86 86),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u96 (R u94 Z1530 94) 96),Z5774,(R u96 (R u94 Z1530 94) 96),(R u96 (R u94 Z1530 94) 96)⟩,⟨(R u113 Z2530 113),Z6715,(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3351⟩,⟨⟨(R u79 Z556 79),(R Z5059 u84 84),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R Z1868 u108 108),Z5980,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u49 Z2719 49),(R Z6959 u92 92),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3596⟩,⟨⟨(R u15 Z739 15),(R Z5225 u84 84),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R Z2108 u42 42),Z6164,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u49 Z2920 49),Z7171,(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3794⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3854,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R (R u82 (R Z912 u81 81) 82) u84 84) u86 86),(R (R Z5279 u84 84) u102 102),(R (R (R u82 (R Z912 u81 81) 82) u84 84) u86 86),(R (R (R u82 (R Z912 u81 81) 82) u84 84) u86 86)⟩,⟨(R (R u106 Z2186 106) u108 108),Z6315,(R (R u106 Z2186 106) u108 108),(R (R u106 Z2186 106) u108 108)⟩,⟨(R Z2989 u42 42),(R (R Z7429 u92 92) u108 108),(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R u1 Z195 1),(R Z4797 u86 86),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R (R Z1310 u18 18) u30 30),Z5519,(R (R Z1310 u18 18) u30 30),(R (R Z1310 u18 18) u30 30)⟩,⟨Z2364,Z6596,Z2364,Z2364⟩,⟨(R Z3202 u30 30),Z7746,(R Z3202 u30 30),(R Z3202 u30 30)⟩⟩,⟨⟨(R u1 Z424 1),Z4977,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1735,(R Z5808 u102 102),Z1735,Z1735⟩,⟨(R u113 (R u82 Z2577 82) 113),Z6808,(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩,Z3432⟩,⟨⟨(R (R Z615 u92 92) u108 108),Z5109,(R (R Z615 u92 92) u108 108),(R (R Z615 u92 92) u108 108)⟩,⟨Z1930,Z6032,Z1930,Z1930⟩,⟨Z2776,Z7014,Z2776,Z2776⟩,Z3666⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3882,(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨Z979,(R Z5308 u84 84),Z979,Z979⟩,⟨(R Z2238 u108 108),Z6436,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u63 Z3025 63),Z7589,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z244,Z4896,Z244,Z244⟩,⟨Z1387,Z5573,Z1387,Z1387⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6656 u108 108),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3240 63),Z7813,(R u63 Z3240 63),(R u63 Z3240 63)⟩⟩,⟨⟨(R Z481 u42 42),Z5019,(R Z481 u42 42),(R Z481 u42 42)⟩,⟨Z1799,Z5855,Z1799,Z1799⟩,⟨Z2647,(R Z6843 u108 108),Z2647,Z2647⟩,Z3498⟩,⟨⟨(R u79 Z660 79),(R Z5164 u102 102),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u104 Z2006 104),(R Z6083 u108 108),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨Z2829,Z7098,Z2829,Z2829⟩,Z3722⟩⟩,⟨⟨⟨Z113,(R Z4617 u102 102),Z113,Z113⟩,⟨(R (R Z1100 u24 24) u30 30),(R Z5351 u86 86),(R (R Z1100 u24 24) u30 30),(R (R Z1100 u24 24) u30 30)⟩,⟨(R Z2266 u42 42),(R Z6484 u92 92),(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨Z3085,(R Z7618 u108 108),Z3085,Z3085⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),(R Z4925 u84 84),(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨Z1447,(R Z5676 u102 102),Z1447,Z1447⟩,⟨(R (R (R Z2503 u80 80) u108 108) u128 128),Z6691,(R (R (R Z2503 u80 80) u108 108) u128 128),(R (R (R Z2503 u80 80) u108 108) u128 128)⟩,(R u63 Z3272 63)⟩,⟨⟨Z506,Z5045,Z506,Z506⟩,⟨Z1834,Z5890,Z1834,Z1834⟩,⟨Z2690,(R Z6896 u108 108),Z2690,Z2690⟩,Z3564⟩,⟨⟨Z715,(R (R (R Z5199 u84 84) u86 86) u102 102),Z715,Z715⟩,⟨(R u104 (R Z2079 u102 102) 104),Z6135,(R u104 (R Z2079 u102 102) 104),(R u104 (R Z2079 u102 102) 104)⟩,⟨(R (R Z2883 u24 24) u40 40),Z7129,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,Z3759⟩⟩,⟨⟨⟨Z161,(R Z4751 u84 84),Z161,Z161⟩,⟨(R u96 (R u88 Z1217 88) 96),(R Z5392 u86 86),(R u96 (R u88 Z1217 88) 96),(R u96 (R u88 Z1217 88) 96)⟩,⟨Z2329,Z6560,Z2329,Z2329⟩,⟨(R u63 Z3127 63),(R Z7665 u92 92),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z364,(R Z4946 u86 86),Z364,Z364⟩,⟨(R u94 Z1545 94),Z5783,(R u94 Z1545 94),(R u94 Z1545 94)⟩,⟨Z2541,Z6723,Z2541,Z2541⟩,Z3359⟩,⟨⟨Z567,(R Z5071 u84 84),Z567,Z567⟩,⟨Z1885,Z5995,Z1885,Z1885⟩,⟨(R u113 Z2733 113),(R Z6974 u92 92),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3633⟩,⟨⟨(R u79 Z750 79),(R Z5232 u84 84),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u106 Z2115 106),(R Z6248 u92 92),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u49 Z2932 49),(R Z7320 u92 92),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3813⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3826,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u15 Z759 15),(R Z5245 u84 84),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u106 Z2169 106),Z6272,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u113 Z2952 113),(R (R Z7338 u92 92) u108 108),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z167,(R (R Z4768 u84 84) u86 86),Z167,Z167⟩,⟨Z1238,(R Z5408 u86 86),Z1238,Z1238⟩,⟨Z2345,Z6571,Z2345,Z2345⟩,⟨(R u127 Z3152 127),(R (R Z7680 u92 92) u108 108),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R Z4951 u86 86),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5790 u102 102),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2547 49),(R Z6736 u92 92),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3393⟩,⟨⟨Z580,(R Z5078 u86 86),Z580,Z580⟩,⟨Z1896,Z6008,Z1896,Z1896⟩,⟨(R u113 Z2745 113),Z6992,(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3863,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z922,(R (R Z5284 u84 84) u102 102),Z922,Z922⟩,⟨Z2197,Z6339,Z2197,Z2197⟩,⟨(R u106 Z2997 106),(R Z7448 u108 108),(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R u1 Z212 1),Z4866,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R u82 Z1323 82),Z5548,(R u82 Z1323 82),(R u82 Z1323 82)⟩,⟨Z2377,(R Z6611 u108 108),Z2377,Z2377⟩,⟨(R u94 Z3213 94),Z7764,(R u94 Z3213 94),(R u94 Z3213 94)⟩⟩,⟨⟨(R u65 Z440 65),Z4988,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1765,(R Z5813 u102 102),Z1765,Z1765⟩,⟨(R u49 Z2598 49),Z6814,(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3452⟩,⟨⟨(R u15 Z621 15),Z5151,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1941,Z6052,Z1941,Z1941⟩,⟨(R Z2801 u86 86),Z7032,(R Z2801 u86 86),(R Z2801 u86 86)⟩,Z3684⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z4116,(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨Z1025,(R (R Z5318 u86 86) u102 102),Z1025,Z1025⟩,⟨Z2249,(R Z6456 u92 92),Z2249,Z2249⟩,⟨(R u127 Z3051 127),Z7596,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z260,(R Z4912 u102 102),Z260,Z260⟩,⟨(R Z1393 u95 95),Z5584,(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6667,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3254 127),(R Z7847 u108 108),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z486,(R Z5025 u102 102),Z486,Z486⟩,⟨Z1815,Z5860,Z1815,Z1815⟩,⟨Z2665,Z6860,Z2665,Z2665⟩,Z3515⟩,⟨⟨Z689,Z5178,Z689,Z689⟩,⟨(R u104 Z2061 104),Z6092,(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R u127 Z2847 127),Z7104,(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4713,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1148,(R Z5378 u86 86),Z1148,Z1148⟩,⟨Z2303,Z6535,Z2303,Z2303⟩,⟨Z3092,(R Z7625 u108 108),Z3092,Z3092⟩⟩,⟨⟨(R u15 Z308 15),(R Z4932 u84 84),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u94 Z1480 94),(R Z5757 u102 102),(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨(R u49 Z2518 49),Z6703,(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3322⟩,⟨⟨(R u79 Z539 79),Z5051,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1848,Z5938,Z1848,Z1848⟩,⟨(R Z2698 u84 84),(R Z6920 u92 92),(R Z2698 u84 84),(R Z2698 u84 84)⟩,Z3577⟩,⟨⟨(R u15 Z727 15),(R (R Z5205 u84 84) u86 86),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z2095,(R Z6151 u108 108),Z2095,Z2095⟩,⟨(R u104 Z2897 104),Z7149,(R u104 Z2897 104),(R u104 Z2897 104)⟩,Z3764⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3830,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u15 Z765 15),(R Z5269 u84 84),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u106 Z2179 106),Z6284,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u113 Z2958 113),(R Z7389 u108 108),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R Z188 u84 84),(R Z4780 u84 84),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R Z1285 u81 81),(R Z5414 u86 86),(R Z1285 u81 81),(R Z1285 u81 81)⟩,⟨Z2351,(R Z6583 u108 108),Z2351,Z2351⟩,⟨Z3175,(R Z7686 u92 92),Z3175,Z3175⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),Z4966,(R u104 (R u88 Z395 88) 104),(R u104 (R u88 Z395 88) 104)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5795 u102 102),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2570 113),(R Z6774 u108 108),(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3399⟩,⟨⟨Z586,(R Z5083 u86 86),Z586,Z586⟩,⟨Z1917,Z6016,Z1917,Z1917⟩,⟨Z2761,Z6998,Z2761,Z2761⟩,Z3649⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3873,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z960,(R Z5299 u84 84),Z960,Z960⟩,⟨Z2214,Z6348,Z2214,Z2214⟩,⟨Z3006,Z7487,Z3006,Z3006⟩⟩,⟨⟨(R u65 Z226 65),(R Z4874 u102 102),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u82 Z1334 82),(R Z5555 u102 102),(R u82 Z1334 82),(R u82 Z1334 82)⟩,⟨Z2384,Z6619,Z2384,Z2384⟩,⟨(R u94 Z3223 94),Z7773,(R u94 Z3223 94),(R u94 Z3223 94)⟩⟩,⟨⟨(R u65 Z450 65),Z4999,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1783,Z5823,Z1783,Z1783⟩,⟨(R u113 Z2623 113),(R Z6820 u92 92),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3458⟩,⟨⟨(R u79 Z645 79),Z5156,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1948 u40 40),Z6064,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R (R Z2805 u86 86) u102 102),(R Z7063 u108 108),(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩,Z3699⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4217 u84 84) u102 102),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1063,(R (R Z5331 u86 86) u102 102),Z1063,Z1063⟩,⟨Z2259,(R Z6464 u92 92),Z2259,Z2259⟩,⟨(R u127 Z3062 127),Z7602,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z267,Z4918,Z267,Z267⟩,⟨Z1402,(R Z5621 u102 102),Z1402,Z1402⟩,⟨Z2466,(R Z6676 u108 108),Z2466,Z2466⟩,(R u127 Z3260 127)⟩,⟨⟨(R u106 Z498 106),Z5030,(R u106 Z498 106),(R u106 Z498 106)⟩,⟨Z1821,Z5868,Z1821,Z1821⟩,⟨Z2670,(R Z6877 u108 108),Z2670,Z2670⟩,Z3525⟩,⟨⟨(R Z695 u30 30),Z5185,(R Z695 u30 30),(R Z695 u30 30)⟩,⟨(R u104 Z2065 104),Z6100,(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨Z2855,(R Z7110 u92 92),Z2855,Z2855⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4737,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u88 Z1158 88),(R (R Z5382 u86 86) u102 102),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2316,Z6547,Z2316,Z2316⟩,⟨Z3099,(R Z7644 u92 92),Z3099,Z3099⟩⟩,⟨⟨(R u15 Z320 15),(R Z4936 u84 84),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R Z1499 u95 95),Z5762,(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u113 Z2526 113),Z6711,(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3328⟩,⟨⟨(R u79 Z550 79),Z5055,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u104 Z1856 104),Z5959,(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R u49 Z2706 49),Z6929,(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3591⟩,⟨⟨(R u15 Z731 15),(R Z5220 u84 84),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z2104 u42 42),Z6159,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨Z2912,(R Z7165 u108 108),Z2912,Z2912⟩,Z3773⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3843,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z5274 u84 84),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R (R u106 Z2183 106) u108 108),(R Z6301 u92 92),(R (R u106 Z2183 106) u108 108),(R (R u106 Z2183 106) u108 108)⟩,⟨Z2978,(R Z7411 u92 92),Z2978,Z2978⟩⟩,⟨⟨(R Z192 u84 84),(R Z4789 u86 86),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1298,Z5468,Z1298,Z1298⟩,⟨Z2358,Z6591,Z2358,Z2358⟩,⟨Z3194,(R Z7743 u108 108),Z3194,Z3194⟩⟩,⟨⟨(R u1 Z411 1),Z4974,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1712,(R Z5805 u102 102),Z1712,Z1712⟩,⟨(R u113 (R u82 Z2574 82) 113),(R Z6788 u108 108),(R u113 (R u82 Z2574 82) 113),(R u113 (R u82 Z2574 82) 113)⟩,Z3417⟩,⟨⟨(R (R Z612 u80 80) u92 92),(R Z5087 u86 86),(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨(R Z1922 u102 102),Z6027,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2769,(R Z7011 u108 108),Z2769,Z2769⟩,Z3661⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3879,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z967 u81 81) u84 84),(R Z5305 u84 84),(R (R Z967 u81 81) u84 84),(R (R Z967 u81 81) u84 84)⟩,⟨Z2235,Z6412,Z2235,Z2235⟩,⟨Z3013,(R Z7575 u92 92),Z3013,Z3013⟩⟩,⟨⟨(R u65 Z237 65),Z4892,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1366,Z5562,Z1366,Z1366⟩,⟨(R u106 Z2393 106),Z6627,(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨(R u63 Z3234 63),(R Z7809 u108 108),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z462,Z5016,Z462,Z462⟩,⟨Z1789,Z5833,Z1789,Z1789⟩,⟨(R u113 Z2634 113),(R Z6827 u92 92),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3464⟩,⟨⟨(R u79 Z657 79),(R Z5161 u102 102),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z2001 u40 40),Z6072,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u63 Z2814 63),Z7081,(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3706⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4605 u102 102),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R (R Z1072 u81 81) u86 86),(R Z5346 u86 86),(R (R Z1072 u81 81) u86 86),(R (R Z1072 u81 81) u86 86)⟩,⟨(R Z2263 u42 42),(R (R Z6476 u92 92) u108 108),(R Z2263 u42 42),(R Z2263 u42 42)⟩,⟨Z3073,Z7608,Z3073,Z3073⟩⟩,⟨⟨Z272,(R Z4922 u84 84),Z272,Z272⟩,⟨Z1409,Z5650,Z1409,Z1409⟩,⟨Z2477,(R Z6684 u108 108),Z2477,Z2477⟩,(R u63 Z3267 63)⟩,⟨⟨(R u106 Z503 106),Z5042,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1828,Z5872,Z1828,Z1828⟩,⟨Z2681,(R Z6889 u92 92),Z2681,Z2681⟩,Z3553⟩,⟨⟨Z706,(R (R Z5195 u84 84) u86 86),Z706,Z706⟩,⟨(R u104 Z2076 104),(R Z6124 u92 92),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R Z2880 u40 40),(R Z7115 u92 92),(R Z2880 u40 40),(R Z2880 u40 40)⟩,Z3746⟩⟩,⟨⟨⟨Z158,Z4746,Z158,Z158⟩,⟨Z1167,(R (R Z5387 u86 86) u102 102),Z1167,Z1167⟩,⟨Z2326,Z6555,Z2326,Z2326⟩,⟨(R (R (R Z3122 u92 92) u108 108) u128 128),(R (R Z7655 u92 92) u108 108),(R (R (R Z3122 u92 92) u108 108) u128 128),(R (R (R Z3122 u92 92) u108 108) u128 128)⟩⟩,⟨⟨Z349,(R Z4942 u86 86),Z349,Z349⟩,⟨(R u96 (R u94 Z1538 94) 96),Z5775,(R u96 (R u94 Z1538 94) 96),(R u96 (R u94 Z1538 94) 96)⟩,⟨(R u113 Z2531 113),(R Z6719 u92 92),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3352⟩,⟨⟨(R u79 Z557 79),(R (R Z5064 u84 84) u102 102),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1871,(R Z5984 u92 92),Z1871,Z1871⟩,⟨(R u113 Z2727 113),Z6969,(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3613⟩,⟨⟨(R u15 Z741 15),(R (R Z5226 u84 84) u102 102),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u106 Z2110 106),Z6168,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u49 Z2921 49),Z7172,(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3797⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3858,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R (R u82 (R Z913 u81 81) 82) u84 84) u86 86),(R (R Z5280 u84 84) u102 102),(R (R (R u82 (R Z913 u81 81) 82) u84 84) u86 86),(R (R (R u82 (R Z913 u81 81) 82) u84 84) u86 86)⟩,⟨(R u106 Z2187 106),Z6328,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R Z2990 u42 42),(R Z7431 u92 92),(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R u1 Z200 1),Z4824,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1311 u30 30),Z5530,(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨Z2368,Z6599,Z2368,Z2368⟩,⟨(R Z3203 u30 30),Z7747,(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩,⟨⟨(R u1 Z426 1),Z4978,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R Z1736 u42 42),(R Z5809 u102 102),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2594,Z6809,Z2594,Z2594⟩,Z3433⟩,⟨⟨(R (R (R Z616 u80 80) u92 92) u108 108),Z5113,(R (R (R Z616 u80 80) u92 92) u108 108),(R (R (R Z616 u80 80) u92 92) u108 108)⟩,⟨Z1931,Z6039,Z1931,Z1931⟩,⟨Z2778,Z7015,Z2778,Z2778⟩,Z3672⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3883,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z980,(R Z5309 u84 84),Z980,Z980⟩,⟨(R Z2240 u108 108),Z6440,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u63 Z3037 63),Z7591,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z247,Z4897,Z247,Z247⟩,⟨(R (R Z1388 u92 92) u95 95),Z5577,(R (R Z1388 u92 92) u95 95),(R (R Z1388 u92 92) u95 95)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6659,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3241 63),Z7815,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R Z482 u42 42),Z5020,(R Z482 u42 42),(R Z482 u42 42)⟩,⟨Z1800,Z5856,Z1800,Z1800⟩,⟨Z2652,Z6846,Z2652,Z2652⟩,Z3505⟩,⟨⟨Z669,Z5166,Z669,Z669⟩,⟨(R u104 Z2007 104),(R Z6084 u108 108),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u127 Z2834 127),Z7099,(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3725⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4620 u102 102),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R (R Z1102 u18 18) u24 24) u30 30),(R Z5361 u86 86),(R (R (R Z1102 u18 18) u24 24) u30 30),(R (R (R Z1102 u18 18) u24 24) u30 30)⟩,⟨(R Z2268 u42 42),(R Z6485 u92 92),(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨Z3086,Z7619,Z3086,Z3086⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),(R Z4927 u84 84),(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨(R Z1470 u30 30),(R Z5678 u102 102),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u49 Z2509 49),Z6692,(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3317⟩,⟨⟨Z512,Z5046,Z512,Z512⟩,⟨Z1838,(R Z5906 u92 92),Z1838,Z1838⟩,⟨Z2694,Z6898,Z2694,Z2694⟩,Z3566⟩,⟨⟨(R u94 Z716 94),(R (R Z5200 u84 84) u86 86),(R u94 Z716 94),(R u94 Z716 94)⟩,⟨(R u104 (R Z2080 u102 102) 104),Z6136,(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,⟨(R (R Z2884 u24 24) u40 40),(R Z7132 u108 108),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,Z3760⟩⟩,⟨⟨⟨Z163,(R Z4752 u86 86),Z163,Z163⟩,⟨(R u96 (R u88 Z1228 88) 96),(R Z5393 u86 86),(R u96 (R u88 Z1228 88) 96),(R u96 (R u88 Z1228 88) 96)⟩,⟨Z2330,Z6563,Z2330,Z2330⟩,⟨(R u63 Z3128 63),(R (R Z7673 u92 92) u108 108),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R Z375 u40 40),(R Z4947 u86 86),(R Z375 u40 40),(R Z375 u40 40)⟩,⟨(R u94 (R Z1551 u86 86) 94),Z5784,(R u94 (R Z1551 u86 86) 94),(R u94 (R Z1551 u86 86) 94)⟩,⟨(R u49 Z2542 49),(R Z6726 u108 108),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3372⟩,⟨⟨Z569,(R Z5073 u86 86),Z569,Z569⟩,⟨Z1886,Z5996,Z1886,Z1886⟩,⟨(R u113 Z2738 113),(R (R Z6977 u92 92) u108 108),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3635⟩,⟨⟨(R u79 Z751 79),(R Z5233 u84 84),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u106 Z2116 106),Z6255,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u113 Z2940 113),Z7322,(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3814⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3827,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u15 Z760 15),(R Z5254 u84 84),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u106 Z2170 106),(R Z6276 u108 108),(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u113 Z2953 113),(R Z7340 u92 92),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z176,(R Z4770 u84 84),Z176,Z176⟩,⟨Z1259,(R Z5411 u86 86),Z1259,Z1259⟩,⟨Z2347,Z6572,Z2347,Z2347⟩,⟨(R u127 Z3153 127),(R (R Z7681 u92 92) u108 108),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z4952,(R u104 (R u88 Z389 88) 104),(R u104 (R u88 Z389 88) 104)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5791 u102 102),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2549 49),(R Z6743 u108 108),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3394⟩,⟨⟨Z581,(R (R Z5079 u86 86) u102 102),Z581,Z581⟩,⟨Z1897,(R Z6011 u108 108),Z1897,Z1897⟩,⟨Z2750,Z6993,Z2750,Z2750⟩,Z3644⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3864,(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨Z937,(R Z5288 u84 84),Z937,Z937⟩,⟨Z2198,Z6340,Z2198,Z2198⟩,⟨(R u106 Z3003 106),Z7450,(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨(R u1 Z213 1),(R Z4870 u102 102),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1324,Z5549,Z1324,Z1324⟩,⟨Z2378,(R Z6612 u108 108),Z2378,Z2378⟩,⟨Z3220,Z7766,Z3220,Z3220⟩⟩,⟨⟨(R u65 Z441 65),Z4989,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1770,(R Z5814 u102 102),Z1770,Z1770⟩,⟨(R u49 Z2610 49),Z6815,(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3454⟩,⟨⟨(R u15 Z622 15),Z5152,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1942,(R Z6055 u92 92),Z1942,Z1942⟩,⟨(R (R Z2802 u86 86) u102 102),Z7034,(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩,Z3686⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4125 u86 86),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1032,(R Z5325 u86 86),Z1032,Z1032⟩,⟨Z2250,(R Z6459 u92 92),Z2250,Z2250⟩,⟨(R u127 Z3056 127),Z7599,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z261,Z4915,Z261,Z261⟩,⟨Z1396,Z5586,Z1396,Z1396⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6668,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3255 127),(R Z7848 u108 108),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z488,(R Z5026 u102 102),Z488,Z488⟩,⟨Z1817,Z5863,Z1817,Z1817⟩,⟨Z2666,Z6861,Z2666,Z2666⟩,Z3517⟩,⟨⟨(R Z692 u30 30),Z5179,(R Z692 u30 30),(R Z692 u30 30)⟩,⟨(R u104 Z2062 104),Z6095,(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨(R u127 Z2849 127),Z7106,(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4731,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1153 u24 24),(R Z5379 u86 86),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2304,Z6536,Z2304,Z2304⟩,⟨Z3093,(R Z7626 u108 108),Z3093,Z3093⟩⟩,⟨⟨(R u15 Z309 15),(R Z4933 u84 84),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u94 Z1481 94),(R Z5758 u102 102),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R u49 Z2522 49),Z6704,(R u49 Z2522 49),(R u49 Z2522 49)⟩,Z3324⟩,⟨⟨(R u79 Z543 79),Z5052,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R u104 Z1850 104),Z5942,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R Z2699 u84 84),Z6922,(R Z2699 u84 84),(R Z2699 u84 84)⟩,Z3578⟩,⟨⟨(R u15 Z728 15),(R (R Z5206 u84 84) u86 86),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z2096,(R Z6152 u108 108),Z2096,Z2096⟩,⟨(R u88 Z2898 88),Z7150,(R u88 Z2898 88),(R u88 Z2898 88)⟩,Z3765⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3831,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u15 Z767 15),(R Z5271 u84 84),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u106 Z2180 106),Z6288,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨Z2965,(R Z7390 u108 108),Z2965,Z2965⟩⟩,⟨⟨Z189,(R Z4781 u84 84),Z189,Z189⟩,⟨(R Z1286 u81 81),(R Z5415 u86 86),(R Z1286 u81 81),(R Z1286 u81 81)⟩,⟨Z2352,(R Z6584 u108 108),Z2352,Z2352⟩,⟨Z3177,(R Z7687 u92 92),Z3177,Z3177⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),Z4969,(R u104 (R u88 Z398 88) 104),(R u104 (R u88 Z398 88) 104)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5802 u102 102),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 (R u82 Z2571 82) 113),(R Z6781 u92 92),(R u113 (R u82 Z2571 82) 113),(R u113 (R u82 Z2571 82) 113)⟩,Z3405⟩,⟨⟨Z588,(R Z5084 u86 86),Z588,Z588⟩,⟨(R Z1918 u102 102),Z6019,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2764,Z6999,Z2764,Z2764⟩,Z3651⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3874,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z964 u81 81) u84 84),(R Z5300 u84 84),(R (R Z964 u81 81) u84 84),(R (R Z964 u81 81) u84 84)⟩,⟨Z2229,(R Z6404 u92 92),Z2229,Z2229⟩,⟨(R u106 Z3007 106),(R Z7568 u92 92),(R u106 Z3007 106),(R u106 Z3007 106)⟩⟩,⟨⟨(R u65 Z227 65),Z4879,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1341,(R Z5557 u102 102),Z1341,Z1341⟩,⟨(R u106 Z2386 106),Z6620,(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨(R Z3224 u128 128),(R Z7788 u108 108),(R Z3224 u128 128),(R Z3224 u128 128)⟩⟩,⟨⟨(R u65 Z452 65),(R Z5012 u102 102),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1786,Z5824,Z1786,Z1786⟩,⟨(R u113 Z2624 113),(R Z6821 u92 92),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3460⟩,⟨⟨(R u79 Z646 79),(R Z5157 u102 102),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1977,Z6067,Z1977,Z1977⟩,⟨Z2806,Z7067,Z2806,Z2806⟩,Z3701⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4385 u102 102),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1065,(R Z5336 u86 86),Z1065,Z1065⟩,⟨Z2260,(R Z6472 u92 92),Z2260,Z2260⟩,⟨(R u127 Z3063 127),Z7604,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z268,Z4919,Z268,Z268⟩,⟨Z1403,(R Z5623 u102 102),Z1403,Z1403⟩,⟨Z2467,(R Z6679 u108 108),Z2467,Z2467⟩,(R (R u127 (R Z3263 u95 95) 127) u128 128)⟩,⟨⟨Z499,Z5032,Z499,Z499⟩,⟨Z1822,Z5869,Z1822,Z1822⟩,⟨Z2671,Z6881,Z2671,Z2671⟩,Z3528⟩,⟨⟨(R Z696 u30 30),Z5192,(R Z696 u30 30),(R Z696 u30 30)⟩,⟨(R u104 Z2073 104),Z6108,(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨Z2859,(R Z7112 u92 92),Z2859,Z2859⟩,Z3741⟩⟩,⟨⟨⟨Z141,Z4741,Z141,Z141⟩,⟨(R u88 Z1159 88),(R (R Z5384 u86 86) u102 102),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2317,Z6548,Z2317,Z2317⟩,⟨(R (R Z3118 u108 108) u128 128),(R (R Z7647 u92 92) u108 108),(R (R Z3118 u108 108) u128 128),(R (R Z3118 u108 108) u128 128)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4938 u86 86),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u96 (R u94 Z1527 94) 96),Z5763,(R u96 (R u94 Z1527 94) 96),(R u96 (R u94 Z1527 94) 96)⟩,⟨(R u113 Z2527 113),Z6712,(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3341⟩,⟨⟨(R u79 Z551 79),Z5056,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u104 Z1857 104),Z5960,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u49 Z2707 49),Z6930,(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3593⟩,⟨⟨(R u15 Z732 15),(R Z5222 u84 84),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z2105 u42 42),Z6160,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u49 Z2914 49),(R Z7166 u108 108),(R u49 Z2914 49),(R u49 Z2914 49)⟩,Z3774⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3847,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u82 Z910 82),(R Z5275 u84 84),(R u82 Z910 82),(R u82 Z910 82)⟩,⟨(R (R u106 Z2184 106) u108 108),Z6311,(R (R u106 Z2184 106) u108 108),(R (R u106 Z2184 106) u108 108)⟩,⟨(R Z2986 u42 42),Z7413,(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R Z193 u84 84),(R (R Z4790 u86 86) u102 102),(R Z193 u84 84),(R Z193 u84 84)⟩,⟨Z1304,Z5471,Z1304,Z1304⟩,⟨Z2362,Z6592,Z2362,Z2362⟩,⟨(R Z3200 u30 30),Z7744,(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨(R u1 Z414 1),Z4975,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1733 u42 42),(R Z5806 u102 102),(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u113 Z2575 113),Z6790,(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3418⟩,⟨⟨(R (R Z613 u80 80) u108 108),(R Z5093 u102 102),(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨Z1923,Z6028,Z1923,Z1923⟩,⟨Z2773,Z7012,Z2773,Z2773⟩,Z3663⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3880,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z969 u81 81),(R Z5306 u84 84),(R Z969 u81 81),(R Z969 u81 81)⟩,⟨(R Z2236 u108 108),Z6416,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u63 Z3019 63),(R Z7576 u92 92),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u65 Z238 65),Z4894,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1381,Z5564,Z1381,Z1381⟩,⟨(R Z2398 u102 102),Z6628,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u63 Z3235 63),(R Z7810 u108 108),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z465,Z5017,Z465,Z465⟩,⟨Z1791,Z5853,Z1791,Z1791⟩,⟨(R u113 Z2635 113),(R Z6828 u92 92),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3465⟩,⟨⟨(R u79 Z658 79),(R Z5162 u102 102),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z2002 u40 40),Z6079,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u63 Z2815 63),(R Z7095 u92 92),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3716⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4613 u102 102),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R (R Z1074 u81 81) u86 86),(R Z5348 u86 86),(R (R Z1074 u81 81) u86 86),(R (R Z1074 u81 81) u86 86)⟩,⟨(R Z2264 u42 42),(R Z6479 u92 92),(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨Z3079,Z7609,Z3079,Z3079⟩⟩,⟨⟨(R Z294 u86 86),(R Z4923 u84 84),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1410,Z5668,Z1410,Z1410⟩,⟨(R Z2478 u40 40),(R Z6687 u108 108),(R Z2478 u40 40),(R Z2478 u40 40)⟩,(R u63 Z3269 63)⟩,⟨⟨(R u106 Z504 106),Z5043,(R u106 Z504 106),(R u106 Z504 106)⟩,⟨Z1832,Z5878,Z1832,Z1832⟩,⟨Z2684,Z6891,Z2684,Z2684⟩,Z3560⟩,⟨⟨(R u94 Z707 94),(R (R Z5196 u84 84) u86 86),(R u94 Z707 94),(R u94 Z707 94)⟩,⟨(R u104 (R Z2077 u102 102) 104),Z6131,(R u104 (R Z2077 u102 102) 104),(R u104 (R Z2077 u102 102) 104)⟩,⟨(R Z2881 u24 24),(R Z7116 u92 92),(R Z2881 u24 24),(R Z2881 u24 24)⟩,Z3756⟩⟩,⟨⟨⟨Z159,Z4747,Z159,Z159⟩,⟨(R Z1181 u95 95),(R (R Z5388 u86 86) u102 102),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z2327,Z6556,Z2327,Z2327⟩,⟨(R (R (R Z3123 u92 92) u108 108) u128 128),(R Z7658 u92 92),(R (R (R Z3123 u92 92) u108 108) u128 128),(R (R (R Z3123 u92 92) u108 108) u128 128)⟩⟩,⟨⟨Z353,(R (R Z4943 u86 86) u102 102),Z353,Z353⟩,⟨(R u96 (R u94 Z1539 94) 96),Z5777,(R u96 (R u94 Z1539 94) 96),(R u96 (R u94 Z1539 94) 96)⟩,⟨(R u113 Z2534 113),Z6721,(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3353⟩,⟨⟨Z562,(R Z5067 u84 84),Z562,Z562⟩,⟨Z1873,Z5991,Z1873,Z1873⟩,⟨(R u113 Z2731 113),(R Z6972 u92 92),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3620⟩,⟨⟨(R u79 Z747 79),(R Z5227 u84 84),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u106 Z2112 106),Z6236,(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R u49 Z2926 49),(R Z7295 u92 92),(R u49 Z2926 49),(R u49 Z2926 49)⟩,Z3799⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3860,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R u82 (R Z914 u81 81) 82) u84 84),(R (R Z5281 u84 84) u102 102),(R (R u82 (R Z914 u81 81) 82) u84 84),(R (R u82 (R Z914 u81 81) 82) u84 84)⟩,⟨(R (R u106 Z2188 106) u108 108),(R Z6331 u108 108),(R (R u106 Z2188 106) u108 108),(R (R u106 Z2188 106) u108 108)⟩,⟨(R Z2991 u42 42),(R Z7432 u92 92),(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨(R u1 Z201 1),(R Z4859 u102 102),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u94 (R u82 Z1319 82) 94),(R Z5542 u102 102),(R u94 (R u82 Z1319 82) 94),(R u94 (R u82 Z1319 82) 94)⟩,⟨(R Z2369 u42 42),Z6600,(R Z2369 u42 42),(R Z2369 u42 42)⟩,⟨(R u94 Z3210 94),(R Z7760 u108 108),(R u94 Z3210 94),(R u94 Z3210 94)⟩⟩,⟨⟨Z429,Z4981,Z429,Z429⟩,⟨(R Z1737 u42 42),(R Z5810 u102 102),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u49 Z2595 49),Z6810,(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3434⟩,⟨⟨(R (R (R Z617 u80 80) u92 92) u108 108),(R Z5118 u102 102),(R (R (R Z617 u80 80) u92 92) u108 108),(R (R (R Z617 u80 80) u92 92) u108 108)⟩,⟨Z1932,Z6040,Z1932,Z1932⟩,⟨Z2781,Z7024,Z2781,Z2781⟩,Z3677⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3885,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z990,(R Z5310 u84 84),Z990,Z990⟩,⟨Z2241,Z6444,Z2241,Z2241⟩,⟨(R u127 Z3045 127),(R Z7592 u108 108),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z249,Z4899,Z249,Z249⟩,⟨(R (R Z1389 u92 92) u95 95),Z5579,(R (R Z1389 u92 92) u95 95),(R (R Z1389 u92 92) u95 95)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6660,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3244 63),Z7816,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R Z483 u42 42),(R Z5021 u102 102),(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1812,Z5857,Z1812,Z1812⟩,⟨Z2654,(R Z6851 u108 108),Z2654,Z2654⟩,Z3506⟩,⟨⟨Z671,Z5167,Z671,Z671⟩,⟨(R u104 Z2009 104),Z6087,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u127 Z2837 127),Z7101,(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3726⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4685,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1129,(R (R Z5373 u86 86) u102 102),Z1129,Z1129⟩,⟨Z2295,(R Z6488 u92 92),Z2295,Z2295⟩,⟨Z3087,Z7620,Z3087,Z3087⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),(R (R Z4928 u84 84) u102 102),(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨(R Z1471 u30 30),Z5700,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u49 Z2511 49),Z6695,(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3318⟩,⟨⟨(R u15 Z518 15),Z5047,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R Z1843 u40 40),Z5914,(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨(R Z2695 u84 84),Z6899,(R Z2695 u84 84),(R Z2695 u84 84)⟩,Z3572⟩,⟨⟨(R u94 Z717 94),(R (R Z5202 u84 84) u86 86),(R u94 Z717 94),(R u94 Z717 94)⟩,⟨(R u104 Z2081 104),Z6139,(R u104 Z2081 104),(R u104 Z2081 104)⟩,⟨(R (R Z2885 u24 24) u40 40),Z7135,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,Z3761⟩⟩,⟨⟨⟨Z164,Z4758,Z164,Z164⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R Z5395 u86 86),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨Z2339,Z6564,Z2339,Z2339⟩,⟨(R u63 Z3136 63),(R Z7676 u92 92),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R Z4948 u86 86),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5785,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2543 49),Z6728,(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3375⟩,⟨⟨Z576,(R Z5074 u86 86),Z576,Z576⟩,⟨Z1892,Z5999,Z1892,Z1892⟩,⟨(R u113 Z2739 113),(R Z6979 u92 92),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3637⟩,⟨⟨(R u79 Z753 79),(R Z5234 u84 84),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z2135,Z6256,Z2135,Z2135⟩,⟨(R u113 Z2943 113),(R Z7327 u108 108),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3816⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28082 ok28082)
