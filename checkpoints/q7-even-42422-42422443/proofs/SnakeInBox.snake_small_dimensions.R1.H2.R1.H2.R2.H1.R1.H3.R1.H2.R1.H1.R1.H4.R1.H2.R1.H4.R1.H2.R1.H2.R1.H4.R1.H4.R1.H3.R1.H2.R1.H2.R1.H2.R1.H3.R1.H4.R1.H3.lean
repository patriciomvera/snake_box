import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1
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
private def s35444 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3162419) (lf 882782497342455820) (lf 90117)) (node (lf 1876101) (lf 954876383787122766) (lf 115456506216508) (lf 1876101)) (node (lf 1728595) (lf 9150566931048665137180) (lf 1728595) (lf 1728595)) (node (lf 68727060930605) (lf 972882532268441612) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 2885804043) (lf 3244381) (lf 115454224252948) (lf 2885804043)) (node (lf 11068532865973856059404) (lf 6715389541134645952528) (lf 972892976018292818) (lf 11068532865973856059404)) (node (lf 9076798001593970114710) (lf 9298167911833444024360) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 137455464243410) (lf 14966226994) (lf 137455464243410) (lf 137455464243410))) (node (node (lf 1543675923) (lf 113262784528419) (lf 882796794214907942) (lf 1543675923)) (node (lf 33539064487979) (lf 963862685005709336) (lf 33539064487979) (lf 33539064487979)) (node (lf 68725718556701) (lf 8043645202929371578414) (lf 68725718556701) (lf 68725718556701)) (node (lf 16846119099) (lf 630578715964833800) (lf 16846119099) (lf 16846119099))) (node (node (lf 51129237020685) (lf 954855485616971816) (lf 972888576092618800) (lf 51129237020685)) (node (lf 963883583311200390) (lf 6420223628153316507676) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 13134604257418583777348) (lf 9298276011418640646208) (lf 13134604257418583777348) (lf 13134604257418583777348)) (node (lf 17248821441) (lf 8707745983091911983112) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 1089541) (lf 3277117) (lf 882782500563746828) (lf 1089541)) (node (lf 1035927981531660455) (lf 1117010368419266646) (lf 8707755023276515573828) (lf 1035927981531660455)) (node (lf 1744981) (lf 8264916056523206393896) (lf 1744981) (lf 1744981)) (node (lf 15906676909) (lf 122610311200788) (lf 15906676909) (lf 15906676909))) (node (node (lf 24740957888517) (lf 3211625) (lf 945863679390810132) (lf 24740957888517)) (node (lf 1071961176664260774) (lf 8855220860888101011472) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 66526426865689) (lf 7822239236948668891180) (lf 66526426865689) (lf 66526426865689)) (node (lf 7986798647) (lf 129749620613180) (lf 7986798647) (lf 7986798647))) (node (node (lf 10182981046451145187346) (lf 878307490117713936) (lf 93466273398826) (lf 10182981046451145187346)) (node (lf 68723839311931) (lf 1135001672419213336) (lf 68723839311931) (lf 68723839311931)) (node (lf 16980353237) (lf 7822284278442500816950) (lf 16980353237) (lf 16980353237)) (node (lf 141304224653533) (lf 882780298318872584) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 270351) (lf 963877534184423468) (lf 129750157590576) (lf 270351)) (node (lf 1477237858288320520) (lf 7822194192156302082076) (lf 1477237858288320520) (lf 1477237858288320520)) (node (lf 16040911047) (lf 9298167937122211463254) (lf 16040911047) (lf 16040911047)) (node (lf 3375377) (lf 8560262102494514708488) (lf 3375377) (lf 3375377)))) (node (node (node (lf 2617368583) (lf 3342661) (lf 1044912087149379596) (lf 2617368583)) (node (lf 128104447402121) (lf 864770297587499024) (lf 8707854102468317904964) (lf 128104447402121)) (node (lf 64327403610133) (lf 7896026211044618059816) (lf 64327403610133) (lf 64327403610133)) (node (lf 16040943823) (lf 1004418176765280294) (lf 16040943823) (lf 16040943823))) (node (node (lf 1171471) (lf 3228021) (lf 1062960569982205972) (lf 1171471)) (node (lf 35737416605713) (lf 8855301925681393827856) (lf 35737416605713) (lf 35737416605713)) (node (lf 67626206978123) (lf 8855301941074556616748) (lf 67626206978123) (lf 67626206978123)) (node (lf 113643749955258445950943320) (lf 122608700784708) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 963870385950048390) (lf 113262784528408) (lf 8117540263416377835562) (lf 963870385950048390)) (node (lf 1581247) (lf 927847081589604376) (lf 1581247) (lf 1581247)) (node (lf 106390194929471084095537184) (lf 8265006138411358617658) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 2105567) (lf 7969759126551875895304) (lf 2105567) (lf 2105567))) (node (node (lf 1237135) (lf 1008913530592428078) (lf 115456506216498) (lf 1237135)) (node (lf 1810629) (lf 6863008536317934354460) (lf 1810629) (lf 1810629)) (node (lf 7584161833) (lf 122604673466376) (lf 7584161833) (lf 7584161833)) (node (lf 3244315) (lf 1044912086343385100) (lf 3244315) (lf 3244315)))) (node (node (node (lf 22541666230281) (lf 3277139) (lf 1062942977795899412) (lf 22541666230281)) (node (lf 837765199746654346) (lf 9150287701274697891856) (lf 8707854103567829532742) (lf 837765199746654346)) (node (lf 65426915254343) (lf 7896134297435675148328) (lf 65426915254343) (lf 65426915254343)) (node (lf 16175194349) (lf 122608700391472) (lf 16175194349) (lf 16175194349))) (node (node (lf 13892968591) (lf 3441021) (lf 91263492030502) (lf 13892968591)) (node (lf 11437512784544503480342) (lf 774704900767711256) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 138003407790235) (lf 9298140892434703007788) (lf 138003407790235) (lf 138003407790235)) (node (lf 8389615723) (lf 990910678095855704) (lf 8389615723) (lf 8389615723))) (node (node (lf 6107389979) (lf 963877533110681628) (lf 120952453562416) (lf 6107389979)) (node (lf 1614019) (lf 1135023662652096536) (lf 1614019) (lf 1614019)) (node (lf 1990885) (lf 8265096213702441074752) (lf 1990885) (lf 1990885)) (node (lf 8658067521) (lf 1062924286098292744) (lf 8658067521) (lf 8658067521))) (node (node (lf 6510092321) (lf 954870335869190202) (lf 1062957271447273532) (lf 6510092321)) (node (lf 13893198023) (lf 8265006121918684200988) (lf 13893198023) (lf 13893198023)) (node (lf 7315742795) (lf 1004418174752014344) (lf 7315742795) (lf 7315742795)) (node (lf 3309863) (lf 891789696731316236) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3309875) (lf 972854491232043020) (lf 77978150488493595035746308)) (node (lf 56628540153895) (lf 1080977173353726030) (lf 118755041148988) (lf 56628540153895)) (node (lf 102158438002440724053245970) (lf 9298167905236374257692) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 13429788193594314407980) (lf 1044957718492545036) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 9597722763) (lf 3408225) (lf 129749620244500) (lf 9597722763)) (node (lf 15906218125) (lf 7822194185559232315408) (lf 1062964968565866578) (lf 15906218125)) (node (lf 48934106603545) (lf 6715398563727063498796) (lf 48934106603545) (lf 48934106603545)) (node (lf 68727597867093) (lf 111063492804668) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 3422773267) (lf 138551552344099) (lf 8707836071577133973542) (lf 3422773267)) (node (lf 32439015923739) (lf 1134999473395925016) (lf 32439015923739) (lf 32439015923739)) (node (lf 139103322218715) (lf 9298023799943902789678) (lf 139103322218715) (lf 139103322218715)) (node (lf 68727732019293) (lf 630578718649188360) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 85837127663781805736280084) (lf 1008913530189774888) (lf 1044950569250865200) (lf 85837127663781805736280084)) (node (lf 5973270597) (lf 7822176177757792567324) (lf 5973270597) (lf 5973270597)) (node (lf 1941733) (lf 9298239990318203011150) (lf 1941733) (lf 1941733)) (node (lf 3219847) (lf 7969885227341442498568) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1409392645) (lf 3375425) (lf 8707754992490189996044) (lf 1409392645)) (node (lf 1384489) (lf 1117012567442522202) (lf 8707773037675025088580) (lf 1384489)) (node (lf 48933972369429) (lf 6715398561528040243240) (lf 48933972369429) (lf 48933972369429)) (node (lf 7584211047) (lf 129757338238996) (lf 7584211047) (lf 7584211047))) (node (node (lf 9887652997285959254020) (lf 3260781) (lf 1062957271447273492) (lf 9887652997285959254020)) (node (lf 35737416622125) (lf 7084369458605781860368) (lf 35737416622125) (lf 35737416622125)) (node (lf 8120901657) (lf 9150404810258172526636) (lf 8120901657) (lf 8120901657)) (node (lf 16712130775) (lf 1004411581708681284) (lf 16712130775) (lf 16712130775))) (node (node (lf 1237015) (lf 981891930814890000) (lf 1044928579018129450) (lf 1237015)) (node (lf 35738221912093) (lf 1008901980485435416) (lf 35738221912093) (lf 35738221912093)) (node (lf 1826911) (lf 8855301946572114755638) (lf 1826911) (lf 1826911)) (node (lf 1153060609606910172) (lf 972852292208459784) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 516119) (lf 1008913530458210348) (lf 120952453562418) (lf 516119)) (node (lf 50033081278475) (lf 8855211860285916020764) (lf 50033081278475) (lf 50033081278475)) (node (lf 15503777959) (lf 9298167939321234718810) (lf 15503777959) (lf 15503777959)) (node (lf 3490065) (lf 8707854069482969071624) (lf 3490065) (lf 3490065)))) (node (node (node (lf 11208302727) (lf 3490121) (lf 91263491948564) (lf 11208302727)) (node (lf 15637749897) (lf 1080943082922508304) (lf 1062957271984472132) (lf 15637749897)) (node (lf 64327135043605) (lf 7084387486198430908456) (lf 64327135043605) (lf 64327135043605)) (node (lf 16040714415) (lf 1044957720237375526) (lf 16040714415) (lf 16040714415))) (node (node (lf 5301723147) (lf 3252619) (lf 1044950569250865172) (lf 5301723147)) (node (lf 62126769446953) (lf 8265096187314162008080) (lf 62126769446953) (lf 62126769446953)) (node (lf 67626072629275) (lf 8855364991469339918380) (lf 67626072629275) (lf 67626072629275)) (node (lf 13872528070710259417176) (lf 1004423676470984774) (lf 13872528070710259417176) (lf 13872528070710259417176))) (node (node (lf 48929945329673) (lf 123158389325848) (lf 8707908131370195288106) (lf 48929945329673)) (node (lf 1581121) (lf 1008911876090232856) (lf 1581121) (lf 1581121)) (node (lf 17248821465) (lf 9298113878533520130106) (lf 17248821465) (lf 17248821465)) (node (lf 2056415) (lf 74770817613832) (lf 2056415) (lf 2056415))) (node (node (lf 1826959) (lf 878304194132918326) (lf 1044956066809086002) (lf 1826959)) (node (lf 1810573) (lf 8855256896282189807644) (lf 1810573) (lf 1810573)) (node (lf 132506789404841) (lf 1004396184519131144) (lf 132506789404841) (lf 132506789404841)) (node (lf 3490077) (lf 7231871351402665394188) (lf 3490077) (lf 3490077)))) (node (node (node (lf 92918464454791) (lf 3359063) (lf 107756703318036) (lf 92918464454791)) (node (lf 1053944579064422538) (lf 6715371526736136437776) (lf 1062958371496099910) (lf 1053944579064422538)) (node (lf 103367511432038939215151126) (lf 8855392010868080934952) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 17248952553) (lf 127556167467056) (lf 17248952553) (lf 17248952553))) (node (node (lf 26939175837705) (lf 3383707) (lf 1062940778772709414) (lf 26939175837705)) (node (lf 1581239) (lf 963856087935844376) (lf 1581239) (lf 1581239)) (node (lf 9224371956933029609626) (lf 9150666019036560490540) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 8255332411) (lf 1062972122102333528) (lf 8255332411) (lf 8255332411))) (node (node (lf 12550643867) (lf 1080971123422527516) (lf 891820483057057840) (lf 12550643867)) (node (lf 1613893) (lf 1135024762163740696) (lf 1613893) (lf 1613893)) (node (lf 1892547) (lf 8265105220901695832128) (lf 1892547) (lf 1892547)) (node (lf 8657969249) (lf 909801896486076424) (lf 8657969249) (lf 8657969249))) (node (node (lf 12953329809) (lf 1116999922454822970) (lf 990900775847247932) (lf 12953329809)) (node (lf 8781650092016033906830) (lf 7822347314543632957468) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16040960235) (lf 1044940126038065160) (lf 16040960235) (lf 16040960235)) (node (lf 3309867) (lf 990868890009862156) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 1597573) (lf 3424567) (lf 76973599064076) (lf 1597573)) (node (lf 88859811084653856798556166) (lf 981901280086278228) (lf 1062977062656868412) (lf 88859811084653856798556166)) (node (lf 118211795902611) (lf 6420241649148895789096) (lf 118211795902611) (lf 118211795902611)) (node (lf 16175177963) (lf 14965768212) (lf 16175177963) (lf 16175177963))) (node (node (lf 13624369291) (lf 3514795) (lf 111055640952852) (lf 13624369291)) (node (lf 61026049777679) (lf 9150359758868735950864) (lf 8707908156658962727000) (lf 61026049777679)) (node (lf 8120901719) (lf 7822203208151649861676) (lf 8120901719) (lf 8120901719)) (node (lf 13724918087124272316500) (lf 118760074313788) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 14161240211) (lf 756683906732064784) (lf 1044926380800540710) (lf 14161240211)) (node (lf 94905178124557991190806554) (lf 864785690750451736) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 16980353243) (lf 8265105211006091182126) (lf 16980353243) (lf 16980353243)) (node (lf 68727329366077) (lf 8117197971152999383048) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 87971467575436) (lf 1116999921246863400) (lf 1044953867785797680) (lf 87971467575436)) (node (lf 5973270537) (lf 8855193845887406506012) (lf 5973270537) (lf 5973270537)) (node (lf 7047274567) (lf 8855446078252865290324) (lf 7047274567) (lf 7047274567)) (node (lf 3293443) (lf 891787500795248648) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1122437) (lf 3506497) (lf 8117540246923703418892) (lf 1122437)) (node (lf 57727649128457) (lf 1135030264486920288) (lf 8560235113882099269700) (lf 57727649128457)) (node (lf 64327135158341) (lf 7822203205952626606120) (lf 64327135158341) (lf 64327135158341)) (node (lf 7449960495) (lf 105014500917286) (lf 7449960495) (lf 7449960495))) (node (node (lf 9731940485) (lf 3375473) (lf 972886377069330452) (lf 9731940485)) (node (lf 26941189333009) (lf 7822257235954015617040) (lf 26941189333009) (lf 26941189333009)) (node (lf 136904298930389) (lf 7822257251347178405932) (lf 136904298930389) (lf 136904298930389)) (node (lf 16577781975) (lf 1004421477313478724) (lf 16577781975) (lf 16577781975))) (node (node (lf 3691175955) (lf 1135014318145765392) (lf 7969876238833885413418) (lf 3691175955)) (node (lf 11658630518499585654812) (lf 864791188308672536) (lf 11658630518499585654812) (lf 11658630518499585654812)) (node (lf 778319) (lf 8265105215404137693238) (lf 778319) (lf 778319)) (node (lf 1056879) (lf 74774575480840) (lf 1056879) (lf 1056879))) (node (node (lf 1319063) (lf 1116999921515298860) (lf 909834881834975282) (lf 1319063)) (node (lf 8634058124478159274122) (lf 7084333436405832597532) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7584161895) (lf 9298240000213807661152) (lf 7584161895) (lf 7584161895)) (node (lf 3277077) (lf 1062924286635638792) (lf 3277077) (lf 3277077)))) (node (node (node (lf 11208417415) (lf 3293515) (lf 1062940778772611092) (lf 11208417415)) (node (lf 90068884478223274941366282) (lf 6420169578360718196752) (lf 7969939304621831503942) (lf 90068884478223274941366282)) (node (lf 121510330785989) (lf 9297996775047603634216) (lf 121510330785989) (lf 121510330785989)) (node (lf 62129722695729) (lf 122606687518758) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 9731956875) (lf 3473785) (lf 1062968266563715092) (lf 9731956875)) (node (lf 91882494649641645491191848) (lf 8855401004873196158992) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 104576584825607806998102042) (lf 8265096202707324796972) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 16712130777) (lf 122608835002438) (lf 16712130777) (lf 16712130777))) (node (node (lf 10330573015638421454856) (lf 878294296783290396) (lf 118753161789488) (lf 10330573015638421454856)) (node (lf 96718788228421268288176160) (lf 954876376337989656) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 876645) (lf 9150666026733141884986) (lf 876645) (lf 876645)) (node (lf 2023615) (lf 990866690986606600) (lf 2023615) (lf 2023615))) (node (node (lf 2214830097) (lf 963877534855512118) (lf 127551134302258) (lf 2214830097)) (node (lf 1062970471896088716) (lf 7822257242551085383708) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 136905372803241) (lf 105012487749640) (lf 136905372803241) (lf 136905372803241)) (node (lf 3440927) (lf 765688905688498188) (lf 3440927) (lf 3440927)))) (node (node (node (lf 756683911430455428) (lf 3490135) (lf 120952453464084) (lf 756683911430455428)) (node (lf 59926672416811) (lf 7822176171160722800656) (lf 8560280153176907939914) (lf 59926672416811)) (node (lf 119311441748119) (lf 8855401018067335692328) (lf 119311441748119) (lf 119311441748119)) (node (lf 8255348851) (lf 122608700391474) (lf 8255348851) (lf 8255348851))) (node (node (lf 10035244966473436856328) (lf 3506559) (lf 972868784883204134) (lf 10035244966473436856328)) (node (lf 16711688375) (lf 1116978477548142616) (lf 16711688375) (lf 16711688375)) (node (lf 68725987057755) (lf 8264961095818015064110) (lf 68725987057755) (lf 68725987057755)) (node (lf 16980599027) (lf 1044957723861254236) (lf 16980599027) (lf 16980599027))) (node (node (lf 12550627467) (lf 774711499381112872) (lf 990899676335603760) (lf 12550627467)) (node (lf 1026937276495052932) (lf 1135026961187029016) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1089999768121016514) (lf 8855419045659984740416) (lf 1089999768121016514) (lf 1089999768121016514)) (node (lf 17249050865) (lf 1044909887320457224) (lf 17249050865) (lf 17249050865))) (node (node (lf 319523) (lf 963877535526600768) (lf 972888576092618812) (lf 319523)) (node (lf 16175079631) (lf 8265096193911231774748) (lf 16175079631) (lf 16175079631)) (node (lf 16040943787) (lf 122604941901836) (lf 16040943787) (lf 16040943787)) (node (lf 3457327) (lf 76969840885772) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 1204363) (lf 3391803) (lf 7969876222341210996748) (lf 1204363)) (node (lf 100617059360903) (lf 1135023667417153620) (lf 7748524331441874059332) (lf 100617059360903)) (node (lf 8043744303020015894674) (lf 7600833269868454576168) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16175177957) (lf 122609103093780) (lf 16175177957) (lf 16175177957))) (node (node (lf 24740957888523) (lf 3260771) (lf 129749620326420) (lf 24740957888523)) (node (lf 91277957943849737030778894) (lf 7084333429808762830864) (lf 1044956067614490716) (lf 91277957943849737030778894)) (node (lf 66526963769429) (lf 9150368781461153497132) (lf 66526963769429) (lf 66526963769429)) (node (lf 8121147507) (lf 127550328660028) (lf 8121147507) (lf 8121147507))) (node (node (lf 15944596496389) (lf 878301992559493136) (lf 1044928579018031146) (lf 15944596496389)) (node (lf 137451705688218) (lf 981879282806915096) (lf 137451705688218) (lf 137451705688218)) (node (lf 123709890928797) (lf 9298167915131978907694) (lf 123709890928797) (lf 123709890928797)) (node (lf 114852675792889672658288700) (lf 765686706262409224) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 120956816408716) (lf 864785690951942188) (lf 1062970465587003440) (lf 120956816408716)) (node (lf 7046995977) (lf 6715389547731715719196) (lf 7046995977) (lf 7046995977)) (node (lf 16040927463) (lf 9298239993616737894484) (lf 16040927463) (lf 16040927463)) (node (lf 3244301) (lf 8117513223126915891208) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1105927) (lf 3195205) (lf 8560280119092047478796) (lf 1105927)) (node (lf 11342766217) (lf 702640708586242064) (lf 8560262135479863541828) (lf 11342766217)) (node (lf 64327672078421) (lf 9297942731852075089960) (lf 64327672078421) (lf 64327672078421)) (node (lf 16175194347) (lf 882810541465698342) (lf 16175194347) (lf 16175194347))) (node (node (lf 95118293049477) (lf 3482023) (lf 108859436351508) (lf 95118293049477)) (node (lf 62125695688721) (lf 7822284257551779889168) (lf 62125695688721) (lf 62125695688721)) (node (lf 136354476007638) (lf 7600923344060025405484) (lf 136354476007638) (lf 136354476007638)) (node (lf 2039929) (lf 1044957722250641476) (lf 2039929) (lf 2039929))) (node (node (lf 14429642899) (lf 107214061027352) (lf 882798993238163498) (lf 14429642899)) (node (lf 532543) (lf 864793387331960856) (lf 532543) (lf 532543)) (node (lf 1827023) (lf 9150666024534118629430) (lf 1827023) (lf 1827023)) (node (lf 115457138689183988937637950) (lf 765686706665242632) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1269911) (lf 878301994572759086) (lf 1062957271447273522) (lf 1269911)) (node (lf 1663117) (lf 8264925057125391384604) (lf 1663117) (lf 1663117)) (node (lf 8121032805) (lf 127558314950719) (lf 8121032805) (lf 8121032805)) (node (lf 3424537) (lf 882782497342128140) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1122313) (lf 3457359) (lf 882798990016725012) (lf 1122313)) (node (lf 129204361732267) (lf 7822122127965194256400) (lf 8560262136579375169606) (lf 129204361732267)) (node (lf 118761551708356) (lf 8265006128515753967656) (lf 118761551708356) (lf 118761551708356)) (node (lf 13577380161132323242032) (lf 972882534281707562) (lf 13577380161132323242032) (lf 13577380161132323242032))) (node (node (lf 11745222795) (lf 3219847) (lf 120954064437268) (lf 11745222795)) (node (lf 11289920815357025861650) (lf 9150593946049359642640) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 138003542139083) (lf 8855401020266358947884) (lf 138003542139083) (lf 138003542139083)) (node (lf 16712016089) (lf 1044957722653294666) (lf 16712016089) (lf 16712016089))) (node (node (lf 3959660571) (lf 878304192388087836) (lf 108856349261872) (lf 3959660571)) (node (lf 565315) (lf 981901273039798296) (lf 565315) (lf 565315)) (node (lf 942187) (lf 8265069192104676802624) (lf 942187) (lf 942187)) (node (lf 2105473) (lf 74770817630216) (lf 2105473) (lf 2105473))) (node (node (lf 4362346521) (lf 1116999922186387510) (lf 945863679390810172) (lf 4362346521)) (node (lf 61028197556239) (lf 7600923335263932383260) (lf 61028197556239) (lf 61028197556239)) (node (lf 1117020816129425576) (lf 1004410478170505224) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3162407) (lf 8560054939110678544396) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1138699) (lf 3440987) (lf 4026941460) (lf 1138699)) (node (lf 33538393350157) (lf 8855193839290336739344) (lf 1062960570519355466) (lf 33538393350157)) (node (lf 9076798002144061571270) (lf 8855419032465845207080) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8255332403) (lf 122610311200818) (lf 8255332403) (lf 8255332403))) (node (node (lf 10805715085) (lf 107212852977692) (lf 91267250225190) (lf 10805715085)) (node (lf 2039977) (lf 837761893560287256) (lf 2039977) (lf 2039977)) (node (lf 68725718605853) (lf 9297996778346138517550) (lf 68725718605853) (lf 68725718605853)) (node (lf 16846315739) (lf 127551134302271) (lf 16846315739) (lf 16846315739))) (node (node (lf 1286173) (lf 878304193193394216) (lf 972886377069330480) (lf 1286173)) (node (lf 5302181895) (lf 1117024657037197336) (lf 5302181895) (lf 5302181895)) (node (lf 7047258181) (lf 9150593972437638709312) (lf 7047258181) (lf 7047258181)) (node (lf 17249018081) (lf 7748515291257270468616) (lf 17249018081) (lf 17249018081))) (node (node (lf 1384581) (lf 1080969471201927232) (lf 111058459639868) (lf 1384581)) (node (lf 1843345) (lf 8855401011470265925660) (lf 1843345) (lf 1843345)) (node (lf 9224444023324234301610) (lf 122604942229516) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3211569) (lf 990868890009878540) (lf 3211569) (lf 3211569)))))) (node (node (node (node (node (lf 155653) (lf 3195187) (lf 891789696731414540) (lf 155653)) (node (lf 125355869667460) (lf 963883583041880142) (lf 990910671452045372) (lf 125355869667460)) (node (lf 50033618231379) (lf 9298140883638609985564) (lf 50033618231379) (lf 50033618231379)) (node (lf 13429788193594314408036) (lf 1004421473555382284) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 5033287691) (lf 3277149) (lf 118753161789460) (lf 5033287691)) (node (lf 11611234445) (lf 6862963493724590800912) (lf 8560280157574954451026) (lf 11611234445)) (node (lf 1777753) (lf 9150666016837537234984) (lf 1777753) (lf 1777753)) (node (lf 68727597867123) (lf 107764957872188) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 1812111379) (lf 116561319460899) (lf 7969903258232626429990) (lf 1812111379)) (node (lf 67624059232307) (lf 1008898681950502936) (lf 67624059232307) (lf 67624059232307)) (node (lf 12839492372788973043740) (lf 8265006131814288850990) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 9298289549712696230074) (lf 6272523563778688778248) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 51131384569877) (lf 954870334661230632) (lf 1062960569982206000) (lf 51131384569877)) (node (lf 1035941177349128326) (lf 6715371533333206204444) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 15906709733) (lf 8265123242996786741326) (lf 15906709733) (lf 15906709733)) (node (lf 9482761497348356702400) (lf 882780301540491272) (lf 9482761497348356702400) (lf 9482761497348356702400)))) (node (node (node (lf 872488965) (lf 3309885) (lf 7969885229540465754124) (lf 872488965)) (node (lf 1035923583082487942) (lf 1135024766928781398) (lf 891820486144081988) (lf 1035923583082487942)) (node (lf 51133264076883) (lf 8855211866882985787432) (lf 51133264076883) (lf 51133264076883)) (node (lf 16980484269) (lf 127556167467028) (lf 16980484269) (lf 16980484269))) (node (node (lf 9887580933094851559428) (lf 3178861) (lf 972885277557686292) (lf 9887580933094851559428)) (node (lf 1071961176664260750) (lf 9150368766067990708240) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 8120967257) (lf 7896026213243641315372) (lf 8120967257) (lf 8120967257)) (node (lf 7986667575) (lf 129757338239036) (lf 7986667575) (lf 7986667575))) (node (node (lf 10182981044251920580612) (lf 927848735286345744) (lf 882798990016872490) (lf 10182981044251920580612)) (node (lf 33539064438813) (lf 864786790262095896) (lf 33539064438813) (lf 33539064438813)) (node (lf 14832803997) (lf 7896071254737473241142) (lf 14832803997) (lf 14832803997)) (node (lf 1153060609606910172) (lf 891787497707831304) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 221207) (lf 981891932693938220) (lf 107756703416370) (lf 221207)) (node (lf 1477237858288304136) (lf 7895981168451274506268) (lf 1477237858288304136) (lf 1477237858288304136)) (node (lf 16040911015) (lf 9150666042126304673878) (lf 16040911015) (lf 16040911015)) (node (lf 3408145) (lf 8707836055084459556872) (lf 3408145) (lf 3408145)))) (node (node (node (lf 4765048839) (lf 3375433) (lf 1062926485658894348) (lf 4765048839)) (node (lf 1384585) (lf 954842291477086224) (lf 990899677946413124) (lf 1384585)) (node (lf 64327672045637) (lf 8264961092519480180776) (lf 64327672045637) (lf 64327672045637)) (node (lf 16040943791) (lf 1004421475300212774) (lf 16040943791) (lf 16040943791))) (node (node (lf 1140973575) (lf 3277173) (lf 111058459639828) (lf 1140973575)) (node (lf 62126769446957) (lf 9150449830861283524624) (lf 62126769446957) (lf 62126769446957)) (node (lf 51133398212635) (lf 9150449846254446313516) (lf 51133398212635) (lf 51133398212635)) (node (lf 13872528070710259515496) (lf 1004413780866187334) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 13745439023113) (lf 116561319460888) (lf 8560262121186212380714) (lf 13745439023113)) (node (lf 1564859) (lf 954868679756480536) (lf 1564859) (lf 1564859)) (node (lf 12987084341976450695200) (lf 8855301948771138011194) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2105535) (lf 8560054936911655288840) (lf 2105535) (lf 2105535))) (node (node (lf 1564823) (lf 1080971124630487086) (lf 1044953867785797682) (lf 1564823)) (node (lf 1941701) (lf 7084369465202851627036) (lf 1941701) (lf 1941701)) (node (lf 8121032745) (lf 860278797419986952) (lf 8121032745) (lf 8121032745)) (node (lf 3375389) (lf 1062926485121302540) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1677860873) (lf 3293523) (lf 93466273333268) (lf 1677860873)) (node (lf 1053944579064430763) (lf 9297861653864642740240) (lf 990900777458040902) (lf 1053944579064430763)) (node (lf 65426781003847) (lf 8265069178910537269288) (lf 65426781003847) (lf 65426781003847)) (node (lf 16175194345) (lf 108864469516336) (lf 16175194345) (lf 16175194345))) (node (node (lf 7600842263877932630150) (lf 3506557) (lf 882796790993518630) (lf 7600842263877932630150)) (node (lf 12282290327) (lf 837755296490422296) (lf 12282290327) (lf 12282290327)) (node (lf 9224371956933029675210) (lf 8855446056262632734764) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 8389615707) (lf 1044953873624399960) (lf 8389615707) (lf 8389615707))) (node (node (lf 85232590957988797898440714) (lf 981870486713819164) (lf 127550328635440) (lf 85232590957988797898440714)) (node (lf 1630403) (lf 1008923970718318616) (lf 1630403) (lf 1630403)) (node (lf 1876163) (lf 8855392024062220468288) (lf 1876163) (lf 1876163)) (node (lf 8658034801) (lf 74774575726600) (lf 8658034801) (lf 8658034801))) (node (node (lf 10805813393) (lf 981891933633462330) (lf 107759924707388) (lf 10805813393)) (node (lf 16040714443) (lf 8855301932278463594524) (lf 16040714443) (lf 16040714443)) (node (lf 7315742763) (lf 972882532000006152) (lf 7315742763) (lf 7315742763)) (node (lf 3424553) (lf 909804095509233676) (lf 3424553) (lf 3424553))))) (node (node (node (node (lf 1106053) (lf 3326259) (lf 990868890009960460) (lf 1106053)) (node (lf 30239724199943) (lf 1117005970372755534) (lf 1044956066809086012) (lf 30239724199943)) (node (lf 102158438020455122562727954) (lf 9150666010240467468316) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 13429788191944845590572) (lf 105014500835348) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 11476770955) (lf 3440993) (lf 7785037844) (lf 11476770955)) (node (lf 129753983303820) (lf 7895981161854204739600) (lf 8560280160873489334360) (lf 129753983303820)) (node (lf 6510288983) (lf 6862972516317008347180) (lf 6510288983) (lf 6510288983)) (node (lf 66528306045013) (lf 111057050353724) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 5570256915) (lf 107212047581200) (lf 972868786762481702) (lf 5570256915)) (node (lf 67623924949035) (lf 783720896249823256) (lf 67623924949035) (lf 67623924949035)) (node (lf 123709890977949) (lf 7822347324439237607470) (lf 123709890977949) (lf 123709890977949)) (node (lf 68727732019261) (lf 7231754255613330292744) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 85837127663781805736280076) (lf 1080956277062172707) (lf 1062964968028782640) (lf 85837127663781805736280076)) (node (lf 7047012421) (lf 7895963154052764991516) (lf 7047012421) (lf 7047012421)) (node (lf 1876165) (lf 9150548947436481200212) (lf 1876165) (lf 1876165)) (node (lf 3227907) (lf 8117459179931387346952) (lf 3227907) (lf 3227907)))) (node (node (node (lf 4630618117) (lf 3408193) (lf 8117477196528920117260) (lf 4630618117)) (node (lf 26940786663433) (lf 1135026965952036954) (lf 909834884653596740) (lf 26940786663433)) (node (lf 51132995625029) (lf 6862972514117985091624) (lf 51132995625029) (lf 51132995625029)) (node (lf 7584211023) (lf 12818743316) (lf 7584211023) (lf 7584211023))) (node (node (lf 9887652997286160605188) (lf 3309933) (lf 107759924707348) (lf 9887652997286160605188)) (node (lf 26941189365777) (lf 8855256889685120040976) (lf 26941189365777) (lf 26941189365777)) (node (lf 123709622509781) (lf 9297978762848117375020) (lf 123709622509781) (lf 123709622509781)) (node (lf 16712130743) (lf 909834889686761540) (lf 16712130743) (lf 16712130743))) (node (node (lf 1677910023) (lf 1008913528579162128) (lf 1062942977796046890) (lf 1677910023)) (node (lf 68723839311917) (lf 1080959575597105176) (lf 68723839311917) (lf 68723839311917)) (node (lf 794719) (lf 9150449851752004452406) (lf 794719) (lf 794719)) (node (lf 139105000063196) (lf 990866690986377224) (lf 139105000063196) (lf 139105000063196))) (node (node (lf 778263) (lf 1080958476085461027) (lf 127550328635442) (lf 778263)) (node (lf 12175328513094792527882) (lf 9150359765465805717532) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 9076870068535266164902) (lf 9150666044325327929434) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3522833) (lf 990866692597579784) (lf 3522833) (lf 3522833)))) (node (node (node (lf 13355786375) (lf 3162443) (lf 882796790993436692) (lf 13355786375)) (node (lf 1400875) (lf 1116971880478343184) (lf 7748542346939895201862) (lf 1400875)) (node (lf 102762974726248130400632852) (lf 7822257249148155150376) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 8855513644349823500462) (lf 1062954526560845862) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 3154239495) (lf 3375481) (lf 115456506216468) (lf 3154239495)) (node (lf 62125695639569) (lf 8855391997673941401616) (lf 62125695639569) (lf 62125695639569)) (node (lf 104576584825608357357961290) (lf 9150512896649229615148) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 13872528070710125199448) (lf 1044943978019749958) (lf 13872528070710125199448) (lf 13872528070710125199448))) (node (node (lf 84628054144109948558278664) (lf 131954482479128) (lf 1062942978333311018) (lf 84628054144109948558278664)) (node (lf 70922862567473) (lf 1080969471201902616) (lf 70922862567473) (lf 70922862567473)) (node (lf 15101272225) (lf 8855446063959214129210) (lf 15101272225) (lf 15101272225)) (node (lf 2056383) (lf 882780298319101960) (lf 2056383) (lf 2056383))) (node (node (lf 8191210140627507527822) (lf 878307492667850806) (lf 1062970465587003442) (lf 8191210140627507527822)) (node (lf 1941645) (lf 9297978754052024352796) (lf 1941645) (lf 1941645)) (node (lf 136905372803301) (lf 105012487651336) (lf 136905372803301) (lf 136905372803301)) (node (lf 3522845) (lf 7969741114352389636108) (lf 3522845) (lf 3522845)))) (node (node (node (lf 92918464454789) (lf 3408215) (lf 111055640854548) (lf 92918464454789)) (node (lf 1417261) (lf 6862945479326081286160) (lf 8117513259410799607882) (lf 1417261)) (node (lf 103367511432038939215052822) (lf 9150539916047970631720) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1153054011731837160) (lf 127558314950704) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 10035172900632860393480) (lf 3408255) (lf 882796790993616934) (lf 10035172900632860393480)) (node (lf 1499305) (lf 981870486713761816) (lf 1499305) (lf 1499305)) (node (lf 9224371956382669815962) (lf 9298239971626505338924) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 8255266907) (lf 118755041148991) (lf 8255266907) (lf 8255266907))) (node (node (lf 14698127515) (lf 1116999920441557020) (lf 909834881834975280) (lf 14698127515)) (node (lf 6778691653) (lf 1008926169741606936) (lf 6778691653) (lf 6778691653)) (node (lf 1990891) (lf 8855401031261475225664) (lf 1990891) (lf 1990891)) (node (lf 8657969217) (lf 945830694041911304) (lf 8657969217) (lf 8657969217))) (node (node (lf 15100813457) (lf 1135014320964337722) (lf 1044943972181000252) (lf 15100813457)) (node (lf 1843407) (lf 9298086840443081441308) (lf 1843407) (lf 1843407)) (node (lf 16846266603) (lf 1044957718224109576) (lf 16846266603) (lf 16846266603)) (node (lf 3326251) (lf 1044912086343614476) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 1138823) (lf 3506487) (lf 7305793435686459179020) (lf 1138823)) (node (lf 100617059377319) (lf 1008922877850550356) (lf 127551134302268) (lf 100617059377319)) (node (lf 133605361361107) (lf 6715389554328785485864) (lf 133605361361107) (lf 133605361361107)) (node (lf 16980484331) (lf 107764957872148) (lf 16980484331) (lf 16980484331))) (node (node (lf 13624500363) (lf 3539297) (lf 118753161871380) (lf 13624500363)) (node (lf 91277957943850287122169894) (lf 9297933711458680799248) (lf 1044953868591235160) (lf 91277957943850287122169894)) (node (lf 5973401625) (lf 7895990184446622285868) (lf 5973401625) (lf 5973401625)) (node (lf 13724936101522781798484) (lf 120959097602108) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 115459056910483) (lf 878294295977984016) (lf 1062940779310055462) (lf 115459056910483)) (node (lf 138001260044443) (lf 927836086473162776) (lf 138001260044443) (lf 138001260044443)) (node (lf 14832853149) (lf 9150548926545760272430) (lf 14832853149) (lf 14832853149)) (node (lf 68727329235005) (lf 8559919828922833928200) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 990879889489084556) (lf 1135014319756378152) (lf 1062968266563715120) (lf 990879889489084556)) (node (lf 7047012361) (lf 9150341751067296202780) (lf 7047012361) (lf 7047012361)) (node (lf 7047274535) (lf 9150593983432754987092) (lf 7047274535) (lf 7047274535)) (node (lf 3318163) (lf 7969903241739952013320) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13221568645) (lf 3522881) (lf 8560262104693537964044) (lf 13221568645)) (node (lf 1333122667527872550) (lf 1117024662070427760) (lf 8707809066472044118084) (lf 1333122667527872550)) (node (lf 46734814781461) (lf 8264925063722461151272) (lf 46734814781461) (lf 46734814781461)) (node (lf 7449927759) (lf 105014500933670) (lf 7449927759) (lf 7449927759))) (node (node (lf 95118293082253) (lf 3408241) (lf 990900775847247892) (lf 95118293082253)) (node (lf 62125695688745) (lf 8855274904083629555728) (lf 62125695688745) (lf 62125695688745)) (node (lf 123159866687700) (lf 8264979109117012951084) (lf 123159866687700) (lf 123159866687700)) (node (lf 16577781943) (lf 990899676335603775) (lf 16577781943) (lf 16577781943))) (node (node (lf 5838659591) (lf 107212852920344) (lf 8117450191423830261802) (lf 5838659591)) (node (lf 11658900734477227884572) (lf 954863182198259736) (lf 11658900734477227884572) (lf 11658900734477227884572)) (node (lf 1843423) (lf 9298122883533751631926) (lf 1843423) (lf 1843423)) (node (lf 1007735) (lf 747672308961034248) (lf 1007735) (lf 1007735))) (node (node (lf 1319055) (lf 1135001672419213347) (lf 972885277557686322) (lf 1319055)) (node (lf 1663173) (lf 7600842270470639566876) (lf 1663173) (lf 1663173)) (node (lf 8121032807) (lf 9298276029010826690656) (lf 8121032807) (lf 8121032807)) (node (lf 3293461) (lf 76969035333644) (lf 3293461) (lf 3293461)))) (node (node (node (lf 13355901063) (lf 3342667) (lf 91267250044948) (lf 13355901063)) (node (lf 90068884532266470469812234) (lf 6715317483540607893520) (lf 8117513257211776352326) (lf 90068884532266470469812234)) (node (lf 121510599237829) (lf 7600923341861002149928) (lf 121510599237829) (lf 121510599237829)) (node (lf 70926084186161) (lf 105014769352746) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 9731956871) (lf 3506553) (lf 118755041148948) (lf 9731956871)) (node (lf 91882494582086001678942224) (lf 9150548910053085855760) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 121510733439179) (lf 8855392013067104190508) (lf 121510733439179) (lf 121510733439179)) (node (lf 141303956185305) (lf 972888583004946506) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 10330573015638421438472) (lf 878296495806578716) (lf 127550328553520) (lf 10330573015638421438472)) (node (lf 11806492703664705503264) (lf 1008919572671741976) (lf 11806492703664705503264) (lf 11806492703664705503264)) (node (lf 942181) (lf 9298239979323086733370) (lf 942181) (lf 942181)) (node (lf 1958111) (lf 1044909887320358920) (lf 1958111) (lf 1958111))) (node (node (lf 4362346525) (lf 981891933365026870) (lf 129750157590578) (lf 4362346525)) (node (lf 1695823) (lf 8264979100320919928860) (lf 1695823) (lf 1695823)) (node (lf 1117024664621465828) (lf 74773166522376) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3473695) (lf 765688906493804556) (lf 3473695) (lf 3473695)))) (node (node (node (lf 92368171745412) (lf 3539287) (lf 127550328537108) (lf 92368171745412)) (node (lf 33538124898317) (lf 7895963147455695224848) (lf 8707854105766852788298) (lf 33538124898317)) (node (lf 135804250415303) (lf 9150548923247225389096) (lf 135804250415303) (lf 135804250415303)) (node (lf 7852679251) (lf 122608834625586) (lf 7852679251) (lf 7852679251))) (node (node (lf 9731956877) (lf 3539327) (lf 990883183661121574) (lf 9731956877)) (node (lf 16711606441) (lf 1134992876326060056) (lf 16711606441) (lf 16711606441)) (node (lf 53332555816989) (lf 7084387489496965791790) (lf 53332555816989) (lf 53332555816989)) (node (lf 16980599019) (lf 1062972122370768988) (lf 16980599019) (lf 16980599019))) (node (node (lf 14698111115) (lf 878296496611885096) (lf 1044942872669356080) (lf 14698111115)) (node (lf 1630279) (lf 1080987063388209176) (lf 1630279) (lf 1630279)) (node (lf 1876069) (lf 9150566950839874437184) (lf 1876069) (lf 1876069)) (node (lf 17249050849) (lf 1062924286098374664) (lf 17249050849) (lf 17249050849))) (node (node (lf 352291) (lf 981891934036115520) (lf 990902974870536252) (lf 352291)) (node (lf 15101190289) (lf 8855392004271011168284) (lf 15101190289) (lf 15101190289)) (node (lf 16846250187) (lf 860278797688422412) (lf 16846250187) (lf 16846250187)) (node (lf 3506479) (lf 882782497342373900) (lf 3506479) (lf 3506479))))) (node (node (node (node (lf 1597579) (lf 3440955) (lf 8117450174931155845132) (lf 1597579)) (node (lf 127005875364007) (lf 981902379597906006) (lf 7969885260326791331908) (lf 127005875364007)) (node (lf 8929188018558074372242) (lf 7822194198753371848744) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16980517101) (lf 122609640030228) (lf 16980517101) (lf 16980517101))) (node (node (lf 15944059559941) (lf 3309923) (lf 7785119764) (lf 15944059559941)) (node (lf 131403384971431) (lf 7822203192758487072784) (lf 1062970466124005468) (lf 131403384971431)) (node (lf 53332287332377) (lf 9297942734051098345516) (lf 53332287332377) (lf 53332287332377)) (node (lf 8121147495) (lf 127550328922172) (lf 8121147495) (lf 8121147495))) (node (node (lf 46731190542357) (lf 837748699420712976) (lf 1062942977795948586) (lf 46731190542357)) (node (lf 1126004372998013082) (lf 1008900880973791256) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 16980386013) (lf 9150666020136072118318) (lf 16980386013) (lf 16980386013)) (node (lf 114852675792889672121417788) (lf 74770012078088) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 120957017759884) (lf 878307491996762156) (lf 120954064437296) (lf 120957017759884)) (node (lf 7047159817) (lf 6862963500321660567580) (lf 7047159817) (lf 7047159817)) (node (lf 16577798375) (lf 8265123247394833252438) (lf 16577798375) (lf 16577798375)) (node (lf 3260685) (lf 8560235080896750436360) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1006706695) (lf 3227973) (lf 8707854071681992327180) (lf 1006706695)) (node (lf 15637749927) (lf 756683904919994384) (lf 8707836088069808390212) (lf 15637749927)) (node (lf 51133264076821) (lf 6863008542915004121128) (lf 51133264076821) (lf 51133264076821)) (node (lf 16175194343) (lf 1004410480183771174) (lf 16175194343) (lf 16175194343))) (node (node (lf 10537246853) (lf 3506545) (lf 972888576092618772) (lf 10537246853)) (node (lf 35737416605737) (lf 7896071233846752313360) (lf 35737416605737) (lf 35737416605737)) (node (lf 136354476007636) (lf 7822284272944942678060) (lf 136354476007636) (lf 136354476007636)) (node (lf 66528440393833) (lf 1062957277017636932) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 12282159239) (lf 107214597963800) (lf 8560181056392919564330) (lf 12282159239)) (node (lf 516155) (lf 954865381221548056) (lf 516155) (lf 516155)) (node (lf 1843297) (lf 9298239977124063477814) (lf 1843297) (lf 1843297)) (node (lf 2105595) (lf 765686707470549000) (lf 2105595) (lf 2105595))) (node (node (lf 1269903) (lf 878307492130979886) (lf 107759924707378) (lf 1269903)) (node (lf 13624713357) (lf 8855220867485170778140) (lf 13624713357) (lf 13624713357)) (node (lf 7047258153) (lf 860264503768612872) (lf 7047258153) (lf 7047258153)) (node (lf 3473689) (lf 909804095509004300) (lf 3473689) (lf 3473689)))) (node (node (node (lf 13745036271623) (lf 3490127) (lf 909820588183601172) (lf 13745036271623)) (node (lf 102815948431499) (lf 8043483056850111528976) (lf 8707836089169320017990) (lf 102815948431499)) (node (lf 120960574963908) (lf 8855301938875533361192) (lf 120960574963908) (lf 120960574963908)) (node (lf 13577380161132323209264) (lf 1044940128319766570) (lf 13577380161132323209264) (lf 13577380161132323209264))) (node (node (lf 13892706443) (lf 3375485) (lf 1062977062656868372) (lf 13892706443)) (node (lf 1499191) (lf 9150666003643397701648) (lf 1499191) (lf 1499191)) (node (lf 138003407855819) (lf 9150548925446248644652) (lf 138003407855819) (lf 138003407855819)) (node (lf 1153058410315186392) (lf 1004423677276291154) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 6107144219) (lf 878307490923020316) (lf 111055640952880) (lf 6107144219)) (node (lf 581699) (lf 1008922871206674456) (lf 581699) (lf 581699)) (node (lf 106994141370981130044981282) (lf 8855365002464456196160) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 8658067577) (lf 882780298319118344) (lf 8658067577) (lf 8658067577))) (node (node (lf 6509830169) (lf 1135014320695902262) (lf 972885277557686332) (lf 6509830169)) (node (lf 12322848423038629232654) (lf 7822284264148849655836) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 1117024664621465768) (lf 891817738707189768) (lf 1117024664621465768) (lf 1117024664621465768)) (node (lf 3211559) (lf 8707628891700623392780) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1006739467) (lf 3473755) (lf 107756703334420) (lf 1006739467)) (node (lf 59927477755949) (lf 9150341744470226436112) (lf 8117540285406610391122) (lf 59927477755949)) (node (lf 8191327264458147414166) (lf 9298140890235679752232) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 7718199347) (lf 127556167467058) (lf 7718199347) (lf 7718199347))) (node (node (lf 10805715081) (lf 107214061027363) (lf 7748515307749944885286) (lf 10805715081)) (node (lf 16711688361) (lf 864783491727163416) (lf 16711688361) (lf 16711688361)) (node (lf 68725987057749) (lf 7600923345159537033262) (lf 68725987057749) (lf 68725987057749)) (node (lf 16846315707) (lf 127556167565416) (lf 16846315707) (lf 16846315707))) (node (node (lf 33537051025429) (lf 878307491728326696) (lf 990900775847247920) (lf 33537051025429)) (node (lf 47834057990151) (lf 1135039055815114776) (lf 47834057990151) (lf 47834057990151)) (node (lf 7852630117) (lf 9298167925027583557696) (lf 7852630117) (lf 7852630117)) (node (lf 17249018049) (lf 7969876220142187741192) (lf 17249018049) (lf 17249018049))) (node (node (lf 1876137) (lf 1080971125838446656) (lf 990907372917112892) (lf 1876137)) (node (lf 1974417) (lf 9298122869240100470812) (lf 1974417) (lf 1974417)) (node (lf 1941613) (lf 882810539720867852) (lf 1941613) (lf 1941613)) (node (lf 3244337) (lf 1044912086343630860) (lf 3244337) (lf 3244337)))))) (node (node (node (node (node (lf 155659) (lf 3227955) (lf 909804095509331980) (lf 155659)) (node (lf 1368103) (lf 981897981551394894) (lf 1044953867785797692) (lf 1368103)) (node (lf 63228026200147) (lf 8855446047466539712540) (lf 63228026200147) (lf 63228026200147)) (node (lf 110016824881924623630630956) (lf 1004423672578670604) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 5033385995) (lf 3318163) (lf 120952453480468) (lf 5033385995)) (node (lf 15906218155) (lf 7084324422609508073488) (lf 990907374527807570) (lf 15906218155)) (node (lf 53332287348821) (lf 9298239969427482083368) (lf 53332287348821) (lf 53332287348821)) (node (lf 66528306159701) (lf 122608700391484) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 3422724115) (lf 123158389325859) (lf 945847188998209574) (lf 3422724115)) (node (lf 67624059232299) (lf 1080956277062172696) (lf 67624059232299) (lf 67624059232299)) (node (lf 12839492374438441811996) (lf 8855301942174068244526) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 2072701) (lf 630578717843881992) (lf 2072701) (lf 2072701))) (node (node (lf 51131384569869) (lf 963877533915988008) (lf 111058459639856) (lf 51131384569869)) (node (lf 1035945575395639430) (lf 6862945485923151052828) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15638241477) (lf 8855446074954330406990) (lf 15638241477) (lf 15638241477)) (node (lf 3162371) (lf 7453376393276635529224) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1409359877) (lf 3326269) (lf 8117459182130410602508) (lf 1409359877)) (node (lf 1035927981128999046) (lf 1008926176385433690) (lf 8117477227315245695044) (lf 1035927981128999046)) (node (lf 48933972369477) (lf 9150359772062875484200) (lf 48933972369477) (lf 48933972369477)) (node (lf 9298240007368016167084) (lf 127558314950676) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 9887652990688889487364) (lf 3195245) (lf 990899676335603732) (lf 9887652990688889487364)) (node (lf 1071961176664227982) (lf 9297942718657935556624) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 6510288921) (lf 8264961094718503436332) (lf 6510288921) (lf 6510288921)) (node (lf 16712130803) (lf 12818743356) (lf 16712130803) (lf 16712130803))) (node (node (lf 10182981046450943836164) (lf 954870333050617872) (lf 972870983906459690) (lf 10182981046450943836164)) (node (lf 68723570860077) (lf 954858784151683096) (lf 68723570860077) (lf 68723570860077)) (node (lf 16980353181) (lf 8043645207327418089526) (lf 16980353181) (lf 16980353181)) (node (lf 140754468946156) (lf 909801896485748744) (lf 140754468946156) (lf 140754468946156))) (node (node (lf 221199) (lf 1008900880973791267) (lf 108856349261874) (lf 221199)) (node (lf 1663051) (lf 8043555121041219354652) (lf 1663051) (lf 1663051)) (node (lf 16577781959) (lf 9298239994716249522262) (lf 16577781959) (lf 16577781959)) (node (lf 3440913) (lf 972852294088065032) (lf 3440913) (lf 3440913)))) (node (node (node (lf 9597689991) (lf 3424585) (lf 91262686642196) (lf 9597689991)) (node (lf 1908905) (lf 963849490866044944) (lf 8707908145663846449220) (lf 1908905)) (node (lf 51132995510293) (lf 8855256902879259574312) (lf 51132995510293) (lf 51132995510293)) (node (lf 16040911055) (lf 1004423674323501094) (lf 16040911055) (lf 16040911055))) (node (node (lf 3154255887) (lf 3309941) (lf 972892974139195412) (lf 3154255887)) (node (lf 62125695672337) (lf 9298023783451228373008) (lf 62125695672337) (lf 62125695672337)) (node (lf 67626072694859) (lf 9298023798844391161900) (lf 67626072694859) (lf 67626072694859)) (node (lf 13872528070710259515480) (lf 1004418178912763974) (lf 13872528070710259515480) (lf 13872528070710259515480))) (node (node (lf 48929945346069) (lf 117660831105048) (lf 8707854088174666743850) (lf 48929945346069)) (node (lf 1564855) (lf 963875879145439256) (lf 1564855) (lf 1564855)) (node (lf 12987084341976450662432) (lf 9150449853951027707962) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 2056439) (lf 8707628889501600137224) (lf 2056439) (lf 2056439))) (node (node (lf 1826967) (lf 1116999921649516590) (lf 1062968266563715122) (lf 1826967)) (node (lf 1613965) (lf 7822239228152575868956) (lf 1613965) (lf 1613965)) (node (lf 108807751488355205487820840) (lf 1004393985495842824) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3391773) (lf 76973598736396) (lf 3391773) (lf 3391773)))) (node (node (node (lf 2751602697) (lf 3342675) (lf 3355836436) (lf 2751602697)) (node (lf 1053937981860438154) (lf 6346436645261274316816) (lf 8707908146763358076998) (lf 1053937981860438154)) (node (lf 47834326425623) (lf 7896161319033439420456) (lf 47834326425623) (lf 47834326425623)) (node (lf 16175177961) (lf 118760074313776) (lf 16175177961) (lf 16175177961))) (node (node (lf 1187857) (lf 3539325) (lf 972868784883105830) (lf 1187857)) (node (lf 16577388711) (lf 864776894657298456) (lf 16577388711) (lf 16577388711)) (node (lf 8191345281055680184474) (lf 9150593961442522431532) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 8389615675) (lf 1044957723592818776) (lf 8389615675) (lf 8389615675))) (node (node (lf 10537361555) (lf 981891931620196380) (lf 129749620326448) (lf 10537361555)) (node (lf 1663171) (lf 1080981565829988376) (lf 1663171) (lf 1663171)) (node (lf 1925351) (lf 9150539929242110165056) (lf 1925351) (lf 1925351)) (node (lf 8658034785) (lf 882780298319200264) (lf 8658034785) (lf 8658034785))) (node (node (lf 12953329821) (lf 1008913531397734458) (lf 909835981346619452) (lf 12953329821)) (node (lf 16040714439) (lf 9150449837458353291292) (lf 16040714439) (lf 16040714439)) (node (lf 7449960523) (lf 1004421473286946824) (lf 7449960523) (lf 7449960523)) (node (lf 3522857) (lf 945832893065068556) (lf 3522857) (lf 3522857))))) (node (node (node (node (lf 1138821) (lf 3359031) (lf 1044912086343712780) (lf 1138821)) (node (lf 56628540203047) (lf 1135020368882270286) (lf 1062970465587003452) (lf 56628540203047)) (node (lf 120410953392339) (lf 9298239962830412316700) (lf 120410953392339) (lf 120410953392339)) (node (lf 13429788193594314358828) (lf 12818186260) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 11476787339) (lf 3473761) (lf 107756703416340) (lf 11476787339)) (node (lf 1433647) (lf 8264916043329066860560) (lf 8707854113463434182744) (lf 1433647)) (node (lf 66526963769431) (lf 7084333445201925619756) (lf 66526963769431) (lf 66526963769431)) (node (lf 13724936103172250681444) (lf 122609103093820) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 5570453523) (lf 878287698908119056) (lf 8560280133385698639910) (lf 5570453523)) (node (lf 94905178124558541550665754) (lf 819749693805658136) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 14832853205) (lf 8265069182209072152622) (lf 14832853205) (lf 14832853205)) (node (lf 70926889558125) (lf 7305541231908302716936) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 85837127663780156267462668) (lf 1080956277062393896) (lf 115456506216496) (lf 85837127663780156267462668)) (node (lf 4765294601) (lf 8043537106642709839900) (lf 4765294601) (lf 4765294601)) (node (lf 1892455) (lf 8265123246295321624660) (lf 1892455) (lf 1892455)) (node (lf 3260675) (lf 8560181037701221892104) (lf 3260675) (lf 3260675)))) (node (node (node (lf 4630683653) (lf 3440961) (lf 8707773006888699510796) (lf 4630683653)) (node (lf 57727649128487) (lf 1080987068958376032) (lf 7969939303522319876164) (lf 57727649128487)) (node (lf 64327672045651) (lf 7084333443002902364200) (lf 64327672045651) (lf 64327672045651)) (node (lf 7584210991) (lf 14966226964) (lf 7584210991) (lf 7584210991))) (node (node (lf 9731940491) (lf 3342701) (lf 909835981346619412) (lf 9731940491)) (node (lf 62125695688749) (lf 7084387473004291375120) (lf 62125695688749) (lf 62125695688749)) (node (lf 136903762043093) (lf 7084387488397454164012) (lf 136903762043093) (lf 136903762043093)) (node (lf 16577880279) (lf 1004413780731969604) (lf 16577880279) (lf 16577880279))) (node (node (lf 3691192343) (lf 1080971122617221136) (lf 93466273480746) (lf 3691192343)) (node (lf 68723839311901) (lf 1116988373152940056) (lf 68723839311901) (lf 68723839311901)) (node (lf 778331) (lf 9298023804341949300790) (lf 778331) (lf 778331)) (node (lf 140754468831452) (lf 1044909887320129544) (lf 140754468831452) (lf 140754468831452))) (node (node (lf 86441664369572614215221262) (lf 1080958476085649452) (lf 129749620326450) (lf 86441664369572614215221262)) (node (lf 12175328519691862294538) (lf 9297933718055750565916) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 1908841) (lf 9298239996915272777818) (lf 1908841) (lf 1908841)) (node (lf 3178773) (lf 8707908112678497615880) (lf 3178773) (lf 3178773)))) (node (node (node (lf 11208351879) (lf 3244363) (lf 945847186716147732) (lf 11208351879)) (node (lf 32438747504683) (lf 6198808649475800924176) (lf 8117477228414757322822) (lf 32438747504683)) (node (lf 121510599237843) (lf 8264979106917989695528) (lf 121510599237843) (lf 121510599237843)) (node (lf 1974385) (lf 1062972118746890278) (lf 1974385) (lf 1974385))) (node (node (lf 5301723143) (lf 3424633) (lf 990910671452045332) (lf 5301723143)) (node (lf 62126769446929) (lf 9298113855443775946768) (lf 62126769446929) (lf 62126769446929)) (node (lf 104576584825608357357961242) (lf 9298086849239174463532) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 136905775456473) (lf 1044957722384859206) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 10330573015638421454868) (lf 136352529055768) (lf 4026941488) (lf 10330573015638421454868)) (node (lf 11806208975238779502624) (lf 1116998268757737496) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 9445746397716005191840) (lf 9150593969139103825978) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 2023663) (lf 891787497708060680) (lf 2023663) (lf 2023663))) (node (node (lf 1318945) (lf 927848737836482614) (lf 120954064437298) (lf 1318945)) (node (lf 14832672909) (lf 7084387479601361141788) (lf 14832672909) (lf 14832672909)) (node (lf 132506789388457) (lf 122604673695752) (lf 132506789388457) (lf 132506789388457)) (node (lf 3359007) (lf 8707610877302113878028) (lf 3359007) (lf 3359007)))) (node (node (node (lf 756683911430455428) (lf 3424599) (lf 115454224236564) (lf 756683911430455428)) (node (lf 33538393350187) (lf 7084306408210998558736) (lf 8560262138778398425162) (lf 33538393350187)) (node (lf 119311441748167) (lf 9298113868637915480104) (lf 119311441748167) (lf 119311441748167)) (node (lf 1990771) (lf 14965768242) (lf 1990771) (lf 1990771))) (node (node (lf 10035244966473436872716) (lf 3441023) (lf 891803990382575654) (lf 10035244966473436872716)) (node (lf 2039991) (lf 1008892084880637976) (lf 2039991) (lf 2039991)) (node (lf 1810525) (lf 9298276000423524368428) (lf 1810525) (lf 1810525)) (node (lf 8255266875) (lf 118760074543192) (lf 8255266875) (lf 8255266875))) (node (node (lf 12550627475) (lf 1135014318951071772) (lf 945863679390810160) (lf 12550627475)) (node (lf 11953940565910645915652) (lf 1080983764853276696) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1925315) (lf 9298122889031309770816) (lf 1925315) (lf 1925315)) (node (lf 8657838145) (lf 972852292208787464) (lf 8657838145) (lf 8657838145))) (node (node (lf 15101075617) (lf 927848738507571264) (lf 1062958370958917692) (lf 15101075617)) (node (lf 1974479) (lf 7896161312436369653788) (lf 1974479) (lf 1974479)) (node (lf 15906726059) (lf 1062972116733624328) (lf 15906726059) (lf 15906726059)) (node (lf 3391789) (lf 1062926485121531916) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 1204359) (lf 3522871) (lf 7453367388276404027404) (lf 1204359)) (node (lf 96218610196615) (lf 1080980471888609364) (lf 129750157590588) (lf 96218610196615)) (node (lf 133605361377491) (lf 6862963506918730334248) (lf 133605361377491) (lf 133605361377491)) (node (lf 15906726061) (lf 122608700391444) (lf 15906726061) (lf 15906726061))) (node (node (lf 1155085) (lf 3162467) (lf 120952453562388) (lf 1155085)) (node (lf 91277957943850287122169870) (lf 6715398548333900709904) (lf 1062968267100749912) (lf 91277957943850287122169870)) (node (lf 66526426882073) (lf 8264925065921484406828) (lf 66526426882073) (lf 66526426882073)) (node (lf 13724936103172250566740) (lf 120952655151164) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 15944596496403) (lf 878296495001272336) (lf 93462515286058) (lf 15944596496403)) (node (lf 104466155389082) (lf 954857684640038936) (lf 104466155389082) (lf 104466155389082)) (node (lf 15101305045) (lf 8855446057362144362542) (lf 15101305045) (lf 15101305045)) (node (lf 68726792364093) (lf 8707493781512778776584) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 120957017759898) (lf 878297596391964716) (lf 118755041148976) (lf 120957017759898)) (node (lf 7047159877) (lf 9297915703657241051164) (lf 7047159877) (lf 7047159877)) (node (lf 7449927719) (lf 9298167936022699835476) (lf 7449927719) (lf 7449927719)) (node (lf 3326211) (lf 8560199052099731406856) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1155205) (lf 3547567) (lf 8707836057283482812428) (lf 1155205)) (node (lf 1333122667058085896) (lf 1135039060579942512) (lf 945863681672626244) (lf 1333122667058085896)) (node (lf 64327135158293) (lf 8855220874082240544808) (lf 64327135158293) (lf 64327135158293)) (node (lf 7449927727) (lf 105014501015590) (lf 7449927727) (lf 7449927727))) (node (node (lf 10537279629) (lf 3441009) (lf 1044943972181000212) (lf 10537279629)) (node (lf 35737416622097) (lf 9297996761853464100880) (lf 35737416622097) (lf 35737416622097)) (node (lf 1117015867454570708) (lf 8855274919476792344620) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 16577650871) (lf 1004423676336767044) (lf 16577650871) (lf 16577650871))) (node (node (lf 5838921751) (lf 107213658325016) (lf 8560172049193664806954) (lf 5838921751)) (node (lf 11658900736126696652828) (lf 1080963973643681816) (lf 11658900736126696652828) (lf 11658900736126696652828)) (node (lf 1827035) (lf 8855446061760190873654) (lf 1827035) (lf 1827035)) (node (lf 1007727) (lf 8707610875103090622472) (lf 1007727) (lf 1007727))) (node (node (lf 1564833) (lf 1135001672419401772) (lf 990899676335603762) (lf 1564833)) (node (lf 1810635) (lf 7822203199355556839452) (lf 1810635) (lf 1810635)) (node (lf 66528037642341) (lf 9298276037806919712880) (lf 66528037642341) (lf 66528037642341)) (node (lf 3326229) (lf 76969169551372) (lf 3326229) (lf 3326229)))) (node (node (node (lf 13356032135) (lf 3359055) (lf 93461709930516) (lf 13356032135)) (node (lf 102816082665643) (lf 6862891436130552741904) (lf 8560235114981610897478) (lf 102816082665643)) (node (lf 990910679573217476) (lf 7822284270745919422504) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 13577380161132323242088) (lf 882810541734133802) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 11745239183) (lf 3539321) (lf 1044956066809085972) (lf 11745239183)) (node (lf 91882494649641645491159056) (lf 8855419019271705673744) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 138003542139091) (lf 9150539918246993887276) (lf 138003542139091) (lf 138003542139091)) (node (lf 17249018089) (lf 1004421477716131914) (lf 17249018089) (lf 17249018089))) (node (node (lf 1269787) (lf 878297595318222876) (lf 129749620244528) (lf 1269787)) (node (lf 140750441922720) (lf 1135020364117164056) (lf 140750441922720) (lf 140750441922720)) (node (lf 876647) (lf 9298276008120105762874) (lf 876647) (lf 876647)) (node (lf 1958079) (lf 1062924286098276360) (lf 1958079) (lf 1958079))) (node (node (lf 6509830173) (lf 1008913531129298998) (lf 891820483057057852) (lf 6509830173)) (node (lf 61028197556295) (lf 8855274910680699322396) (lf 61028197556295) (lf 61028197556295)) (node (lf 9150666052579048063144) (lf 122604673794056) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3490079) (lf 7231889365801174908940) (lf 3490079) (lf 3490079)))) (node (node (node (lf 92368641532038) (lf 3359067) (lf 129749620228116) (lf 92368641532038)) (node (lf 59927477723179) (lf 8043537100045640073232) (lf 990902976481296458) (lf 59927477723179)) (node (lf 119311441649815) (lf 9298122875837170237480) (lf 119311441649815) (lf 119311441649815)) (node (lf 7852679219) (lf 118760074313778) (lf 7852679219) (lf 7852679219))) (node (node (lf 9731956873) (lf 107212047671312) (lf 1044926379994873894) (lf 9731956873)) (node (lf 1581225) (lf 774711497837576216) (lf 1581225) (lf 1581225)) (node (lf 68725718605909) (lf 8264979110216524578862) (lf 68725718605909) (lf 68725718605909)) (node (lf 16980599003) (lf 120954064437311) (lf 16980599003) (lf 16980599003))) (node (node (lf 14698373275) (lf 878297596123529256) (lf 1062957271447273520) (lf 14698373275)) (node (lf 5839118407) (lf 1117015860944044056) (lf 5839118407) (lf 5839118407)) (node (lf 7315726437) (lf 9298140903429819285568) (lf 7315726437) (lf 7315726437)) (node (lf 17249050817) (lf 74774575808520) (lf 17249050817) (lf 17249050817))) (node (node (lf 417827) (lf 1008913531800387648) (lf 1044946171204288572) (lf 417827)) (node (lf 16174932113) (lf 9298113862040845713436) (lf 16174932113) (lf 16174932113)) (node (lf 16846250155) (lf 1004393985764278284) (lf 16846250155) (lf 16846250155)) (node (lf 3522863) (lf 945832893065084940) (lf 3522863) (lf 3522863))))) (node (node (node (node (lf 1597587) (lf 3506491) (lf 8560172032700990390284) (lf 1597587)) (node (lf 127005875298439) (lf 1008923977362178134) (lf 8117459212916736180292) (lf 127005875298439)) (node (lf 8929206032956583854226) (lf 7895981175048344272936) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 139104396091565) (lf 118760074313748) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 24740152582149) (lf 3342691) (lf 891820483057057812) (lf 24740152582149)) (node (lf 131403384938639) (lf 8043564121643404345360) (lf 1062977063193772136) (lf 131403384938639)) (node (lf 8120901717) (lf 6863008545114027376684) (lf 8120901717) (lf 8120901717)) (node (lf 8121147479) (lf 129749620351036) (lf 8121147479) (lf 8121147479))) (node (node (lf 46730922074117) (lf 837748700024881168) (lf 882798990016790570) (lf 46730922074117)) (node (lf 35738222026797) (lf 1080958476085461016) (lf 35738222026797) (lf 35738222026797)) (node (lf 15101304989) (lf 9298239972726016966702) (lf 15101304989) (lf 15101304989)) (node (lf 114852675792886373586534460) (lf 74770146295816) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 270363) (lf 927848737165393964) (lf 1062977062656868400) (lf 270363)) (node (lf 1477237858288320580) (lf 7084324429206577840156) (lf 1477237858288320580) (lf 1477237858288320580)) (node (lf 15638257863) (lf 8855446079352376918102) (lf 15638257863) (lf 15638257863)) (node (lf 3293453) (lf 945830696323792904) (lf 3293453) (lf 3293453)))) (node (node (node (lf 2617319431) (lf 3260741) (lf 990868891620835340) (lf 2617319431)) (node (lf 11342766217) (lf 774698303697911824) (lf 972885279436898372) (lf 11342766217)) (node (lf 64327403610181) (lf 7084369471799921393704) (lf 64327403610181) (lf 64327403610181)) (node (lf 16175194319) (lf 1004411579695415334) (lf 16175194319) (lf 16175194319))) (node (node (lf 11611119757) (lf 3539313) (lf 990902974870536212) (lf 11611119757)) (node (lf 26941055115281) (lf 8043645186436697161744) (lf 26941055115281) (lf 26941055115281)) (node (lf 1794139) (lf 7896071249239915102252) (lf 1794139) (lf 1794139)) (node (lf 70926621122665) (lf 1062972120760156228) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 14429642887) (lf 107214866432024) (lf 7969903260431649685546) (lf 14429642887)) (node (lf 516151) (lf 1080966172666970136) (lf 516151) (lf 516151)) (node (lf 12987084341976450695256) (lf 7600923351756606799930) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 2105591) (lf 7231889363602151653384) (lf 2105591) (lf 2105591))) (node (node (lf 1564827) (lf 927848737299611694) (lf 108859436351538) (lf 1564827)) (node (lf 15906611403) (lf 9150368772665060474908) (lf 15906611403) (lf 15906611403)) (node (lf 8121098345) (lf 1004379691844468744) (lf 8121098345) (lf 8121098345)) (node (lf 3490073) (lf 972854491231715340) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1677795335) (lf 3539279) (lf 990885382684229652) (lf 1677795335)) (node (lf 129205167038635) (lf 8264843985735028801552) (lf 972886378948526150) (lf 129205167038635)) (node (lf 120960776315076) (lf 9150449844055423057960) (lf 120960776315076) (lf 120960776315076)) (node (lf 13577380161132188991536) (lf 1044957720505810986) (lf 13577380161132188991536) (lf 13577380161132188991536))) (node (node (lf 11745222791) (lf 3391869) (lf 127551134302228) (lf 11745222791)) (node (lf 65424633258023) (lf 9298239956233342550032) (lf 65424633258023) (lf 65424633258023)) (node (lf 120410684874907) (lf 8265123224305089069100) (lf 120410684874907) (lf 120410684874907)) (node (lf 2056315) (lf 1044957723190165586) (lf 2056315) (lf 2056315))) (node (node (lf 3959644171) (lf 927848736091652124) (lf 115454224334896) (lf 3959644171)) (node (lf 614467) (lf 1080980466318344216) (lf 614467) (lf 614467)) (node (lf 1892581) (lf 9298086860234290741312) (lf 1892581) (lf 1892581)) (node (lf 8658067569) (lf 972852292208705544) (lf 8658067569) (lf 8658067569))) (node (node (lf 4362346513) (lf 878307492936286266) (lf 990899676335603772) (lf 4362346513)) (node (lf 12322920488879339945998) (lf 7896071240443822080028) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 1117024664621449384) (lf 1004411577682149384) (lf 1117024664621449384) (lf 1117024664621449384)) (node (lf 3227943) (lf 76969840869388) (lf 3227943) (lf 3227943)))) (node (node (node (lf 2885787659) (lf 3490139) (lf 108856349179924) (lf 2885787659)) (node (lf 59926672416781) (lf 9297915697060171284496) (lf 8560262143176444936274) (lf 59926672416781)) (node (lf 9076798002144061571222) (lf 8855446054063609479208) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16577880275) (lf 127558314950706) (lf 16577880275) (lf 16577880275))) (node (node (lf 720655664502898824) (lf 107214597963811) (lf 7969876236634862157862) (lf 720655664502898824)) (node (lf 136352328237224) (lf 927833887449874456) (lf 136352328237224) (lf 136352328237224)) (node (lf 53332555767837) (lf 7822284274044454305838) (lf 53332555767837) (lf 53332555767837)) (node (lf 16846250203) (lf 127558315049064) (lf 16846250203) (lf 16846250203))) (node (node (lf 51129237069845) (lf 927848736896958504) (lf 1044943972181000240) (lf 51129237069845)) (node (lf 56630687883271) (lf 1135043453861691416) (lf 56630687883271) (lf 56630687883271)) (node (lf 7315693637) (lf 9150666030031676768320) (lf 7315693637) (lf 7315693637)) (node (lf 17248952545) (lf 8117450172732132589576) (lf 17248952545) (lf 17248952545))) (node (node (lf 1417349) (lf 1116999922857476160) (lf 1044950569250865212) (lf 1417349)) (node (lf 16175079569) (lf 8265123215508996046876) (lf 16175079569) (lf 16175079569)) (node (lf 68727060930667) (lf 1004410478438940684) (lf 68727060930667) (lf 68727060930667)) (node (lf 3309873) (lf 1062926485121548300) (lf 3309873) (lf 3309873)))))) (node (node (node (node (node (lf 286739) (lf 3277107) (lf 945832893065166860) (lf 286739)) (node (lf 30239724216359) (lf 1008919579315667022) (lf 1062968266563715132) (lf 30239724216359)) (node (lf 63228026183699) (lf 9150593952646429409308) (lf 63228026183699) (lf 63228026183699)) (node (lf 13429734148749317144620) (lf 1044940126306500620) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 5033517067) (lf 3375457) (lf 127550328553492) (lf 5033517067)) (node (lf 130303739125901) (lf 7600833256674315042832) (lf 1044950570056351826) (lf 130303739125901)) (node (lf 5973401685) (lf 9298275998224501112872) (lf 5973401685) (lf 5973401685)) (node (lf 68727597867109) (lf 122608834625596) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 5570207763) (lf 131954482479139) (lf 8117540261217354580006) (lf 5570207763)) (node (lf 67624059232283) (lf 1116985074618007576) (lf 67624059232283) (lf 67624059232283)) (node (lf 15101305051) (lf 9150449847353957941294) (lf 15101305051) (lf 15101305051)) (node (lf 68727732084845) (lf 630578717978099720) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 85837127537679366701088780) (lf 981891932425502760) (lf 972892974139195440) (lf 85837127537679366701088780)) (node (lf 8486466157489704943750) (lf 7084306414808068325404) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1908965) (lf 9298167932724164952142) (lf 1908965) (lf 1908965)) (node (lf 3195139) (lf 7748524298456525225992) (lf 3195139) (lf 3195139)))) (node (node (node (lf 4630585349) (lf 3350935) (lf 8560181039900245147660) (lf 4630585349)) (node (lf 1035927981531652230) (lf 1080983770423492698) (lf 8560199085085080240196) (lf 1035927981531652230)) (node (lf 64327403610195) (lf 9297933724652820332584) (lf 64327403610195) (lf 64327403610195)) (node (lf 1957999) (lf 129755190755348) (lf 1957999) (lf 1957999))) (node (node (lf 9887652997286160605194) (lf 3244397) (lf 1044942872669356052) (lf 9887652997286160605194)) (node (lf 26941189365801) (lf 6863008529720864587792) (lf 26941189365801) (lf 26941189365801)) (node (lf 66526963769369) (lf 8855256905078282829868) (lf 66526963769369) (lf 66526963769369)) (node (lf 16712130791) (lf 14966227004) (lf 16712130791) (lf 16712130791))) (node (node (lf 10182981046451145187332) (lf 963877532305375248) (lf 990885382684377130) (lf 10182981046451145187332)) (node (lf 68723570860061) (lf 963865983540641816) (lf 68723570860061) (lf 68723570860061)) (node (lf 9298167940976811344028) (lf 8265006136212335362102) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 140754468946140) (lf 945830694041583624) (lf 140754468946140) (lf 140754468946140))) (node (node (lf 188431) (lf 1008900880973979692) (lf 118753161871410) (lf 188431)) (node (lf 58829979639883) (lf 8264916049926136627228) (lf 58829979639883) (lf 58829979639883)) (node (lf 16577781927) (lf 8855446081551400173658) (lf 16577781927) (lf 16577781927)) (node (lf 3457297) (lf 8560280116893024223240) (lf 3457297) (lf 3457297)))) (node (node (node (lf 10134560903) (lf 3457353) (lf 91262820859924) (lf 10134560903)) (node (lf 15637749897) (lf 1008885487810838544) (lf 1044942873474957380) (lf 15637749897)) (node (lf 64327672045589) (lf 9297978760649094119464) (lf 64327672045589) (lf 64327672045589)) (node (lf 16040911023) (lf 1044940128051331110) (lf 16040911023) (lf 16040911023))) (node (node (lf 5301739535) (lf 3342709) (lf 990907372917112852) (lf 5301739535)) (node (lf 35737416572945) (lf 8855364976076177129488) (lf 35737416572945) (lf 35737416572945)) (node (lf 50033349713947) (lf 8265069181109560524844) (lf 50033349713947) (lf 50033349713947)) (node (lf 13872496543863466164312) (lf 1004421477447696454) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 18143619751945) (lf 119859854393368) (lf 990885384295252010) (lf 18143619751945)) (node (lf 1564847) (lf 981890277923356696) (lf 1564847) (lf 1564847)) (node (lf 15101305049) (lf 9298023806540972556346) (lf 15101305049) (lf 15101305049)) (node (lf 2056431) (lf 74770146525192) (lf 2056431) (lf 2056431))) (node (node (lf 1564815) (lf 1135014320159031342) (lf 118755041148978) (lf 1564815)) (node (lf 1941725) (lf 8264961085922410414108) (lf 1941725) (lf 1941725)) (node (lf 136905372803303) (lf 860280996443275272) (lf 136905372803303) (lf 136905372803303)) (node (lf 3473693) (lf 747674507984289804) (lf 3473693) (lf 3473693)))) (node (node (node (lf 2751668233) (lf 3424597) (lf 4026925076) (lf 2751668233)) (node (lf 1053944578930204810) (lf 6420223621556246741008) (lf 1044943972986585158) (lf 1053944578930204810)) (node (lf 65426780905495) (lf 8265096200508301541416) (lf 65426780905495) (lf 65426780905495)) (node (lf 17248952557) (lf 122610311200816) (lf 17248952557) (lf 17248952557))) (node (node (lf 26939175854093) (lf 3359103) (lf 91267250126886) (lf 26939175854093)) (node (lf 1107989974220062870) (lf 954848888546885656) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 9224371956933029675162) (lf 9298167914032467279916) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8255332443) (lf 1062968272133914712) (lf 8255332443) (lf 8255332443))) (node (node (lf 10537361547) (lf 1008913529384468508) (lf 7785119792) (lf 10537361547)) (node (lf 1728707) (lf 1117010363385823256) (lf 1728707) (lf 1728707)) (node (lf 1990887) (lf 9298113881832055013440) (lf 1990887) (lf 1990887)) (node (lf 8658034753) (lf 891787497708158984) (lf 8658034753) (lf 8658034753))) (node (node (lf 15100813469) (lf 1080971125435793466) (lf 972886377069330492) (lf 15100813469)) (node (lf 13893165199) (lf 9298023790048298139676) (lf 13893165199) (lf 13893165199)) (node (lf 7181262891) (lf 1004423672310235144) (lf 7181262891) (lf 7181262891)) (node (lf 3162411) (lf 972854491231944716) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 1204357) (lf 3408183) (lf 1062926485121630220) (lf 1204357)) (node (lf 56628540137479) (lf 963886881576763476) (lf 120954064437308) (lf 56628540137479)) (node (lf 133605092925651) (lf 9298275991627431346204) (lf 133605092925651) (lf 133605092925651)) (node (lf 139104396091627) (lf 14965669908) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 11476885643) (lf 3490145) (lf 108856349261844) (lf 11476885643)) (node (lf 26941189349415) (lf 8855211853688846254096) (lf 990910673062690904) (lf 26941189349415)) (node (lf 53332287348761) (lf 7600842279266732589100) (lf 53332287348761) (lf 53332287348761)) (node (lf 13724936103172250681428) (lf 122609640030268) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 14161207443) (lf 756683904920084496) (lf 8707854085975643488294) (lf 14161207443)) (node (lf 94905178124558541550600218) (lf 837764092583575576) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 121510733455517) (lf 8855392014166615818286) (lf 121510733455517) (lf 121510733455517)) (node (lf 68727329366109) (lf 7969624018563054534664) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 85837127663781805736230924) (lf 1080971124227833896) (lf 990910671452045360) (lf 85837127663781805736230924)) (node (lf 7047159879) (lf 8264898035527627112476) (lf 7047159879) (lf 7047159879)) (node (lf 7449944167) (lf 9298140914424935563348) (lf 7449944167) (lf 7449944167)) (node (lf 3285391) (lf 8707754990291166740488) (lf 3285391) (lf 3285391)))) (node (node (node (lf 9463472261) (lf 3473729) (lf 8707809035685718540300) (lf 9463472261)) (node (lf 57727112241161) (lf 1117015865977405536) (lf 8117513256112264724548) (lf 57727112241161)) (node (lf 51132995624981) (lf 7600842277067709333544) (lf 51132995624981) (lf 51132995624981)) (node (lf 7449960527) (lf 860280998456541222) (lf 7449960527) (lf 7449960527))) (node (node (lf 11610988683) (lf 3285391) (lf 945864778902454292) (lf 11610988683)) (node (lf 35737416622121) (lf 7600896307069098344464) (lf 35737416622121) (lf 35737416622121)) (node (lf 136904298930391) (lf 7600896322462261133356) (lf 136904298930391) (lf 136904298930391)) (node (lf 16577880247) (lf 1004418178778546244) (lf 16577880247) (lf 16577880247))) (node (node (lf 5838675991) (lf 1116999919636250640) (lf 7305793452179133595690) (lf 5838675991)) (node (lf 68723570745373) (lf 1135002771930857496) (lf 68723570745373) (lf 68723570745373)) (node (lf 778327) (lf 8855392018564662329398) (lf 778327) (lf 778327)) (node (lf 1056887) (lf 1062924286098046984) (lf 1056887) (lf 1056887))) (node (node (lf 1319067) (lf 1080971124496269356) (lf 7785119794) (lf 1319067)) (node (lf 14698537163) (lf 6862972507520915324956) (lf 14698537163) (lf 14698537163)) (node (lf 66528037642343) (lf 9150666047623862812768) (lf 66528037642343) (lf 66528037642343)) (node (lf 3227925) (lf 1044909888126124040) (lf 3227925) (lf 3227925)))) (node (node (node (lf 13355835527) (lf 3260747) (lf 972868784883023892) (lf 13355835527)) (node (lf 90067113590792198824411146) (lf 6346382602065745772560) (lf 8560199086184591867974) (lf 90067113590792198824411146)) (node (lf 119311307530437) (lf 8855274917277769089064) (lf 119311307530437) (lf 119311307530437)) (node (lf 62129856946281) (lf 105014501474342) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 5301985295) (lf 3449251) (lf 1044953867785797652) (lf 5301985295)) (node (lf 91880723694654925561987088) (lf 8265105194513416765456) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 104576584825608357357895706) (lf 8043735273822407524396) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16712130793) (lf 1062972120894373958) (lf 16712130793) (lf 16712130793))) (node (node (lf 10330573011789929414664) (lf 138551552344088) (lf 107756703334448) (lf 10330573011789929414664)) (node (lf 11806492703664705601568) (lf 1135012667535654936) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 843877) (lf 9298167921729048674362) (lf 843877) (lf 843877)) (node (lf 2023647) (lf 972852292208689160) (lf 2023647) (lf 2023647))) (node (node (lf 2214830105) (lf 954870335600754742) (lf 1062977062656868402) (lf 2214830105)) (node (lf 15906611341) (lf 7600896313666168111132) (lf 15906611341) (lf 15906611341)) (node (lf 136904835899561) (lf 122604673712136) (lf 136904835899561) (lf 136904835899561)) (node (lf 3408159) (lf 747674511742386188) (lf 3408159) (lf 3408159)))) (node (node (node (lf 79174032212100) (lf 3473751) (lf 118753161773076) (lf 79174032212100)) (node (lf 26941055131661) (lf 7600815242275805528080) (lf 972888577971781706) (lf 26941055131661)) (node (lf 135804250415315) (lf 8265105207707556298792) (lf 135804250415315) (lf 135804250415315)) (node (lf 7986913395) (lf 107764957872178) (lf 7986913395) (lf 7986913395))) (node (node (lf 10035244966473436872712) (lf 3473791) (lf 909818389160493094) (lf 10035244966473436872712)) (node (lf 12953510057) (lf 1080949679992307736) (lf 12953510057) (lf 12953510057)) (node (lf 53332555817045) (lf 7084369475098456277038) (lf 53332555817045) (lf 53332555817045)) (node (lf 8255135803) (lf 122610042962008) (lf 8255135803) (lf 8255135803))) (node (node (lf 14698111123) (lf 774711497837576227) (lf 972885277557686320) (lf 14698111123)) (node (lf 15369674949) (lf 1117012562409111576) (lf 15369674949) (lf 15369674949)) (node (lf 1990851) (lf 8265123235300205346880) (lf 1990851) (lf 1990851)) (node (lf 17249050873) (lf 990866690986704904) (lf 17249050873) (lf 17249050873))) (node (node (lf 1008911880453062800) (lf 954870336271843392) (lf 108859436351548) (lf 1008911880453062800)) (node (lf 1695889) (lf 8043735265026314502172) (lf 1695889) (lf 1695889)) (node (lf 16040943819) (lf 122604674252808) (lf 16040943819) (lf 16040943819)) (node (lf 3359023) (lf 76973598965772) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 1597575) (lf 3359035) (lf 7748515293456293724172) (lf 1597575)) (node (lf 127005338443943) (lf 1117009268907638868) (lf 7453376426261984362564) (lf 127005338443943)) (node (lf 8929206034056162730178) (lf 7084324435803647606824) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 139104396091621) (lf 122608834625556) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 15944059559947) (lf 3228003) (lf 127550328635412) (lf 15944059559947)) (node (lf 91277957943850287122137102) (lf 6862972500923845558288) (lf 8707908158857985982556) (lf 91277957943850287122137102)) (node (lf 6510288981) (lf 8855220876281263800364) (lf 6510288981) (lf 6510288981)) (node (lf 2023543) (lf 122610311200828) (lf 2023543) (lf 2023543))) (node (node (lf 46730922074131) (lf 878297594512916496) (lf 972870983906361386) (lf 46730922074131)) (node (lf 137451705688234) (lf 963864884028997656) (lf 137451705688234) (lf 137451705688234)) (node (lf 139103322218709) (lf 9150593962542034059310) (lf 139103322218709) (lf 139103322218709)) (node (lf 114852675792889672658419804) (lf 630578722407284744) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 990879889489084556) (lf 878301994438541356) (lf 1044956066809086000) (lf 990879889489084556)) (node (lf 5973254153) (lf 6420241642551826022428) (lf 5973254153) (lf 5973254153)) (node (lf 6912794663) (lf 9150666041026793046100) (lf 6912794663) (lf 6912794663)) (node (lf 3178765) (lf 909801899304763400) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1613957) (lf 3178821) (lf 972854493111320588) (lf 1613957)) (node (lf 1384615) (lf 1135043458626453624) (lf 8117540277710028996676) (lf 1384615)) (node (lf 51133264076869) (lf 9150368779262130241576) (lf 51133264076869) (lf 51133264076869)) (node (lf 7449731119) (lf 122606687060006) (lf 7449731119) (lf 7449731119))) (node (node (lf 11611021453) (lf 3457393) (lf 1062958370958917652) (lf 11611021453)) (node (lf 62126769446959) (lf 7600923328666862616592) (lf 62126769446959) (lf 62126769446959)) (node (lf 136354006221012) (lf 9150422824656682041388) (lf 136354006221012) (lf 136354006221012)) (node (lf 9150697582724241866934) (lf 1044942878508122180) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 12282159251) (lf 107213926793240) (lf 8707746001783609655338) (lf 12282159251)) (node (lf 1564735) (lf 1135007169977434136) (lf 1564735) (lf 1564735)) (node (lf 1827031) (lf 9298167919530025418806) (lf 1827031) (lf 1827031)) (node (lf 974959) (lf 747672312719130632) (lf 974959) (lf 974959))) (node (node (lf 1826977) (lf 1135014320024813612) (lf 1044942872669356082) (lf 1826977)) (node (lf 1941707) (lf 7895990175650529263644) (lf 1941707) (lf 1941707)) (node (lf 7584161893) (lf 118760074371160) (lf 7584161893) (lf 7584161893)) (node (lf 3375385) (lf 76969840640012) (lf 3375385) (lf 3375385)))) (node (node (node (lf 7305658333200028598407) (lf 3440975) (lf 93461844148244) (lf 7305658333200028598407)) (node (lf 96218878664843) (lf 7084252365015470014480) (lf 8117540278809540624454) (lf 96218878664843)) (node (lf 120960776315090) (lf 7896071247040891846696) (lf 120960776315090) (lf 120960776315090)) (node (lf 13577312605488510992432) (lf 1004410480452206634) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 13892722831) (lf 3187075) (lf 1062970465587003412) (lf 13892722831)) (node (lf 11289920813158002606098) (lf 8855446040869469945872) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 121510733439131) (lf 9298113870836938735660) (lf 121510733439131) (lf 121510733439131)) (node (lf 17249018073) (lf 1004423676739420234) (lf 17249018073) (lf 17249018073))) (node (node (lf 1946378259) (lf 878301993364799516) (lf 107756703416368) (lf 1946378259)) (node (lf 1597507) (lf 963886874261880856) (lf 1597507) (lf 1597507)) (node (lf 942183) (lf 7822347334334842257472) (lf 942183) (lf 942183)) (node (lf 9445859000902036996286) (lf 74774575710216) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 2214797329) (lf 1080971125167358006) (lf 909834881834975292) (lf 2214797329)) (node (lf 43435743043599) (lf 9150422815860589019164) (lf 43435743043599) (lf 43435743043599)) (node (lf 1080992019110461608) (lf 882810539452432392) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3522847) (lf 7305676342096147333132) (lf 3522847) (lf 3522847)))) (node (node (node (lf 92368641532036) (lf 3391835) (lf 7785021460) (lf 92368641532036)) (node (lf 59926403964941) (lf 8264898028930557345808) (lf 1044946172009840714) (lf 59926403964941)) (node (lf 135804116164807) (lf 8265123222106065813544) (lf 135804116164807) (lf 135804116164807)) (node (lf 7986896979) (lf 122610042732594) (lf 7986896979) (lf 7986896979))) (node (node (lf 9731940489) (lf 13086515224) (lf 1062940778772791334) (lf 9731940489)) (node (lf 2040001) (lf 783718697226534936) (lf 2040001) (lf 2040001)) (node (lf 51133398294557) (lf 8855274920576303972398) (lf 51133398294557) (lf 51133398294557)) (node (lf 16980598971) (lf 122610311397468) (lf 16980598971) (lf 16980598971))) (node (node (lf 8043618171440365453450) (lf 878301994170105896) (lf 107759924707376) (lf 8043618171440365453450)) (node (lf 6912860231) (lf 1135030259721961496) (lf 6912860231) (lf 6912860231)) (node (lf 7852597349) (lf 8855446067257749012544) (lf 7852597349) (lf 7852597349)) (node (lf 17249018097) (lf 7453367386077380771848) (lf 17249018097) (lf 17249018097))) (node (node (lf 1417385) (lf 1080969471201902627) (lf 1062960569982206012) (lf 1417385)) (node (lf 1974497) (lf 8265105201110486532124) (lf 1974497) (lf 1974497)) (node (lf 15772246187) (lf 76972189777932) (lf 15772246187) (lf 15772246187)) (node (lf 3178801) (lf 972854491231961100) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 873778601320824964) (lf 3522875) (lf 8707745985290935238668) (lf 873778601320824964)) (node (lf 819750800968704134) (lf 1080981571400237142) (lf 8560181070686570725444) (lf 819750800968704134)) (node (lf 8929206034056095482002) (lf 8043555127638289121320) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16175177901) (lf 122610042732564) (lf 16175177901) (lf 16175177901))) (node (node (lf 24740957921293) (lf 3424613) (lf 909834881834975252) (lf 24740957921293)) (node (lf 855780147877691534) (lf 8264925050528321617936) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 5973385241) (lf 7084369473998944649260) (lf 5973385241) (lf 5973385241)) (node (lf 8121147447) (lf 129755190755388) (lf 8121147447) (lf 8121147447))) (node (node (lf 10182728842672787832836) (lf 878304191582781456) (lf 945849385739501610) (lf 10182728842672787832836)) (node (lf 35738222026781) (lf 1116987273641295896) (lf 35738222026781) (lf 35738222026781)) (node (lf 139103322218653) (lf 8855274924974350483510) (lf 139103322218653) (lf 139103322218653)) (node (lf 139105067180253) (lf 74770817384456) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 270359) (lf 954870334929666092) (lf 127551134302256) (lf 270359)) (node (lf 1477229060987322376) (lf 7600833263271384809500) (lf 1477229060987322376) (lf 1477229060987322376)) (node (lf 15638257831) (lf 9150593984532266614870) (lf 15638257831) (lf 15638257831)) (node (lf 3326221) (lf 8117540244724680163336) (lf 3326221) (lf 3326221)))) (node (node (node (lf 4764803079) (lf 3293509) (lf 8707908114877520871436) (lf 4764803079)) (node (lf 15637749927) (lf 783705503086870544) (lf 8560280149878373056580) (lf 15637749927)) (node (lf 48933972254741) (lf 7822239234749645635624) (lf 48933972254741) (lf 48933972254741)) (node (lf 16175194287) (lf 1004413778718703654) (lf 16175194287) (lf 16175194287))) (node (node (lf 6346382602072256233604) (lf 3178869) (lf 1044946171204288532) (lf 6346382602072256233604)) (node (lf 62125695672361) (lf 8265006115321614434320) (lf 62125695672361) (lf 62125695672361)) (node (lf 51133398278219) (lf 8265006130714777223212) (lf 51133398278219) (lf 51133398278219)) (node (lf 66528306077785) (lf 107764958265412) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 14429905047) (lf 107215269134360) (lf 945849388021465130) (lf 14429905047)) (node (lf 516143) (lf 1135009369000722456) (lf 516143) (lf 516143)) (node (lf 12986944728738600517664) (lf 7822284280641524072506) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 2105583) (lf 7305676339897124077576) (lf 2105583) (lf 2105583))) (node (node (lf 1826971) (lf 954870335063883822) (lf 111058459639858) (lf 1826971)) (node (lf 14832722061) (lf 9297942725255005323292) (lf 14832722061) (lf 14832722061)) (node (lf 66528037642281) (lf 105012487421960) (lf 66528037642281) (lf 66528037642281)) (node (lf 3522841) (lf 990868890009632780) (lf 3522841) (lf 3522841)))) (node (node (node (lf 2751537157) (lf 3162451) (lf 1044928579017981972) (lf 2751537157)) (node (lf 129205167055019) (lf 8855139796094808195088) (lf 8560280150977884684358) (lf 129205167055019)) (node (lf 1761367) (lf 9298023796645367906344) (lf 1761367) (lf 1761367)) (node (lf 132507192107241) (lf 107764957872176) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 13892706439) (lf 3416479) (lf 129750157590548) (lf 13892706439)) (node (lf 11437512784544503578646) (lf 756690501989793816) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 138003407855771) (lf 8855419034664868462636) (lf 138003407855771) (lf 138003407855771)) (node (lf 8389615731) (lf 122609640308818) (lf 8389615731) (lf 8389615731))) (node (node (lf 6107127819) (lf 954870333855924252) (lf 118753161871408) (lf 6107127819)) (node (lf 680003) (lf 1117009263874179096) (lf 680003) (lf 680003)) (node (lf 1925349) (lf 7896161332227578953792) (lf 1925349) (lf 1925349)) (node (lf 8658067553) (lf 990866690986622984) (lf 8658067553) (lf 8658067553))) (node (node (lf 6509830161) (lf 927848738104918074) (lf 1044942872669356092) (lf 6509830161)) (node (lf 12322920488879339913230) (lf 8043645193033766928412) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 1925227) (lf 1004413776705437704) (lf 1925227) (lf 1925227)) (node (lf 3260711) (lf 882782497342357516) (lf 3260711) (lf 3260711)))) (node (node (node (lf 5033271307) (lf 3539291) (lf 111055640870932) (lf 5033271307)) (node (lf 59927477723149) (lf 6420241635954756255760) (lf 8707836095766389784658) (lf 59927477723149)) (node (lf 9076798002144061472918) (lf 9150593959243499175976) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16846315731) (lf 12818743346) (lf 16846315731) (lf 16846315731))) (node (node (lf 1204243) (lf 107215269134371) (lf 8707745999584586399782) (lf 1204243)) (node (lf 1531963) (lf 954855485616750616) (lf 1531963) (lf 1531963)) (node (lf 68725987057693) (lf 7896071250339426730030) (lf 68725987057693) (lf 68725987057693)) (node (lf 16846250171) (lf 129757338304620) (lf 16846250171) (lf 16846250171))) (node (node (lf 33537050976269) (lf 954855485616750627) (lf 1062958370958917680) (lf 33537050976269)) (node (lf 1035945575865442498) (lf 6346436651858344083484) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 7852564549) (lf 9298239982621621616704) (lf 7852564549) (lf 7852564549)) (node (lf 17248952513) (lf 8560172030501967134728) (lf 17248952513) (lf 17248952513))) (node (node (lf 1876141) (lf 1135014321366990912) (lf 1062964968028782652) (lf 1876141)) (node (lf 131956429406352) (lf 8855419025868775440412) (lf 131956429406352) (lf 131956429406352)) (node (lf 68726792478765) (lf 1004411577950584844) (lf 68726792478765) (lf 68726792478765)) (node (lf 3326257) (lf 76973598982156) (lf 3326257) (lf 3326257)))))))
set_option maxRecDepth 524288 in
private def p35444 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4b0e2c592c285430d1c15043e98a720fa2271c53509c50ec61b283b085cf0d14173441786ce105a18bc343062d0c561a18314883f0d9c20f441986ce10621c2c3630709120629b848088ff14dc23f447d8a6e11f21c1c36307050dfe1b1837e87030d8c1c0441d86ce107223cc53708f111ee29b847a8a9b14cc2a644eb8a6a13aa273c53509cd139629a84e489d314d4274438786c60e1a9b9c58926e54d961b39364a78b079499a53c3820a0b5c996d32d02494f060a693bf91161ee646787b88547087c11285a305454ef614f80dd2777035403647cf8f9e06b23f1c8cf0fc521c644888709023233c40853b98c7e19aa9dbc25506294ed60b48190a20b20fc462504da09a44129d9c1e506a94ec63d988c4a75f183c30b8570853b1d5c14e81ca870f01542d48386a75b037406c801ea75700442b18202a75314ac3b68540a73f41c48b0817f1fd148b615e82bf158143ee3b6849b09fa046c9c59315273d43168628427088210f485050c5a18a10d421890a2a18b4314224922ca09b4ea4826844921f54ea621a843120954e9e1a380d525a94e9601893672747157410153a18b3e4c840058224a73f074c18f815903114e762248435246121ae3b2852f272a100c43a887711d2237c443886b267a067c234539b8eca126427e938b03aa4e6644981890f9720d43e55397a72e29941618a78a72f0b041668c22a72b0584377840309994e4e37b83168a8b14ac2a2437180660dc2827c59f0bb13f2e82790f102fe3f2a9c8d239219e1114945538f8c7618e42b8538d9116233646788cca71714ac0ea84fd0a814e267b88f1302fe3cb29c3d3872712060c0c28f00a7133cac0bf8f10a70f3c7c78481811edd4d162c59344a70b42ac91e842924694a1686c924308664a129c1c73d0e8a1c8a9c0c36706c211629b0d36117ca2f5c18e8baaa6ff43e4829817f1f9d4df63b8861d0e4944168299105086644029bdce2d1dbe10cc7605379a136480421991e2a6ef45dc83b843323194dd61b285f70ae14d869b08cc3063e32da9b9c0350512080a9b8c569002e089218cc34306314dbe018804900d91fae41387eaa6db004400b806ca6d74d8c9b35369802a01b29b3c04904494d9629a8537082d4d8e2d385a30ead0b5e0fa82d6a6c30c8c1948d44a6bf1bdc18c441b86ce106a9aec3630b3a0e0a965c59f04411fbe96587ee852f031414b535b83c614949ab431b86860c6a9acc3430dee0c6a9abc169032d3f4e2fb809304cd0a961a382a49fa33f447ed8fd304e2403a7edd2a104da3f6a7e8cfd11fba09d47f652b184f24ac2127c1f300fa093a9aac0e914ce29b415b8a78a6a70a849a8c6470c8615c292cd25924720e4c90d525987320e3492c43e387c60ec279acf351eaa08b47d647e986ba179c3f4934ca69f00ac9a5534d83e6021c129534b8afa0db241fc885107d1ece44287b2a6930d640c092e325fe4d1e42087b5904e1ed29a2c03704054d0e7cc93419f5610c47be533f8aca159c38152b38b524aca99ec4990a814cee3ba8728a6731e040f68354a66f18b419f82b9018a0a5299ac77506a94cce3b0834ea66314ac3b48542a65f07a41aa48618af62182996c8010f594cae379876f0ead4ca636786d50ead4c9e0a4844102454c9604382509003235c400532385660b2454c42df867a0b7a990c58704054c2619c9308a63f161c98ec283263700d4101531991d21fba98bc52b0a86061c98ac8890f8b237c3e246f38de61bc42b8531382b6133a988c62d0566196a987c62d040e0a5a986c6f90826139a985c831111f2244447530983c20d4a983c3430dfe18e43ab53058a6614642a653038a6a0d0c3808756a60303540cdc1e901f906660cc81af03354bc62ad92f10c154bfe224810502494bf60b6801ea5f71bdc3ab52f990d223a43db52f78e1e182a97ac5630aba0e0a979c55b25e3228c46b8894a5df194430352ed8e1e111c34952eb8bc2181a974c7110aa14b9e41d88a79192229a972c7110d251e3e3c788c30d254b8e2bf802d08920db2970c435020e049296fc1d5035a15043e688e9110d1e8e46e88df0f451ec645787b09097212c46b8796a5bb060405552db825e1a740a892d98d924b5e3de889111a54b5631f82a48da70cf4096869f05c21b36364880d11d2232a03bc08b017d01d603b800b00e918362e986cd0da61d5a304c59f047e0b8c02882248aa318342a88608a5a7178430552d18dfe0c5a967c34705451cb629c864907d11cae395873b0e594b0e2c392468fcf4b0c3f352cd8e72196c47392cb91d222c2964c8d71095228646b87e690c31c4430548078f1e21823c4c7891141200e3c788068fb71f6c46c88028fd30eac3c987e8a58f182c962c84b2587235c45152c187860a2a95fc8d90fb521462c3858b0b12491214fc347053d1e4e3c988508fb3235c3ec52bd86c20dc295dc0f1257322343d3c8b90f4d4ade09c813d003d04ee09d8137003d0d561a08354a56b031415a80eea56701541124351902e23a446d406b86720d42034c06900d6007a958c27d04de44aa957c1b10372065a956c1b30376065a7c4c38b07320e547c452ab8e861cec0b48318a5534a9c4fd8921057226ea953d2a713860ad449652a7856e0b3448b52a58e861d04026805103954a8e2128437218d4a8613f827b04ea3f4294fc1e1069d) (ReplayFast.packedGroup 6 0x19241ff5495a412424c22491daa9274f3c2a054918f7220b41a9547783aa126c08d947727154fc60f093f0a82f099413085f7282d523e2af8264a91b21b4445548b90ee2222a27c0c701d9512ea27825506aa06bc0d9944aa91306cc1aa548790d252164438544a9071dfc997544582b25112a40c7ef0cb151161939444a8ff04b40a8533587be0e3c32d465783d24cd2078c5c100ca195c9a480f0a8fb1e9c3e8547b8b8201949ea542fa85e03ba9acc16926b151e62a29477a77e054aa31c62d018a221c44693190f4e22dc99b946301d951d63cf88aca8e751349e354718c361ca2a37c6ad0ead51b631b83dca8d71bec18c546983ca519e3bf8354a8cb18dc14a546384ee1962a30c83128bf223c2a2545d805602a2a2dc6ff0635516612585fb05154d2e062862d2695515e0e8945128ab0c9c1285453818a0ad4076545189fe1d7c2a1544f84aa1cec39f831b03765062a26c88d116e1e9c4439319059603143169311052e08bc077544ba83251263a3831aa88f0564a22c6e5061d510e2f68262a8831c6ca1fc8c3105550f6423888ca87721b4235543980c603baa1bd3e50cb150d60ef8063094a50ce2a293bf02a102ee05d8192a7a31da49e893c6a8630a7c152864304cd50be3dc87a4a85b4ae42a2542b858a031412680ed266e50a698c87a0a84f0d3c9f18150a84b033c1ef53f789fe4fdaa11c70109d5508608d814ca7ef0754162809f278e4fdc44681a50f4e03b231ac48b06ea1a8c186c13508d509463728159067613fc3af81d50a56221c44488170f8a230c187830d0312062c38d871925da01f42f18675020a181c45188a110021f5c12882d70d4218d444b462990021f5c16b86a10c52225aa0fc0c707be0e4c32d541d80d64ffc076541b81aa506612a92cea82f05d427454158e36504e3e588e4a8230584377830ea81f0584267540da7a2150aa05c62b07b9502637184cea7ef07549fb53f9a7f20f72a03c1750e0213a2a02c11b0311500e3a6847e8cbb0c3c12592ce8caf19743988656a8031dac03553ff8f5220c29fec0d5259d4fee3b6806aa7f30e941e853f7a78e4fd698a818aa7e703549ec53f18eda01ac9f7d30b0a854fb60098266a7d722dc32d53e982b2062a9f3c62b06ea0f7a45ec83311794f969ed8544a7c71ef441853e186ea0e829efc15b0dc6100c26653dd8a864f6e44788baa7b318fc96753d78c924b3a9eac0ef2692196a9e9c6e309994f4638d93cf918622229e6d2b901dd4f2e41f87d28fd71fac3ea53c9912e221a9dbc795110d0116022804703954e563c887d2a70b160c2ea52bba5764f1a9a9c1ad11354d2e076865926931eac45e533d802601b2999c8af0ab54c9e3718890a64b031c077532389fe150298bc43120d14c4e09792dca61f01dc05f80d9053d4bfe31f82a0a5ef207c44952ed8e3215ec38d429d868e0a721f1c36507c54b7e11b8222a5bb14ac96f486b8d3a21aa96dc34726a54ad60ea9316a53f125496d522da18a4e127edc2791fb523ce012932691e31d9499e48ef80524b72476c57b25d923ae2bd92f691d30acc98748e786864eda46fc2bb2459237629693948fd3021c3f44297867e0a5a46cc2cb2645235e19c9332919f0d649a548c9805a4d2245cc5e7264922462969312910b00b497f435386720d4a14ac33f0529094e0f9825284a307cc128487d83ba4ad22a1c52b0a850b8619e82e0842307c410843ab86ba0eaa14cc33f05310a4e19f829285b307d416c483586724a7a1a7c339069d0d3619c834c86db0d641b6440986be1022267c52d099d0f7629883dc899714b426547cd906a1f32419c8351065207e41a881e902b20d440a47f5906a1fd23f2c8350fc91efe41a87be8f5720d43d541ad912206b23e4c8910f91216e448885a9093224443e47a991221ea2413c89110911ef644887bc8013209c0044825904e20923ffc8270ffd1e7e413879e9017209c4054791910a1e423cec8850f39218e4428862916f22e445b485991722162423c8b9108d1fc645c87f08b03233c2c04867919e219a436c8cf10d9211646788449187237c46e487791be21da40cc8df10311fb646f87ec912f23a444b479591d21e5243ac8e910e921a6474886890ab23a442a481791d2205a406c8e9101922be45788c2910722bc4414821915e20820b1c8c902c522064648880909b232442647fb91921fea3ccc8c90f311fe646c87f88faf235c3eb478591ae1e1242fc8d710bd1ce64778738913f23cc39c489d91d61ce244dc8f10e7122664768738912f239c39c4581913e16022adc8990ab5225644b855a8faf22542ad47d5913a156a3e9c89b0ab506b63ea81ac8fa31f4c0d647cd8fae06b23e0c7d103591e563e681ac82c71f040b140098f2a00223c8c79100111e363c680088f171e2c00447878f0e00223c2c78500110c4619d8310861b0cec186430f86760c3a268c52d09a1133629684cc88d314bc234446b8a5e11aa1edc53107b50f7e29883de875b0d741d6440b86be102a2a0c52b0a8114f6295853c8a7f14ac29f52a3887e4a8a9d4c1e127514e9611c93a4a74308ec9d0539386864e4a1b8c36106e14dbe11c936ea6bf0d0c9af535b816a4d6a9e3c1df26614c263b69308a69b179c9a652e386b24b8a982c1e726094bd602592f4a61b14d498652d5868e4b52968c34325a1)) (q (ReplayFast.packedGroup 6 0x99c631802f00924bf4a754c63aa0607a417b82f501aa5484a418b7d1a6e1d7417485db0bba08141e585bf1f5a467415f90db194a052436946c38dca0cec3ae8b8f1886318ca23869f0d8534de17485dd03d20bdca4180d52a42081432b8c8787f236cc3b18d3696fb177432b8b7d26722dda5bec2e92a06022c17a8b7d2a3617740f480d52a06022ca9082f526720d545768c0182d253aa5becb7d0bba0bdca4182f50bb64ce45ba8b1b0b7e0afc197916296fb177417a933916051b0e40c85311aa117760f482f729060354a81808b2a420a6c17a80950cae3004174941503aa17745848b050ebe13fc3618c8715f25064a988af48d87180405b8af48bbb50540f480d52a06548417a82e925660bdc60094830cae537c2ee951d0bb61b0c9a293a516f91b0e3b481d50116025427f8601161a2c7c34f85bf1b561c4436188d3111e51425becb7d164216fc15f8f53167b45f41c691728bbb50540ea82f71802520c1259503012a195c5bd84ff2a46512c2ee8b3caa4750540f482f72906300432b8b7b163a0cbc27f8b790eca075417480d52a06022ca9082f5012a36aaa6fd41503aa0ba40f482f71802520c06a95030116548414d82f5012a195ca6f8b7916f61d9427f8c87167a5064a988b1ca9bf540c05b94152a060bd417b8c012906195c2ed83cb02f2548c2df94df163e0afc8b25523a33a0afc59084ff07924a5aa0ac2e903d20bdc600948301aa540ca9082f50cae50541aa9523016a2bcaa91c08b03d202d45779523016e2b8415f94eb29622b8c0ba8aeb09e254d2a58c2ff064a52c413355238c0202dc570541585ee3004a8182f5016a2b7a6d1c4ff18d93546315889c9803540c05b8c008bbb056419385dc990f0c9ca0a4c01aa06022c17a951b1b46548c6a894832a56321c0ed81e901aa540c045952105ea0d54174953309fe13c4600817529d554cea998c0b17260afca9ac3cb07924662a99c75f01160254a98c32f1b5707a41aa94eb02aa062c3e288890a85368ea918d512a56321c3af81db03d20354a81808b2a420bd404a89b1184a2eac27f8da306aa0ba405894eb02da007c02483cb0792019c7d44da3aa6654c26a8d503016a520ca958c870ebe076c0f480d52a06022ca9082f5049602546a883550e7a0ba49599537181654d4a7581b902ea36ac9fa8483091e11fc6d155378ebe18046128ca9025a12940339432aa6b302c1978ce89aa33544a998601065e302aa99ccb7064e2eaa6a8cd510c0232dca998baa8bbb1774a234d5198163544a99c4ff288e05642ee5531996e50545d5552baa0602dca95552f894e076ca94545fa8be204aa96c88b111a233445b952f0d9154ae0f4946706aa0bd406a9503011654841749523094e1ae4643875f03b6081404a94eb02aa0f242a285db111622244468811119a1f1445b95192a5a16f436586c92a5654be39b8654aa5b2f2465384ff065e062aa95c7110e1e482aa91c0b52a0553ae39d92a5044a0c64a754c87aa46321aa94c5452a4f5464a92c8151125548e0f4875906a9321e0f480d52a4208141748c86aa430a94a8fc73f06a9547605b9502990f0bd40f483550ef6519ca818657016e03dc2ed8c86aa37099ca86c55f2639321ea8d8ced190e36d415f85c12a19546e0ed84a70a8a222c4089519188e32ac69d82bf0b8654360338f52aa0b099c2b6801f021e54129fac1d502b613cc9fa8540aa070bd4a814d379b622ddc69b84a92a19543ea88950eaa3304b434f82e0aa2f16f463e551599ca31fc6d78db3180e0afc300832f22c9544e6cf8b7509222d8a6cfc4930952367aa88cce509522c6aa87cb1b19c63294a86c5bd0da5542e25284a3092e2d7aa84c4a509462bc2a83d257246e0e2c9454fbd830606147de5503a6024cbc06a950299c3541c67084f31759541e27884ff174954167e984eb011e05bc133856d003d540e39f82a52a030124a7fc03100e553c625294f0a9fb180438e54fb827e1202a19c1db286553e62788af2a9ef0c9ca0654f58dc65032a79c1db02a153c6251848b16cd53be34e86c4994704b40978ca2a9db04b4a6d54eb8aca099aa74c1650321539e90386512409043e088810f039553962e083a0a9c700cc03954e1881a11e2a6fcaf116fa0cbc58f54dd801a004c03954db8eca076c2539432a9b333940f4832f28ce36bc30083cb22c9535e2918194a9ab0d0c0b481caa9a705a418d547f80c651fa05dc523017652ec00f54d18ed2180437184f10e354fee126831d0dde05849fd830f103220aaa67c08b294b17b413253578a3e079c9ab45dda94a062a2edc5db0aba1772a39c75d03be13eca3954cd818e0744a2894cba57203b210cc0dd04320a92a3ed47d01d905160ef852b01de1e843d38795111a05142a254ab8c9252aaa64c1c105cd531e0318150a98b1b8c38d54c385721962a60c1510f7a204aa5fc3dd297b216444654bb82ca064aa5ac4fb03b652d2a5cc13f08fd52de16582c5184952d624d93cf8a824f3c38c54b3883e116aa58c5ed22c950363af940ca95f4eb415254ad86ce0d9427254ab81c20a9299ac62b0f421ea442a88bb266950eea1d8856a9531f3442e54a7a826062aa52c7c9103950560ac86e5282a062aa51c7b90f81528601e85932729527e12b92cea93b16a402a8384a7af03849eb549b814a52663cf8840a92f) (ReplayFast.packedGroup 6 0x37fc1cc8381009636f238ec75f0e3955f63b9851f1a6d55ee23583930d912fbe2788beeaaf31c040ba831aaaef0cb41938b38a9f317849fdc57d27f54bee33c86e505b123c629584fb0d1223c49c686c495d72baca7c8aec95a71dc497d4acf959e2b4aabac2ff04cd55ce0218210aae31b642ec556f8ab2102aab6c1250f621e6aab5c17f25c155a637a84e2aacf01fc052556582d613aaab1c4bb0d5212caab0c593007a0842aafc07f0bc20eaaaaed2e502fe23143d992e0a57f0e4c92d4787a57e1e1aaadc7b5024553ee35a94faa58f01fc2f092c70755556612d81710629555e10882d32aab1fec3ee555385b2221419386928cf7043433d840aaaa338d444d554f800a0b62aa6c5e30c15552e41988d4aa9322bc454554785b2202c3ea4081824a1ec441e836c808307c404080410011551625f840aaa871e143d65541914e2182a9ec2831b8554d63ec8210a7f70db49738606a74720fc97153558b0654f2972c4350ce64b92960c0f700e936fe1cc8dbe9d9710cc1b64e5380fe12fc1d64de98716398a6ebc2a927f536ee6dd8027004637ea6ddcdd7005636ea6e3c2ab058234125e6cdc7046e2f326edd47525a5371e6ed8343068e2f341a282210aca087c00982691bd239541e28343068e2f341a282210aca087c00982692a82396c9d1950f0516371c0e381b50c3e394c07e8eca9bd32f349d18343068e0d141108565043e004c13495411bd23adc1e292c09bd337a45e693a3068e0d141a182210aca087c00982692a1e071c0da80fd0516187c9aa83c31bad4d5676583c31cbd3b2e1a3834104624d541e18dfa9bd32f349d1950f2a821d543a182890cd637a41e28dd69bd337a41e28e6e9bd30d0c1e28e5f1d763a0c11886510602313a6edcbcd2a6a2f34aa08e311d96376c6f44ecbaa822f347188399071a3b2aaa0cbcd068a0d1c11d92caaa7f15ac1344e4f80fa01fc72a8e4f1d5554f633285d2aa77179c3f5934ca7470d141a3821f00160d141a393a30441376e1c583991bb554e60058202aa6f0a149be55358472543aa99cc11056a305aa98c12f29de54ae96b814caa47134c20b551d80fa0292727c343068e392e2fb809304d1391e438889a9c73179c1d54e0b894e366a56cc5771c152b3e24a84a7159d2b4e5698a4b091e2b62719c743068a1d441a08e329c6b14c406781ac9c671b6c17e4e0b8cea382a718c345068e16a402a82269c171afc22086909be7151c25d47f5914e182a149c62d05261fd444f4dc386860d1ca8e4cb7806e32762c592bc979b2f340e381b5037a38d47278e331c1632746f9819102fe32dc71c9345048638c46e18e2f81fa09e40748a4e996f05fc33a810506b2112444287ad0f62200441e82d9269e0c04725937d1c5d32767188e0b1c6638d45e68343068a0d1c1a0952305f2090c1228dc31c8e4df4717826d060232746458b0f196e32b415a82b703b20524a8c8a83196a20543b383fd11261514659537d86860d1ca214e479c8e393c71a874b0eaa1d0c9be5523806a393c71a8bcd0e961d543a1932126e6391c9bec66b1c961c943288d478e2209ec6754bcd8e960d0c3a18347068207dc0ff8bcd263a4dcc7188e2f1c9638d472787251c661c441808c5119f20abc6a34bcd9c62382c6f981f70e960d0c0da81bd068e0d0471a81911c9e38cc0bf952b170e2f345d88301056638bc5f1828526fa548c725552b9c6a07dc1a183472a560a147178301170a0abc5d7552b9c9e38d43a58743068e392c3928711177e0abc5ca55238e222f9a977c57525dd547e03e80a8aa3b022c13043858b3a0e12a8dc67b021a1022a8ac6750d21543e1a283472a1b012410f54c38c5a530a3f6c4950fd9541619d86e5112d540e4068828a9d71dac0ee82cd283917463bb85d10cd5537e372871aa93f007c9d6949ea8db033ca3654d98e7a1d3433554bf83be031ca5f8544a96302d40f18196a89f031c437886910b2221c1ef8731180d50560ba870109cd4f3e3af93cea7ff076c0319478a5fb0344069801ea54b1de469b4db3a7fe0d4a6d5c6230e51354635982e69a9b1d7c27885429a6f079c2a64c878eda301a631c1df289d301e0ef854498031a8c09a82e096fb0cbc126944690370cbc1938cb4805f07a406a802f2a3e4b3a407c4ff03151fb6097869d08d100bea8180b7005d0a06408881a805f07a406a86572a060bd417b94830bba0fe401780b1016a0a042fd9521040a0d54a8a875905d2321c300950e8503022ca90829b040a0bdc04a834119c636bc6d88c05065e2dcc0e7828106aa0ba469a94eb2a3205540ba88131b4e1f246a84281839e338c197824b04ce352c2fa944702b2206c40e88110f9254640c58d3509f208646d385352a0900be1fc86572a0607a417b94830bba00bc05b80d50116548410282f5049602546d78db116e6338c1748d352a32203c3f68b7d06aa0a041978c0118092df6045951a805f540c05b83f91a6e0ba42ee81e901aa540c045952105ea0bdc0178c7f19ca0afc1aa94d92962301c6008d4c805f07a406a95030116548417a8b7d1a6e0ba42ee8205012a0d540178c2118865464409880f0f92206463194eb02aa05a40ba8b8f18ee073c1978d5189f2062a631cc210496099c62685650dca0c94112830f02aa4a92017c1e906aa0bd406a95030116548417493712a1a))) (q (q (ReplayFast.packedGroup 6 0xbb425a454f8b26164435f8edd0b1a0eec76c95571d0e3ae42a785dd11e6114c70545dd83061c4c2ee48f38d7e32dc76e46bf8b22164c2c685370a720e641bf8dc50aaf38f4228c2432a010eeeac185ad1b5a39cc2c885931d721afc241874f0b5a1d0436d958d0776155c2288b5e8aaf14cc5ba8b6f1c150eee1b08e730b22164c75c86bf2b1a153c2ab8691118a1ecc2c687530e921d3cabf8681020e23cc0918dc50052162c12194a90ae24c749b983bb0bf139ce73985ad1b5939ce2c885931d721afcac6854f0aae1a4445f88010b1a05246e295a11c7a39cc95d81052b09564e74383871c6d56362c885931d7216b42208dacab070e5476e557f8a6e14e472083871d89371629b85391bba0e1c6e255578a6e14e41bf54a98a6e14e4ac152bb847a4d9a77fc1f304da0a3c45c4df1811609926d6cdad079237c2714c38f07163ac26f8ce191be138460ef92ba9c1f3bfc77b87151d4d36b671094a91c5238b438787490e821c8c70c8df11c22555c6d684f32afe02d4714817d0ea607243a08e0f0cd619446758add05560af468e8c85046e0a92abfce2902fa1d4c3a08e0f0cd619446064dad9c5205f43a987410a6a383c33586511b59555e714817d0ea61d042998e0f0cd619446d85447a88e3032708ce21295238a470c8df102fa1d4c3a481c90e8206dc14180b71c221ca470792cf0cd60d5438a86511afe347415a8adca95338641e5957f078637f297dc185015138660be8e1925f60ecc70a5499851e555a97dd2fb0716385aa23cdad09e636c2a16c36d293202a29edc593007a08bc108538d8bda099a77ec1e10eda0d4c98593a89c33386477e83c11c2a0e2c0be44078f0a101c3eb4efd9dfa386295ec0e50c9a0ffa77ec17d1c2e56846e083c10732385270cc17d1c42386477e8e15257a385c97dd5a10732370295ec38b1c293bf6716817d1dfa387c1cd838f1b82568470b4efd8aee3bc470d8673085a4af470b85911df94af629b853906fe163477ec007078617847144ef18a6e14d422795a29dcb003c95e484fa9520f723c9c0c703be50b40774007897e0d74729884f0f26201c3e9800708153b7629b85390b2616443c6ce3b070e3aa2086c35d0cf604343c644c38ace0dfa260c4c309824d4a76cc5370a72390c1c38ec69d9b08f4ac34eb98a6e14e472883871da139f6299853709713896ad08ec89c1714dc29c85930b22382672283871d9137aeace8eb09b7317b43124963a7b6196233dc4bf0cf51fd636088cd1131177633993b125c105f62ee817d078a3ae22eec17d1d721fd470485dd12c60ecc76c496392c60f04778496380fe5684766835b006639f471281f5020a00a40c081250f5a1ebc3c287990072010c0518e4901ca08f403645dd8bba3b640be83b31d7117767048deb004605f475c87f51dfa17740db81bf0a6a0d7403f8db91de2382cace844f1dba38940c98673097e041c0c08963081601743c6c8070f19382e2ee8ee5029238926dcc17d2b351fd677e85330a6e108471284412b1905f677e95a502fa00b471245298fea23020becefd0afe0db441e88af02fa19cc3488efd02fa14a47124d9ba71a1b22294c5330a6e177435c86730afe0db441b885f020e102424a959282fb05f477e857f06da20f44578837100221042ee8db90a5239f47128d838cea1ed42bf8359110a04143498691039e056c97d82d905ae13e42668327025a21e443f8811103e1f34a8c8041288d05f677e857f06da20f445788410f6a20dc40083590bba36e4ad58edd1cfa07d433a8e0b1de2389444281050d22073c0be82d71b0613fc3494d838a6614dc29485350a72366c6c181350fda032443687c09c173bf429b85351cfa19d441e88af10821ed42bf85dd0a6656b438295af089a3b9434884951c1556be29a8e7d0a66149c7128179110956b677e8e7d0cea1a4aad5cefd0afe0db441b885f0cf639f2ad4c12f03b6123c3af93c10a81569e01e8784ab4b112471255a388324d9400785612579568629b85392b01567e3c7883c8f6302a43cd87b1024d365622783709b1f14cc29a8bf51b1e13cc6ca555ba5ce21825b8c0930bee0ec22eecb710bba3b94acf842108a611347128eb91dba3bf40838465805a556c971446388ca118c1eb83d526a5567e2ee8ee52b3b14cc29b84b28bbb1774245874f09061d0436d85dd0a6612445ba559b87823ae2064c0c9019a1e12accc8cd0d912dc677885330a6a56445b855978a6e14d429c837f0702159400983b0ab2b048c9d8d3b10d252dbe0db81bf0a6a2dbc279819515e12dc65758b6b836e06fc0ca4aeb95d656545b584ff16e1565627984f916ed564e25c8ee4ab231d243a08726aab7556c4205465819e5192ac7c61b07fd56362598ee4ab1703f41ff55899cba150a9f5d3eb06a539ae3b493c71cbb4f6c32d45dd8a6e397458085dd162e56245b282bf1cd5562629b8b0107f601d452280651bd5177629b87530e8217745b2861f0cd5177629b8e5d160214cc5b18753039239ac16582b3059229145938b450bba4b3a9f5d3eb105d3976735875303921d0429b8237048639241528deb164e56241478e091cba022c14194a5162e19ac1568b64ab1302540e48537036e016407e80e91489561e0248072aaff55fc704558585b60b5aac1cdff070e37d2ac0c04b070155fe29b85390716) (ReplayFast.packedGroup 6 0x54ec6428b911d3a3b6403b831901ee0fe40ba8e0b18fa31e43af839b27e93a76893870f2259360e6c195c6983f3a74ae29049183d43a62de8c24a0931d1c39f858b0e4a412411690e90ca233ac40d871126fe54d65d4939782d20c62874cfcd222643fc82892e302fe21043da888521d141263a3873f0e4a162c6118c270ca24124ae8939716fe572c19383552b7630529cbd3b3182e4e5c19080fb276a3052824cc230ca2162c2af855d20920ed487780e900460e6453290ff24520fbc2c9803d00fe192c052828d2a6a1e5a877c399203d41261cc92490e26490260fd5c51d3a1d1c39f858b0e4a307c1168fc721ee43ac87c8651005633ac38790f320920ed422494f921dd307e611865123c2485484c8449183d5716ae28e9d0abe1d1c39f858b2a021c94ae482312ba21944adf881aaba33c547d88f811e5e00ac22492e302fe21043da879f2b9f049400280a8ab931cfc6118c272b922dfc9d98c17056e4e5c60880d52b9b078c07e55c9864e56fc60a55c59d3a1d1c39f87250b1657143288c2319d608c4a808f751eca3c247058f1f00560ed422494f91ed157163a387530e7e478490a909908924b8c41b8801183e08c47b9936b05b646b4ae1c10505ad307e6138c1b2b861454291850d18422dfc60f81d529e9570e84c900f033248340c08b7e9d3b1d1c39f83c9078a0ee43948e9d2b9257142d687470e7e00d418b8319011606bc0b480bf06aa03dcae5822d04623cd479b86512b85572e6138b7f065a305aae4d5c70ca2308c675822d21e61c3c87c55c78abe15cc8fb90f723c2485484c91ad06ba07c42c992e30cea041441b87d71002179c16c912b05fe3b6274ec7470e7e0f2439483b9078a157c74e95bf2b8b206c2e0953b184e30541938b7e9d3b1d1c39f87291b0619446118ceb04623a72750c2c719813a7670580f726dd382e7ba870f1edd360e2af91f723c23a74750920d242a4264221802d25c656fc8d68837108220f476c8675020a2004964885f0f6a22bc8958e0b0246021c2f38d830759206e6758cb510360c849d98cc0ab871c4467555c18536088c0098264ab7f1d1c18b83190536023c13255bd86aa4ecc40d82cb03d2293c5418327152556ee0d78318ab731d1c39f872490372ea440d8ceaaa7702d49cb93b318b629b41628c16821b07d4086553186ba54eaa3cc4952a61518e0ed9478a6970ae49a5541d858a518a078c2cb01e117be0ee941c87c717bc1f1559d894a5672729c4ef1ca53b2e0168eca91e31d6c478555d8af65572a7ac4f129e94ffe25293fea9fb1d74a7e480f83aa203aa5ac75f296951fe0eb947e90d71234435536baa1e4daa9bdc1d526f53b960ef8ee49c8313cc7204e19891a3862705c42f1c152b4e1a18ad2aad700a4ab555b780560db2ad5c57d25a538d619f8e34a8a70774a2953f7865e4fda9efc4f727bd23a619f88e8a8a30754a28534f86b24d3a45cc1f3117120d63b68834a99f00c4ad54e49850e533a214c4291c9156d6a188260a9731ad4a5c55b38b32166c3ab53d189fe4f42478c49911e156b628795acab631a7c16f40898116022496755af8a8652f41ef55ad881a5692ad5c247264156960b584e6ab4700cc037559d80ce53caacdc74d0e8e1a049c755938ad2158c2e955858df25612ac6c053070156160b584150a26139aac1c24900e955fe2918513083955d62d08382aadf013c0e55557892e129452140d383c6034c0e555458886112486a54cb848601d2a54c5930421035e29c80d70395521e0ec814ca83f0d8c2d486f2a6f713cc2a04945928a15c271fc48d1c7d4d9631580c7106220bc3d4885b116e507c07746418c8215c2772c2b9018a532c9e34edf8c021d7432c4edd818e18ac1ef4edb83da1e042a64ed98116099a75cc73f0e8e1c8a32ec15503761972739c441087e3b02720c15b1c81394e24288dd291614fa728c1d5031139360ef8d4c9c8307540c54e3f8eca53ba16bc67505ad38663b281db290e1fb2705c1072a8937d642f84089bd70b2c0774dc58eca4fd2214c5571b8a16b42148e19078a37d2214c557085237125b7c4bf2ade394a214cdeb1c8210a45b78e430776382c2298e511c8a15dc33983c51bea0ecc1e18e3f1c9a38f62f080069c172dbcace8e429bd72dbc72185571de237161c58e3a96df0e3c2ab48f3848601ca25ac38b07263762214c8f30852108429985370a6a2dbc224843f26f63944777841926ca08dc25a4b6f884214cc29b85351c763b047578237088210649b28eb1096b00542b384b4885323cc2108433085237aa479c8f3084215849b283c116dd23ce21083710842155c29b853511e610841c98de1085256746f24b6f96de3bdc21a8eda96df111c2178ede91e73b9420c478d83221c9429345dd884232da2abc5570aee3ae22abc5571b8a16b46d680250a6e14e45b784210f1a3ae47058ed908a6113cabf8e3d070e39142ee88f29c7b3b242ee8e869c17155c1cd8dc48f1b155c6e283990f192dbe2ab8dc50a6614dc1cd84b31db11e3629b85390f1923ce29b85392b25155ead085568d7f20040fa87d705b2177caba43bb8b22164c2c685ad0d7e3b74aab8e3d0a9e37141dd8dac8a9f00cc76643bb804a16442c98eb90b1a0eec76c86bf1dba555c71e88f32afe10d42a748f3846e14cc29b8535089e106400a84b5844a)) (q (ReplayFast.packedGroup 6 0x316c1548c34ac0b0154111554baa960d3a96cc69f25b251fab01cc69057a2b2aa81c76703b2540ab00c1d9069e552c36455ff9ac6575c6c855fdabfa2dcc24c8b5cabfb129c2508d90abf71a7c4784f899f423e247bd55f990d256627c8cf911f5e0e2c7c1416382c61e2aafbd5f714f20a9c55055f785560af461a55f59ac635c427a8d7e9b8f371c56082a9154157ce15d82a71a0915ce2b988df14f157c6286840d08a94fb63a3873f27d957be853954521b957b6a6e8264abd71d6caf4c69f025a4d4aaf3c1d9094a3cd2af2c049008e0b9aaf1c76503b6129c2a2424f9142093aaedd5db05660b2c53f55e196160acc57a55df9826308409695dd894a50caaedca6505723042aecc06300ce2992aebc1e11e69575653280671479574e58882b71615210e1ba93e108d621a442155cbab96330aa81d5192a060d3aae8c3f90975572e15b8c98ab9357241648cb906ea32f2ae4d5c9183150f6a1e85449b071d8c6c155c986ea30729d4c1d92751571e57a82c91621571664f82c9182556f6291845cab774f042a2559986ea11aaa9acb11059a28f2a5bd4b7152153a6a7482b705923042a74cc17056632329f6c51b0e454f2e0f084a31e694ea62538f34a7472a241668cbaa6d7170c61152c3838203f2888c39307324882824d3a9261620d279ac76d28c220d274ec54707fd3a6e66182cd15213a6629087229b37366c15c82b71509366e64682cd14fd214666282cd15251716087841e80db171403688509037128c404cd9b0a891b0e1658a4e8d43223c29e40ab8d3e1b22053c88b0d3e5662000c0ab0002029a329d3cb25c518a6025935c8ae70b0415e8c5a86130c2454282c914c90efe17b85da86130b2c1668c1680db1d1c39f872503f601b2104c1e3016a03f2036c5870b16157c036827d04f609c4806921323be425c8948ed905fe46ac33a8105101101b62c3858b0abe1d1c39f806d2586082482482c919d6206c19695348413484c8ef9097005a11241048ceb184653e4669870f058e0abc8fa920b192e19241df900d269e2104286879f076201e40524209859a0b2479a8c2680db1d1c39f8355035e01b482483192b790806888822b1f5d01b639f835503d206cc0d785870abe1d1c3a992130412308c58e8a8f00c20ac47b88c9704020ba49b5806d06324fb414f42098b0e425c2c591df0e7e0d540f481af039a4ecc99c85730c4e194c350870f0e0e4b8c41b883d115e0c242fe858722523a7487a81f11002162c8ef909708920d6474d8e990abe15cc3a382e923560c6433a81050c52098c3eb869105ae0b6444386490412150c3614309a12e3a6c74c830923551a8661382cb15250c2608286750bc607cc3298449005a0d64387870725c620dc42088010c521f5c3da82d705b2221c3e186a1110a048c1848543113604b40c581ad01ce2a32961c5870b1615842b98cc1198a305c1658a851e6a1c543889299258643741e483b5005a410493b956702fe1e7c5ce884103c6148c28994e91d9610749434f35a426477c84b870f005a4b8c905884107920ed43cf900d2ace47d2428c1fb10a1360e34f86550d92233445a4cad879203f263cc0d5053d21463a3873f0e4a1714ae2885104da09e42af85871b0640fc8a482bf18f23b62428c5c510a257124c6c88d116e1952428c7470e7e1c942c3929d10a233ac40d8319035e05a41aa8ba9065a3302428c58721b64124428855f0e8e1cfc16482b3059626348e78cad06aa56ecade4cad8892331465d8c8d150a1c4c06a9297053e3cd481f817f0a462e72404c2d9274620224c6d0490b0e1cfc74e898d229256f46568301239d57162c39210ab830ad464b55bf85860ab4683554399060b0c62e429b8536192a874d0e918454dfe60b8c270642305297ac07f0219452e5cb82b717394516aa18124a24f06bc0dd80fca227078c0c84d838e7e444c63c87470e7e4e5c6c15113a22632141928c4ea2270b0c6c193b318be0c94624510f825e50ca824c7470e7e309c8248c150632309c8248c15035e05a41aa95caa0930c841938c1727662dfa79ad2e31db219d4082883705fe200416c4c798e8e1cfc18c81af02d20d5463c82bb1afe0cbc5f14c79990a0cac62d4c1f8cea041416c498d8abe56fa4c5c6492ae917160fd85c490730e647d54789805653e22e2cc1f18f2162c2e2827b04f23f6c80f90431f863a749718fcd106e08b43ec910f27b652a478a80431e6a40a22e2c58b0b8a08b4118878904fa3f4474e8fc68f1343dca808f728b8b1d1c39f87250ae6443c824865104fa2634642898b186a3f4480890011f6e17fc14d92e31f8e20dc41c85930f12171434187d6a093403c8f0921521324ac49718e9d106e43dc3ec9048a21f157c2ae828d05560ab432583ef14f141269ed94a91ee6010c8f68f3587ca4bd274ec55f0aba57026c1c2c3058a382c1aa81e914fa0cbc5264c798e8e1cfc1e487290b5a157c01a8c7904f609b46c182bf057a08b411890492226443c79a87131d394126a8095bf1db23d126c1c26d04f654ec6c1808b00ee09940178e0b06520b0c5c84e0b98be0cbc5c34d83a2964514830871303062e5263cc0350e8e1cfc1e4872907720f142af8d830ca209c463c82bd045a08c470590f921e63ccc3878e9d81ee2b72705d5012b7e3b6479d4c798ca20f2404a87470e7e) (q (ReplayFast.packedGroup 6 0x1a8ca1d56c989725b2425d56dd84ca023407e56db992a0abc65f56d9825a5b5e25296d2adab04bcb69c75f28655b46370820d2a8d5b3e2278480ad9b0cb45d341a195ea0abc585406d83420fec03656cb8b860e8ab64c40d29f55b1e0ac95e8ad8b056409692dcad87076c47886890e6652d2b60cabf05522a7ab5fca3f05522902b5ecc8d27520c841968c8b272e2e5a647ccb9056a323ab5dc0632d195ae658582b516215ade65f82b5192954aea9586c4ad6353b41c980aa834307ec0d047a38f4603aab56c4a70eca15129ccd3990a7d038e00c801501c5577e9e0853e834301b431f81a12a6754ccaef96ad05760a9c54c56ad950a0abc53f55dfaa66299453382a914d954cea9982bd058e0ac46465533aa660b041558c2c834301b431f81a105ee577cb5682a7147e2a8c03385c300da18fc17b8aa30c3256e4552946914a25ac4b5ac3f7153d5ac63ad832f039e514427f94db103622240d187330f8a503413e880ead5b0684aef8a3b00da18f4537863f14ce0bdc53d9469149a189c30c95b92d5a0fdc53b96b529da5ac2b5ac75b019e12a40e7945109fe222cad788cd072602acb58c2e914d1577e0369469034218f431f82ab057a2bdc6178b8103ae018c063809f01d61e9c446863f28d22e0430c95b92d5a51441fb8c32abb304fc17341a180da18fc17b96a70c3256e4aef96a903425764b5894ed2d670ba454041a180da18fc30c95b92d4651a4b52863d0562018464781a12d630fdcb5541a18c4e12a40d08c93018e1d6c0e7874d09fe58e4a5f95af012a0e941b9943328ee04a4648847f09020dbc22683d0abbf2bd461395d907ee30843af82e92bbd5abe254876528c55ab661c82ab14f95aae54682b119295aa651e82b116155a9e6128a9105623262b52ca4f05622e5ab51ca930562326ab50cb2b054e2c12af0d5e1057e0ab457b569f8946360ab4bd69717215a7665394ed19d15a6e09687b9119a054411880aaad330184a764c41825e3102b4bcba9057a297ab0ac1db03ae29daa5bd4b7057e585298ad3150a815a5664182bd15b5360e2de8d82ad2704b4b26569183b2338c3b684a52bce593c09481a3025a04bc6538cd929f652e4176840119c615144438875111623343a3873f0e9a33a425d961d0b861b2c20687271036337c67587330e261332a1dd43b07bd530625284a91b5d2cd66c2968d1b3927e6096964e93ef4ea4b2794ed063a04a459a8d1f03c65352437c12f2c9d027656080c70a62075c4fc89f71a52530419e812d28fe1edc3dd880d10aa1e543d395b107ba0f7c084808501d60de4ab9809d0f0d06861ba8d392d1a21bc0d0885907bd5a3ea768d28ad1b04bc69c92f9a5f20542b45c3f919c55a266758ba92d0f13fc19690488a2f145c22e568583b62632b41cdc71b355a0609c841cacff04b41ba86a308d621bc43988590f7e4f9c0d08150acc75964b31567d825a50ca69cc4a9025e34e295ac1a3256959ee09695b0a7d3075419193e8acbf16f40f0965e8a3f1d1c39f83290e4e147c52f4aab95560b0469453ef8eda4fbc41a56798eca54bab3bcb351a5101b62c4806ca9832b046948b4b00c604b4a8c81d7298134e61ba8bc98d3a11aa59acd39166a34d45e4967586524ea2b39c7690a8959c6096814cacdf1da429e5333a6661a4ab36c5bd2cbd59ae28484e8aa5332fc58881db2a5159a60d383deaccf575c6525529962232fc64f8cc30ed254a2a2fd519094e517a7c4d2591f1158a66e38d9b151e5706ae08cc0a9d358a4af994e919820abc64b5659855a0b0cb2b96591a0559965888b0b056e2c72b30d6612cc70ab41618b22acc32d2c1548b2aacbf128c4c6565d9af2360c693565b816204eab2cc1db0c4e12944c6565785860ab42de8d06931b1da44c68544acab126c2538cd4aca7528c0a656518ec2509ab27c76d2bb959363b495dc8e0f1c1c44b564b8976103425c5649997e0adc64a564782ea05b420e564582a24b5e96b86c4a98312a4a604fd79e063f5c1c98fd8a0530e348145623a07e588c80f564399720b345435641a07e3c541c99028ac7f1d94b1c52659f5a49141c69264ac7b1b2434f8aa985d62aa2b1dd1491e8a0e6489b563983be128c2a29637a57203aaab9c5972ae51b363668c00ac6b12a43695633993e0b34540563185e2329c58e812d2b3a5774b17c7b70e5e58b640682e0a7f3223c42d853d0a8a13b40d093f8ac57074c19688d6ac5357cca748c22ac4f0dd42de9264a94f056ca5394c4ac4b496c7d18f8f07123e0292dd25b24420e4491d525b871a0e5c92d419d8db2176a0c6c18d033a063a982c37308fd054e2559304829f054c0cf814eac470e2c814562183460622aedc4ed07a11b0eaed82bf0d85576e52682c516fd3a86afb95db18462a3c1588c96861315cc1848c231d422a3ab0fc38301ba0a7a4c5d60500aa262ab0ec4bb09721134240561b85860b1455c561985860b1456156178ece509ab0aca7b058a320ab09c2c5057e29c26e3cdc705860b141568a98ac23124424e8b56aa87550c15d82bf1af9555616182bf0c02317a16ad4a92aaa0b52b07c3f90971509e0ec9426ac1b0be425d4d9fa9e2367c5b9560b95b60b046be5609808e1202afbd5f7058a0ab415f8a668ae715cc46f82c3058a29b2b03c765103557ceaf982c3055a0afc61655f3abe6) (ReplayFast.packedGroup 6 0x12342a296fb1115042631f8a8f135e4d443248cc90c8e1cfc3a6810919c60c1c67484b1023a1b6c66c82f30b5a04bc65386a300c6124c42143078c7e04246718a8f0c9233244d79351060e3364199c49503ae5aea183c6490c8e1d3416fc4ab08f1042631f8a8f03ae26bc9a886491992191c3138109023a3364247812f018e0dd4a2783df08d621543979484823b1d3465441098c7e2a3c0eb89af26a233a425396ad1116042466c82eb2df6329a084c6490c7e332454780c70c4e075c67496ad110e21541ef83732e0642c2042c63f059e2a3c66996ff2a760be431f82cf163a18fc1678ce90c923324063806d135e4d44a9d84a103ae042466c812f010a0bac6758ca705ea33043b3811c821318fc16781090c9201b44d793512a76191c3a68ccb194e04b419e81d709423324063853125ae51fc09e8ceb0f6e1054abe879519be056c5d441638eb61a2436241098c9218fc1678cc9018e54ec3138483163a04242578cd928764e8a084c63f059e0424674411d867a1a7429887470c4e5bec42b87c111320f740aa84c9074a59ac66f408580da18fc16789af26a254ec344875b0d3a04bc0eb86490c7e33240638531135a26ac31382eb194e0cf4b7d947910ae1f0444c8103023604741ef83dd010a1b8c372837b02c504260eb84830c9218fc1678cc9018e14c44d689ab2a7608a4146862700c64b5c1758ca7067a1a7c096947f0f6e1eec40688550f2a1e9c17082df07be0f7404280eb2ae6010c08487e10fbe1f743c888210ff6026c16887672c2e225c1838332a5af1d6c34482eb194e1a7c96b947eab4b1494393553589fa046c29f93bf02954e8e1758ca6a163018cb4e4e9ba14642c41c68f28859f54ec17c82ce99b7434432890ce90a3104cad242cf859e0fe44284cd599b62c7c24f8cd499b712a466d4851ae1654d4b858e9b0952214266dc49d16292146b8595352e163a6c3b185bd0c92590c298806d0c8e190cb5b953b0c4e0bacb19965f067a04b434f8d83015617ec46988cb11aa1ef44068897106651fcad88a8515160764b48834f27460c0c3858cdb15062144527966782d24d7ab2fd7071a71336e09681d90ed60d243a3873f0236521c3dc882d069e0cb439288509997084caec42cfaa765c2c1678cbf05f2544458d8ce50c92331c29882eb03b21dac19c87470e7e189c65296670d3e360c46588d5112e17ec419834f0e161c9467342cf8c86191c324806d0e9a0b3c25284970946122c58f8b172d5e32a458a4b198e8e189c0d2815502b60f7458c83a5082a13aa654c4ad08f10b3e16782f92a7526c61048952859f1da4a9d82cf03c259cc44588cd136232a4b338b1e99530bac58649b1859e0784b39888b119a21b4b7f80d50ed2190c323864900da26c4b2f8ca9025a577402c96671996082431a8bab19b64f0466a96918e8e1d342078680accf16f4055565f85d654ea654c1e12ce6222c46687470e7e189c65496670b7a597c36385fb0e225c324d8d691136215c469c85bd01565c3e1b38363134253ec4cb42cfae162c44b7f970b19860394146953b0452076cb56888b119a0bac16747db88261a0208bc69f025a076419c888b110e224c3dc8811119a225c419814d02a20b8416f80ab069e045c01e830329521f6c16c570d8e4a32aab5bd6b7059a55864cd857088f3103c09ec47d08f204f41c1552986ce0d8c23c42cf8ed20b3c64f95290fee53b405587d92ac15c2e17a953aae1314ac3a3862716262c3451e8b17067a04d434f81df018e12342a294bf1116221c1d2886d112e1e5423484c902aa10042758b18ae0b1b2cb2a8b14ad5f24dc2b849b1936215c2b48c99d0ae157264d48570ab8b216c9f3553b8c7e5c04184953b2b89571e28384e2ab8b18fc660863f163a0fe431f8c2300ce338c252876d286604a40968ca72e165a42a9dc63f2e020c241fc97012b8e1924a9d82c90b82019c65f81db094a59cc4458845119a0e841d183732b9257146618769286604b4b8655c5894a5c0403686c729da5abcae284492e0632eaa9dd7012b8e18fc0368c212e123094a9d82ed2e0954ee31f97012b8e3084b848c25183654ecb86c2ed2b895c2e323874d13160b9ab84cc1703b21294b39888b119a1d1c39f862726d659b49d486c70bf61c44b8456fb8d4604d43a3874d10da5beab84c725184d4f0624d81db02364f049c5553b8c7e308c24d9701182e07643b5830901aa1cfc09694332b76016408d8b7f03c654ec07e54ef893604bc70c94ef086a56eab80c02f2e015c1e34e886911961b22b82c63f0c8e175c324873f0e9a2bd46108c191826076c25296730db6222c256886d0c6a3072b81d4fb06ce103c9a85701a6725bfe31f9496a6d716f49b556fda56e11fab7dc4692db7100434046cb8942126458d46c78d961cbc36356b7922a15c2927c5211d71485eb6d8c2099332a4415a8c98951b5adc5464f859f0a493c1cc9216adf35b041558d02adef14945cb56f5adea0af41538aa2adeb30dc1558a7aad575aac61056a5ad4a2dfab79ca890562306ab51d6a3184d4e6624b81d509fa4e62b40c47f2d0211e2b78c08d04c95bbe27596ed83721202b75c12d2b395ba60ed812d2bbd5b9e067943b826a50eaa09d41303115b960979426903320643e756e38656575ab70c32b11ad524ea4994deadbf0cac9d4543b86ea))))) (q (q (q (ReplayFast.packedGroup 6 0x5ab444588cd0586129c3b2806d0f22189c64985bd2cda02ac2fd860104fa30746964c9380da021460d82eb03b6129c31f87910a76189c2de966d0bf65554647c27d183b3ae41e48521097640ca60dc02f162f18fc29d9496962700d403b4b0da5623f42547c32917212a2e3a3873f0e4a0f3c39349f98c0204b40ed8769065e4f04a7a8d650fb635ca4d6d3c103461cba428c50f10a126a63a3874d2db63862397c11b27351b0e4fe82c3146518ee31d89fb058224b231dc2c3058a248231cc63913f60aec4c74639857e0b0c4bd42cf8d865a5a0d0d4b72d290476b099602810b021417c811c810b068454782cf010a30741fe921683430b3c31d863d0c720474042806d0c4e1d344fc872f16160684b578b13162232a41788b1715162c32397c74d00da047416786390c7a18ec25281db010a189c60e89a9195226b40978c1b00ce50cca79964f0e5e1edcafc8cb89837305c6088c190eda2a1a4fcc11d010a27e40d082f7162127e625282cf010a324c60d8c1d191e019c4fc82af193e04b410394332c5e56724fccc8d13f23222647c1db182e304c79a812d191e29fc370937e9837306c6488ca1040e019c09695dd2c5e53ca649c2ed0239323e60b8b7f0eda4f024d4c9a92ac12a3e08e808505ee54ca167c11d05f22a3c1678b1d010a325c08e94e918460bc4653820700ce58c4b454a8786ea2a1c2a24c1d85ee047258cc5990bad2a3e167811d010a3a8454782fb2b812a2e24596e6950f52f4a1249ad997a30741578c92935315c44ca82af12e523c68589048823b04741fb82cf010a4ce447849a58ace15ac32548d7825e1a7425481d90ece0cb446b9427105a21b4466957a901b073c406834e91e357041fc8a8e9043046c0ec832d0a02235c406c82d10621ee43e488208d971a7c096833f0eb6073c4068795112e5464ad881572da10c6e096869f2a550476167811d06360fec58e431b823a0b3c18d83fb19d10c6e08e82cf06360fec671431b823a23c418d86cb07f60b3c04289af29d2266605a85252962059c0b28069224d1b8629289a48d970c6c47886e10d961d941678ba911322662370c6cb0dc1269e27689a58c363ae2370c08513591b2e3a3873f16310c6e47882cf010a01b43138a8719c632fc4d4921719ce18e431e876703b24e3c6638531063624dc6598321069e20a4a82869f05d6329218dc5310cda32fc0ec87670672339c64a89a5134e1d1c3138ba7065a0d3c41688311052204446682eb194a04b434f95032b6238d4a828897041a05540ad815719661b8466e831b2a8e0994049868709d61b1420986ca950f23c408e82cf010a2a1c0f186df07f62a2a36fc1690dbd2a2e6608ceb196a0c849d44a87894e23c408e82cf07f65a24660493782d224da542d687174129fe31c8747126e0c5c4b7c17104c909463a3873f04a123c608e873f265d227627f969b11161502128c61b1d310476042825108f204743e0d6b9147911e664c8cc2823b02141288a8d2a660b3c0368479151e2454542938f05d62a0434f87c115120474b488a8a8f83076c3a3873f11e22c645494479810a094454684a70eca076c16786272b8218f464780c72d5a222c44388cd10aa0f7c23c87c1056a5ac464f47c183b65ab444587b9094e51fc6444479810a0baca994251810a094417a96a684a3021412882f52d55094639f93b3113a021423c82f52d4a129c0ed87650a560214750863d05d229941288a7f15022a0c543896f067e04b40ac80cf0f8109460428ea114ca0b3c3a3873f04a25a8c58cc61b0e49299639f893712e306bc1aa496f94ca5a6c5404251894e1d940ed84ff0a82222c4b78c15064e09424b7c2b12d363222128c96f182a25c412849378e8e0c6223cc7650a560b3c042806d0e8e1cfc58e8a3d161624dc57084790c7a077c062938f05de2c4cb84840f1632221ca288543164242c6276947096330cfc313874d10aa509458c83730f2a337e0948480913b1cfc9d982f511391b2e3658b1f2caa3392365c6cb2e0a33424ccccd3194e04b49e0489d810a5a9cb5296ab0eca5c140ea8479113a13f49c5811b28ee4f0444481a3025a1f140c380e92d652276b798c9088f35aa457a42cf810a11e416795d28fbb15b432546df8e8e534c4d5819088f3021436f864d29d20be423c47bba77e150236fc2f708f3021416795cb08f2337c3dd80850e8e1cfc36f87dd113a56948a5489d810a1d8c09693c109921b7c3ee81db11391b7e25381db0a561a7c096833d0ec602143a386272d5a56eca2f888b110e07c440888cd2a0a225cad896bd0d8a1b7c3708105056e083434389992a8d337e64482b7193d0b3e39f932f059d33662f486249993148c0cc489d8e8e1cfc74c8627113926b617594e8935717c46f8489d8bf659b244cc7470e7e14843934857839e150444588890f721f14410d62102991fee29793df0dc621dc44e47dd998a0adc64d47bbac920fe416747918b32174a322c2b7172d19062de86c688f3021417584788993324415b8cba88f3193417494e886f7191432042cf810a04263268ea105ea5a0a042c28d2a7608a4167808501ca0b4c3fb87d905f218fcb45863f163a076c31f8ce9094e1d9414682eb194e04b434f9433021254ba183c059041104760f0811c82134f6c40d40858c7e0b3c036953b010a042458e411d8eda) (ReplayFast.packedGroup 6 0x2a6c15e8c3085bf1cfc997810900d2021439f82df066651a417a816686674ecc5dd42df85d2021431381cf013a18f453282df153e34646868cf119ea1d6c3728531018e0cf4b6342df85ea0b7a18dc4ff262a203a16fc4a70eca073c16f8a67154a227454a42df857a30e46178c29185613fc063833d2d89082654f82bd1865059e52882bd170104f63b2813c821301a408483f900d20b7c04282ad05860c6c5d8816702120214326806d016a4d6c10487912cae596413e82711fb10c6e04282c3055a01a416f8d070ec6340c09e8cfd02ce148475c85fb2cc50b7e0b380690cae04220b3c069010a0ab415f8167186e0bd4adf42098be2098a0b3c16700d20fe4084416780d2021415682c302ce3424300966282cf021415682bf02ce0bd4619416785ea02140ed82ad057e189c61c86012cd904f625381db09fa26b408d938b278209e408bc88903461f140c3409d85ea3a82034c0850c7e045cb808069013a2d2c5b982c107f2292204ec0692e02045c04282c3058a2d241fc8a4080d302741fc809d01aa059c0349701022e18fc324808500da36bc6bb82bb18fa53041048899027908263b381d91b0a367459a8d3900b221cc1048833180a0ca41a7413d8c7e36bc25d8d9129821d9c51693510c8e19243a6813d082a369c3d18999180902760b380692e02045c31f86470c920214036874d2c1618ec9a8831b013a0b040ec8767158e0ccc16f851f15a20d3c69c887110610cce31f8069010a5c04b058167022e0c6c04e806d0f2218ec9a883090c7e191c32487470c4e4fb41608acb158e14c40ec960b0952112c56a8333096e2b441bf968d07864962225c76703b20b0419c87a314be0f2c9ab8ab3063a1bbc1a788290896225a3d1c329023613dc40643338a3610541db84e2813b18fc04284a90e9a0c2446f8649051a189c6ad8ac100c60ccc04e8ccb1ad51e3e00980dd28610c6e6bb82c115ad059e0b383f902ce01b431f80692e02191c32480850e9a582c184863b26a20c6c16081d9158e2b74b70882d10da23342548d3915a20b7c565816308971a7c1758aaa86371d34042863f2e0201a4b05806d0c764d440b386470c92356c560831b05be0ccc6b5431b8c9218fc034970100da021431d935102ce336439f831b03ce582c6bf8d630d12356c56080c703ae1d6c28e854d00c612dcac28d712bea1b8c94d827b04fa1e8c38c431b8c7e01a4b808d631afe0214184960b17c60bac16a8d2882cf01a4b8081170c7e02140368daf1b6235dc3ad832b0576076463e834f105a23340b3886d0c7e28b49a886491b0a36bc69c96911b39059e6c895fd02c61a7c1758d3480d3059c1fc80690636493c04282c3022e5c046bc8d6109420c6c03680690c7e1e443c785bd191d0c6e04282c32e02045c6bc82bf18b2189c2fd84a90b7a0bacb2e4167810a0b141619701022e18fc323864900da1d34b0c863b156e2afc3b1935102ce0b7c25485bd2cbe2aea0b3d701010a0b0c1629619022e2afc03493ed010a0b0c1628ab9094218fc18486270bf6360c5544069810a0b0c15f9701022e01b418d844b07f2035431f8cd918b235ec30087db13ea078c05a852301fa52ec034816729ad1f6e6bc863f1ac212843c7cd790f2212ec2de929088970c6c036863f19b2021416282c32e02045c32386490e7e586455b8abf158a180422581530f222aec1bf962688970214b8082c3058a0c6c562806d0c7e18ec9a88117157e336422546c3864a4e5c556444b85860b1455c86012c321cfc28e87911a6e16f425b92972b0a13d455e431b810a0b0c15f9701022e01b418d844b07f219243a3874d1af22f844fa8c591ab235ec3b1832f26a214c430082eb1a4e1e3c37186c28f1f1a7c19e87470c4e1d3444b88db0e3613e4361c7db1add112e04281172e020b0c18d83f90e8e35e45f08d7b1ac2073c19784a102361a2428094fd11c2238c43387c908960624200815502b635bc27583b509cd0c6e036863f19b2021416282c32e02045cb0c863b157e2b1452b93510c020cbc18d961b0a2a48343a3874d09f21f6c55e431b839e0cbc250811b0d121404a7e88e111c6219c3e4844b031210040ac815b155a2af42839414860f391c69c42d58eb6073c250811b0d120c6a0d0c50d2619045e31f8085022e306c0d08b7905862d320d0cc1b022e18fc04281a112962d2c25182c10576292458295d72dc60ca45bd899915dd068660d8117010a0afc1618afb05d62cc4313969f0bf61804adc8b4e822f18fc29d8085022e068451994c105aa582c6be95432bce5b8c1948db51332302a0d0c63f022e01b404282c303420b54361961926a21da41758d2b025a03543a3874d2bba01641048be513f24f046c088991ac90b5608b82f50343021431f81a1005e550a08bc9a90452306c60e8b1701aa039429d863f051a021403687530c4e2a3c64993510cda045c6949677060e27da08bc1db2d5a222c46684a70eca14ac34f94ed2a5e02ac362805d295216e416a87df2dbe045c3c74c938a7627ec9d489f7065201641048968951f0bac4d4cc1b183a2c5c06a853b0c7e021403687530c724d4454789a9041201644fb968e951f01b4042863f0c724d4406a874d13520824af294fe93531d944d48c9305762a3c9d44c9398b635ac5f180672d2251dc6b14c1d8a7618fc0ed80851836)) (q (ReplayFast.packedGroup 6 0x41b25a9d46126112d361c69026966b1da4a1b4ad795ae2f4c18e8ba6962f129458f4aef86520c7c65a4ad786520c7c6594ad5815a596a4b7d39312de4d7a568c4a32a212b1e41081d903a62bb2561cac306420cb45e94ac39a9e0c7c6044abf8976104425c4abd8dca0564a09871a9577514497b9444951f120c5474ab7956e0c841968bd6956f303c18f8d54956729545624aaf871a4062555c689093213ec9e74aa9890227c23eec7dd1f112a9e254947e953f1404a024a9d8eb6129c991484380c616f434e812f10852a66297869d26a5295652a8a57064e2ab254ac3212ca12a3e16f844a94ab0c841968a5494ff4a542a3929a94cb13c45ef4a5f83c21512524c6232675045e0ed853f022e577a520d6370a8520263b2869d091a202251fc75f2b5d27e60ef960693ef0e3492e49ad8bc24bc24d4c50d083e1162361c4a90d8526662478d12923b129c24a8d1092373db407490089223408c1c9903291e3061453148df8e8e1d34b77489d96a60dd45b1489989fe524a439d43d0741219e3b3834e90af2f846a083271af521463b39600904307840ea81db15c9203e91b8f9f071a495a406d25b1f451fce8a0828f220d1fb63f6839507363d923f6d1df072e3dc23efd20523b60e647b647dd8fba124c254849f1b151f76b088b5f090e2d9a3edd4b908951e8e0f180b301f91e462d0837e8e3b06c496146ed9afe2f8c1938d428dbf2f9c2798d74889753c4a894307a4ae4a2c1c98f9e85bf54a4b7e42a79692073c5f0420d85160c6413442098ad21f720c7d24325320e2c931418d8b7a3e9c92f838d247d013e027838282cf1a741ba966908d5054e2f88264827b03f406a94e8821331fc2458c72813b023c0e54069810a01a404e820d02125784b504109810a01a404e820d05ea598204ec18d00d202140848167054e083409e94e9013a320a09ec20d010a059c1548109031a0bd44fd813d1332063409e81e3041a02140b382a902120bd46be833f00d235fc3ad818f0dbe350c372832502a635dc12682a90dd9054e39f862702a635ac1f9852f0d3a0c1c6ad418f85ea35f46bf875b03c61d1c6b184a10d120fe46bb81db09f606842a08d43111605a4a6987b90be2112a09ec20d010a059c154818d05ea04246be8be307f2063c6bf8d77027a22646b1418f810a0aa46bb813d1ac6129c3b281cf065e13fc0c785411a86222c444886d118608246b882df080210343f68d6a8ddb129c0ed87650e8e189c1f78d5b150e5ab46b588872b5a205ca088d708d970d9c1b084548d87129424f8d928cf30e64787463b801a09920b3c18d041a01a4084863b1776270c68d808507f2059c68a8d0529d25b7c4cc8d1c8c77083408480691a36063404283f902ce3454b3a8d04813b0fe404e4351823614043af849b10ad08361fd818c83431b9419294b4831b01a4042818d0342083415582a705ea28ea0c7c4ff16fa063c40e827d0f924fa2106c069031a021451f82bd15ee0bd40d0d6bf05560b04591418f865e2df41a894de831b01a431d820d010a371c33c818f05560aa40c683f7157d0636036808505560aa46e38921271e2b1419f874703b6129c0c68a570d86068455c84fb0d124f3c3728937155906863a3808500da371c490938f0d861d6c31e8ab70a6254cc3138851157a1b8c27893cf0a82222c44388cd112e1aecb1e418d894e076c3ad82a905560cbc27f8541110e222440b87c511862df41048aad157a068455c811b0d12063413e871c831f02146e3867900da1d1c0c7891715322a949c7832b0d965ad2370c4a110411b2e25396872d8641245288a9b09e2214454e418f810a371c160818f07ee340a0c7c0850cf2189c0428dc70c7a0b0467d8d090eb6129c603888711121f14a5f83a50a6254cc3a3818f176224dc67995050d3e0bac677418f83ae0cbc04f84ff101e4fd40c781551a02046c274850d19f918ee03480850c76371c33c86cb0f220b0437696f90eca129c60388890f8a29fc679861b0dc23ae45d884ed013e4fa23c8c6cb010a01a431d86791b8e1d1c39f8a990dda5b042538a7f152e0c7447846cb810a01a431d86791b8e0aac15486cb157e1bb630d93ec8dd3004c1c146cb810a0aa41558dc714fe2ab436586e114ad1b2e0ac83230e5e094455c46798cf22a8c1608d068cf30aac1548ac28c7701a4106c085041a0bd4b7a4299893613f4aef420da672027631d8657010a059c15582a70f22027431d8167278a021415582a70d960ba4253876503b614ac31e8705010a0aac1538627027a299417a8a6f121e24445348a6b049a0564096820c813b18ec03486570139083634f833f019e38d43f988d311360a6405586c50dd21bb41068577266518ee0b3863b0cf2520c04282ab054e1e4617a8a768cf318ec0428167054e042417a8c7c8c7702140b382ab054e042439f863b0cf2520c39f93b30d970bd45264679a7660bd45c8463b82ce01a439f932f013a299431e808505560a9c31382e90c760bd453e463b894e1d940ed852b067e13fc2a0888b110e2044466881716fa246c48e8aa7155e1a7cb3d80cf112e1b1433c86870d9506860ba81a08a3f13cc0ad92dc88971d543a98265011603440e580fd02520cce02c815085bf1434a0a420989fe1d946e2827d2989059e034808505be4f1432b82f502ce0824afb813d04a2) (ReplayFast.packedGroup 6 0x219e474930b284d191e1a386470ead065e0f180b3032d05ce2ce837e82df05cc0b747018e3250fc433417582ea1c0418c416f82de007aa20d441069d508e0ba94228dfb144427146f98df21bf42b854d7884212ea479c03111e552962368416a91b1aa436d53ef850a529246ac5e1075911aeb39948d08d51fae0f987ea8fcb07849f74233840e02ac11987e511a91aae1a286ab0ead534e34b874d05c2081415252d989524b62a63c4a9015552fe163876b186944d602a94bea25f172c2e385709e7b44bc89a83931e79530680c9023071640ca788d039204a0e4c1c58f112b46406aa5fc5a9070552f6358847ea75b0d9c20893ac81b318fc96a80d9054152ee2b2855f0bb152de1c48f4ca96b08941728756a53f075c030929ea94f089496a549786ea2faa33ec67f0cfa1d5a356c6ad0eae19fc24040d981b2099aa49d35d0b3a013c02a92d4a923167c1125485847e413aa3cc1d1065e027c0c554718dc613d438b546183ba0b0418e806a97bf0cb45ef545f8ed62d4e0f08b528d4b1a9c3528570a87b0d4c0d3882d0f725092a1dc1dd292251fa6d9c1dd1b6550de35484ad0db5212eab3884b2abd36ce6d980eea84f0b345be4bc9825e12545e453e5a7ca4c42a12c1d7298d5056033964c91d31da460347ef8b7e1d8c06293110fde23a2a09c7370cb550462a8947500012206354847e8a07111c97188810a053d3e2bf88850cea4ec261ac62d018a51ea616cca11e9e46441cc916e94f330b461a8a79056a316a650cca107360e547a545a586fe1e442d28756800f19cc00349f7a47a27dc7d24c2d985a0b3415b8a66985b30b415c8a6ca80b527415286490f21500600f93ad00920a929f6c36506c20f428ecd277253212fc9434c1d8ec630727b5d1d923fa0e647b5516d90e2216c0b350b1a2da42c416682c119a545b655c8acb05862a22858ccbb2c36358a6acd0b1248d35568b68d591aa94f8e34e84912b314f762b3804ea0e3409c8b8919b089241c29edc55d0aca18929dfd17107323d42635cc6b0b7a31a26f4ce5f1bd239a29d1c6230e554e6e0e8832f013e529a9cac1bb0166444a9c5c5c32c694e262f58624a6ff1d1c39d866aa6ef14843954c2f8ec630ba2e6c0bd033117262e585c70de5049e2e485cd0de50486093800302414cee2ce85d68bab160c2b285eb26521752999c76903aa5622991cb8117220adc5c35317a5260e4c92e531586422e12986c181030a419a97bcbd91a7a0c9c6ae52e5970e317c1938c4895870c8460648579586215a96bc7690ebe35fa6d3cda71b6213e46024d7198ee320427c8b8e99f713f46b848b9917233ea961d15722c60e2c8ac52b18af64b92950c0292ab9375e0f08dd690d713bc435429b8be20a6a94dc63728494a2637d9396a4ff16a4b0244c18a5a1302203c35f080d118e2988462909f14c4427526783ea551a149c33f0525346602596089927324cb39498b805a53e22d1c5a31315197e32f8d18a4b71d942a05259801e0054039524f802e01ca90bc03120d916662cc85850bad45e626b8176a2db355421e843f20ed452e902822d21e1450602594e2a237012caba4425a45a431421f84252195431e2e0898c869b05449f1834c89cf1d1c3a684810372139a440c881107542c6943843321b9353e0c08125000a028a5b1cd4f16c64dda836c5890405409e8139077088641a2813c447088a45da687c2af0592343a4b1c76912c659ba7cec0d501f93cd603393889d33076c49f4d238b460882686c12f1a4522e668682af059234523f5c5e70fd622e2728c76927ba196267dccfb18b1391e5828afb056e2bda45ec8bd16f938e62448c6e9a03340462d429b8b460a6a71ac5990b0e175a5ebcbd72b71323e78283971fbd2b5e6098c2115ea53b4612429983aa046c14c45a18b420f9432547ed95ae323a3efc7ed0fbd371645e94009b6b019c0a84d9d9e16365e786838b1e25364e1cc838d24cd362e2e185c11b2d22f645e8b669b0b021c71c4d7995de3302658ccbb17420c7c6584d75888610ac7ce4d739fd6467c8b9907322a623248cb4d7189de2e32021c043272935966188c55056e31a26adcd5b1e423c9c2188f309ab7356c22484331f39356e7c184351ef135668ca844920dd35568bb916f088241a26a7d377086a11248b64d39915e19cc3494d2ba2f23d3c1c991909a3316642c185d69a270acc5914d0d9aee0acc6814d01989e0c7c5c84cfb98fa0adc6194cf599ea33ec4fd82b3137533ee16482af138533d64c78975056e25ea678c2fd29f612e2677c2e705f92cf659e8f531e9a0e2c7a54b3d967a0e4c1cc91688213042424884a318dd2c1e67784a3094a2c1a677cb03095231fa665cf4f22de0e348bc4427999648ec92484272465332e6658425087a4a22665d295086249fa65ecf73195348441cc91e0991f323c5f04bd397a632a48be838922e532a61c7839522d132867a9839722e5326623684b2992f445413b9164958f09cc950911a854f2b1c1534c938ed23972647cd41064632fa639c1f9003d208625d96cf09710a9e41082a695df2bbc5d4831d17a930beb3985bd1cb930762de865a9837431c21890a497bf056c2798e5097af0f1c5ba4bd3a32245e41c5916e96eb1d1c39f87268d87542c3618b5b093a2dd25bec76b06a52de623f844a96cf1dac32c4b63a62e))) (q (q (ReplayFast.packedGroup 6 0xcde0208ee71c024dcc12282431dc60e646f1430b888656da020c0411dd90b5e1fc806e808301042248e1c808315f41ac8343068e010472c8e4b1da654f4700802b269e01fc41b8e1d0bc22f3473a820f900207c433a81050fae1e1410782d6808338742f1857d1b6e2f3419b8e7525c6041433a802d06b207c441b8841107a20043eb87b5008222bc16b82d90b2a221409186910d26056418581cf2bd536ae29b946e96bf0ba41124b598bb24ee25abc5670ac217625a8c2cd1b892cce3b1882d105e233445b94130d912c56164945e8f130cf409687cc8527031ca7542578dee1dcc9ab83cb0e51047635782e681e3150ca4584ce814f047412b8a43014e2b9c1498b15013e1e245ae82c516662d6c17a8aff01e2019470840f18f122d7417a8aff04ae290c1498b15014e2b9c5998b5b27ee2d843ba809f09da13cc5ac80f10dea17ec3914b3384ae290c1498b150f122d7416280a715ce027c0e883eb16a2031c31580ed269230723c4c77f04ae290c0538ae705262c5404f86b903a20fdc1f68b5b09761b0c5a887650f12031c445888d2c7223343d3806516ae2bfc59282ef16661a7c36485ad27720f2c1cc83c320312d5e1558a3f818a03b23c4c7650d721b0c2a24293814e2b9c3c48b610eea2d7c5ae933916b628fc3b29467036218740fb8aff04ae290c0e885431116221c446884526321e9c1498b25277216b44048dab16ad0a4e0538ae704ae290c0e882b1018a03b404a828b04960fb41494dab96b61ae425d86c300ca27e41d0869726092d7e3c48b610eea07dc57f86b9014e2b9c12b8a4303a21d8c2df82cb26722d6c51f93330a861cdc44588cd0d861b2251fc4ed09e62d6437a8daa8f1328fc0fb8aff04d61ae412b8a43014e2b9c29d84ff00ea12ec36180650b863e7c7d083c10bb619941da83c91ef619347d18f930f123c3a12bc2f504ae520c5ae425795fe00bc59282f716be16fc1598257147f4ce45ad4257805e2c94316865716c2095c053933315cd1fbe89a94b885c34f6c9c24293a8ca2d4212bc0a715ce13fc1fc8b5a814f029c08ec2f716bd03c60ef80f0814f095c01793c516c2029c58a80b916760c9435c946905ea2d7408e8aff0c0245942df93db270a458a12bd3c516c202e459d86e5014e2c543ad8b25049a51a499c82e905ea2d745ad8b3315fe5784295869f040e0a4a05cd2ab2765029e99c82f503ca519c5ae80a7148600bc592862d265e1cec5ad852b278a2d843ad8aff0b7e0ba49cb8b3316761a7ca8288b12621029e5ad81e528ce2d749e28b6127661cf439f87ef05ea0b840ef8aff0b7e20245ab875b05b602e424180a7180d02e605c80c103760704070847f032a2d441b984ed0c5628fa05cd2cf054a095c95982df08fe02e40dc81908fdf0bd40f2946716ba2c9457f87ef05c30ba4599428185020b8204ec261011a0272704c4a50a89381615c862d0ed239744744dfb8eb6081c9c54de78afa15e42bf929c99f315e42bf9292993b494490d4bc1a71e19aa3c3c7870421082e1058784970b2f341a18345170a081c5e04a839cde397c5418c9d1caa379c75d874b06861d0c1a38e8306023afc392871119f1305e07480a49507305c6fd8e4f150609ac7418e0511561e74709802902fe02a2702cde71d762a0c13583470686392c75585e11d06218475f4dc38f3e366e4568860982f0a0c541c3431cbe379c75d8e051b8637ec7048c1715063a0a60bce091cbe379c75d8e051b8637ec13e8bcd038e06d41a283470682327c1038c171c4219446cd8eb7049203f2710c3411cbe379c75d8e051b8637ec13e8bcd1c120d1464f8207182e1d543a18cc1048a19aa541c27d056e0ad47108a8307f632d2710c31f06425042704ce5f1bce3aec7028dc31bf609f41a18fd3068e0d046468c8b07a23a0c190831f2dee326a702cde71d76397c72a8c9d04e23a0c1a383431c09379e72f8343068e3a0c6f3937d1caa32741368e0599160c047374de79d06397c14282891caa32747378dfb068606d40de83470602384c0c8817f175d32765e6828f1ca9206e31b96e6833f128c3b285c3040e02ac40d88cb033e58b2303d30d1f66060c7ee404380863ad4303817d2a1638946f3460780863ad43038c9d1dae0ee47024c9d80863ad43038c9d1c0b38147108e091cf23bdc97188410f6a04940bf8e969c8b09aca674e09aa263bda64ec60700863ad477b95130afe399c74b83cb1de6178413d955b06d9181e0218eb5004e00ac6f38e05048e4b02021c3c507660f0c7028ed71de60d7403f85e11c1205f402180291c41010e77b952b1d9215eca8186071c8a165c0218e791c41181e2bd8037193a10842c5823b0b3e413c10185d70d7209ac32686912a92181a704c3c31de60ecc76b85e1078a381403f835d006e16b41dd85751b5a39e40148e091bce56847648ef72a06010c7668e44808707c40214e09878a38142d68dad005239e41e18ef30aea0eec1d98ed70bc201fc1ae8e090726155c0f880090faa540c77b552b8a6e14e40b94e2587163892a89c4491c41382629b8539007a00fc704550b8a6e14e41cc838d02fa05cc7644e79820a39e2a81c6751cf149763a98741078619aa928d25d08624942205c673081553f6a7e908b08624202a7ec44908664702a78c77f0cd550fe93f80e122694c2e27f81d5279d) (ReplayFast.packedGroup 6 0x3f6c93d52fb86c60d9431e83e8a4f7268c2f7836106ce12ec928d27b246e10c49474fdb8d5212040dc81b10329268e24b849f12911cc605e83d08bdf34dc2b785630ada0d842b4836306ca0d9c4d18a250a5a13d451887710c360f449c18729012a02d405e83ed0dee24acae48a0713ca031c19d8161278a27d40ee82c1063a03b4a3e85ef0f4204a4398885509020f7c1ba8a1c934734dc1b08365092e13ec2778a2b0ee2186c1e88729016a02f437b89291346278c7ed93c513e53f6e3b693569f3302e41fd8f279266005c1b08011121a01bc0318dd7268210bc2158f209baf0d841b38f271f3211147bc4d3782d652b25b3c36106c648fc7be8393243919761b0836323ba47a41c68f6e850f24844cd82ab137502e64af8287033101ae05c816b142214b40b489e1067606ec0d7815500d624940ef81e70cba27bc9e28a1909e2519c4a18a15269a4edc9e3482f86c60d94313862b07d2280232ec0b9037601ac49281e7050e4fb40b58a1102d227840aa865d105e188c50c482f8eda077c29689e10676267ca308831069606b232ec1e106424bea035c06b133e0a1c05c816b142205a44f081bb06c20d941e885fb0c46187c50c8a1509e21974417802f13dd20be0f0832129e919764f089bf0cba27bc19082b727e1197600b88f3033501ae14380b902d628440b489e10ac6006c2b6836106ca09ac133806b13de520c1e893c50c4901ae1b0836503c21db418e8dd7137e4fcc50a82c300d620bc45b83d10bf60fbc5b3862b14010a1e05c816913c206ec1438a130cba27bc9a4876d012a079c05e899f05820c742f7465da8d219723e8cc632852519232ec0b9037602d449281e7050e284c0b489e1067605ac5088155017a28540ef80950a5a267c162947d269a029a143c0b50172249499c89ef050e0d2e9a68942850f05540ee816913c20cec0dd81e702d6284429687d10f4e06b4469881d012a1bbca3e9453059a0b1c4df8a1513064f6496a863f0efa0a1c109865d1a6e4ee42e889cf0696120c2d680ab142d079e1b18365018a031c92840b98172284c0f38194817302e47ed935f13c13f6e9c28fdb13dd4e164a1930d03321db405e94b1133e24949abd4611062223c603530d894e123c9868a170d52283a9a6c36306ce04b409792e8a69302d4492530d8906123ca948a0e8173250ca568a110ade0d8c50c84f1017227849868a1705ee27bc19090490906123c50786a92d014c3605c89e1295a284450c84f11286076c253925b112620cc98689ef26230c8441a530d9112230c0cc80bd26191cb6070872ca61b02e44f094ad142228644cf832529a251a450a40b9a61a02e44f7530d943252b450884f1033202f44cf832b0fc94bee1b0836507a24be62fd94f4a5d3273ca7d8a0ea4a3280439689be978315742b385c7178105960b281949fb707940ca4ef783b62a74a92967a9de7039403a4eeda87e4b3a773cb9d058e293a564cd61058e2b22771c3ed226935c61908aaa99f733ec6b847218a42116a26dc75709b63b4a38fc7210e3e1d5a770c3ef22693b5e0ed81e116953b4e33e841c986730cc63e4e6788da116a0cfc69f033d31a67338c6890e7128c2e188729d9b012ca7f4ec989fe0754a064ebf87f222e275dc4db08b530ce53b82b9186517ae2f485eb0ead3a4674894e89d6f129c09694f29d6b5a1c5264af795ee0ae451d4eab9a0a0d5274bc1b103825482748c30900d238ba741c32914c536661648ab89ac74d442b885ed259d354e5f98d631b225a1c6cc4bd58bd217b49fe46ed8dda2b0c5ea832d1aa52b0e18f8ac2861b1a8c09792f9061939d60d992ce95972b2c73a8c689cf3525473c908d087a426a73cc43f0882478a73ac2c71ac539be16582cd18a930de61b82b914f5399e15b8c309ccb42ac21c90a49cbf17d418c4e4f84f64ba223ec6a908f9343e687843d0892433a687d0dd087e4a4a67ecd0f19fa0acc6b14a9b95360ac41578ab8953733f41638a9a95830a9496a806d19b12a862f68e4e91b323645608aa09a0b06cc1524ac185620abc5604aa195420b1c6824e598cea0b624d4c9a908b939561418df082f705ec08181249687029c5a142538602553c1294e4fa71a098c04682a4892b125409792f9179138be06a82a49c4b0e94351830d08d20dcc26283e90c4e225a231c33f08c64a6a143c5ed050e3b62710d67311162114a724e1d8b821da425293e49c270cf434f889a958f3f447ed8ac69c2302143354e01abaa01940318af49bc71ad4aec43e187c244d26e2c225259601349674db7851e1e1a269c4d30839317e2548d82975f0adc45e47e784ea182c3f3934c970b0564193818a8417082c53e82cd18bd165694586512519082e16482cb1589010673a8e91179a07c43a583430e8606d40de8345068e387408280411dc206540c185951cb2392ca9b953d1da63b9c3948e0106ba01fc13f871500520cdc5e58bbf04161e5a2cacbcd06860d1c5c2404180822a0c1e68e1d1d22010454181c7036a06f4700819102fe16549a282431cca38bc6f145959d222f341a1834703ee1654a9b8e59170b3994180828f175d16567768e91179a1d2c3a18345068e3b9c3928711172a2f2c1038bbe866f01fc97d40419cea387419b809500823b9ca9b8e59068606d40de83471d220644139817f06022e6c5d781f71709)) (q (ReplayFast.packedGroup 6 0x51444c48a07145a031c16580ec91630bd4928895d018e118404a836306ce25441e58a4107ee1dfc9dc89670b5a077c032893301d612943d287b9108a5bac9f0865992ae53ec4b04461802e158c2b6836100220d8c17a93ed1c82241c4b6895108c218944a98665057a01c459e4461a4a2257429889510bf60d8ca25861f12b225a4165862b0eba196445d88b1111e216ca828edd0d2e4ce44b381df1c9a2cd42a18965090611843fc94e112c1241e72093ed0bf60bd40e8890713263eaca25861f12f2263c19386e527a24ce44c44fab932617ec2b1856d06ca0d9c312897307ee0cbc4c494f51d92261c36e84e2920f4fb417a89070c3e4eaa483ce4127da17ec92885630ada1894a25826b03a24ce47ed890705963eac51889e50ffa0c9c8b04fab9f56277c5068a05064e53d2483c357146a241c4f3945714593f6e1b28367295a138c0d78fad8e760d527d5c62b1ca213fc793c4f314553c362df929e9c834fb430d925114834ce41ff429d803615b43a386f704ce4b3a00ec7750c3a2904452801d002e006c2b6856901b2099c0bb822527b206cc0e481c105ca0a72520c61d003615b437b82671482519a6a6c36506ce55a2631c77f0c7e512c1a3856f002e15b42b49467035e06cc0db94ad25aa1c0ca5a4a9f8c562cd2520c1b327b122963ba897126bd1ff63fe84f909fe28923fec96709e225923fcc7f90a0213fc50947f992be13ec4b347f79e4e257a3e5d03d1f5603a48cd47aba852266a0abc92102ae18fc3d546ab90fe1f2c54f465d8d5254a21d0c36306ce1a7c34e89cb29f627c2168c6ab0d52272c4f88485026a4edc29f4157a89e1934490925113da031c146836106ca0fdc4fa81df02ae1ff41e880950cba266c05e895b05a227fc3af84ff07422902168d3e906ca0d9c38282d109e6504a168c1df018e14fc44687a718c603ac0328e4105a215443fc88a48cbb513c1fb89f506ca0d840ab89210ffa0f4400d801104d602fc32e872b13fd197669b89f3012a49444f681df018e1d7c6a684f11482223402c87a71c821fdc32e4e4186c20d8c930838d24811ff62fd861f0c36266c4ff87fd12b60f2c0cc47fd89fe1ff26a6d4511a9a4d5a555cd3713e5055e1e381568ffb077c3af854311121f141b28367065e51e49cd8ec902aa27cc36e84ea8ba3144c29189f313de1a24a38415789da49444f68921289e0fdc4fa81df018e0d8c1b381570a4a144c29189ff13e627bc3af8d4d0dc6222c44687b9108a1e9c3fe8a4101de02542e889fd155609e44cd828b04aa277472989f129f657ec4e545d1a81a17423fec157289e24843fe80650ba317444bd47fd8a4a27fc1fb89f51242077c92889ed0a2627cc6a6888d0f4e222446186e30ebe148c4f789fd0d122aaca388fdb27e21fde13f827b18c5055e2768e411242055c1d0c0652851055ea2783f713ea4fa449081df24a227b44ad9335111a1e9c44588450f7213b41e48f0d0136025c720826b0c9a031c47f828d06ae0d8c1b380ef1f5a08a42e882d113fa1fdc3fe8765107e51849dc85ad07424f841bc89f10f0a53ec0ab89cb067a04c496e5461a59227f44fa93e912b64cd4443887511162114449836106ca0d9c3b889ff28c216cc2dc946513de149c25d8689097a109c46a926ea8cb13b447f84210a1a0db44f9839f02b61b8c99383a7099a0de4203546193ea4fa429888ff06ae0d8c1b383a127c20de44f8878529f6055c4e58789127d3eb64fa93e9289e09ac32680170ac60d842b4801106c60d944bd8071281a27f42ec85c32d963e247ca8fad29ae53e2a06d3e924a227b41b183670eee4ee42d693e113e253ec4e596eb127d4fa6252893ea66b13b4a28853f13fe125c29089ee9e1b390492889ed1242513c1fb89f503be031c00b836100220d8c0fb897b00e2019478680eb1e161e9c1c4888d0a7d39064ad925113da2484a2783f713ea077c063801b06c200441b1836506ce266c05f809f266a17444fe87652c72150c444888d0f8a1e9c9f48c6313ba508c4f98e4104f640a480f53359242005c008897b00e2019415e8f048f571eac4bd940d2669514e8fe920b0856477aa27c9fb12424cd4162899b0f5650a60fb897aa82755a44f94a9f953e24faa06c9fb058a4fc60fb899a8a17142c69b4c2f93fa128c617533592424cd4031893ea66b27ec49093350ed24fc44fa533592424cd44fd53f7a7ce27c299ad25113da031c9f889f503be03bc3d3888d266a23a29f8d25113da18ac063940d01de1e843d4885511764f9c60e89f113fa4f9635484af2a511eae92889ed13f618ac49080c705961eac4ff875d281a51ea3d5c7ab10bb1bf44f947aba7e2248403289fb059649444f680c727ca27d49fb940b10ba1eac077940d83ae24fa9fbc22913f6158c2b483670a36175c2e08fa727e712fc7cd53f184524db29f2c2cb0dfa27cc0ef80ef0f4e223447493c7090613b427786cb13dd1bf61b283670dea1bf29c5c5131a6d49463249250a70b2774371942313e54d5e4f98d3712b54d261ba86350916513a928c36306ca03841f44fdb924224fc030897a9f333e6416382af122d3e6648982b512e917be1fb80b91f3217bc7ed9250a6830d841b3927b250748bc21a90a4a4f70d8c1b3927b0716494c21990b2a4f74a0c21990d4a4a3268c1b08367096649427edc36306ce) (q (ReplayFast.packedGroup 6 0xb6c92880170ad20d8c1b2836726724ecc52482f50e7a1cec39f82252aca3a5c1528481018229042958543110e223442a87950f4e23944c796991465239640e897d130a261c4c8940b098e386240ec1d711c913ae00e84ed24a20bdc4a0894b129a18ac99c894905ea24d4165881c826b13ac9e28135126513ae3ba80170ad20d5417a81b3294d04d600e84ed24a21dd41aa82f50269045e073815708c20074275890105d2045a480c2e91201278e0eb89c98596031c315947a826b075c0f281ed12ba25444b38969018e01843b481350a8524060eb925112ae27344ed81e505ee27643ad82f512ee0184480946713ad2406063862b059616fc9ea44eb89d624ea40ec5bf1cd513ae174815683130b941124117a78a255a073c15708c2007427681170312039c27582e913b513ae2759339103a0ba44ea48e580c237aa40ec3270dca07447649451157617ec444824b0f8a0a2c04a8b8489d7512c17489c8826b0b2c9e640e7826a0624a25801d03a2494400b856906ca0d9c16d833d025a4ce44f580e713be279429880c728a2221c3ca815502b6278c275873b0e8e0bd41aa82251a09039e096833d04d60744276925106ae0564193881d1202281c3af88e525ba150418d945501ce193474e915e91cb129c24d848f141628044588a02903b0c9c0ac812d067a0b6c0e880170ad214c406387890f2a06b447287c3103a2e14a22809504960a2c0fb85fb044a537c97f875d0ebe28b24f5c1d1141a27ac5188531018e05643c488932bc60bdc51b4135803a494409a80c7128104d60c4801d026a0ba449d4135a4a22d64a25813502b224f25acc531128104d609a8893129e4ce4a288948826b0cf416d944b03a215bc00b85630ada15a41b18367103e1f34094813505ea08944a7893d128a5114240824b0e9a0a82483c73d090118764a394231279045e0ab811703130bd49d5411782ae1dd41aa81b3022e187496a93b9047e4dc41788906822f055c3ba83550362512c230851b003a0744276925106c60d9c2888521031214c4063811713ca2524509833b02b2046c54e96530906122423d8a1c953b0d8c1b3812d025e1bae4ea85b5a9f6287208bc5b5127a045c4f045b5818e0cec0ac85b5142a2d0c9a68769261a4b722dac33b0a6207442b785630ada15a41b18367022e251c4a58e530dde1da431593c7128a221c2408697112d045e0e8836106ce046c24d853f022e222c3dc814f01d22d8a0c4c36306ce277c5038a0512822804729811b0936280cb7494fb1399007600e93391255007627680170ad20d8c1b38d83121a07542da892d0efe0074a25891f0dd606249dc85ad28ce06cc96a823f044a53ec1788927101224ba0c4c1d50bf61874a7b8930803b16d4496877f003615b400e826729124f6200ec5b5125a1dfc6c1890d002e158c2b4836506ce508c49481891112519c0d9890b25aa2a74112801d05e22d6254ec2ef05f62464720892e803b24340ea80170ad20074112893105e22a7449741899b0624342da892d122a39341b38365284624a40ad80110efe075427687c51186062470989310ebe1b8c38d85fb277209149904e4d865e229449845b58b6a0bdc4974e138a42249408d890a8b6b1da42768d83121a075492889230a86223c315853106c60d9c2da891f06761bac44d869f0d3a25c648c94fb124d1bae1b283670dba1b94377893112521dd44b884ea8b6b1da42768d83121a075492889230a86223c3158531289624542da86eb12260bbc70989188dd716fc15f93328b6b0d9c1b2942312520bfc27686eb0dce0ba448c876903aa150c44588cd10220d5c48584a72dd254bc055967b022a164c2da92669b074944491853109da0d941b382e912320cf417b892f0eca1a7ca34892d0c561f1c44388970dba559449486e30a4a24c23e3c765094614f2230c15708c20ba448c8d8305ee24bc3e393c51a9a24344948e4187ee24ac3b294670366242c96a84a7040a549c9bd4d8392320bdc49787c707ee24ac498946928ce24340e681b312162a7496a888b040a2044a8c47c7a4a2248c49687c7125e564c3b185bd18c624941ff8edb0956120c493965f1215318e49685bd124618ac298836306ce12745af8375124e53ec48c869f067a16f43b1801706c200441b1836506ce242c0378d83298e063446588970dba1c242718931114a24a4377891e96bf0d841b1836724be487c21592548f8f24b492889230ac615a41b183ff1db612bc17d892726da242c48985d706ea019c2e08f8c88c3055c3e38460949329245178769146529263b18765145929064c48a2f145a25247868a1c92cb28d45068a37129e210c51148b1895a19723feca3513d628345158a37129e276c31587630676058429880c70dde075caf447c785ea005c2b48b5f0f8e006c2b693b30e7e4aac13382a08f8f0bd405e93b30e7e005c2b492ad1c8111860ab9251003600442308095017e512c45881f726723f6c4b28a4914821ff463187c6948329245208a1913260d841b3936d129e01849a14a49802e15a43ba8a4906aa1d1c0d98e4196be0a924b2c15708c2006c00880bf24a24ce40fb896507fd29067938a3092cb1dfc30f93b9120e1b643654953930e13cc4c449078ac615a43bf861f16b11f1e0e887c7170a25e44f289df13ce0b2ca6647c783a21f1c3e287a71112) (ReplayFast.packedGroup 6 0x3c60a589f50742248400e89bb08c627bc07889fb0c0251cc3d543a181e217ec0a589f50ebe14ac050895b08ce00744dd833f06c20d8c1b383a107f627ec316840707de27b49f4853d27f2221c44d88550d2e4f9c4f884810372444a231c0a112b6148c07885fb029627d43af80a112b600744dd93ed012a0e8449080c503be150c44687a701da02f414343a1814202d44ad40f181e227bc1d0846186c20d9c22d40f1884202841d080f10bde27ea1d0c0cd029627d43af852b0142256c233801d13760cfc1b18367074217444fe84611116221c3dc889708c627c4a7d89cb127e5bac17c897a88c71a8c17689ca88c313b40a589f50ebe03c44fd854303be0fec49043a18142256c29189ef09da03340a589f50ebe14ac233801d13760cfc47188db111e225c29e86970473120c242952913e103c6078801d137618b432680a112b6131c67a82ad27e103c60a589f51d32052c4fa80a112b634dc4f984f1047200744dd862d0ebe14ac233833f06c60d9c9988e51110e0ab442a8875112e266c34b80b3032e4abc0aa848101e213341f789f108c627b211cc01d137618b432689212552077c728414b803a26ec073840707ee24fc4fd875d029617ec1fc89212552530c45d87a92871052e050895b07ee27ec3ae851d01ce00744dd93ed07f2025405e8921133618049a540e7927e075c0a540a181ce27d405081d10295028611c80a113fa1d6c23380cd003a26ec19f83a101ce27d428f889f02b2118228fc53107d627b211cc23908ce0d9c1b289dd284627cc0ad80a113fa1d6c1d0801d13760cfc066852d113e118620387cd09d611844f844eb86c60d9ca7d89cb025a24fa233c36506ce1b949c240e7819a02844fe875b074200744dd833f06ca0d9c29581d509fe4fa42a08887111e226ca829384819b00744dd862d0c6e27ec1f689ec8143101c05089f50ebe033407389f327d222c44f8801d13760cfc28f8461825e24fa203c01d13760314067892107af0fbc4f640e7819a22c44f880a113ea13fc3af801d13760cfc1b0836306ca0d9ca11850d13ba138ca5681590e8e06ec1f489ed019e115449f84832625033605089f506ca0d9c4f780cd28462774193836706ca508c4ee8159127e046c9cc40cd93de02844fa84ff03aa05e4382836106c60d9c4f98527019a27c4a7d86a9139654a449f812d0906046c85990a5071a54d2066c4ff03aa1d7c24293df29161502050c3f713f64f944f880cd13de140407389f30142052e1fc892081cf03344f793e513e20d8c1f5850713da24fc08d83752165033625885150d9502860ad852d03a200744dd80c50c5a1d7419f836306ca0d9c9ef84030ff621ec43b86ab0f9e1fc442c832708ce4cdc76e924b065e1fa200ec0a1003a039c01789ff02962774372895b019a0f5c1fc80b713ea2aeca2c8ec887af028400e80e7005e27fc0a589dd0dca033423089fb12b6266c3008ec907f227d211cc1cf127d052e050801d01ce00bc4ff846113f61d741b38365284627cc4ad84f9019a052c4cd8601298a238c44783f928a227d20a5c01d01ce028401780cd13fe256c1b38365284627cc12a83f9016e27d414581d525f1033600e80e7014200bc4ff895b064e0cbc4ee899b283609543a383168143007432b885d04720f1c073895b09d627d411c925113da056c27981d50bf614c41b0836306ce4fa429f888711261ca4311861b133627ec3158769131a16c42db80a1245e3acc90e84c507ae0dd444b87cd13e21a5c66f40a18e520e9c1d484f303aa4fa429f888b0f7223fc1b1836707320e2c92995af0796069c0669025127e052c0508ecb080e20da394c4f303aa4fa429f888710ea17ec1b0836306ca4894926889107161cd4938898d0cca27ea275c3f9003908e600e83f904710a762848d4c84730d841b382390e4227ba11cc23913ea039c4ad84fd084213ac00e80d5053a27d41b0836301ee0f249f4880f0e521dbc25d423993ea1084275801d27d22f5c717836106c60d9c9d5823904761c747c484b32ac61202275c0e712b627d40ea801d01aa0d841b1836506ce055c4ee80b707a213b499a85110a42221c4f989ef10ea23740fb89f117ae53ec9b882a482af2f5ca0d40e7803a039c05981e31f3a045e00b801103ee01ca073c01d07f6007408b80d50036039c1098e2f126e50c2073c01d005e266c0ab89ff13f6180492889ed0c56158c2b686250c72039c263c4ed0a4614744f789f5092e258a230c3fb0039045e00e83fb022e055e00e801b0ada4d6c1338bd727f904d61b08365016a14941e84117a4a2007401789ed13f618ac4e5899b0ac615b41b0836506ce27fc312875d0c024eac08b9165231645d48c1832513ba3b7ca1188b313e6230c37180e7097e1c5c218852313dd045e00e802f133618043ae833d022e09e400e81e301aa0d841b180b501fa091cb114117803a00bc4cd925113da006c2b6836306ca0d9c8ff91ed23ee3a8c1eb811704ce02d45864117a4a2007401789ed0a62078c06a836506ce508ca6a89f302521b8c26384bf0e36238c1fc81ad1d3227d2073c0b527d900760ab846101ce045c16d801d09da04d427583f728d225b44b381df0ebe150c44587b905ea2544b75893289d70b6c09a801d24a213ac472895d12da25a43ae82f513c62542472c01d09da0bdc09681d7067a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x22fa360c53b0971197620381db0eca13b42a0888b0f720534073c36306ce04bc09680e68cb31d94203836306ce1b1471f85d18d3e039a2d8c5bd13ad16063af8407128e24cc49c937b03aa05fc17a932f111a24d448587a7056228fa2a1c36306ce1a7434f8658898f18dcaa844c5943653ec4e9449d880e4c2c9e781db1265121e1c586c088470de4203c36306ce120c20384232a5211ec39e81b10a9a1742231c7790a9911563158b508847101c241856f0ac615b42b48463090e251450e8423254a1b2c51084a1141d108e203848306c20d9c22a848712c215b42b485630ade2514203836106ce283c08d92a3214a108c8504487880e120c365848688c715bc2b1856d0ad2122c263440788c6122c23184070a85118e2318515080e131450e44638dce16c4241856f0ac615b42b484630cba1604507446388c612742038a208dcf268c50946ab86720cfc00e89c08d530dd494d464b944a508c4f2460d8c5618b42f7ca0724a227022d8c515090f124c2438942880f174420385150b62250a203c4830cba14542d884068ba7031c49245d1890619742e884a5095228ba2e8c4830cba2524251894c8b6f285c28c896a8b63127c241865d093a25322c0c49f1289150e2b785630ada15a4263451f8a4614844b644eba672027a263c4a512891316249894888cf18b45044463942e12a44a144258dc61d8438c44078952285a1eec1bf0ead0f5e00e89be86f3052c1218378875334e445443a1803a25d21bcc14b0022493a1b5c36106c60d9c64e838b24fa10c494942d180de052a14bc77b265d0a563b095d7143a5b944a4423b914e56aa11cc2cd057200744ca414b829609141b083631f11052e1b0823b1ef6052c2b18569052a08c4115923921fa08e417685d8852b0d841b1823b2436158c2b48f890bae17641f6865d050f26141ba897c849b09142eb423b86c60d847c485630ad20d9412293810262175c9d589830c9a1994135880d1286019c7c9898b1e5108e600b8569047608920a5c36106c6332a09ac62d0c56282c92889c482630d841b390c5247a03b68698433250103aea7d8a2081cf276ca7d8a22819b14ec00b856306c215a400883630ba603340398f8906c60d9c25c8011002e01cc04f81e9275602dc1aa871d120d033617a809e81430cf419f89b8813f00742b1856d06ae0d842b4836306ce23fc4dd833f014227fc04f80e713ea14ac9f480ed12b60754098826b080e03341f786fd01d60fec31180b713da27cc4fd864b09e61da4b3995af150e4b749fc888706ee27c409488550a6e11ec24083dd0d2e1d143a886a9074e226c30689fd0dce1314b3685bd246215f49784131814227fc4cd885d003a26ec09889ed019e18dc07389f501da256c0ea93e90a56027c19f836306ce056c279853f110e215494d879506ea04a44f883fb090227ec35482ad185d04c61f7809e81db027c1eb80a113fe027c076935b13b903b600e89bb019e18dc05089ff01ce27d404f83fb026a27ec2fd86230ed2266c12682ad29020a52075c0a113fe1bf44f9809f02aa056c4ad85252961039e1fc809f814227fc00e89bb067e248406280eb13f64aa404f8095026235344f9852d029627d4073895b03a2056c1f580ed28fa27b43d084eb10aa4fda073c14b13ea04c404f809501d627ec49080a113fe00744dd8257017a039c4ee942b1335052e05089ff026235344f9809f012a007407592a913f626ec49080c5003615b40ef8ee501da13cc3d0895b263202f499b82651336093411c4131813e025407589fb124200744dd84ed02963b944fa409f814227fc09889f50a364fb4143813113ea007407592a9124202844ff89bb002e006c2b680110c4609944cd809f12b624fc037825700c627741268f38850f02844ff813113ea0a744f9801d01d64aa41b28367050e3f8c25f8fe4850f04c44fa814b003a03ac9548fe88297028428d89fe826303ac4fd8921003a26ec0a584ed1dca02844ff81310a2227ca098c921003a03ac95489fb03be26ec31684ed1ca204c43b493c7283a02847358575258e221c98c82970b264cdc2f1887513fe23fc1ab852525e2256c373889084734d644ee414b9242077c00e89bb01d627ec31692a927da17ec9f48b34826324840ef80eb13f61da400e89bb0c5a4aa406284ed278e39acad7888d0f4e0e4c07740eb803a26ec49080c5014227fc19f88ff06ae0d8c1b3864d0ee2033411c89ef029613b429285110a36256c4f989f503a2056c296828707da27b499a888b110e223444788550f2a1e9c1ef83dd02520ddc1bc837507520e9c4f8853729f612044e586970e8a1d34168813113fa1d9444d86e7098a03ac04f809b001222b43ea85510b721a2c1b5858081d70d841b380eb071a405a143c3c9029708e44f780a113fe186c066801d13762484062833f06c60d9c6a693ed07ee27cc4fa83ed0a5a077c27789ed02964fa44ad853f02b6221c42a879527060f7c0948375155108e605089ff0c364dda0a5c095124202844ff801d1376006c2b680bd04ca266c14393590fa209344ee40f189061092050c0f1029627d4050895b09da13c455540f1829627d43af83a11242077c2a1888b0f72221c23189ef01e2052c4fa892103be00744dd875f0a56119c19f836306ce033444b83ed0d2e27b411c8a8713e253ec4e5947f127d) (ReplayFast.packedGroup 6 0x3ae04d86ab080e18342de87f4819328bc04d8949153a101c1fd892b03ae018cb22409b86c60d9c34e869f0dd500ee01d80c90136259c1b0836702bd03261fc809b080e005c008806f029612ac0758115126624344b080c907d6257208ac36106ce146422d40eb813610841b083670b6e116a066c941025e280a065c36106c60d9c06580cd06ea03ac08a812300c624b408c892e82470d841b18367129a252c08cc5bd031a12fc92a411586c60d9c7c584bf1f0d03ae2038929144e251c4218a28819b15bc2b1856d06c215a41b18367128a28844938a1f1436018c2de93f30319032e2b785630ada15a41b280cb06ea25145108927143e018c2de8f9481970d841b183651f09032603181d7080e5a32050c3f71469026e01d809b1462101c1fc893107ee0fac21184ab12c9026e01d809b129228bc050892b019227041f78a07019e18dc06540c9814224ac3ad81cf153a2414203835706c60d941b39251003a281c196962b0a6220b4418882910561ee43e488491186521c08a811907f628b430680cb034a03243cb80cd144a508c28684e313ca52b43a295050372120434e8a1c819b13e499394c503161804ab340a1953a101c05080cb0c1a28b41f68a070c6e270400e832d00c6585a065c75b039e2a74355836306ca0d9c0658a250a1a52b4271815503721d1436e848115322872065c75b039e2a74355836306ce14b4371815b035a57a444d89d50d3a16d2050c0c7018a17ba04dc42306c20d94255809b019614541e883f907d60fdc2fd84eb03a60cb405080cd08aa28cc4a588d7143d0336485892f11ae249a065c095095602dc1fb83eb09d60cb405080cb019a235c4a582931215033649782931465032e4938293143d02864a08a0311ae282a04dc1790036004404d83f9017d026e2b1856d01360fdc312409b86c20d9428a83d081070d941b3861c8077026c230803b0106028404f81331452101c27f875f03aa150444588cd10221ee417489d32a323adc055822f05ea261a050c4072d0d020e20380832d0e027a041c349003a056c371840709fe1d7c0ea85411112230c00d856d010609ac197826506361c6c13e82772229020e1a4801d019a046408a84ff0dc6101c3af81d50a82221c43a815b099a4c9c445886d0a5610841ab80eb01960ba405081230182069c04180c5018e030c47d89b9137a002477b8e2510ca546a091c1d5080e13fc3af8541112614ac3c48119022a222c466842106ae028447e92dd025e04ac0a1815d08122194b1f807f0011032e1a4801d080e13fc3af81d50a82222c3dc888f112614ac09180cb122e05343c482e91371032e08c8115080e13fc3af81d50a82222c3dc88930a560d8c1b3833f01964b743c48129025e061c997873d09020ba44e8429186c60d9c4e694fb1405061e1b1836712e1032e06780cb030d048e1a4801d122a048ca4189ae830f020c060840706ae0d8c1b2814d11ea248c3c592fb07d2213417a892d0c4e0eac48985fd218d05360d380c1016e0ccc0cd40eb869200744e2833f01d6033c0628a0b07de24ba075c40703aa1504449852b06c60d9c96e8789025e03ac4ec40cd880e13fc3af81d50a8222243e28bdf013e4ffc203875f0a82222c3dc80cd080e0ba4b3889188247265419f862d11361a7434f970e819b101c3af854111161ee41b18367265e1cf4174814d2b5204a4096848113a1026e2038461007613fc3af81d50a8222243e2888710ea223c2958421129a04cc4a386e302b64c9c04d84cd121603345ef801d013e24e4a41833f129618b444d82e90d3e24ea066c94d080e048c196809f29060332091c40709fe1d7c0ea85411112230c18d871b005201fc09183fb0c02252a099c36106ce143422d409b880e13fc3af81d50a8222243e2888710ea1b8c0ad932728f213340c3809b012e048c5ef809f1116233420382e905ea24ec05585c31269048e47b840709fe1d7c0ea85411112230c0bc8357020e05fc091849d0e364bb43d687af0d06178442f87d70f0a229c204869b02660df423592ea830f13fc203875f03aa150444487c502b612f40bc93f5030e0cb400e809f12721604772877f129500ee1b083670076057c499403b86c20d9c01d815f12d500ee01d87b91116578a01dc46100760d8c1b394fb0a76084620384b906f100ee0ed875f080e0d841b3845b09da150444588cd00763adc29189568077076c3af852b080e0d5c1b08367102200ec0ae8291025a1a7cb3d80ab2a32053436281f5020a15dc1178593007a0094970845b0f5a13b43ec88010fae1504a548211110e18c4a82429186c20d9c4ab815f8a46116a0aec6770d061b1201dc81106c20d8c1b3803b00bb42841c690ae8077101c0ed875f0a5610841ab836106ce009422d84ed0a82221c449803b020604943d6880102ba147c0b0815f042223f402e878484231a7cb3d8e590d8905761ab836506ce508c287895911f2255c0ae95a72a3100ee43a84ed004a1084203836506ce4f4c28f94230a1e25642a189572a0a1b24b3d87892a320a442c78105007608bc10881250f661f8228fc40706c20d8c1b389d301560e4c1cc921888c3118428f8407129e076c51b876508c213b42a0888b119a20443dc842106c20d8c1b3865d022a4e04360845f29f6276cb3d8eb7298e16e432c867507260e6434992191bea)) (q (ReplayFast.packedGroup 6 0x2e40758a12817304640d6803b0172032c050875b0dca0bfc203801b0ada1a2427d82d1003a09a48e6914706020c0a08cc4ed019602843ad86e5067600ec2038119098a284c29581e6823313b4289821103a2032c050875b0676101c1b183670d1203ac29582d1003a027c0f2830f0d2e1a7c1be848113720584094811903b606842a089971116221ca3387b90f2a275c062814d08d50c3e276875b080e14f4162888a860b118423389bc86071c6435088e285a31b940f08d7081d7028406586890eb61b94512852d019303ac0648a2c81d71a243ad80ea858b23340b141e783ce28043508831113618dc4df93110039079e203925107de0fb44df8925142a23a431693c883a30d8c1b394fb042102860d68187019600ec1b18367143225b405094fb144604ac518886b271628aa095c3f905a1039e0f0876529dd0286065833b030e06b44b681d1014228c42858a2b01ce0bfc1fb83f90ffa24c2073c52d0256101c92883f1138e28d41878763113e1efc4a783f301ce509449840a18142061c0d6896d03a2032c095803b14320cec2958765060628ac0b084ef03ce221c43a8897281e13341828a0d24a20b12182c4050bca13bc0f3888b119a24241ab836106c618dc315863307aa271c51a801d063a26dc32c861f0d1610c497892208143061c0d6896d27160282181c187035a4e2c4b640a1830e276c0d6896d01960c0c5188a2b098e14b40e8812b067602844e3830f112e0c12187c6370c5a28341f88a34860b232c0b0852d03a204ac19d840706c20d8c44f8815103e0c3c4a780ab2a3216b414792c2814304ac928801d141a0284414834f03b2253a050c52d03a20cec44b862b01410c0e0c38a2b0a5a06b44b681d1019604ac01d8a1906761d9427781e7110e224c44b82c5106620d400e42c5858a271a0f3c765066507461b283670dba1bbcab28a2a835b00ec0c382ff0676032c203801b0ada05640d68a1903ce0744518876503aa15044438893106613ac287801d04d20c0c397894e86070d841b38305060644748908431223d143e0c381ad03a228c401d8a1921f6253a275c7650a5604ac19d8897058a271c00e831f10690b1631b862d141a0fb451a41d18196061c0d682c503a2131e3b180a0858b0d941b386dd0dde571c51541d1830e06b40e883eb141907460c381ad0142061c0d681d107f224c20e8c5310196061c0d6812b067618ac0ac81d1018e4d4c073894e83cf04ac203836306ca0d9c27684f709fa28ac51894ad09c60fac1fb81b90e8a1b745068a35090214c43158763144645b444d41ad82f20cec065803b06c60d941b386e50eb606b427687f909f214041fc83f7142213144928a15295a138c1f581b903761d1450081e7105e1204298889b2b8a283a0d6c2c50076250c16284c5064e032c3ad86e502b20cec01d81cf269a06b44df834b1402131c1f780c51249131e20392dd07d6284a1a5c531098d06b601d934d039e101c928801d14024124b158531142620c40d683f90ba50b1619380cb06c20d9c3449378830f1bf419d80cb00760b5c275852d0dde058428783f9030e0fdc16284c5124a28540e880c70ec618ac1a59352858b0b5c275850f06761bbc1fc818707ee146c38284f72b260d84162811b24f642920c3c18705a300ec2038017002212dc168418785ae0cec27586ef0a1e0fdcac9851b02c214b438280cb002e00441b1836708be53ec03782c50b72061c2da851f121916e6065803b124a28544e785b78ec616f496c4187802e004403783d30676101c2da8915125a318c0c385bd013e1a7c18e88508b6b031c0eb80630b02275c09694a3154d16061b0836306ce16f40c68f7f08563e6a28fc36106ca188c39842c5ab2614b4065803b080e0d5c4a1894b023223dc48587630c561ce406385bd10b222dc5af87f5259a502c32a83770d161a1416283a725e1143e16b83f90a1e0fac065803b12ba248cabe83f7096e2504504845f0ec616f496c82908a1f13ac16b80cb00760d842878a0109ee146c1fb8a092b2616f493d923e8a1f0fac16b44c5819600ec1b18367098913ae06584eb144e1d8c01d8a1105ae0d8c1b383f90a360fac4949593140a16f45af8375143653ec4e992d9128d13ae1fb82d6898b1a7434f92e888d71bbc296833b019600ec492886b09de061c34f846b112e221c3e3446b8c5618b44919251122d1186315863713850df61b183670d3a1a7c26242d780760b5a199c4070a790b5e20384bb06f1032e01d8a17080e04c40658135807612ea065c3f70076285cac980cb146e04d4514850b12d61404283836106c60b5a09ac0cb146e00ecac98a1706c20d8c27a813505af4d040c74135880e005c008854705ae052a065c3eb1416146c14e9593146604d400b801106c60d9c1fc833300de2764a7d80ca8667253400b836100220d8c1fc892f00de018c1998f7d1f160e2c7d3433387f224bc0eb80c7025a0cf414e8a290076285c27b896b04ae27a40b0884f097e375a18dc76d16a50a4e44988332611057e2e189f882bb101c36286c70d3e16c20adc1db2b75050ea41809e8267221c42a888b10da4f8c1ba81a707b500ee01d836106ce1c82059c1e301663e72095c36306ce1a742e8412386ca0d9c44b95050dc6192a08cc56f0ac615b42b4836306ce1a7434f894529f624ea08ac637150d) (ReplayFast.packedGroup 6 0x26e41fe89c10eda59f4064418785ee006a0b1c1350035057600d8407002e0d84008836300e6052c0a6c6d91679050e2038011002e0394038814b0266006c1b083630db22cf400d82c7026b0bdc04f41338106048c4c789770266244c00d8407126a04b4a1281d70f72222c09a898927ca0fc44c28287061904d6203853b2dae593c29f8993013e13b49e28d4d12a62542099c3fd126a04b44c4964f028504c6203831a8107020c1fd894b00ce263a091c2ed0035020e0418123126904ae92883f51f31020e0338082824701944854119a95a24a2085d42500c650ba065c56f0ac615b42b496ae819324d415789388137141c381408380c6244a035c3992275017695c887c80771d7c2a0401b85ae01ac00d803b002e004402e8943127a020cb3383f90a360fdc499959309ee01bc93d8b6680bb0fe4035851b07ee04ac00b801100de01741b1836729f601ac14e80cb0076564c2dc809b2cce1fdc08d80c9144e24b427b80631e5503261b083630b7a063421590a68137006c06589e70136247a02ec06b0036032c01d801700220fe428d83f72b2601bc02e825713c2279c48f893d0137018c2c0405d8256005c008806b07f201bc1fb95930a360d8c1b394fb0036032c01d83610fee01744a18083129613dc0c6405d8b720d841b183671bae046c02e406b826201ac51880cb06c60d9c09583f729f6253c1fc8a3513b616dc498406b80d6006c04d81230a02058c08c809b07ee0324085801b01960d8c1b38a27025618aca7d808318be274a091c15d01350466065810b0a621d6c371840700d61a2404d84f503560324a3888db030e04641ea88970d3e048c94781350359048e065840700d61a2404d84f501920f1c53f409b819201ac06586890eb604c4085853100360d8c1b2836713ca1aac04d9423144a13d4a38813311b6048c1ea814d078e49e2064c13100d6006c1b28367019213d432580c900d613d4384850101961a243ad810b0a62006c20383f72b26058c1be8a270c5616f477c87f482c70d941b394230a162562064c06b01961a240648163080e005c1b0801106c60fdc1fc959300de063c2a3814a835b032c1b2836707ee151cac985b123b106ae77585471de9061e203836106c60d9c64e854724c5058e03580cb0d121d6c098801b080e0d941b389e50136508c51286e30e320b1447040c980d6032c344875b0262042c298870b01920576211806b01961a241b083630a8e057209ac36306ce53ec09a415d87ee564c0c74135807612da099d263078e49a2098c53b05ad042e03580cb021604c43448a0d026628c2098c131021601ac203836107da04d4ac9836b247904ce92880cb080e271c1f783ed126228d42de8e048263042c035801b0196101c1b28367141a277c503942309f604c4502888b110e21b4466887502660a4434e840308d2068c9e94133880e1a7c0b1410b80d6006c065840706ca0d9c1fb83eb1412564c50689df0b7a1a24a119293140a151c8ec406b8036032c01d836506ce13144f08a1928461d6c508852d0dc6061c0358a0124a20fbc1f689bf124a285415c862d0b7a4b32035c0cb007628643ad836706ca006c4f0942314221b8c035803b030e0d9c1b2801b13c2508c508852d098a032c1fb83f9142a249431585bd259a0b3415c83d680d700ec50c836506c2284c0ae895f00d606ac085922b23ae0f1c3889228821706ac20380cb007628641b3836500362784a118a11142613c4098888710aa21d4a0481a507b61b8c265810b0a5a1d6c2628187112e18cc317888b119a240c1ab81ad0d0e1a0c3e98863026610220d6c0cb007628643ad84c5080e121a0d5c03b142605744af8407019628641b3836500362784a118a1109e204c4296875b110e1b8c2628187112e18dc4df801d00d618ac50a86330c5e2224461890306ae0d8c1ea83d9035a06ac85c80cb0eb600ec48183570d0e1a0c3eb883706da56dc013963907f624920d6c36106c6488c8ea83c70e2248820d5c6e30eb600b40d084250e2e0caca7c41a18d0e1a0c329415d80760d9c1b2801b13c2508c508852d019628643ad8407142613c409888870dc613140c3889711121f1443a8179264e149c0ae418786720cfc1eb415d80760d9c1b2801b13c2508c50883a709e2240c065835706c20d8c31983d50c6e487493189bf0d0e1a0c00e87d717be20dc971414d86c20d941b3922524d610c493a41318eca14f208cc40706ca49d42a3926e81731a7c36240a18e8a1c9a00dc01b00760d8c1b3812b07ee53ec1fc80a10b72250a050c187003602e428e83f906c60d9c09594fb07ee15bc2b682ff0a161c0c29980cb01421d6c372833b0d12046400e809f06821e041f5959318c60c1410487570d2e101c0ae88d311961ef444b81ab284a2d6208cc6e5064204640ee81d912150466344875b080e0d3c380882d09ea23341be81628173032c050875b035a00ec203895f0a8602e404f832112660764aa5816281d70e347ba40b9835a0d2400e89550076257c00b83610ad20d9c05c8957044e413410382f512a102e60d6803b12be101c098836306ce53ec25b401b817206b406580a112ce00ec4af82d1003a006c17f856d04d21a241b0836701d644fc89c843320c503ae0d680cb0142259c01d895f0d121fe4372836106ce127418094fd237502e601d81191a6e))) (q (q (ReplayFast.packedGroup 6 0x296c2788a5c89eb16f42e08b9286bf143c24187490e8213b439381b7037e142c0ca8dad085205f427a811708420714299874f0a6a0b9c18c851f0d722bac1af85310af200b42888841107a1ed4457854110ae060c29581250e26041474045419d4e5454736435f8e9206fc18c874f038a0b9c24181f10776045c9a2844f07860ecc13585411d4e39b47478ea31d1a19d41af870f0bc215dc97845418e921d0427687270a66215c0c1852b0e26383a298c7490e8213b439385331d0a3b0442b81830e2614ae5ca8bcb17ce08bc3b6967c8a3f39f428745118af200b41b6450f8e82142c27a81c50e9e1b6c677450b89ea045c2768533036e06fc29a9591032a142c36c8aeb08ba10cca95826b078613b408b845d0e9206fc18c81b7032a14cc1d9850f1d4e3bbc25288568a1f1d240df831909da06dc0ca850f1c6e39b47438e8d1d4607c433a835b0b2e15ec38789ac8a1f14cc38988570a1e0d742528e431cee3ba476381f10cea15ec2f0859725e1143e2528ed48a171d3c0e282e705fa13d63a081b706a910e605b819a822f1d043a484ed022e10e439141178a16045c2878d8e822f14cc29a81170a2213bc27a8c088a2314d42998117180613ec5fe44398a22147c22384388a3f38b422283c31d81144628584ed0e921d0428787271b1d143e28585330a6a143c5f78bf08a1f14cc29a84ff09f2363221cc4391c5a10b42218e1b1de2385221cc4391c3d142e2768b6a8a0f1c3c3898ea289ef00f401f855689d7147495244d989b23aea266c75f2869132eabb8ae306422b92263c32120911316308861906191276006933c890f0d043bf867c88d749fca5c44698cea15ec38885e30d2622fc450880104a510ce12293448813041c219840888cf15fc221870f2b3e233a230d55f258a4baa22ac83110b61aa2212c51302d652c2211c5830c49101e029956e8127024c2fb826481bf037c00f44058a6a14449c187568807167c2ce8057003d0ff62e5811907ae05da1fac3d7062605da1efc6f50e490f765d88bc317b2206c5ee403b8dc613c444b8887007500460088d6287b700445e043d9802252ba1ebc0110df105be008816e87ab0044a0041278022049a1d0c0110b910df600886a486f70044897437980222b521b5c01118e50d9e008837a86cb0044acd43638022527a1b0c01125f902ee00880ba86af00449a8434f80224eba1a6c011271d0cee00892da86730044995433380221bca09dc01102750c3e00892b6803f004400f430d802215c2185c67f09aa107a182c70f0aa10c0e477870f0f361e7c45788ad0d26156447542d7820a19d493342d183b20d32162cbcd0852072a161c1bd07b9082635c8ad083bb075410441ad83ba06b204fc2cd013d057e34f815e857f076c70442ad83b6387214ec1e110cd0a560ee94be8523122c40d42878eda297a12bc57f061509060ee942684731db496b42278052353a108c327157908263af889882cf12440b341f3892659fa08ac48b0229079e252968483cb07cca9841d18ece02aa0d6c2b506a5027e0ee876b013d06ae3b5943a831f077422a418d8dea1c9a0c3c315035e3eb418b41638ece36ca0b0c1db093615120aec37510aa21a41ef87372b31017602e8c8682af1d94055414d8b3e09049b3414b88da52720a1c319062a17d46f8413583c218ac00e4133895a2202098c271293104ae3a6873f0db503c635385aa81db431491680f101d9048e24b8f888233004437d86ff225d045e27b850109fa36a2066c607273d032e46c8a788193319c5c48c552d0e31b2060c13f0d6a5874a5c4071959639bc6cc8a70803b1dac9f5401b9e6643b41c690ea802f005c7b2839323bd005e1c6838b1ee100460b18071002e0b2400e80c10ade158c2b68569002257240fb8988802f005c008c3f90021005e0388163003a006c203894903b22a745be882d0f72054403382f91311004603881630ed60074060856f0ac615b42b480112b92032c48a80630472005c6d99251018a2652008c16300e2004416682c903ee244a04fd365284d005e203801b27ca01c40b1876b03ba509c41693650f720334a1289408023005c008806f080e0de400d836106c6053200ec01b026a0304064801d132a01c415b8130803b027c06080c900e21da400d84070ade158c2b6856924a2007406a899d0262297c58a8085111625cc717886d0426265c31a89a11162267cb57967d025a01649e089b0813f03040648071122a027c11c81310039032600d8135022e14ec038864d0191045e038811702c60b240984117803604d403881310692193408b811903ee33d208cc0d5080e575c3d181f712a25a1c18f899302ae25e2060c1190182057208cc2f90035030603882ad057e0b0c1d0409f80e21934060809f0ed2006c4ca89150c5a031415c81df28f60bec4b940c987fe4944060d2a7026101c600d82f900e1020ea0c81bb11cd01c600b801100e6048c04181330286057403880170ad20894496818719ea18e44d78c7904aa279c06a82a50e9a101c04f856306c60d9c3d1931d050a56e4561871d146a0fe4240829480e3005c2b48225019224640b18011002e01c4203814b067a04ac7cc82bb12464bfc96a89150a62095406081bb123e242c09681d902a2593c3db892b0f2a151c0b081188193005c2b48225080e4e9c0c3809f055e) (ReplayFast.packedGroup 6 0x1ec21d4c57b0e1e0ea418245b58bc20d742bd867325e64baa2d2c3d7038916661a181190395147e08381810052147c3d68124897f538c0198049002a0fec2cc83d90b0a175c2b280fb078a0f0c0099345097e09a414544bf8bb60d0c022828b06260e0a205c57b0bc20d7425f8673112a156c4268807081510261a0877f081105c60b8816d003d168e0118c168b2f3db41c691e68b0304dc0894207840e1b32149c2932bc515c675b8393298d15be0ed80671c4115b63b281df00ca21ca2b4c58326750b663b9851b0a99089e84c9215268a08a411b8243235a43dc7b991650cea041401e802505b21e5c3d683c5201e32dc07483c10842089c90642d983ea1f6440094a905b20a3414782ff22563f4c13091f700f20d743c2405180a201340e445638b463bb493f442b8ac610ac8658443214110ae215842d2155158e60d90d889431284a104539a33a45d41cc838b1eaa446c8bf44879fd63f7c1cc838b1e0a446c7f040438086121a203c043080d14de02185ea89b7010c26d453580863b4a299c0430e3d0276021809c8a63010c323451180861ab2285c0430cf9125602185a48853010c2ea40d38086034a204c0432b650eee0218ad2821f010c0874045808601121c4c04326c50e0e02193288673010c19c423d80864c1a0e5c0430ead072602181ca838b010c33e85c4837f2d242428b44836f06dc0df8c67091e31920dfc49b1c7106de57f8b01090a2c0a0bec043080e0e0a08bc779095e5232021c1c9037e14dc29984b3036e05f429c8537038a56041c585791b5a00b40df8059022e010c210844d0a223b447628837108220f4339810710be1ed4457846508124b8424a86908393142c0dfc5390a6e0714ac081bf036e0da47638e2902fa3bbc11e83bb039108f672281c4839306dc1b485390a6e0714ac081bf1d8e38a40be82491dde15fc2b48e03005610a476a807f2b6e21043cf8ef3014906fe0db8389037e05f41ca81b6837f06dc0e28117008614e431481c90ad237fc1da83c71d863b3c03f81bf269d07260db8369047906fe0db857d0056071429c8533108220ec3cf88a7299e09ac05292bd25d506de2b781b71d6215a408b8043078e14d20dbc537038a120c2b1817d0ea607242998249037e053471d81b7054a124c2528d1118de081c69841b78a7214dc0e295811d5214cc0db889c837f14cc29b82ed089506de241856302fa06dcac181c4836f122c29b81c5036e06fc07b8dfd03223a1470a817f15d1141e2b385610bad13de2cb87d6896b2d0c5b08321167510a608b83b500850eee2248e1e847b39cc7168e73087a38520e2c1c5048a08f40be83bb073214cc29b8395096637921ddc1c5048a08f40be836907320eec2b18de4877708f40e2824502fa08dc21482291b5a13dc01683bb07320da40e48753054a045c02187410a6e14e42268de1020e12d46ee85710702565c33580390026377c9f785311b9112560e7849489ef05f41cc8dcc847b15bc11e43bda8d60c3211ec1c5048a05f41dd8237085236b4114811700861d4c3a481bf0a0e376473084f703ee39c418c8105047a0ef475685311542395a298c35d03e2021c6db423d9d0a3b04730817d0ea61d243a0866b1d7a14c43928d46838b15a40e28581047a14d608b80430a6a114c226856d1d8107160e28569822e0f2402141c58b02071429ac11700861d243a08533036e06fc29a878c838b07140be8569073236f22b4c1c51b5a05f411e8117008611341cc8dd51bde3784ab593470ad108f60e287410e9e1b6c2b781c502fa14cc29b844b1bca0e6475841c5836e08f42c3874106aa07122b6ce851c2a37f475e92a11d5d07160e2874f05fa5214173423d8db215bca95823d0ada3b1a2d8c453196d160608b83c7008515c608b8043039214cc0db8539195a0ffa2b7c1170782010a2b6c56302fa54ac6ee83971d51158e1ca85628ad315e47654557948e29142468a4a8a3f4b2442f8b6e8a0f141c01680271b81141e70a80251bb10e1e1fd8074847b08f46f2838d1d6108f61c883891bb1064e2cf85d6822f08f429b853903260e1c2768117046e4d1413585cd2b220f0c28383c50766155c2b4851f0302060c6fc451f8a3e387a2b4c5370a72525c5fd45578a0e3b4470b8ecf1d0e37fc761857b0052376c19b450789da141c7074117847a045c276845c847b064c08b84ed0a6614dc29a8557047a153c02484b924b2116c20f856705da08922abc193040a142c0be8557022e15a422783930776045c2108def1bc215dc33983c51b7a0f0c1d98ded1c7a377a2b4c193040a142c0be84b50aad158e71485370a723ac4754839b2b0237622a1c4bf180515062788b8c8a633af43288e6088172354002840a8a1714cc29b850a8a3f14cc29b851f0a5736842528b688a3f14cc29c848b06ea361a287c67508cd142e36c84b886bf1a4c2ac8860832707240db835f048a090c287851f0a5603f40be8dad09da06fc0db81930e921d041cc87270a1514ae1af8245048607243a982a50a1e147c3a781c5022e13b4173845d090605f43a4874107961c8c335852b0732398432885310e1e3b02298c5370a7236946c48d1d103634ea295c3991d79147e6d68def1bb2373c01688c90cea36f423383cb1bd9143e0e48533036e14e492e83c52b15142e29985351cc237f40c080e914c6)) (q (ReplayFast.packedGroup 6 0x485c9b9934500224fbc344826d04f219f2008c27d04d601a4836800d0016485c9b993450c7e004499c802f0c8e51a43bf9467040a062417b82e903664acc9ec8017271a09e44529303078e0dac6ce806700c629a453b967914f5004613e863f04d601a48368021001a002c2c4921726e64d1415d87df002e17dc333801129560e041db846d1ed60f1c0868f591e3e3dd47b788c91ec900461a381890ac650fc2d481cb271a1bec00842bb84d601a413e83fb0c7e4dcc20582a125aa2a840dd863926be0aea205c26b00d209f41fd906d00160624205827d0c7e0d1c135806920da003490b93730b121dc41dd81cb271a507c300440b80d24dcc2fe82ba84fb09ac034906d001a485c9b99345044a4fbc75095f30e3a449c0f48657068203f406b93db009e005c136806a844b09ac034906d001a162490b937304fa15cc112864684fb2f5403b827d0c49097e13d827904bd0436086839921ea482c8fa91ab28a600f497a410da1d6475c84691dd234600f403f842f021909f69fe912726be4e3207bc27d01ee09c213ec26d04f6452489b839901ee3d12137c26d04f658ea034c24500d1099e1978b4e81270e340494227866618ba0fcc64306ae4a241334093a3da09f4801408da3c209f4800407797ae3362034c24300d101be5f183231a8501a6034806f04d609bc03b8b0d01260bd46e3808d0cee183465b822707820fb4205408d9b8e18dc13d82790c6a3c54213903e80ef01a432c808d0c9601dc1cc83c303f1023632c826f00de4fbc00983c3002e1f7c17a82f91b8e0f1c1f683f7011a0e0232cc26f00de0bd46e380690c3618d42fec3c7033109be034806f04d6449c342826f161a024c2fe86770c1a32dc11383c107de102e210827d2016403480283930736400c8049135089e1964803901103e2164c20545fd84f609e478a902d207e0e6c1cc9035203e32dc1e0872b089e40ec7e1902f09ca17f4821426f80d2449c037826b078609bc34186898c9601dc1cc81f88d0717b4131935f07f6169a137c069078609b413c826f0cfb3c0c7ea83991fb109be1fd806900de09ac2f68263224e4d7c2d341f9a00209bc8914077a01a09bc8944069848619f41e5806900de07e413582f51b8e0f1413889ab0116098403b92ab0cd519f607b8069078a1f7c00b82f90d1109c6341867d19520e64138468987f20f24154467985f212e2155ce6709710aa625c808d9cce12ea034c06f04d601a417a8dc7079618dc31a808d028705a40a1408d85560b04154831d152d01a613d826d00de09ac17a83cb01ee0f140b282f900d258ec135808b2a7a37c413086550aca17d40b483fb07f20fbc1e4837f0e561e0c0e5847708e6116c046465da7620492329c3991e810ef6187958c82cb4994044d1111f020e2c7c7406b9e7a02240358f3e81130e2c1c68f4280df08dc13583bd054a037471781f900de09ac11b865302ca022432e822704fa40341de81f907b232dc15281c1037619dc1cd8113089e402232ec26b046e194c0b283bd1c5e0a9406e81f90112183403786768ca709e413d823704d60ef415280dd038206ec71781f907b252ac04481650ca632dc0379641070210440894653a07e407c1cc806f1e2905961de82a5036638bc0fc83d902ca1972113c26b044d18a633b860d995209f4306900c884f0e6480f8cc9196d097e78a90ef207d05961e48164842b3b8400b408d884e18ca044c26b077a07e411b82a51c5e03740378237295609ac1de82a501ba0a84046825f03762a840fc83d906321d142d58381042a0fdc1e181c101120be40898abf275a1b0c3ef8279017d180613682791fad0f3e1f69135002d0dae5758f10842b09ac1de82370ca5005e00b862923a902fe8198679203102260fc83bd0112180415283d9079e1972044c08903f2085c10a825f06d64ff496780bf079f06cc1e781648d0f3a8432b82f705c1191e17b8069054a0a8475581bb0c8e2a82138c27122510b06556832515890aae16082ab19e60c946844685a24e444a341cf7304e23cea33ed12304e2478233bcf7304fa3c2232ec035261d19667e3827d21ed1956045814304c1194e15281bb0542169c9af8aa08c973cec1378f088c8f1cec18c4639837606cc0c845a78b1236e2112d06d0016003417b82e900d208949ed8775114a0d549c68e748313169c0c446378ee256e433546358c620b041558d09065e2ec212fc25f06d518c631a8630844f089c908425fa71a05b412f462f8ede1c921dec2f900d1097e12f81fb07790af600a83d4832b06ec0d98194857718bc15d82bd0c6118ce319832b06522fd231ac32b1d05180606a86008c67359c1978bda8c63295c1978ac48c5f382c194832b172905060a081c88c5347ac1cc8f668c3b44d48ea460d87324002300cac115160a922fec1830e26150a2fbd0011e120e6480645ef8e1e1c548b345eb80521ecc3ce95ce8bcb041427045d5a2be3f9c8ca91932542461a25fc1f10b69091e12384be840f1a7c10345d38e2606145ca452b8a56124c2458aed16ee0cb45a4452b8ba61754196852a8bab2d1462b8cff1ad60ab46b445d397162ba45fb8bb7055a2fe22e8c10702fe1386014956d00010ff600a80130b8e0ff21d8c4e10be60ec226fc4df0585172e38a85508b930c4c13345c58bc61f9a25fc4bf00e916e603f81810052) (q (ReplayFast.packedGroup 6 0x111c85147f5a3b644c491e923b08d246ca3f8d15f232645448ca8469222d1a2621e86888fdf2a6c62a8a71056a30c2352ccff1012341a302c6a50bb10ff63bb866307fa072a244d5490c0910be217848924691fa67b791610462482a3f3cfa525260e6491e47e189062de2208c59b0b3a12ec25c830f0902104420147c980821f2454147db895a0c3c29a84808fa7559ca3a92ea826300f42c981308fa3537492c80730972011468c964b02ed1e8e9ca87a28f9f452c8af471780e6012c38b47618ec24b94196831f18a11d865ca9315170d074e0e987608f9b5a441a647618ec251023e4c3971ba11f1e9028f6d0726479a3e2cf57072e45da3dfcb49092635a23decaed09262fda1d0c3a10d95023e04782688f6f2e2c1968c7488774a1421d928286170c2c22e47b1861e11b402b4535821e14d2398cafb2d0e2b7a0a8c29103b614fc44587b902a204b40978d3285232d545b48b2f05222cda397cc6110de2bf21a7c53b0e621cbc3af96d32cfa3432199c6170ee20d3c1998daa8f5b03ec07a81c88817102c0e547ab87420e0a1edc77707b5049e33281270d951d5e3ab8b1a8ef71dec58841dd864e07723abcb1116425a1c57045c981161722380c757197d08861108701043d1b863a090490dc118e631c8b10858705ac16147a999ca2c6c6528ce71bf632523d0c19f163e5b64676479599361d7c3c6cc9519122c2c033967c8f1704b4b28478997560cb467647818dea072a3a9c31b0ea512860e784a08ef72c841908b0e8eaf5b34673475399ce0cb41908ba7276a32ca31ccb21065a2b82161c1bd058605a431c415d825e05440ae87b68ea30604804474f9ee20e3c7b3474989721ad4410420984122c5ca884389979a0e222f9d58d24fe35441bf44db8396136c28584d90be51b866738b1b19ca33443708ba688d711ac6f14741997e330c5888cc52d8632ea39ccd3f06462f6a28fc42f0a3d1cde6d18b888e6335746968d6d05223422397c647169102ee06980ba86a334245d88d0306a22c8a168c12d05a11ca66258c6718aa131c636472387363d320a0c04502811c8623d830c8d631444a5e830c88f71ac42d54139827211ea38fc00b0026523c101463b8aba159431d82028e37030425c471982760bf238bd4dd151d17ce2f987028e17455c1cb8f488e130dfc1c087018aba54e237fc7ef1bc51bf62258573226a378a37ccfa3257e4a42379c3991ea91bbe8b18f490732455a375d1631e9208bc87046e9958e004464b8fd086170c2c22c46e789962bca366ca831b960e64734426384c609842b286e88d971dc439246c580223fac13991188d830e3473146b381823ae22bcc5790aea45d2021c04308b518260e0860905491abe0318a4c8d5b532496a46ab889e32da354d4ab07fd1196224846488f7104423d46a79652247468b46a5a09e3542350c58726351a2e3b2875b1b611a2612f90d88d0f142c22c46839e1e2abc81145a58b4a072a05dc0d1017519f6a2384ff09e22ffa33bd0b7071a3cba213c59d297908f61a181cb047a109a0e1c751038611fa089cabf022519661be86da8c9713fc532464796622d1459182911681190e29b86248c7314dc38143cf89720f3c25d4635836a071c07e462981f203cc0e442bd80260af22b1c5631b2e0e645a6460d8ace106a300c3991e0d16a61e38eda8ae7120c3ed4563a02640741c98f0a8aaf0b940e54489888a10aa21dc42b08924a12213c6fb06190af600582bc881736ac358830c879f11bc22d41bf837e126c2448d6887172444787436b8a16116a15dd0db21520e64797427b9f823c041cc8fb884f33ec41cc929c84e33c5c1cc904084df043c20d426d8892111c91b425f887e110421d9242844b08948538f2d071a42d2112c22507320e2c79142259e420e4c84e4215a16642941c68f2a821b1acc357830c81ef2b3c2ab40938d6e072a036caa1054101a69eb83fe80ab1b4436b81ca802309ac034801100aa01b42c3932126360034586815304ca09842fa94bb06860e0a036c055002209ac034806d161a024c01882030abe57b2036c10d00aa00441358069268a4c6c046806d29e203dca99410d80aa00441358069268a3a8404980310406157ca6e826501ee2c32049c055002209ac0349345012609c4046862881270154008826b00d24d14137825f011b39542af931a80ab00441358069268a01542c394cf26424c6c005810d29564d7410a808d012619da10ac26b00d201542c3931b00220434990800b29564d74a67934504f609e480f90291e2904362c3810c80ab09ac034821504fa015400893450c5209ac034821504fa52ac02a93452636157403682a5009e005a10ac26b00d2540410a8055268a0f3a10ac05504d601a49a28215044a005a10ac05504d601a49a2821506110156135806900aa09b413ec031040601b41ec82a5002a4eea136c055295609ec008826b00d24d1412f816526361574036804f05490156034950100aa004413d826b00d24d14771816480ab0154136802f26dd09b602a827b002209ac034934502ca089617492b280ab09ac03483092a02035413d8347002209ac034934504be059401a931b01ee0154959855f01163b6409d801f02da03e40e4401180221994112801100d209ac34395f2844b00443328224821b413c17693a0802309ac034906d001a) (ReplayFast.packedGroup 6 0x496401883612b0e07fc1458ecd070e016417e8389054e378c1738573023a1cf43a2810d10f61c9412e88b9047215144458893108a20cc1d188971f9608b443e887310d10116024848f11e6011c03a92590062561c145873f1d9a0e1c2ed80590d6a0d04174802f0cae07a499780450eb21cf438b83ef0a2a0f44b0e847f0f42029ca6045158a2a392a053c3d110d6029c394888918cd21ae07684d708311e862ed8421199211741da94c10e5221f416b8cdb02fe539a394c01110561f3c418889d105e178443092e7269d1ad6024848f11e6011c03a925900620d84ac381ff05161cfc766838705fa1ad46f182e70ae6354408e873d0e8a043443d93750e4a09741e889a909da106c0768cfd0e51123e39f807507f200c40088209010a4964a6e8075070e0164ac383d51d220ba432b848e8e7f01d407283870bb6012443b826b006223cc02580470e7e32dc1fc84210f424cbc1e0873d0e2e20847f3919323224654837918f0aea0c0a3d0c07501ca0e1c2ed82fd071215cc7f3919323224654837857506060f048c7473f809221dc03a828b07f223cc023804b00ea00c4ac381ff070e176c43582fd068207a4997873d0e7e16ac5e984b909761e8468c825d1163103c1864877a68a01d407d83f911e6011c025803100ea0e1c2ed886b05fa0d0401783550e3e1cf40c387a117a521ae479804b0d6a2f4a433cb7107a121964338be290870cd441288ac8f2b467c8399163233a3fac95091888f171d343a3868106cd18860bf85ea8a67459c833844922ad14560ba8b70893b330477e8ce2891f00443ca8ad686fb145422e431788a20d3c164886a80930f0c02442c399020c84626421195f20c8458441ddabae310c640878b160506fe4328c552bae319a09ad3231172121411c88428093485c142848f03ba0bdc17681351d9a496403a9217070e012463c86210c2a188c1be88f3008e0fe410885d70db21b5458c8567297a0b0c20d81bf01da1212108c1dd05ee04d41c3807505da012463c80590bf6485c766848f0c2a188c310837d00620fe4479804729ba0fbc1e385cd062e120c259848104221becb2383148423121415388b9047221dc1084317854e22e41be865905be1cec0df834f062e21dcaeb41f398ae316c57d8c5303e630f2247c1dd026a3b3492c8075242e0e1c02c8031050a23ccac393bd008e0fe43118cc902660bdc45c82a705da17ec1f783c7091e116c29588772af21bec20f448f87f20fbc1e388b908ba120c2568451abae0d3a213d515014a1e6446043dd89ae1eb209ac45100ea496490b81dd070e00c414288f3277a012c02383c30b120bdc17681350bae1b6436786d51632159c2138d5513520b0c1fc83c707ba033424742c383c606640c881bd0a660b0a09ac2f711622f4c24185fd07f204d4311849d019104d62418623078e0fbc83880cd1aa62fa45ed8bf10b8204d2458c2f705da04cc5e98483096233241eec5fb078e0fbc06683dd06362bb46028441177121966258c55064231b2427cc5518da0cb45c4449d878e41c21a8c49d109e0f54065421184224c8c27e947720922bea108c485117208e4432904906a20acc1084889a86659f4620448599fa03220dfc8b9036e33f4242849b037e0abc593484d97a22fd41908bda891f2fc45f6848f15cd1f460da819089eb158431241dd870e176c0ee42d7971e22245c941dd909a485c03a932f0e7a0e1c32b85a7030e4ce4018802f05d254340f483410bf60f0c47987170096011c3d082d7078e173422e94c10fa207744589507030a13d49c88b889163476c84991a72412232490147d1905e22743e787a98ff21c4c221818517e91e86b0e81990fa10b5e1db82d68f2b1ea43ca87a10566329a44bc4f51816170c5c8488f912e223a452c7cf113a1c4c3fc489f857230a244cc89905660b2c552489da52608b4885489995ba0ac468e41dd9722321463e81dd189d225e44b82b305962a8a44bcd1b05622b6a448c17f0bc9223e61b8c8291132e0ca768ade90fb31c46428c7d2daa2c1243dc357054921de3b086ed218e2c5431592f690cb33f443b82b3059221945d848778422219c15785011a391ad647984b90d6a579210cc21906c521ce1648761106921ae433832d1a3a0abc64248698b8216f462e4867a6460abc5dd486599fa0acc2808d0890c74c8c1598bb090bb491c223923e84232d2c5f18d7f1a86073c08d8501042121662e087608e330c643a282e68713537417e914100661c641fc874885474cfc1c44049aa1e0124a8680d50545214610d830c909f003c9b4431386261eb2426d21705fa1854310810d2bca23ca421d4770e622c22418d291045a4422417d0fd045a48e2415d103045a49b216bd18121ca45bc88b9191232a41bc8a8915f06ba179c67c859305ad1ff60d881908cfb14ec33e45998eee1662220c1d90ff909b6220826c8adf12942b7407787f601da05cc767017120a60088e10902b11247a7480f80224bba169c01105a51bee37d8316901b0a0c589468b8ec61a2a046c2830119169e14285a6871308141c4478783e21e1a1a5c33f0695201e3b1952c8ffb18b45d747eb86ba1faa2f4c2cb186910a62f48428810b004404247fb858e0c6a16bc30105ad1fe6883822d25151fde3c48cc28d1306c4a334437886e1a2212fc7f704be39923fbd237247a))))) (q (q (q (ReplayFast.packedGroup 6 0xcc2a7807524b20d841fc80470e8e2f5c02483ef07660f0465b8483095a113c1b784e30d0221ec45c815104720c5c4448aea809316c40cc4047808a034c018807500b20e1c02482ed05ee012c2a783f906d2120c71794e911720fbc1e0872b047217341538545111621141cf8047095a32da023c451062e0d3c39783750f6d00c602280d30da2120c0258ecd05ee0bb402483870266011c210807529ba03ec01886270eaa2f5c1fc84b300e6023c1e883e309ce137423887ac811f0fe43aa83b50a4e0e2446f407380ea0a2c125838700b2173488993b50a2623cc27681551a321004039808f01ea35bc62c8d271af6350429686e30b820cf43ae93d310f221fc42487e3103e226c11a82dd062103d611c966f110e21d407a967d169e4f4c5a340f59a5a4f4c692408f85921dac0ee8211058659f462384c7187501ce0398d771a5207cc5a5407380e62dcc6a58db11a6a04b454a407384723b5c29f95d7110e21d4039967d16da4f4c5bd40739a3e0c8469d403180ea03d407d94dd008e10840248387008a012c069813305161b5c36882f71d9a0bb41fc84b300e6023c31783df00621d2c3ed408f884201d41fc84b307de03d407d94dd0db21b44241838700b2023ca8681350a2a00c447983d1061e346429384d70f5a0b14541822d1c46112477d408f857a23ca039c1992226144c01881bd0fb5011e0248387008a012c069813305161b64368848305ee0bb402c8075006205343a3875517ae17c4a6e925900e60d8402380fb0f5a07fc1fc83ef028222e40478515090a0f44276815082834964a6e807517ae1d543a380e50906004402c825506ae1a040a084b3037e10540bb817902d212d411382c91ac25a4c69042279b2234bc0f9c2392cf905a6aff85c1212e40342f291aa828333240a0414d870e011417b804b01a601d4024828b0db21b4476682ed00b207fca6e92592b0e0f540a683f911720fbc28a83d109da05ac0a8c239090614f44498833095a332418b834f02a258ac9914141895a104c0bb814082670bdc176813281a7034c2108cb701a610841c380451d9a03b40b494dd24b207cc367803103fe0b7c30685d683e7496403a80d301da10840258ecd008a0bdc1768049070e0164095811d0c5e00c4479958707b2011c44083f907de10640f988b9084a0c5c09a4203a472433c224929283e7125c24f8b7316060b245a441698096011417b82ed070e04ce04294e906124e9471740d3870e011417b804b1d9a0bb40248059006204cc123812b023a0d4431794dd24b223cc65b83d5008e33241fc88b9110208e41f780d3062e22243988290826700c41c3804505ee012c76682ed0092016403a925911e6561c0238881026607fc14581691c6a175c7178567135205ae67e8d6482d304ac08e8e2f0c5e0fe41f788b90a2a08e406983d129820d3c276872918d2054444485230e6104ce13e94e881a7122c252864716ca0b24580404b808a01241c3820304d600c40ff81330da21b5c36c807501ca012c210837120e22d8c247925911e6561c1b08039008e05349618de901f60f7406983b502f205ac1f7957f0a6a14e44d2848707ea0a3400085790f2e1e7c3ec88ad02d21704a5490e721c6112482241698aa24bac3889184829b2f5c2d58226809701d402281330db2120c10181ff00920bdc176838700b2012c1b88d950b6212c425681990f2a03341f780c9063607cc2e08be2819330142e08b8e8097012402282f7040609ac0ff81330db223cc023804b00ea00c492c83612b0e537435c85610dae1b44241828b05da0e1c02c92c3029a37a43d6816917ae0fd418983f9019217046a9431387ea12c4256831287eb3fac839919f22a645cc0bf871110290c4e07283ef0e8e121c18983d108b613741f14313890613b4226868110f60fd438881510626170464043f5a0ee17448c6431382a236c20b4c6d90da216ac1fa8054829b012c07d836101ca1ae40bc81992226151c0de816b07de33242598d190fb61074243866d00021e6c3cf88af10824d3c8b991770af21a42099c04904060a2c0ff804505da0e1c09986cf0daa053403a94dd11e638d42eb80471c5e159413483430626072a099c0310092080c135804505ee0e1c095811d0c5e12748a0807529ba49644798cb701ca0f540238421026633241fc816922be3f9c8a8889120dd05a62959159071e458a047c28b041a05a404745619fda459483a817f0ac115ce2f582d68ac346747f691a120ea45542f5857705ad12765e9848f809623ca1eec42120e22d8c2a384b30712149a101d345299e496403a804505ee0bb4024838700b200c44798203274a012c2b092c307ba2f4c24186d701f6123c210902720e22d8c2a3841d093a05d41ef84250f1e1fb43b0877b055a08e43c6448f87f2120c2478cd1063632ea247c483095a33249bb87570ea61c0465196d719890f76374871f057a52ac29c827f090d0e2623883dc85af2314a8a411d8e8a1cec36d40a799a22a1466b404580920e1c02c85db00ea1cfc766848f051600c44799587008e0fe40228cb708423324053834905d200bc32b932f07de145439e83c10e2e208423f811d10fa0b5c66d859503061d4208ec01110561f3c418889d0ff222942f0857b10c222b44548825115e0cd434a81850b8640ca053ccb719920da4479804700ea) (ReplayFast.packedGroup 6 0x1ac41518227002e0a1407042a3a8360954a244227861e1bb4220845110ae16f4113429f999608fe11f8397296d0a2625c964b054508fe7a5839122d1064e11f8192849f226461c8c85057229f20a6cde30be501a60348583049e4ce40a685db0ad2197c0c987790db2188c1e383cb07d613ac2a681b3054a032c66587c509ae1c2c3898c8f030a122c53140eba3c603ac8f7424f80d2160c1e383ff0c4618541e583b7029a176c2b4865f0db21b5434a83e9036607040e392ad06aa05440658ccb0a561c2a0a6c24500d301a499c824f03ee032c61685470dde053425885cd185a151c10d85fb053d053614480692672093c0fb80cb167a49fc15483cb02990a260349339049e07dc0658c2d0a8e0a2438f42a985fa30b46f184b6853f0a2413d9071011d03869eb855c81bb501406e80e10701093e154828d00d24ce413581f70c460a242c48285053e089400b856300d62cf40bf80292a3e082c3cb82ff049d01a603482a9878e173210dd3bf232d01a614283cb0c2a188c1ff83c700d207dc15482f703de032c59e86ef185a328419d85a107ce1b5c256845b04360d0cabc81c485530a141e581f70c460f1c034871f01960ba40c387170dce1f7c15480168dcf223c37385c3113208043898fa704564432373c88f03e630cc193806329da1b9a38fc0cd112e35ca2aec29f226a1574b0f46a7848a176a246c6a70e3e1234596471f8d4e24744cc4717a5660ffc34a83b700991c060c08185212d08b611682311e6d191e3f49387019a08c432346e7913e3112371c41701d9123624684a7164d0b2e16582b11a291ad628e81988cb31de432c46b183d63e7234ac3ff076e1cb2348c761171e2e54a03849c8d1f033406f414180960c7c0a08d01055e33da0a0c2c902811a06846909707323c7a105c6ed0ec2082c1658a548677188c1e38199019a41c46a98a5917e20a745ed429fa7ae44d419d93dd053d03d68af906f22a23f9c8ca80f522dd17a65788b9314c2302c6078bbd03ae1d742f4465388820c3c1ba87610952019c7d0448b981a2f9c04f8bea843f1ef4252848b15d1086e3b086ed0882215ca2f821a809b49fc10f8d23009a0fa2201c3150372100a06fc31b17c60d5c59a40db81b6037a050c73d01410c9e1938a4c8c5b14ac7c44611917a18b43158d0a831f2fcc5ed8a59031e2fa209dc13b05cd0c4e9c3861106260e64323d0d50c5f05fc81c42a3adda1392111c2a3044509ee0c1818504f518467b791dd0732482a216cd751ef210b47c1460d8e6e319a205c73d081517c62df880688171d143a6840a864f29f41938a6a866305fc1984321999a32e41908cae886335649ce90c90862429a2f2cf911b26488c1c992468b630fec3268b89130229c44bf8c6718da515c6254597856a2e022cacf69073247d22bccc8d253632e22b0c7010ac235ec1978be08ac30cac1948c0888573dd41c891ee84bb51ac12e842a8aa70f24148450d8a1a0f422a7c711198915063888caa8a733d9407490008a6b00b40138f1e8a2b041423241c9880e07240be80db003d100eaac83150376100a215d46b0855099e133851515c9099e1948266817f02fc29a8f13072a3c2a29ac39707364072291ce4b0515146603187928a2b0cac57944f594fa29b41908a6a89cf459c8b2870f22c1137e033844089bb12b41b594b289af3d448bd838d22e1132e7f583991e09131e7bd80e92031131653b8a6d14fa131c53544bf94da575c53b44b594da29dc75a8a7c865b29b4526832d14f911ee23d84c48967164c25f449f80564fea160c17f1759077e160832b158a0c7455a41d583be075451c449d89fe150220dc7bf094a122c5a2432588362d3c1928b38891f29b43f28a76890f450c3299130890b142c20b425d84ba0c32238c59723b50f6631f83d8875310b41d4445190ae1104253830e8883132c3738b4f063e2cfa187cab7061d10ee2e08ce8886f0f0476d442f802230b2215d45b061910962cf8dc488370cac18e8b3e8833004c00a9179080d1056008917522ae09fc7ef44138b0a064a1f1c6950aa61a3a1efc1d916f90cc6310882306610dd63b086ed06ea16fc18743dd839e0d2a187c30f1a8a0c9c6c043d5886e097a1cfc56b09e90e260c18fc0870f545c63f436f86de21346b383271a7d086ea0a82ad025e33fa086c63f0c221314086821b0b550dd63b086ed0b7e2ada1b8c75f0f250dbe426832d063e35221abc62d0c562eca1a8c5df06190d3e3198cd7062f32ec1968ba086270c0c80d81831f710c3e55b8be4860706140bf90a485bb06e43fe4031a58200c2162cacd06422ac209ace47026a2cac1578b4a85870044af08b1c80df2bbc0378d78857b0c2496a9532852310ec2158447085d04d61648d12826704d4099427d80fe526cadb424b88b21174087850d083d091e0ec801c846b137c29a4227900e578a108c3830bb507ce57b8b0481f757bc07d885c83bb1dd43c04169810a4ff4a744155888e0c0a0a7c14f03b61eea0a8d4030d61053628c81988283312415b8c2a826b170c4348d7c826721a462d40fbabde5514222929881eb05fc40a40d3a65e0bf2047cbdb15ce2fcc2208bb480e740c40bf90cc8097219443182c92645012620d80ec808f096442840458e2a0614a0840338aca157c2eb4031870e016402282ed05ee012c06986d10062)) (q (ReplayFast.packedGroup 6 0x1a1489383fb26ee0f041fc83b3070e082413e844f29cd09f600884e504c633843089213201a48448fe91f50e021c3c2a142638022482c90790f3241a47cc23b91fa832f0bd404982630dde0fe49bb868507f60be40fb8561038a32840cb831b04fa1fdc2de8cc084fb105413f86f284c70bd41f783f901264ddc89383fb04c6117422d83d105f207dc3c183cf2c962afc04284db16e20c52131c3f901261a14153801107de4ddc38e9127046e13b41da82f903ee08240428e2f04c61f7c3fb85611f12496c1b9888710aa0c82131c011041213b4153842107f6113413e87f70ac2496c443885504c60c643a2961d06e60c862bc83212d0e2e7c94d8b968643333494d8c9a84c7158492d888b119a00441908d790c5659b432082630a9d09f607280110bee32f47b5862304fa478c8ef90eb23ae11de32884b284fb14d413e8594856f00441fd966484c7004415b8b97063e322a0f5d18f232a41bc0aa919281eb1484049d127222632dc893823707f60bac17c82f503ee07ec0f5807701ea18946dc93db07f2516c04986c309761e0c32187df1f1211dc076836e81eb449c9af95d107f21c141fd86c301ea00441e387df26c232c43068d7883d707dc65b871d224e5744303826303d603f47ce809d0dd233542434263996e1b0c24383ef04c605d4293886684c730b47c480851c5e098a243ccb7224e0fec0728315185a1f7c243836f26c21bb42de8d0e8c0f0fe45eb8e2f224e4d7c38286c301ea0fbc30382631f11181e00883fb01ca181c9b08cb11af216f410144c980221322323c011010a32ec6698e2f056e32421c3c3fb163a338c67493a919810276b788e5f0139089e1fd8ebe8247048c45c41338266089c1c346338bb641c43199119233e454c8b9919d20e61124202416f82de4cfa322d1a31eb20e348d246339b1631aa0b4c3fb02d118b689a8b3c8a0319145d444fd8dd210ec0e244fb8a0213f427d8bac89931324669450199ce14045d342c18e220b02311cde70aea15ec923461599722e7c18f8cae80d701ac00b461199c616f4672406b80d609cc2b1460d8b7a03ea0e5c29b039513062608f548be7379c2f992470af649122f9c5750be5178e2f191e08c0f44949038f6d21e204c490245f38aee4922284d2d10a11178e8ef8f6521d604c48914385853e0e1461642078b7e081a243d239090e3dec91d813121f909261248db88b4308942b1806b02fe09cc0cf457186362e7221dd0e926d610ea0cfcb9716fe2e9c5d5819f17310cae3c4832b0652303a2aecf53072245f2003d15b22ca3f748ae916722c2458c2f08575000d14b62de8b328a131bec186413d87f604f2113c5c30b82089a27cd143252610148e141558af605521c3c31b070d13ae00891608573338415c44e98e9e0e6c1c891ea89af193c383441f984e13fc61043f589f213fc63b42a38546191a0e2d19d07ea458a071c1c501c6107a265c64b0dbd0c866638cb906421f92260cf391e923d5c2028f46896f178c89e44ad9f4608ac8844479802211e2154c2a919610c2e1a281cb061604dc173448d9f4a110c7cf448b94ee13ec53e42d59512293c5408a9315220b5451e4481878611ae30f806888d33db4902823122bd10b6216918e85470a8c303442d9f3e03a481843d7839616ac1eb4131845604c21eac48307a9101613a846883bb0d040ee43b185d600c2048c09107610ff600587b082bb124c0ae43898ede101201dc52d007506861ac81a083f306f41fe41318ca204c20a9c1f902a50cee3b2857081270e7c9c4878301250c5e34f84c08573339c66e84f9174d0aa6b1487390c222bba0e9ccd71742333c65d82a909f2074a154c633062d0a8e9c382310e020e2480641d583aa151214ecb7519b10a5e152806d03764d7a13dcb9d174e2ea414e8a4e849317b44b7944283ab076c0ea418d8ee614240c642279b5e0c6c6be421b885a4d0a0f3cab314aa2ad418f8a62809b4acc396804c83374c5c7d2414fa2b20e447a440f7878601a206fc249006101a603480df006103c62a4878281bf090c03440d7891a03dc15c8d9e817f03c419c40b395061b046e5406980d202fc059829f0db21a9a059c0d700d301a41fc83cb017e065c3118069224e30b40a786d7194217ec377932f078e0fbc10d94b1054e061414280b301be0c5442b419789963f7a0a7c06907f20f2c05f80690d0a0f1c0a782f50e3d053e05f80690c461bbc34291270bf6089c1428314817f0f2c05f862301ae01a4353912707f20f1ca588069052e1b642c1819305f2197c717804b026a22e411c84a50d0611c40c2817f24ae053c1c6923681af1a9c17c8568817f02fc17b83cb00d20fe4311828500d2449c2fd80b303ee1a14025819704f6035a0cbc5f70d02060406bc3c7062502ce05980e127fa31e415180170c4e08dc42b86ed088221640f340bf87960aa41e383b700d2066c38e932f0e7a4ce405f87e11f1212e42408abf03fa0d8205fc069224e4cbc39d84e903d20d0438e912701ae44d40cb819b26024ce432b81f7050a07f41b081130fbe02fc22e86c30fce0cec3d4882e86770cec18987f317010cee67d860c85530f2c31182a900d207dc17e87a300960cec23580170ac605fc112446ba4fe0fe41f3cde309710cee893871d0fbe194c38c846b07f249fc31642a9879601a405985fb224e) (q (ReplayFast.packedGroup 6 0x44a9982bd00da06ec0ba946b083a0282072d07101ca0d3c37540e389ba50dc38483d68087198433382f7097612e41e383cf0086116c29b846d0e41034620f831281630fdc046c0210902034417a808d07fe0f1c1db83c3011f03e439680b0811b034417a82f905d6008424085fb0a96151c2a4858903320a741e183eb011a0a5c393818d0de258a483880cd011e12ac071845a811b151c2a4858927b60e7c2d386430a121adc237847309560232068c021090203441ff83c7078652ac75080f1027a0f9459e413d9d42048c36886d700aa41c42fd8199019a023c2c4906d0c86003c37a84dc82470f9c17e40f1a9563a8417b84bb0972116c2368b3c81a30084240854701a2162414e40d18042151c240819926720c2406680f105da034444b91630d8a162412482970b4d03c6184848305fa12c41e180f117b62b9c5e28a5903562fca072d071109e30fc57f8c5514e2018c168402189020f0c01040d395c22e9c5cc96791755029e5708ba717322eac03194ec8043048c069802105ea0ba417b9469185a004470082091e1e3ca47b6817f15c22e9c5cc94ed1755008609180d30cc2199c053906d0016008461680112a66380407286db05fa082416d8f5d1ef63c3c7d28f291eda0414ae1844902fe4cb2053c0d302460bac17c8c2d002208241e3861b08ba06640538639069e0b54031848d04bd048e1fb80d281ff3b9c5bf40e58e8a0624152806d03760c62069c0ff0786039417a82f7085e034a072c3c3078e039207fc3c7078616a4072c45d185a42c41ea825f01f60e6424640dd853a17ec0e681af03660a94b14824920e2033418a82a9031d034e700843b04123e82068ce0108763d4a058d629167902860e98e010435023600b844103ce0dbc031821a808f1c3c1f1954925a5007e08d83f907de023400f9345008e4ddc25d86ff0e121f72023c11b003e4d141f7808d07f20274174804703c604f4058404787f20fec04682e90236007c9a283ef0dfa027402380a081630fec37e80a182660712023c3fb00223a4489a8164803f027404683ef07f21a1400f9377097632dc61684bb05d2046c1fd8047029a048c0b5404789761bfc06e87dc803f09ac1f7808d07f21bf404e82e902360fec072801f02660714839919d233e3fac1e08155232d007e17483f9054e07fc0fe83ef0dfa0fec14591270e3a007c6f182e70e32354425c837f0e9a1f1c717814110ad007e38e912707f20fec3c1826b07de1bf489a829b039617d402382270162096c12e821d003e03fc08980a081630a9c1fd878304d2004c11192df2d9252f40a087c6808f0864023850b0b01027604682e907de0fe408d83fb016e0f241e283790e5618a43c1931b0dfa157c04e813322e6465c8a98f53233a467c013850e813b0fec0b485c9055502361f783f902360234058811b268a0bf401781e907f61a14893871d0cae0d5407e873b013a0c6437484fd04fa10ec0cf8f35058502c617e802f07de0fe413580d3087207f439e873b0d0a449c38e80d106c2083407f81130aca013c3f080a19f120fec07283c1196e01cc210889720661384867408d82360bf401783f907f602dc05883c9078a088404680a109761b0c10180110c66457a101c3fb0876335410141658ac608940b285e50582005a13ec3fb04fa2bd20e5c2e503950aae04285571d2109f66128c151826309c5bf8c11184630643b1869f0dca056409683dc828305043b086ed06ea0acc3524203a40a4a4410184f8829b49fc0a64265a2ee3d5c1cc919e83d73dd48f18399242502b6292872a80df01bc3f68a9f015902ee38e912703c602ecae641978bea0992098c4a915d90076066868f17c230141ab801c80e704c47de80728263424c80481812405046e1228006814f1b843a084fb014d043e1958d81065e2f9207cc2f90556583207ac7f7095218e2079c55d071e1c8a049c65105a5001e00383cb012502b630a80ad179e0c745ec40ad86460ca469e409385f2001c01a823701260f14050c0f901e60f2422e845b021e0282049c00703ee0bd411b8cb7015a024c1fc80f48127022c07995b502ea02140498e2f0caa37c40b6856b083a154a056c3f9015903c66aa854720e102b600382f503ee32dc11b80ad01e203d6b068c2c81e331e407883f9056e0fec2648095016a00442b080bf09f608e414c811b256903c61e4872a815b03940568533010a03c47178df10116098432a856b2c8e154a078c6810bc6112487c92151eea44b40989212817f00442808b9c815b024c37740a181e602b400f83fd2c1d024e1fd8646800f001c1e180070b12024c1fd8069014233649c483f9078e117402a83cf0c860bd407840a187f6001c034809301ea117422d80a107f6162414e823707f2184c0cb80bf0b5622c425c419788da19e2003c0930d0a08dc0cb827d26ee0f041d9800706360bd41fc80cd01ca0be40fb85612a123f9c8c9827f03d50c6e11b868526ee03341d9800707f2449c241844f09ca0bd418d43878e2617bc8d0431b863607dc2b0431b8636132c5f38321a3321c448cd4007884243848b18f490b26001c1cd844f22bd09f617a8011032e024c342823707f60bac17c81f7010a38bc15b827d26ee1fdc1fc84a9054e158434585451116224c4668833064216f4320880701561502190cceb198258ac5d4427d8022) (ReplayFast.packedGroup 6 0x4bc249810a81c71ee40978493284902ce0638b9726722e7405f82b50165031e99c8b9d01c6293c04f8ba3025e124ca1287b9105a09045d4806303b20fc45cf80c702b9038e99c8b9d03b2027c5d183fb1752038c5bf82c907be20b43dc812f092636d2071c09f174604bc0428e2f042608145cc84930d46300440988712b3203c204fc0dd01c62eac1fb81d707d62ea42578b9f013e2e740f682d9175a1d744e482fb16fd03fe5d48763010a0432071c0e3095202141fb8ba90ec616f407f810d973a02fc16682c9149e2dfc717820504261b4c5cc40ff975203fc17a8b7f056600bc5cb40ff9752293c16785b705de2e6206cc3bb01b1038e07180ff149e034c5ce810d149e16dc07c40ff87f62ea431580f081c7045452783fb175230742de88b5119a038c1fd8ba90ec616f407f4115822a2e642db810c822b034c08a410d87ee2ea2069c1d700c612a43b3943d1b65021604280d3175604345d483fb0c7a293c5cf80c715c2018c0eb93250f4a1ee45538b9902c604561748b9c821b034c5d585bd010a189c57080e3010a034c5d58627183a22d446685bd0ec62b8407fd4c701f30ba45cc40f187e62e7a071c247173903761fc8a4e81a72b840698ba9010a189c17c82f716fe2e742e0824681a7034c1fb8ba681a714ec5708ba701a62ea406e8a4f094a038a069cba701a62e841fd863d149e2e7c04284a500c61e4c3b4875f175209445d640d38a76021424d80dd149e038c0318ba90c7a034c5cf83711759037606e8b7f07f62ea43b480850c4e0afc2e08e5c81bb129404280f101ba2eaa078c0850526039617a8b9c81c71da4042862711d2221c44688550f4e22dc32d80e3172e19245cf879307263b72071c1db018a50e2069cba70936076c04283fb0c7a293c5cf80c701a62eac0718b7f00c203bc3d3888d134e14fa071c08501bb0bec2b840d387f6293c3b2851881a30bd416740cf975202ce1fd8a4e816310a421140a1a0421c44800407d8af620144018801114e156c45f86030b5e1a3202ec05d171e3204637840d07e9017602e84ff09e631d42068c7a80bb2e2c5ca840d093900ee1fd803b14f60bdc1fd8a6d07f60fdc53b803b14f61ddc03e8a73286e29c424b8287112620cc02e883480770fdc1fd8a3b007619aca78877114ee129c25f84b5255613d201dc3fb07ee29dc51d95e3110e215444588cd0f72129cb0a8031016229c43b286b900fa29cca6c890f0c4e18f431f8a6f14ce4a6c19f80cf28da0dcc050833b06ee29a409f86b30e365b243a48a7d044a29d42f284f100760e9c35d81a1247d02861b984a70eca29cc23f94b929c204a453480a1062e29d2058c3fb07ee29dc24c937f016218dc24584c5272e12d2058c0b107f60fdc53b876514760584443885511161ee403e8a7329b253c4a34863d0c7e29345378a6709424a6c09493048163108435c83f7097502863b2853d1116233453494ed0726055a03ec3f707f602c453d8a770eca01f453e8771016619ac9dc8a6d0c7a299c0f0811514dd01f61fd80b10e0a0284a78866b00fa28ea058c3fb0eee19ac31e8a6f2772299ca6c82ed14d2206c24186da81430fec31f8a67067e189c53e937f01a2034c52680a11476073c99c80b081a30fec0688a7a81a729ec34e875b0a5e226c372939714d502861fd8a6d0c7e299c31e80a114dd034631e8a6f0c4e21c442d816681670fec51d93c529e204bc99c83fb149a29dc14c825114e102c61fd8a770c7e299c31e8a6f14fa1d7c08a40a188aa58aa03ec3fb14da076422f877d0eee29dc0848a7b050e2024437888b10da0e4c5e4405da6fe0fec02e94690efe0d540d786cb06320c9a02ec63707f64dfc196939709e900861a3807d26e601741fd802080bb0a1403e906d001a4e342c483471b721bdc050805d16320842050c28500fa41b4006938d0b1236e49af921726e6449a047c525033101f61218245068e001c02e406d8376044a02ac3c300ba1994ac1858300aa1d540e38743036a0d1c1a080692c5201b42b485d70bb60f1c1db93db0db215341f4958e80db0be49aa859d016501761e583c300aa12041a3834100ba54cc01886cc80bb0154541848126fa06d40de834104520be412181911b76017415386cd06b22f341a283470682004423c8a8d00860e6401e8e5b1c46381c73d960700fa0a3c082869b0f0d01761a3834107ee58a436640558796008601086652b0601541ff8481076e0f0c12285690bb61cb417b86d92c520a7a02ac0210cca160c0c984810786091421485db08460bdc36c83c707d61ad416c851701b9010e1048479151a010ca7687c08087322464f805d15010086a65800f8796003c11b800f0042010c1f691350c320f0c02a86610cce120403682e905da0b8c25c8b3d0a220434a99406d878e0664007804307da44d430d83c300aa12040368b3d0022023415180d0811b004407f406d8332081417b8b3d0022034c700938680ab0fdc021c00f0042120402183ff078e0edc1e1805505ea023a02ac3c3076e0f1c1ff8483009a0ba41768309026635ca021c00f046e003c24083c326720c241f5862c801f008404686670cc2003c17c83c307ee583425c83c701f20dac23d400f816202343308667004212041e1858900860f1c0cc861b07da41b40078589090617ec09182ed0da2015436e80e301ca)))) (q (q (ReplayFast.packedGroup 6 0x33c7988129027a42aa007c587025242ac00785d70b3a04ca09fc587032504f6122813c825f195c0b44129825204bc85c412982521614007859d049904be09480df1e62003c122819d0722434a094c129019e3cc2094d077025e437409483c321bd04a6328857501d2008c0088140801f19340678f31001e437c83b801102523f1401180e9027e43742ba8399215605061d987d3218504fe0678f31027e42ac1cb838d21a6037485c413f819e3cc483b81291f8a03a4008800f21be19341e090d9008a426a094c3c50252161c00790df0772430c83b8011019e3cc432690ab048a15f4975931d1146418c45092c9071a426c6c290b91dfe0f4c89a90528253033c798812921b904f61cc90dc82670e3485c400f8cca0fec0678e2b001d04be1e28fc482530e641e290aa824f19f46d341239c02130208ac78b07d1043e273838706410436086806303be2a4a086c3250ef5042e41c929881ff00c4105876109be130207cc02b28590206222802d010103d62268df281e348cc9248435215103be2bf869281cb03d413384a9021d038e10480a681c3187c9a2409b8ace159416c809b0a99034e1d892ba8163034c8d780e123a209149b98fff011e09ac139906d224200860068020811f46bc84580d301c2474412293731ffe05fc73f80e307f603dc058808f00c1038e02a80d281c3033c7b180e1073246ea010c02127dd03861e180d3819e3d8c06980e12376422c8d78fff02fe474c13f8025196e10849bb8cc900c207dc07191c7029204843d783b307821e648df83372399038e210817f04fe114c22791cd23821c542e88065172903860678f63072e471c1cc838d23a246f406ec587048a1674ab840d3819e3d8c06991d10b0e09141e291bb071a46f42ce85d90db20e5c8e340d381a60f148dd40d3819e0e647b140cf848600c205dc2430235027604e8faf1f060e547d2409d813a0e5c1cc9292813b491c1cd923c80bf09942f28229017649fc07080210bca02ec11492b3226a38c402f828305d20bb404e83ed0611017e2f280bb226a0f4c1f08011019e4a747d792772082019402f884a819f004411885bb0b823ec47cb84611e2d02ee116820080a30144a48401780aa169c0b4805500620f2c0f48635224e4f6c98080cf07de05f41fc83c300220bdc17082091f1212ec17480bb0b42005a068c3fb00a9033e2f68e492db9031e05e852307a103165ae8a43164a3b945ad40c1837a1f4205fd6810dc502e61bd811c814f06640398060813f47dc38791f8811b52aca494085859a14b4120406195c2001e0308ba9013e2e9c0038bad0ebe076c15f8893106602140468b7f055a03145cb802f1739023604f8ba7000e2eb43af8061057e224c41984a505ea031c06e4085949e01845d48085059a03445ce4085813e2e9c5278007175a018c0534061813e2e9c0038bad0ebe0fec527808516fe018425280a72cfa03e404640a78ebe13349ff81a7034606a40a24085810a2eac1fd8a4f000e2eb404f8ba705e6029a042c09f07f6293c5d38007175a02145d1875f094e076c2a280e31115029e5cc812d0999021604f86b907f6293c0428b9d01a6029c175808c810b0fec52780bf013e2e9c0038bad0ebe129c0ed8545110e21d403096992da62e640d186b9000e2eb404f8ba70ada0dcca7d94b90802592c5d28ce127a5001e04f8ba703b60214382800716fe02e403380c107f6293c3fd8b9d01ca2eac05387650ada170c06796072bc65774a31837317461a5c399869b0d32222c443888d034e068ca7d81dd07762114466881710ea1e9c0778401174a2e6cb6586c70562134440a857f0fd60c42072c0c1013e2e9c05c800716fe0fec52787fb05ee2e72060c00716fe027c5d380b903b62ea43b496731116224c3dc88332dd603145cc8b9d01820bc45d540c1813e2e9c0ed800716fe02e4b39888b0f725bac5cc856f06e61ae406785f1174617ec060872a819f001c5bf809f174e1d9405c81db1012443c2df8061019d02e604f84a5174d001e04f8ba7094a039417c8bab013e2e9c3b6800708421c14143888b102223341758b99025a0744a7680b92cf6056c073c02501b315dc059c675020a1972003c09f174e2e8424d8007149e02cc5ce87fb16fe09ec06c80dd85f22eaa06cc007013e2e9c5d0849b01662e7414388931066222c466876d149e021498480e7035a2e8c5cb834701ba183c30b83330816085c06c40dd8ee2049c41440b3816602fe17a8b7e81670d04003809f174e2e8424d81db010a02cc5d580bf05da2e64b7587b9111614fc2778ba50c361bd41c440bf949e0184114809f174e126c0ed8ba9059e1da44748e21289a27242e08887111a0dcc5cb8b9f192621d43d3872d0e6a20741d283af034a2e9427784ce8167001c527809f174e5a6407c4007813e2e9c5d0849b07f62ea43b482bf1116233400380bf175612ec2de80b301562e8c5cc82ef29722dfc1b9856e817f2e8417b8007813e2e9c1fd8ba90ed20afc44988331116204424d81db173a03145bf80c71756517c04f8ba707f62ea43b4849b010a02fc1a380d51c5e084c10b8b99025a59f4a6980590672173c00340c7973a2ea404f8ba70b7a03fc98440c585920d4a059c09f174e0fec5d48769093600bc17a82e9172e2dfc1038b98813f03740638b97018a075c059809f1746) (ReplayFast.packedGroup 6 0x3c86d8f2f2132422435c907504620ecc86080df05fe32dc1e085cd26ee1d8206fd0db1e5e41d49a2826b0b1615dc33a81e520c24c747e1802301d201fc65b8421084d034e2c88593216e4acc82840b9800201d417c803101a501d605c83c5019e000403a80d380060aea05cc001000601d486d80cf1e5e389c7e1907501d2007c05c83c1073242a205ccfc32132003c86b872b03321c4c4784075819e01d41e18055000602ec5418dbf1c4501d69b9800300aa0fec07b812907f601d400bc12907f604bc00b4075a0ce41cc82a8fb304e610ea015c0e101ed000e01580030cca1a9a001c0030056199412282f700620f0c03486650b0e197c2b4813f0066189414b94e9053d00ae000802b216e000c86880df07223cba015c0011c4e000c8688587048a167406f85d70bb23cbc1cb90a9004f32dc219866307820f141c18457051617d433f80b880071b6406f8587048a000400780030bb6199483a904f1e5e42a484c9051045610cc1e083c521ae1cac2e685d31f85000e00080dd0db2037c12285db0cca19da000c00f0af6050c0b387110002034c07d8369000600ac2338027087a06242a888a9115e1a3435c8193048a161c2ec81850b3a0fec03a83b50429064e00780fb000600ac0b3871101a6009c2338001019e0ed4aa283991e5506260c480fb001e059c38880d30006009c0008369031a19441da9544831b0ed483841898c9a003c07d81670e22034c0018027087a0da41228587030b176c2eb86d901be167474d40278af61a4c882934e800703ec06980010006003c1da8fbf08ce009c0678f0081f7000400180fb07663ee207dc001076603ec853800102ce033c790906901d2194402283b5214903ee07d80df1e421b6412280010006003c0b387110bf6176c83483fb01d20ed40cc872b0606298a07dc0fb0bf6059c0078711000606141da8000830b0664395825f060611745fa40fb87660002069c0010006003c0b38711028615ec2ac86751f6a182c455883f01a64d3c1d9907a81a7003c33a842101a632dc83d40d3884215640a1800f0af6059c38880030cea3ed430588ab107e19cc840866d0002095c21e90852106548c269846d002a41f447980fa8003000c00781670e22050c2bd800101a6156433686750ce6182c7da907f20f6420445188ab00fe00ac964883f075a233c25e8421087a105c841846d019e065207dc38d1e39034e0018001001e059c38881430af6034c34988c5118220fc453860b0bc23eec9a7909e81a717ec00180012bb6000400780d3213e10f485d80fb217e033c1cc8f2481f7037c06e8f25071a42b2069c0030002003c0b38711028615ec1ae85e10c16228c455879d01f63ee483d906900fe07d42d192f11e4216341218ecd01a642740c4904a81f7003c2bd81670e2200040a185e10c1622a4457868d0d72229c1ae8185031a064c07d843101ea343a0c6c00f087a421484180f529f9061612285870bb2413c2c6889503e207d48234001801e059c3888143031a19d400085e1001e15ec65b84210a521a4a000c00f0286059c0c680cf0cea000c388857b1f763c9483580e9032e23143ce8001030a0f0485e418d8006003c0b38711028615ec7da907f0bc201fc30588ab0f3a41942d1818c832f177434941959e3a0e3483e40038792000a0c9c3590cea07d4388857b0bc256ac97888a9115e16cc3464191914220040ca418f86021712001c3b9001e059c38881430af617ec395818f0506022c4da81910aaa15642f0907f217a0f140c9909f0d26119c00188be8323063c0c882830bf61cac00781670e22050c2bd860b115222bc0cb8675210a421c0cf83c520f5067e00781670e22050c221839907c6170c78e8243184d065e0a1800f0af6059c388860b115222bc0c781910bf61cac14189b513661a4c978868d078a16cc07d4191848a4c7a0c7c3b9001e059c0c78421196e06420cac67504a50646388857b0322064c2e2830120f6110c8424193a13e110c85e4191a0ba110c82c418f8772003c0b38711028615ec1e2818f0cea1014349905b20b208ec460418f801e059c38881430af641ec82b954d115620fc4678027031b033c78e400380061afa0bec57b09121a4a0b3c17d031a05f40678f1f031e0e5c1c681672125063e84b8399031b0f14846417d819e05f20c4c35b09ed05f67db8f1f02fa423483383590046003c83c867503ea050c2bd80e90732425c1228587031242442f095670fa61e5c32687d70b1a175a0c4c6750046119c1da909482fb003c78f81431f6e008c83380e902fa1784ab3879f115a23ac1e0909482fb0ecc848416781ba423a0a1c0110286419a0a9c42108625294687414384d6050c9a2827f00223ecc83486a120e60e640b3414384fe05f4008826b046e09140fd82431c1a3c6c8398fb30236022c4068153073241a41e681952b6a0a940a1417d8022419c13a905482db15ec221870f0d2505ae139806082d31ae41f1416780623c6a0b2c1f70ec1058e08286752b29055e0de815682c3065ca0b415d82da0c520adc4ed0d21055e0d7823482a3070c0a8404584fe01120a2d2d1272618920a0c51b274504f602a866a81e703cc695413389b21432094c28502524df405d803082530a149be811b0043008483640d581aa21ea024c4210091003e09490ab019e3cc41cc90dd001e)) (q (ReplayFast.packedGroup 6 0xfdc209819d0bb638d421b846307f206cc15280cb021e03345ca8a6317ce303414a8bbe809301040068cb7199210cc1358587048a033c0078001009219340258075013e480c907920d23521b6435581f50bb247ec2c685b5076647ca04fccb7084201dc0c085eb1156027c35583b30121027e90383052411024604891ff0a3e47da048c551060a027c28f920080ef4024808900f0d560ea48034075a6ee1084241807708ae0ecc04880750d7212a4248904f0b7201747ee8f0904563f1a025c0490c9a01040068cb71992003c9bb8421086609ac0678001009602fc05d80b901371c5438980b1020a026a05cc0d1017249841c88fa881731c4405c81050161034681d8711207902fe0c1938702fe0e4481240bb98121294579404b8092010400683b307f619340068cb71992003c9bb8421086609ac1b48587048a033c000804b0d72413c05f80c1017600a40bf8621104603443899261239649cc7d4835b007e07d4082807f228903466048b9514c61fec19a40bb9fda3c5481d8fcd03061c4c05d40c1996e1084388857b0aa222ac4548621115e1a4c95886751fea1aac7fb40bf8b5a02c402c86c7020a234c04d882701720e8c7f7903d1f9e1c5405dc22b1729012e326804b01620164082809b017240dc81e86d90e2a303a05cc0590c42138445585cb0f95026e82191a11f6203a4270404b87f61934025809b021e1c4c81d928d1f5205fc07486d914c1026e1f188c50c4240d481d86d90306303a025c7110aa255241f140498082003465b8cc9001e4ddc210843304d6161c12280cf033a176c2eb86b905ee0bb436783b30122012418a8255017214ac039804b232a464c8c08047231d0246033807500ee0244023842a81233dcc1c891ec80ef3dbc1c891e880eb47941c88f6880cf480c903920923e2011e2bd80468093215c3b086ed088208e403384a52cfa4e1c58a8bc280830f04006401b894a0102006c00d07ee09142c38001001e033c03a800d0036012425d82450b0e000400780cf00ea003400d85d90b36413c5ab94bb00924ddc25c8de305fa10240998703062a01dc344961c80ef0f441f68b7080a300940168f0a8093000400780cf048a161c03a800d00362d5c2ec834d0b3601241a4864d2c4a0fdca33829f036200443f089f708e20244727871110850126334829f05fa17642cd904f16ae0feca5c86050d5a0c2c09b80490fdd006e3bb82f70db2026c14f83ed07421b3c2e382ed07f658941fb866300ee006c210802b01da01a41c184d50a4d006e1fb83fb03de198c008864d0176117427683b5017e079c24787c900a21a1c00d830d0456177c784849f1ec902fe00880bf0ec21f2429c8687005a0d449fd40bf80ca0b1c15880c1083602fc23f86091a0503060088683098e3e4c01494f8817f106c252847f0c122c8a05dc01107f60dbc2d8864501d611c456481052aae1294232853880ef0b74ade81990182144c44084ed090a03b403b409b82320c62006c245019e000400686a705ee1b642c3813f013604fc14f86a90195006600c801681730c5431d81fd2ab20b7a04dc5070d0a035414f88b9026a012c252809188e205fc341407194a2294c1198a4c806740dc3889034803302447a4400da67209142ed86b500ea0914067800f00021b6436786d507f238d4283800d00320d0c0ba935f06fa02e405f9681010601c4242834f029e175200cc13f048a141c01985870bae1b641fc86d50d9e033c0078019019609a46aa828b0dd2048a00cc87b0a6206cc04d400d9c6a0034009801926420d8c05cc0cb053d02460a4915e80eb06e40d78587048a033c007807507da0fdc334866328ce024436c80b4812306e404880b58c0a0bf2048c1af03720fec0de81bb05da171c3d586cf070622042d2823d012203b422c83d109da0a7c03bc0b5159201dc6af8ab91aae4d2469040b5836e06fa03bcac9058e0b143f24075848a1a9c01981bd037606e40d78587048a033c17b86d90daa0544283830d049609bc2cf80ed00ea449c0384075837205440dd81b900ae0e12037c06f00d629441578a4c80df2f845c38a5717ca057c5e1406b858e165a034c25f04da0f54222928e80b3060c0bf903c806301cc09087af0f66229c462803100aa40d49469291238a00a438980d880ab1c442bd835e80634a3c94a92930e2a225c326855080572a0c21f8040804715fc08286752aa5005e8b3914d0a2a455a007c05502521204007800100464dcc90b80170d0a3c1479c8f4902fe05aa011c05504860f2c001400f80aa003c05a85fc80430574201401d82ca01940f3400f81a20f0c02a83cb001e00742358061078e005c066401d878611ac2c4805500ee0f2c0078021028a41b40058059078e0fbc1fc801d03d2195c1df80fd27b6013c035401d802217ec15393fd004616b49ae823f0039008e3778ca100dd003e02c8055000718d405d4001801e000c03a82f9006200049b980210056425c7e090871e5a417c01180b904e642fc2f381910f2e0cdc1e390d4805701d417c800100424dcc2c4803101a63c7c78e8f011e3209cc180802b00aa0fec0348145182a170465a402b80ea0be4015800081a701d417c800101a600ae015934481a711ac17c8055002e0e6483440b9876e0002010c2850041000603a82f905ee00c417680030002436c05c80d3268a) (q (ReplayFast.packedGroup 6 0x1aac33d9006801b003c000800d02fe016400a902b20763fe42bb835d0bc207d433a807d0d26307c46083232a81003600080cf270e0094007900b23e6483c906857709d64584003c65101d21f4a001c013000e32dc1e28cc9001e4ddc1e0800d002e07dc00184eb00c1005e65b8cc9001e4ddc210800b019e00049a2826b002e006444b86b9003a023c81e81050f96138200ec577003a034438885eb05ae472a00ed00b0ae646a200cd20b25321c4494b4017802e3e9c94c91c9252e00942bd80b2801b004c0038cb7078a3324007937708420f0400580cf00020034001934504d600645f38c0d172a005c164919d1ea6467c7f5806502a90066067800f0136000200bcc0d0b822e52001c0cf001e07dc17c800300c2004431880e5021e2f9c6068085181d003665b83c5199210841e0800b019e003c0008017001a07dc0308011021e3d248b380e722990036000800f019e002c65b8421002e004c00383c519924ddc1e083b30b164d1413588970d72003409584571c66047403380190cb20fe41f581170ef217e412c8495019603ca00cc21f08be103402e85c1024d003644b934504d632dc241800d0962170406495d7170d004e99c8012802f3dc49089213235600942bd870f0165004e00783410016033c17b801f05d20bd40038cb7078a33249bb83c107660da400083ff009a004c1b980192956093c00b82a318662c1c27f80730d5600541314017911e1a2c44b8017073a211c44681d518660b2c52e401986e60ba417a800f0682033c17b801f07fe01341b494ab021e033405d88970031006e00d81830302403200dc62f241500662f4839d0d16211c038888d11a2301c0558bc6802f542409885e880270ffc2c58013002e045435580f2802f00dc0dd81c101b6044c079401387fe1cb465b8037049e005c1f481bb0382036c08981390025005e1278cb70b160d9c3c5840f0d56004e06b88a5008201cc35781f2800f32dc1e2800f08420f042c5800b019e00041fb8013000e0bd417b8021268a0d341b287cd04d619b4355844b00e60c1c1c5819b0df217ac46288ec800f004c1fb83ed07f6193465b83c51992003c9bb83c10766162c00580cf002e18fc1b287cd0d5604ac0798007003600ec0848019085a01cc0ad401b801e033c0058cb7199203cc0088001054601bc37e84690336030437c401780260fdc1e283c107660fec65b8cc9001e4ddc21080370016033c000813d0eee001c9a2801729b20fec326801b00760a8c5308a5d14c6295c2e184a300664f2c94880452515006e079826b0032006c17f80832ab22a3c039838b00d60cc200dc26b004e00743b0830f0b8612a47d0401989d2246a00bc3fb001604f43bb80070d5633c2006c6ab090632dc210800d00ed001e007800b29b20fec65b8cc926ee00040fb82eb046e005c0088209014e1aac410828903824b54003401387ee0fb465b83c51992003c9bb83c10766162c00580130032006c010802b03ee005c00880e28057003c00594d90b1632dc00d8021002644d417e86ad0299009e22880308043003ca78401b8f9a1e4200cc58b0016003c355836529e21aac2418013226a0fec65b8cc9001e4ddc01b800b00024dfc27184b908ea378c17e81f7002e001c96a806d07b1005e08780cd181e30245f3829315e5001e00880430eae001c15c806304c62a4c00ac17f01a1004e65b800f00161ddca1b83db06fd00360c085eb11560242005c00f000209142c3800d01ba167401083fb0bb20bdc17687770d9e0e84959801907da0fdc331935d02e6013c04685990016014c23e9321002632dc1e280271992006a009c053002a004c005803502ae00ac00b80c72a7e55fa015c36f03de00ac0e44035ab7a11740f784190037110400d88568033006465b8421086609ac1228587001a16742ec86b90042037400783b30782009c7498e891d4a011c74f4019801a09142c3859d0bb20bb495982f70042037406780011cf200d41fd8019011a1fba01ac035001a09142c3859d0bb21b3c01082f707f603740678cc907ee07bc1f6935d0f9207e42034035801a037473c82450b0e16742ec82ed2566008417b83fb019e003c0008035263a4c6c0578019002e0fb497f8509077a4d740b987ef0f920054af883f702ee07bc0e440579fee0524783404b8cea4f0a024c02900a10086006859d0b0e093200bc0bd051500361228049077e01241228587001a4c6c13580b7017a4c7401a80cf001e00042ed85d71c6a04fc36c80210542032c02b87f1098205240258141078a005a025c0cb012a012c395937709da031202bc421196e3552025c0ff078a0062024c2450b0e003498d80af006a033c02486d90bb2413c2cd813b07ee012c17e40178982007400b404b8db2519c0d984108093003400080490002003c06782450b0e003498e931b009602dc1e283c90cc6117402b92ff0fde0a7a02bd04f05da1092025c26b017a0bdc17483f728ce061c0d993d92596012432683c507920ee4395845d0d8616c43f887f5095a00b4a7c84b727f501261e283c900d100ce019900880833db47d287111f4500360068587048a033c0078cb726ee01040d781b90092519c05a80cf009206f400786d9004d01260de81bb037200dc2c382450826176c2eb8e3500ae0e0c0b8816e8083003465b8cc9001e4ddc12280410092) (ReplayFast.packedGroup 6 0x2c067800f0002000c2f9800d000a00440038013002a05fc8ee91a323c2478c8ef83b503ea041433a91d706ba01fc2f094a121d608dc00488530faa557c2c883d30c39002608281f510160024ae1803f05b64acc8ea40158002033c001800d000a00440038179001e002c2f980150e56477491f9243236a490480d871103ea19d41dc922506ba17840c7807d2266307c141808b101a0bfc191831f198a00bc13040158002033c001800d000a0044003800f001617cc1e483b52042407c800901d1fe6405405081f50cea0d742f0807d2b86307c16d832325e2164c2c88fc9002e404a009cf7d1eca0f240bf8f0a802300a4012805107923df2003c001001e033c0058003001a00140038011248249147c091b907920ed40fa8105203e48a41ae807f002a231c56c923b0a8e004c8a2804b007a00fc16d90ff2442005e11b804d2269004e21080f119320222008c001001e033c0058003001a00140038a830be6004439591dd1efa48fc8da871103ea19d40598013077248941ae85e1031e01f48998c1f05060bfc76c855f263a0bd408d810c80274774395901b03320f4413f806103ee2e54118818c8023000400780cf0016000c0068005000e17cc1e483b50022475c7b291a323be40041ae807f0bc207d40828675002a214c3ea955f0b2616441e9861d21d500461e4800f0006001420a83b50792000400780cf0016000c0068005000e00447f991b100fe17846e180a88023000400780cf0016000c0068005000e1c441da83c9150617cc0fa81050cea004400988a3115622b445488010f66209445795c3183e047c19a868d05b604b417f83490d720bf400f81f700c202b428e8ce7021a593a009c71110c215442f08651244d00468b58f4b1fbe0d7403f85e1002a366a003c5f323c6490c92392491f060f241da8025204248ac13f800722ed0016006800b019e001400880cf00160034002810b0002003c067800b001a0014001801304f20ed41388001016204140fa802d06b2003c00585f3019e005c7ba8f9704fe01fc07c945d1ab61e5c04e85e525921e14236955f00720f4c1c04017800202c408281f5001e002c2f980cf002e0e6493b4017805a0d6403f80151082214c4678ecb0732557c46a809d0bca4a1c1e984bd02a611b426140158f6a1e7c08f800900b6028a009c01103d605fc13840118792042a002c359001a003c00580030be6000422492e3106e210441e88010f6a22bc002809507920ee400881f5020a19d444295c3183e008ca8a846501de3a5490591f3241a1a7c35e81cf0bc22e1400c87d68023002c06791c907323d7a002c00125c620f445788410f6a1124016800d001e002c0678013002a048444292e1000a3fc47fe80571fea1c440b480f4800b000422492e310821ed40168125000a22143cf945d0022005c13f914c802f003c8aa401580024b8c41e88af10821ed441b88010892003c0058003019e005400b80231979005e8d6817f1ff90056000800f019e002c001800d00260ed42f98017002a18047fd40158002002c067817f002a3d6200bd2e3107a22bc42087b5106e2004224802d06b207d408286752b86307c011951508ca03bc19e869f039e04b438680170bfe1f5c00d809904ee083c1409444803705640c58df7201a00663e1858f2a09005e38681cf02b2005c0c58df7201a40143e184d729f1005e0e786e502b21e7c1ac8019012e005c0048dd31ed23dc406193530c9e53e200cc159014a5474ab3807b288a3a2c40c4017812e016c0044013a5c620ec453883d115e21043da8449002622149c383990035004e8e591a91ff209fc02a400d801e002c00185f3019e0004276800d002601240cc83d1074a005c222836d0102210441e8105020e040c3da88af110602c409080190e1e05b428183e30a0a19c4268948b2bc500668e783991ec1005e02484ed0e5617cc00b8447003247848dc87130165006622380490e1e02cc8d18ff31eb609fc0aa806100ca07dc5ca401789da1cac8f1902124921c5413f806103ee017c5ca4013801a003c276800b000617cc06780010772004c05881050102491c9248f83245600942f08019024a108403482910042440400e88a3002d007601e822f0fb252a4146801c8043052c2f2401d86ba02c40fa803d0b261e143eb8079010e19b489c828302c21954088841c8033003c92485e10f5e229c00bc80f22ed004e001800d0772004c007800b0be600042238713002e00b41b68841107a1ed44578883024a048434983e30a0a040433784a70eca578ca6d888b119a0e6436440178002003c067800b000617cc00683b90026111c3898017236e46c47ad91b90bc200948a780110ca208c4407804702fa228c45588ad0d7a1aec33892c90f661ffc0bd812502420014080814700c60eac1a58092802f20540598675004a1a4c7c08f771efe23042f088a7101e3d2a009c00f0016033c00981ea801b003c001800b019e00040c1800d077207ac007800b019e004e65e800b019e004c7ac91a3002b0e648d540138016000433a88ed118a230441f88a725c6477c8eb85e1101e455a006c181030601248009011201e143c7f840038016033c0078001196e0f141d983c10842000c9c3801b004a00340c181812022403c7f890050aee1c3c33a816311da052445f807310be)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35444 : (runProg 6 (evenMask 217) (s35444,get4 s35444 0) p35444).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1.H3 := by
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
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
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z736 := (m.upC 14 0 [10, 30] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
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
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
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
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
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
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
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
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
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
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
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
  have Z3898 := (m.poolC true [11] [16, 32] 0 1 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3914 := (m.poolC true [22] [16, 32] 0 1 (by decide))
  have Z3922 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3942 := (m.poolC true [38] [16, 32] 0 1 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3958 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3962 := (m.poolC true [55] [16, 32] 0 1 (by decide))
  have Z3970 := (m.poolC true [61] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3981 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4001 := (m.poolC true [7, 28] [16] 0 0 (by decide))
  have Z4003 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 44] [16] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4225 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4227 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4243 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4299 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4309 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4311 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4543 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6521 := (m.poolC false [29, 51] [30] 0 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6525 := (m.poolC false [29, 53] [30] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6553 := (m.poolC false [33, 45] [30] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6685 := (m.poolC false [43, 57] [30] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6697 := (m.poolC false [45, 57] [30] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6705 := (m.poolC false [51, 57] [30] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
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
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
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
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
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
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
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
  have Z7579 := (m.poolC false [24, 29, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h36 h76 h82 h88 h90 h92 h100 h102 h104
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u26 := (R u90 Z1288 90)
  have u89 := (R u92 (R u90 (R u82 Z1316 82) 90) 92)
  have u94 := (R u92 (R u90 (R u82 Z1325 82) 90) 92)
  have u74 := (R u92 (R u90 (R u82 Z1328 82) 90) 92)
  have u122 := (R u92 (R u90 (R u82 Z1329 82) 90) 92)
  have u28 := (R u92 Z1394 92)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s35444 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3553,(R Z6982 u94 94),(R u1 Z4 1)⟩,⟨(R u90 (R u82 Z910 82) 90),Z4624,(R (R Z7722 u94 94) u122 122),(R u90 (R u82 Z910 82) 90)⟩,⟨Z2083,Z5185,Z2083,Z2083⟩,⟨Z2768,Z6082,Z2768,Z2768⟩⟩,⟨⟨(R u1 Z206 1),Z3745,(R (R Z7101 u74 74) u89 89),(R u1 Z206 1)⟩,⟨(R Z1101 u18 18),Z4786,(R Z7836 u122 122),(R Z1101 u18 18)⟩,⟨Z2241,Z5309,Z2241,Z2241⟩,⟨(R (R Z2961 u89 89) u122 122),(R (R Z6448 u89 89) u122 122),(R (R Z2961 u89 89) u122 122),(R (R Z2961 u89 89) u122 122)⟩⟩,⟨⟨(R u1 Z408 1),Z3942,(R Z7361 u122 122),(R u1 Z408 1)⟩,⟨Z1452,(R Z4931 u76 76),Z1452,Z1452⟩,⟨Z2367,Z5459,Z2367,Z2367⟩,⟨(R u127 Z3166 127),(R Z6713 u74 74),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z689,Z4227,(R Z7541 u88 88),Z689⟩,⟨(R Z1813 u100 100),Z5058,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R Z2567 u18 18),Z5752,(R Z2567 u18 18),(R Z2567 u18 18)⟩,⟨(R u127 Z3300 127),Z6846,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨Z35,Z3602,(R Z7000 u122 122),Z35⟩,⟨(R Z965 u81 81),Z4688,Z7739,(R Z965 u81 81)⟩,⟨Z2136,Z5204,Z2136,Z2136⟩,⟨(R u102 Z2798 102),(R Z6156 u74 74),(R u102 Z2798 102),(R u102 Z2798 102)⟩⟩,⟨⟨Z264,Z3794,(R Z7131 u74 74),Z264⟩,⟨(R Z1177 u88 88),Z4810,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2258,Z5345,Z2258,Z2258⟩,⟨(R u63 Z3036 63),(R Z6527 u94 94),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R Z482 u26 26),Z4008,(R (R Z7422 u89 89) u122 122),(R Z482 u26 26)⟩,⟨Z1504,(R Z4951 u76 76),Z1504,Z1504⟩,⟨(R u102 Z2391 102),Z5601,(R u102 Z2391 102),(R u102 Z2391 102)⟩,⟨Z3217,(R Z6738 u74 74),Z3217,Z3217⟩⟩,⟨⟨(R u15 Z728 15),Z4292,(R (R Z7566 u88 88) u122 122),(R u15 Z728 15)⟩,⟨(R (R u36 Z1843 36) u40 40),Z5081,(R (R u36 Z1843 36) u40 40),(R (R u36 Z1843 36) u40 40)⟩,⟨(R u113 Z2632 113),Z5859,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3392,Z6875,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3641,(R Z7035 u122 122),(R u1 Z100 1)⟩,⟨Z1006,(R Z4740 u76 76),Z7764,Z1006⟩,⟨Z2152,Z5241,Z2152,Z2152⟩,⟨(R u127 Z2846 127),Z6272,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z300,Z3845,(R Z7150 u74 74),Z300⟩,⟨Z1196,Z4856,Z1196,Z1196⟩,⟨Z2303,Z5370,Z2303,Z2303⟩,⟨Z3092,(R Z6568 u122 122),Z3092,Z3092⟩⟩,⟨⟨(R Z562 u76 76),(R Z4092 u76 76),Z7479,(R Z562 u76 76)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5004 u76 76),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2477,Z5659,Z2477,Z2477⟩,⟨(R u127 Z3251 127),Z6788,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z751 79),Z4356,(R (R Z7622 u89 89) u122 122),(R u79 Z751 79)⟩,⟨(R u104 (R u102 Z1961 102) 104),Z5115,(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨(R u36 Z2666 36),(R Z5960 u74 74),(R u36 Z2666 36),(R u36 Z2666 36)⟩,⟨Z3445,(R Z6898 u74 74),Z3445,Z3445⟩⟩⟩,⟨⟨⟨Z158,Z3703,(R Z7080 u74 74),Z158⟩,⟨(R Z1070 u81 81),Z4766,Z7792,(R Z1070 u81 81)⟩,⟨Z2197,Z5286,Z2197,Z2197⟩,⟨(R u104 Z2888 104),(R Z6364 u88 88),(R u104 Z2888 104),(R u104 Z2888 104)⟩⟩,⟨⟨(R u79 Z346 79),Z3876,(R (R Z7309 u88 88) u94 94),(R u79 Z346 79)⟩,⟨(R Z1366 u28 28),(R Z4905 u76 76),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2341,Z5411,Z2341,Z2341⟩,⟨(R u63 Z3126 63),Z6674,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u15 Z634 15),Z4168,(R (R Z7518 u88 88) u94 94),(R u15 Z634 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5041 u76 76),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2527 113),Z5734,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3268 63),(R Z6816 u89 89),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u15 Z768 15),Z4488,(R Z7695 u94 94),(R u15 Z768 15)⟩,⟨(R u104 Z2004 104),Z5144,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u49 Z2706 49),Z6008,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3505,(R Z6950 u88 88),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3560,(R Z6987 u94 94),(R u1 Z18 1)⟩,⟨Z926,Z4640,(R (R Z7726 u94 94) u122 122),Z926⟩,⟨Z2107,Z5189,Z2107,Z2107⟩,⟨(R Z2777 u38 38),Z6092,(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R u65 Z221 65),Z3759,(R (R Z7105 u74 74) u89 89),(R u65 Z221 65)⟩,⟨(R u82 Z1121 82),Z4792,(R Z7842 u122 122),(R u82 Z1121 82)⟩,⟨Z2246,Z5314,Z2246,Z2246⟩,⟨Z2977,(R Z6502 u94 94),Z2977,Z2977⟩⟩,⟨⟨(R u1 Z423 1),Z3970,Z7390,(R u1 Z423 1)⟩,⟨Z1464,(R Z4936 u76 76),Z1464,Z1464⟩,⟨Z2377,Z5463,Z2377,Z2377⟩,⟨Z3185,(R Z6720 u94 94),Z3185,Z3185⟩⟩,⟨⟨Z694,Z4240,(R Z7554 u88 88),Z694⟩,⟨(R u36 Z1820 36),Z5066,(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R u113 (R u82 Z2574 82) 113),Z5836,(R u113 (R u82 Z2574 82) 113),(R u113 (R u82 Z2574 82) 113)⟩,⟨Z3320,Z6851,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3614,Z7007,(R u1 Z40 1)⟩,⟨Z970,Z4704,Z7746,Z970⟩,⟨Z2140,Z5209,Z2140,Z2140⟩,⟨(R u63 Z2811 63),(R Z6164 u74 74),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R Z272 u38 38),Z3814,(R Z7135 u74 74),(R Z272 u38 38)⟩,⟨Z1184,Z4827,Z1184,Z1184⟩,⟨(R u36 Z2262 36),Z5350,(R u36 Z2262 36),(R u36 Z2262 36)⟩,⟨(R u127 Z3050 127),Z6536,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z512,Z4032,(R Z7441 u94 94),Z512⟩,⟨Z1514,(R Z4962 u76 76),Z1514,Z1514⟩,⟨Z2401,Z5605,Z2401,Z2401⟩,⟨(R Z3227 u94 94),(R Z6743 u74 74),(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨(R u15 Z736 15),Z4300,(R (R Z7584 u89 89) u94 94),(R u15 Z736 15)⟩,⟨Z1886,Z5085,Z1886,Z1886⟩,⟨(R u113 Z2636 113),Z5865,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3397,Z6879,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3658,(R (R Z7057 u74 74) u94 94),(R u65 Z117 65)⟩,⟨(R u92 Z1016 92),(R Z4748 u76 76),(R Z7768 u122 122),(R u92 Z1016 92)⟩,⟨Z2156,Z5247,Z2156,Z2156⟩,⟨(R u127 Z2852 127),Z6284,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u15 Z315 15),Z3854,(R Z7160 u74 74),(R u15 Z315 15)⟩,⟨Z1200,Z4885,Z1200,Z1200⟩,⟨Z2315,Z5394,Z2315,Z2315⟩,⟨(R Z3096 u28 28),Z6588,(R Z3096 u28 28),(R Z3096 u28 28)⟩⟩,⟨⟨Z580,(R Z4108 u76 76),Z7486,Z580⟩,⟨Z1606,(R Z5008 u76 76),Z1606,Z1606⟩,⟨(R u104 Z2497 104),Z5692,(R u104 Z2497 104),(R u104 Z2497 104)⟩,⟨(R u127 Z3255 127),(R (R Z6795 u88 88) u94 94),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z755 79),Z4424,(R Z7627 u89 89),(R u79 Z755 79)⟩,⟨(R u104 (R u102 Z1965 102) 104),Z5124,(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨Z2680,Z5972,Z2680,Z2680⟩,⟨Z3456,Z6922,Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z173,Z3716,(R (R Z7085 u74 74) u88 88),Z173⟩,⟨(R Z1075 u81 81),Z4771,(R Z7796 u122 122),(R Z1075 u81 81)⟩,⟨Z2212,Z5295,Z2212,Z2212⟩,⟨(R u104 Z2902 104),(R Z6390 u88 88),(R u104 Z2902 104),(R u104 Z2902 104)⟩⟩,⟨⟨Z365,Z3881,(R Z7330 u89 89),Z365⟩,⟨(R u92 (R u90 Z1421 90) 92),(R Z4915 u76 76),(R u92 (R u90 Z1421 90) 92),(R u92 (R u90 Z1421 90) 92)⟩,⟨Z2345,Z5415,Z2345,Z2345⟩,⟨(R u63 Z3137 63),Z6684,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u79 Z647 79),Z4180,(R Z7522 u88 88),(R u79 Z647 79)⟩,⟨Z1712,(R Z5046 u76 76),Z1712,Z1712⟩,⟨(R u113 Z2532 113),Z5739,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 Z3272 63),(R Z6831 u94 94),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z792 79),Z4508,(R Z7701 u94 94),(R u79 Z792 79)⟩,⟨Z2029,Z5165,Z2029,Z2029⟩,⟨(R u113 Z2727 113),Z6018,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3524,(R Z6955 u88 88),Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3575,(R (R Z6991 u94 94) u122 122),(R u65 Z23 65)⟩,⟨Z940,Z4656,(R Z7730 u94 94),Z940⟩,⟨Z2113,Z5193,Z2113,Z2113⟩,⟨(R u102 Z2782 102),(R (R Z6128 u74 74) u94 94),(R u102 Z2782 102),(R u102 Z2782 102)⟩⟩,⟨⟨(R u65 Z238 65),Z3763,(R (R Z7120 u74 74) u94 94),(R u65 Z238 65)⟩,⟨Z1148,Z4797,Z7846,Z1148⟩,⟨(R u36 Z2250 36),Z5320,(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨(R Z2989 u26 26),(R Z6514 u94 94),(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u65 Z450 65),Z3983,(R Z7396 u122 122),(R u65 Z450 65)⟩,⟨Z1473,(R Z4941 u76 76),Z1473,Z1473⟩,⟨(R u102 Z2382 102),Z5495,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨Z3195,Z6727,Z3195,Z3195⟩⟩,⟨⟨(R (R Z718 u74 74) u94 94),Z4248,(R Z7558 u88 88),(R (R Z718 u74 74) u94 94)⟩,⟨(R u36 Z1827 36),Z5070,(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R u49 Z2597 49),Z5847,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3325,(R Z6855 u122 122),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3618,Z7027,(R u82 (R u65 Z64 65) 82)⟩,⟨Z989,Z4720,Z7756,Z989⟩,⟨Z2144,Z5215,Z2144,Z2144⟩,⟨(R u63 Z2821 63),(R Z6238 u88 88),(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨(R u102 Z286 102),Z3826,(R Z7140 u74 74),(R u102 Z286 102)⟩,⟨Z1188,Z4842,Z1188,Z1188⟩,⟨Z2280,Z5356,Z2280,Z2280⟩,⟨(R u127 Z3061 127),Z6552,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u15 Z524 15),Z4048,Z7448,(R u15 Z524 15)⟩,⟨(R Z1521 u26 26),(R Z4980 u76 76),(R Z1521 u26 26),(R Z1521 u26 26)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5639,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3234 63),(R (R Z6747 u74 74) u122 122),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z743 79),Z4308,(R Z7589 u89 89),(R u79 Z743 79)⟩,⟨Z1923,Z5091,Z1923,Z1923⟩,⟨(R u36 Z2653 36),Z5870,(R u36 Z2653 36),(R u36 Z2653 36)⟩,⟨Z3417,(R Z6883 u122 122),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3668,(R Z7066 u74 74),(R u65 Z128 65)⟩,⟨Z1046,Z4753,Z7782,Z1046⟩,⟨Z2167,Z5257,Z2167,Z2167⟩,⟨Z2872,(R Z6292 u122 122),Z2872,Z2872⟩⟩,⟨⟨(R u79 Z328 79),Z3862,(R Z7165 u74 74),(R u79 Z328 79)⟩,⟨Z1204,Z4891,Z1204,Z1204⟩,⟨Z2321,Z5399,Z2321,Z2321⟩,⟨(R u92 Z3107 92),(R Z6600 u122 122),(R u92 Z3107 92),(R u92 Z3107 92)⟩⟩,⟨⟨(R Z590 u28 28),Z4124,(R (R Z7496 u88 88) u89 89),(R Z590 u28 28)⟩,⟨Z1630,(R Z5029 u76 76),Z1630,Z1630⟩,⟨(R u49 Z2510 49),Z5705,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3259 127),(R Z6802 u88 88),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z760 15),Z4448,(R (R Z7631 u89 89) u122 122),(R u15 Z760 15)⟩,⟨(R u102 Z1975 102),Z5131,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨Z2691,(R Z5986 u94 94),Z2691,Z2691⟩,⟨Z3463,(R Z6932 u88 88),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3722,(R (R Z7091 u74 74) u88 88),(R Z190 u100 100)⟩,⟨Z1080,Z4777,Z7812,Z1080⟩,⟨Z2219,Z5300,Z2219,Z2219⟩,⟨(R u49 Z2917 49),(R Z6412 u89 89),(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R Z379 u40 40),Z3885,(R Z7348 u94 94),(R Z379 u40 40)⟩,⟨(R u92 Z1427 92),(R Z4919 u76 76),(R u92 Z1427 92),(R u92 Z1427 92)⟩,⟨Z2351,Z5439,Z2351,Z2351⟩,⟨(R u127 Z3151 127),Z6692,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z658 79),Z4191,(R Z7527 u88 88),(R u79 Z658 79)⟩,⟨(R Z1762 u100 100),(R Z5050 u76 76),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u113 (R Z2540 u81 81) 113),Z5744,(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,⟨(R u127 Z3292 127),(R Z6836 u94 94),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4532,(R Z7707 u94 94),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u104 Z2064 104),Z5174,(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u113 Z2739 113),(R Z6032 u74 74),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3540,(R (R Z6960 u89 89) u94 94),Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3591,Z6996,(R u65 Z28 65)⟩,⟨Z960,Z4672,Z7735,Z960⟩,⟨Z2131,Z5200,Z2131,Z2131⟩,⟨(R u102 Z2791 102),(R Z6140 u74 74),(R u102 Z2791 102),(R u102 Z2791 102)⟩⟩,⟨⟨Z255,Z3771,(R (R Z7126 u74 74) u94 94),Z255⟩,⟨Z1155,Z4802,(R Z7850 u122 122),Z1155⟩,⟨Z2254,Z5325,Z2254,Z2254⟩,⟨(R u63 Z3019 63),(R Z6521 u94 94),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨Z470,Z4000,(R Z7408 u88 88),Z470⟩,⟨(R (R Z1496 u89 89) u94 94),(R Z4947 u76 76),(R (R Z1496 u89 89) u94 94),(R (R Z1496 u89 89) u94 94)⟩,⟨Z2387,Z5505,Z2387,Z2387⟩,⟨Z3200,(R Z6733 u74 74),Z3200,Z3200⟩⟩,⟨⟨(R (R Z722 u74 74) u94 94),Z4271,(R Z7562 u88 88),(R (R Z722 u74 74) u94 94)⟩,⟨(R u36 Z1834 36),Z5075,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u113 Z2621 113),Z5851,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3375,Z6870,Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z88,Z3633,Z7031,Z88⟩,⟨(R u82 Z999 82),(R Z4733 u76 76),Z7760,(R u82 Z999 82)⟩,⟨Z2148,Z5221,Z2148,Z2148⟩,⟨(R u127 Z2834 127),Z6254,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z290,Z3830,(R (R Z7144 u74 74) u122 122),Z290⟩,⟨Z1192,Z4852,Z1192,Z1192⟩,⟨(R (R Z2293 u76 76) u100 100),Z5365,(R (R Z2293 u76 76) u100 100),(R (R Z2293 u76 76) u100 100)⟩,⟨Z3071,Z6560,Z3071,Z3071⟩⟩,⟨⟨(R u79 Z551 79),(R Z4064 u76 76),(R Z7452 u122 122),(R u79 Z551 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z4991 u76 76),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z5650,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3247 63),(R Z6779 u88 88),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z747 79),Z4320,(R Z7595 u89 89),(R u79 Z747 79)⟩,⟨(R u104 (R u102 Z1954 102) 104),Z5098,(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨(R u36 Z2661 36),Z5942,(R u36 Z2661 36),(R u36 Z2661 36)⟩,⟨Z3434,(R Z6891 u74 74),Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z141,Z3684,(R Z7072 u74 74),Z141⟩,⟨Z1053,Z4761,Z7788,Z1053⟩,⟨(R (R Z2186 u74 74) u122 122),Z5264,(R (R Z2186 u74 74) u122 122),(R (R Z2186 u74 74) u122 122)⟩,⟨(R Z2883 u40 40),Z6330,(R Z2883 u40 40),(R Z2883 u40 40)⟩⟩,⟨⟨(R u79 Z340 79),Z3868,(R (R Z7169 u74 74) u122 122),(R u79 Z340 79)⟩,⟨(R Z1260 u26 26),Z4899,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2329,Z5405,Z2329,Z2329⟩,⟨(R u92 Z3117 92),Z6620,(R u92 Z3117 92),(R u92 Z3117 92)⟩⟩,⟨⟨(R u15 Z621 15),Z4144,(R (R Z7513 u88 88) u94 94),(R u15 Z621 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5037 u76 76),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2518 49),Z5728,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3264,(R (R Z6807 u89 89) u94 94),Z3264,Z3264⟩⟩,⟨⟨(R u15 Z764 15),Z4464,(R Z7691 u94 94),(R u15 Z764 15)⟩,⟨Z1993,Z5140,Z1993,Z1993⟩,⟨(R Z2697 u100 100),Z5992,(R Z2697 u100 100),(R Z2697 u100 100)⟩,⟨Z3498,Z6943,Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z194,Z3737,(R (R (R Z7096 u74 74) u89 89) u94 94),Z194⟩,⟨Z1090,Z4781,(R Z7817 u122 122),Z1090⟩,⟨Z2236,Z5304,Z2236,Z2236⟩,⟨(R u49 Z2930 49),(R Z6436 u89 89),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u104 Z394 104),Z3902,(R (R Z7352 u94 94) u122 122),(R u104 Z394 104)⟩,⟨(R u92 (R u90 Z1435 90) 92),(R Z4925 u76 76),(R u92 (R u90 Z1435 90) 92),(R u92 (R u90 Z1435 90) 92)⟩,⟨Z2358,Z5453,Z2358,Z2358⟩,⟨(R u127 Z3162 127),(R Z6705 u122 122),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z671,Z4208,(R Z7534 u88 88),Z671⟩,⟨(R u36 Z1772 36),(R Z5054 u76 76),(R u36 Z1772 36),(R u36 Z1772 36)⟩,⟨(R u49 Z2544 49),Z5748,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u127 Z3296 127),Z6842,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u90 (R u82 Z904 82) 90),Z4543,(R (R Z7711 u94 94) u122 122),(R u90 (R u82 Z904 82) 90)⟩,⟨(R u104 (R u102 Z2071 102) 104),Z5180,(R u104 (R u102 Z2071 102) 104),(R u104 (R u102 Z2071 102) 104)⟩,⟨Z2750,(R Z6060 u94 94),Z2750,Z2750⟩,⟨Z3546,(R Z6967 u89 89),Z3546,Z3546⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3555,(R Z6983 u94 94),(R u1 Z5 1)⟩,⟨(R u82 (R Z913 u81 81) 82),Z4628,(R Z7723 u94 94),(R u82 (R Z913 u81 81) 82)⟩,⟨Z2084,Z5186,Z2084,Z2084⟩,⟨(R Z2774 u38 38),Z6084,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u1 Z207 1),Z3746,(R (R Z7102 u74 74) u89 89),(R u1 Z207 1)⟩,⟨(R u82 Z1108 82),Z4787,Z7837,(R u82 Z1108 82)⟩,⟨Z2242,Z5310,Z2242,Z2242⟩,⟨Z2966,(R Z6494 u94 94),Z2966,Z2966⟩⟩,⟨⟨(R u1 Z411 1),Z3946,Z7372,(R u1 Z411 1)⟩,⟨Z1454,(R Z4933 u76 76),Z1454,Z1454⟩,⟨(R Z2373 u38 38),Z5460,(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨Z3175,Z6716,Z3175,Z3175⟩⟩,⟨⟨Z690,Z4228,(R Z7544 u88 88),Z690⟩,⟨(R Z1814 u100 100),Z5060,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u113 Z2568 113),Z5828,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3316,(R Z6847 u122 122),Z3316,Z3316⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3603,Z7004,(R u1 Z36 1)⟩,⟨(R Z966 u81 81),Z4692,(R Z7740 u122 122),(R Z966 u81 81)⟩,⟨Z2137,Z5205,Z2137,Z2137⟩,⟨(R u102 Z2799 102),(R Z6158 u74 74),(R u102 Z2799 102),(R u102 Z2799 102)⟩⟩,⟨⟨(R Z269 u38 38),Z3810,(R Z7132 u74 74),(R Z269 u38 38)⟩,⟨(R Z1179 u88 88),Z4811,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u36 Z2259 36),Z5346,(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨(R u63 Z3037 63),(R Z6528 u94 94),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R Z483 u26 26),Z4020,(R Z7434 u94 94),(R Z483 u26 26)⟩,⟨Z1508,(R Z4955 u76 76),Z1508,Z1508⟩,⟨(R u102 Z2392 102),Z5602,(R u102 Z2392 102),(R u102 Z2392 102)⟩,⟨(R Z3224 u122 122),(R Z6739 u74 74),(R Z3224 u122 122),(R Z3224 u122 122)⟩⟩,⟨⟨(R u15 Z731 15),Z4296,(R (R Z7578 u89 89) u94 94),(R u15 Z731 15)⟩,⟨(R (R u36 Z1844 36) u40 40),Z5082,(R (R u36 Z1844 36) u40 40),(R (R u36 Z1844 36) u40 40)⟩,⟨(R u113 Z2633 113),Z5860,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3393,Z6876,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3652,(R Z7036 u122 122),(R u1 Z104 1)⟩,⟨(R u92 (R u82 Z1010 82) 92),(R Z4744 u76 76),(R Z7765 u122 122),(R u92 (R u82 Z1010 82) 92)⟩,⟨Z2153,Z5243,Z2153,Z2153⟩,⟨(R u127 Z2847 127),Z6276,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u15 Z305 15),Z3847,(R (R Z7151 u74 74) u122 122),(R u15 Z305 15)⟩,⟨Z1197,Z4857,Z1197,Z1197⟩,⟨Z2304,Z5371,Z2304,Z2304⟩,⟨(R Z3093 u28 28),Z6572,(R Z3093 u28 28),(R Z3093 u28 28)⟩⟩,⟨⟨Z567,(R Z4096 u76 76),Z7480,Z567⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5005 u76 76),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R Z2478 u40 40),Z5660,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u127 Z3252 127),Z6790,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z752 79),Z4360,(R Z7624 u89 89),(R u79 Z752 79)⟩,⟨(R u104 (R u102 Z1962 102) 104),Z5116,(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,⟨(R u36 Z2667 36),Z5966,(R u36 Z2667 36),(R u36 Z2667 36)⟩,⟨Z3451,(R Z6899 u74 74),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3704,(R (R Z7081 u74 74) u122 122),(R u36 Z159 36)⟩,⟨(R Z1071 u81 81),Z4767,(R Z7793 u122 122),(R Z1071 u81 81)⟩,⟨Z2203,Z5288,Z2203,Z2203⟩,⟨(R u104 Z2891 104),(R Z6366 u88 88),(R u104 Z2891 104),(R u104 Z2891 104)⟩⟩,⟨⟨Z349,Z3878,(R Z7310 u88 88),Z349⟩,⟨(R u92 Z1375 92),(R Z4909 u76 76),(R u92 Z1375 92),(R u92 Z1375 92)⟩,⟨Z2342,Z5412,Z2342,Z2342⟩,⟨(R u63 Z3127 63),Z6678,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z643,Z4169,(R (R Z7519 u88 88) u94 94),Z643⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5043 u76 76),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2528 113),Z5735,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3269 63),(R (R Z6817 u89 89) u122 122),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z786 79),Z4496,(R (R Z7696 u94 94) u122 122),(R u79 Z786 79)⟩,⟨(R u104 Z2006 104),Z5145,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u49 Z2707 49),Z6010,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3510,(R Z6951 u88 88),Z3510,Z3510⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3561,(R Z6988 u94 94),(R u65 Z19 65)⟩,⟨Z934,Z4644,(R Z7727 u94 94),Z934⟩,⟨Z2108,Z5190,Z2108,Z2108⟩,⟨(R Z2778 u38 38),(R Z6106 u74 74),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u65 Z226 65),Z3760,(R (R (R Z7106 u74 74) u89 89) u122 122),(R u65 Z226 65)⟩,⟨(R (R Z1126 u88 88) u94 94),Z4793,Z7843,(R (R Z1126 u88 88) u94 94)⟩,⟨(R u36 Z2247 36),Z5315,(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨Z2979,(R Z6503 u94 94),Z2979,Z2979⟩⟩,⟨⟨(R u1 Z424 1),(R Z3976 u76 76),(R Z7391 u122 122),(R u1 Z424 1)⟩,⟨Z1465,(R Z4937 u76 76),Z1465,Z1465⟩,⟨Z2378,Z5481,Z2378,Z2378⟩,⟨Z3186,Z6721,Z3186,Z3186⟩⟩,⟨⟨Z695,Z4241,(R Z7555 u88 88),Z695⟩,⟨(R u36 Z1821 36),Z5067,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u113 (R u82 Z2577 82) 113),Z5841,(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩,⟨Z3321,Z6852,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3615,Z7012,(R u1 Z42 1)⟩,⟨Z976,Z4708,(R Z7747 u122 122),Z976⟩,⟨Z2141,Z5210,Z2141,Z2141⟩,⟨(R u63 Z2814 63),(R (R Z6166 u74 74) u122 122),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R Z273 u38 38),Z3816,(R (R Z7136 u74 74) u122 122),(R Z273 u38 38)⟩,⟨Z1185,Z4835,Z1185,Z1185⟩,⟨Z2269,Z5351,Z2269,Z2269⟩,⟨(R u127 Z3051 127),Z6538,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u15 Z517 15),Z4036,(R Z7442 u94 94),(R u15 Z517 15)⟩,⟨Z1515,(R Z4963 u76 76),Z1515,Z1515⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5606,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R (R Z3228 u94 94) u122 122),(R Z6744 u74 74),(R (R Z3228 u94 94) u122 122),(R (R Z3228 u94 94) u122 122)⟩⟩,⟨⟨(R u15 Z737 15),Z4301,(R (R Z7585 u89 89) u94 94),(R u15 Z737 15)⟩,⟨(R Z1894 u38 38),Z5086,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2645,Z5866,Z2645,Z2645⟩,⟨Z3399,(R Z6880 u122 122),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3661,(R Z7058 u74 74),(R u65 Z118 65)⟩,⟨Z1023,(R Z4749 u76 76),Z7770,Z1023⟩,⟨Z2159,Z5251,Z2159,Z2159⟩,⟨Z2855,Z6286,Z2855,Z2855⟩⟩,⟨⟨(R u15 Z317 15),Z3858,(R (R Z7162 u74 74) u122 122),(R u15 Z317 15)⟩,⟨Z1201,Z4886,Z1201,Z1201⟩,⟨Z2316,Z5395,Z2316,Z2316⟩,⟨(R Z3097 u28 28),Z6590,(R Z3097 u28 28),(R Z3097 u28 28)⟩⟩,⟨⟨Z587,(R Z4112 u76 76),(R Z7488 u122 122),Z587⟩,⟨Z1621,(R Z5009 u76 76),Z1621,Z1621⟩,⟨(R u104 Z2498 104),Z5702,(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨(R u127 Z3256 127),(R Z6796 u88 88),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z757 79),Z4428,(R Z7628 u89 89),(R u79 Z757 79)⟩,⟨(R u104 (R u102 Z1966 102) 104),Z5126,(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨Z2684,(R Z5974 u88 88),Z2684,Z2684⟩,⟨Z3458,Z6927,Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z179,Z3718,(R (R Z7087 u74 74) u88 88),Z179⟩,⟨Z1076,Z4772,Z7804,Z1076⟩,⟨Z2214,Z5296,Z2214,Z2214⟩,⟨(R Z2907 u88 88),(R Z6392 u88 88),(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨(R Z375 u40 40),Z3882,(R Z7343 u94 94),(R Z375 u40 40)⟩,⟨(R u92 (R u90 Z1422 90) 92),(R Z4916 u76 76),(R u92 (R u90 Z1422 90) 92),(R u92 (R u90 Z1422 90) 92)⟩,⟨Z2347,Z5416,Z2347,Z2347⟩,⟨(R u63 Z3138 63),(R Z6685 u122 122),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u79 Z648 79),Z4184,(R Z7523 u88 88),(R u79 Z648 79)⟩,⟨(R u36 Z1726 36),(R Z5047 u76 76),(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨(R u113 Z2534 113),Z5740,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3273 63),(R Z6833 u94 94),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z793 79),Z4512,(R Z7702 u94 94),(R u79 Z793 79)⟩,⟨(R u104 (R u102 Z2058 102) 104),Z5171,(R u104 (R u102 Z2058 102) 104),(R u104 (R u102 Z2058 102) 104)⟩,⟨(R u113 Z2731 113),Z6020,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3525,(R Z6956 u88 88),Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3578,Z6992,(R u65 Z24 65)⟩,⟨Z948,Z4660,(R (R Z7731 u94 94) u122 122),Z948⟩,⟨Z2115,Z5195,Z2115,Z2115⟩,⟨(R u102 Z2787 102),(R Z6130 u74 74),(R u102 Z2787 102),(R u102 Z2787 102)⟩⟩,⟨⟨(R u65 Z239 65),Z3764,(R (R Z7123 u74 74) u94 94),(R u65 Z239 65)⟩,⟨Z1151,Z4798,(R Z7847 u122 122),Z1151⟩,⟨(R u36 Z2251 36),Z5321,(R u36 Z2251 36),(R u36 Z2251 36)⟩,⟨(R Z2990 u26 26),(R Z6518 u94 94),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R (R Z455 u74 74) u89 89),Z3984,(R Z7397 u122 122),(R (R Z455 u74 74) u89 89)⟩,⟨Z1493,(R Z4944 u76 76),Z1493,Z1493⟩,⟨(R u102 Z2383 102),Z5497,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨Z3196,Z6728,Z3196,Z3196⟩⟩,⟨⟨(R Z719 u74 74),Z4252,(R Z7559 u88 88),(R Z719 u74 74)⟩,⟨(R u36 Z1828 36),Z5071,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u49 Z2598 49),Z5848,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3326,Z6858,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3619,Z7028,(R u65 Z65 65)⟩,⟨(R (R Z992 u18 18) u28 28),Z4724,Z7757,(R (R Z992 u18 18) u28 28)⟩,⟨Z2145,Z5218,Z2145,Z2145⟩,⟨(R u63 Z2823 63),(R Z6242 u89 89),(R u63 Z2823 63),(R u63 Z2823 63)⟩⟩,⟨⟨Z287,Z3827,(R Z7141 u74 74),Z287⟩,⟨Z1189,Z4846,Z1189,Z1189⟩,⟨(R (R Z2290 u76 76) u100 100),Z5359,(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,⟨(R u127 Z3062 127),Z6553,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u15 Z530 15),(R Z4052 u76 76),Z7449,(R u15 Z530 15)⟩,⟨(R Z1525 u26 26),(R Z4984 u76 76),(R Z1525 u26 26),(R Z1525 u26 26)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z5642,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3237 63),(R Z6768 u94 94),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z744 79),Z4309,(R Z7592 u89 89),(R u79 Z744 79)⟩,⟨(R u104 (R u102 Z1951 102) 104),Z5094,(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨(R u36 Z2655 36),Z5871,(R u36 Z2655 36),(R u36 Z2655 36)⟩,⟨Z3418,(R (R Z6887 u74 74) u88 88),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3670,(R (R Z7067 u74 74) u122 122),(R u65 Z129 65)⟩,⟨Z1048,Z4755,Z7783,Z1048⟩,⟨Z2173,Z5260,Z2173,Z2173⟩,⟨Z2874,(R Z6294 u88 88),Z2874,Z2874⟩⟩,⟨⟨(R u79 Z331 79),Z3863,(R (R Z7166 u74 74) u122 122),(R u79 Z331 79)⟩,⟨Z1205,Z4892,Z1205,Z1205⟩,⟨Z2326,Z5400,Z2326,Z2326⟩,⟨Z3114,Z6610,Z3114,Z3114⟩⟩,⟨⟨(R Z591 u28 28),Z4128,(R (R Z7498 u88 88) u89 89),(R Z591 u28 28)⟩,⟨(R Z1631 u28 28),(R Z5032 u76 76),(R Z1631 u28 28),(R Z1631 u28 28)⟩,⟨(R u49 Z2511 49),Z5706,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3260 127),(R Z6803 u88 88),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z761 15),Z4452,(R (R Z7632 u89 89) u122 122),(R u15 Z761 15)⟩,⟨Z1977,Z5134,Z1977,Z1977⟩,⟨(R Z2694 u100 100),(R Z5987 u94 94),(R Z2694 u100 100),(R Z2694 u100 100)⟩,⟨Z3464,(R Z6935 u94 94),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),Z3724,(R (R Z7092 u74 74) u88 88),(R (R Z191 u76 76) u100 100)⟩,⟨Z1084,Z4778,Z7813,Z1084⟩,⟨Z2223,Z5301,Z2223,Z2223⟩,⟨(R u49 Z2920 49),(R Z6416 u89 89),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u104 Z383 104),Z3886,(R Z7349 u94 94),(R u104 Z383 104)⟩,⟨(R u92 Z1429 92),(R Z4920 u76 76),(R u92 Z1429 92),(R u92 Z1429 92)⟩,⟨Z2352,Z5443,Z2352,Z2352⟩,⟨(R u127 Z3152 127),Z6696,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z659 79),Z4192,(R Z7528 u88 88),(R u79 Z659 79)⟩,⟨Z1765,(R Z5051 u76 76),Z1765,Z1765⟩,⟨Z2541,Z5745,Z2541,Z2541⟩,⟨(R u127 Z3293 127),(R Z6837 u94 94),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4536,(R Z7708 u94 94),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u104 Z2065 104),Z5175,(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R u113 Z2743 113),Z6038,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3542,(R Z6961 u89 89),Z3542,Z3542⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3593,Z6997,(R u65 Z30 65)⟩,⟨Z961,Z4676,Z7736,Z961⟩,⟨Z2133,Z5201,Z2133,Z2133⟩,⟨(R u102 Z2793 102),(R Z6148 u74 74),(R u102 Z2793 102),(R u102 Z2793 102)⟩⟩,⟨⟨Z258,Z3773,(R (R (R Z7127 u74 74) u94 94) u122 122),Z258⟩,⟨Z1168,Z4806,(R Z7851 u122 122),Z1168⟩,⟨Z2255,Z5326,Z2255,Z2255⟩,⟨(R u63 Z3023 63),(R Z6523 u94 94),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z472,Z4001,(R Z7409 u88 88),Z472⟩,⟨(R Z1497 u94 94),(R Z4948 u76 76),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u102 Z2388 102),Z5506,(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨Z3201,(R (R Z6734 u74 74) u88 88),Z3201,Z3201⟩⟩,⟨⟨(R (R Z723 u74 74) u94 94),Z4272,(R (R Z7563 u88 88) u122 122),(R (R Z723 u74 74) u94 94)⟩,⟨(R u36 Z1838 36),Z5076,(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨(R u113 Z2622 113),Z5853,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3376,Z6871,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3635,Z7032,(R u1 Z89 1)⟩,⟨(R u82 Z1000 82),(R Z4734 u76 76),Z7761,(R u82 Z1000 82)⟩,⟨Z2149,Z5235,Z2149,Z2149⟩,⟨(R u127 Z2837 127),Z6256,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u102 Z291 102),Z3831,(R Z7147 u74 74),(R u102 Z291 102)⟩,⟨Z1193,Z4853,Z1193,Z1193⟩,⟨(R (R Z2294 u76 76) u100 100),Z5366,(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,⟨Z3073,Z6562,Z3073,Z3073⟩⟩,⟨⟨(R u79 Z555 79),(R Z4072 u76 76),Z7458,(R u79 Z555 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z4995 u76 76),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2454,Z5651,Z2454,Z2454⟩,⟨(R u127 Z3248 127),(R Z6782 u94 94),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z748 79),Z4328,(R (R Z7596 u89 89) u122 122),(R u79 Z748 79)⟩,⟨(R u102 Z1957 102),Z5099,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u36 Z2663 36),Z5954,(R u36 Z2663 36),(R u36 Z2663 36)⟩,⟨Z3436,(R Z6893 u74 74),Z3436,Z3436⟩⟩⟩,⟨⟨⟨Z146,Z3686,(R Z7074 u74 74),Z146⟩,⟨Z1057,Z4763,Z7789,Z1057⟩,⟨(R (R Z2187 u74 74) u122 122),Z5265,(R (R Z2187 u74 74) u122 122),(R (R Z2187 u74 74) u122 122)⟩,⟨(R Z2884 u40 40),Z6338,(R Z2884 u40 40),(R Z2884 u40 40)⟩⟩,⟨⟨(R u79 Z341 79),Z3873,(R Z7170 u74 74),(R u79 Z341 79)⟩,⟨Z1341,Z4901,Z1341,Z1341⟩,⟨Z2338,Z5406,Z2338,Z2338⟩,⟨(R Z3118 u122 122),Z6660,(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩,⟨⟨(R u15 Z622 15),Z4148,(R (R Z7514 u88 88) u94 94),(R u15 Z622 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5038 u76 76),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2524 49),Z5729,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3265 63),(R Z6808 u89 89),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z765 15),Z4468,(R Z7692 u94 94),(R u15 Z765 15)⟩,⟨(R Z1999 u40 40),Z5141,(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R Z2698 u100 100),Z5994,(R Z2698 u100 100),(R Z2698 u100 100)⟩,⟨Z3500,Z6944,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3738,(R (R Z7097 u74 74) u89 89),(R u1 Z195 1)⟩,⟨Z1091,Z4782,Z7833,Z1091⟩,⟨Z2237,Z5306,Z2237,Z2237⟩,⟨(R u49 Z2932 49),(R Z6438 u89 89),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u104 Z397 104),Z3914,Z7356,(R u104 Z397 104)⟩,⟨(R u92 Z1438 92),(R Z4926 u76 76),(R u92 Z1438 92),(R u92 Z1438 92)⟩,⟨Z2360,Z5456,Z2360,Z2360⟩,⟨(R u127 Z3163 127),(R Z6706 u122 122),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z677,Z4212,(R Z7535 u88 88),Z677⟩,⟨Z1783,(R Z5055 u76 76),Z1783,Z1783⟩,⟨(R u49 Z2546 49),Z5749,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 Z3297 127),Z6843,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u90 (R u82 Z905 82) 90),Z4544,(R Z7719 u94 94),(R u90 (R u82 Z905 82) 90)⟩,⟨(R u104 (R u102 Z2072 102) 104),Z5182,(R u104 (R u102 Z2072 102) 104),(R u104 (R u102 Z2072 102) 104)⟩,⟨Z2753,Z6062,Z2753,Z2753⟩,⟨Z3547,(R Z6968 u89 89),Z3547,Z3547⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3557,(R Z6984 u94 94),(R u1 Z12 1)⟩,⟨Z917,Z4632,(R Z7724 u94 94),Z917⟩,⟨Z2089,Z5187,Z2089,Z2089⟩,⟨Z2775,Z6088,Z2775,Z2775⟩⟩,⟨⟨(R u1 Z212 1),Z3756,(R (R Z7103 u74 74) u89 89),(R u1 Z212 1)⟩,⟨(R u82 Z1109 82),Z4788,(R Z7839 u122 122),(R u82 Z1109 82)⟩,⟨Z2243,Z5311,Z2243,Z2243⟩,⟨Z2968,(R Z6496 u94 94),Z2968,Z2968⟩⟩,⟨⟨(R u1 Z414 1),Z3958,(R Z7387 u122 122),(R u1 Z414 1)⟩,⟨Z1456,(R Z4934 u76 76),Z1456,Z1456⟩,⟨(R Z2374 u38 38),Z5461,(R Z2374 u38 38),(R Z2374 u38 38)⟩,⟨Z3177,(R Z6717 u88 88),Z3177,Z3177⟩⟩,⟨⟨Z691,Z4232,(R (R Z7545 u88 88) u122 122),Z691⟩,⟨(R Z1815 u100 100),Z5061,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2570 113),Z5832,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3317,Z6848,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3604,Z7005,(R u1 Z37 1)⟩,⟨(R Z967 u81 81),Z4696,Z7744,(R Z967 u81 81)⟩,⟨Z2138,Z5206,Z2138,Z2138⟩,⟨Z2801,(R Z6160 u74 74),Z2801,Z2801⟩⟩,⟨⟨(R Z270 u38 38),Z3811,(R Z7133 u74 74),(R Z270 u38 38)⟩,⟨(R Z1180 u88 88),Z4812,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u36 Z2260 36),Z5348,(R u36 Z2260 36),(R u36 Z2260 36)⟩,⟨(R u127 Z3045 127),(R (R Z6530 u94 94) u122 122),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R Z484 u26 26),Z4024,(R Z7439 u94 94),(R Z484 u26 26)⟩,⟨Z1509,(R Z4959 u76 76),Z1509,Z1509⟩,⟨(R u102 Z2394 102),Z5603,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R (R Z3225 u94 94) u122 122),(R Z6740 u74 74),(R (R Z3225 u94 94) u122 122),(R (R Z3225 u94 94) u122 122)⟩⟩,⟨⟨(R u15 Z732 15),Z4297,(R (R Z7579 u89 89) u94 94),(R u15 Z732 15)⟩,⟨Z1871,Z5083,Z1871,Z1871⟩,⟨(R u113 Z2634 113),Z5861,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3394,(R Z6877 u122 122),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3654,(R (R Z7054 u74 74) u88 88),(R u65 Z115 65)⟩,⟨(R u92 (R u82 Z1011 82) 92),(R Z4745 u76 76),Z7766,(R u92 (R u82 Z1011 82) 92)⟩,⟨Z2154,Z5244,Z2154,Z2154⟩,⟨(R u127 Z2849 127),Z6280,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u15 Z308 15),Z3848,(R Z7158 u74 74),(R u15 Z308 15)⟩,⟨Z1198,Z4858,Z1198,Z1198⟩,⟨Z2312,Z5372,Z2312,Z2312⟩,⟨(R Z3094 u28 28),Z6580,(R Z3094 u28 28),(R Z3094 u28 28)⟩⟩,⟨⟨Z569,(R Z4100 u76 76),Z7484,Z569⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5006 u76 76),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R Z2479 u40 40),Z5661,(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨(R u127 Z3253 127),Z6791,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z753 79),Z4364,(R Z7625 u89 89),(R u79 Z753 79)⟩,⟨(R u104 (R u102 Z1963 102) 104),Z5120,(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨Z2669,Z5968,Z2669,Z2669⟩,⟨Z3452,(R (R Z6900 u74 74) u122 122),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3706,(R (R (R Z7082 u74 74) u88 88) u89 89),(R u36 Z160 36)⟩,⟨(R Z1072 u81 81),Z4768,Z7794,(R Z1072 u81 81)⟩,⟨Z2204,Z5292,Z2204,Z2204⟩,⟨(R u104 Z2897 104),(R Z6382 u88 88),(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨Z353,Z3879,(R Z7315 u88 88),Z353⟩,⟨(R u92 Z1376 92),(R Z4910 u76 76),(R u92 Z1376 92),(R u92 Z1376 92)⟩,⟨Z2343,Z5413,Z2343,Z2343⟩,⟨(R u63 Z3128 63),Z6680,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z645 79),Z4172,(R (R Z7520 u88 88) u94 94),(R u79 Z645 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5044 u76 76),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2530 113),Z5736,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3270 63),(R Z6829 u94 94),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z787 79),Z4500,(R Z7697 u94 94),(R u79 Z787 79)⟩,⟨(R u104 Z2009 104),Z5146,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u49 Z2712 49),Z6012,(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3515,(R Z6953 u88 88),Z3515,Z3515⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3572,(R Z6989 u94 94),(R u65 Z20 65)⟩,⟨Z935,Z4648,(R Z7728 u94 94),Z935⟩,⟨Z2110,Z5191,Z2110,Z2110⟩,⟨(R Z2779 u38 38),(R (R Z6114 u74 74) u88 88),(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R u65 Z232 65),Z3761,(R (R Z7118 u74 74) u94 94),(R u65 Z232 65)⟩,⟨Z1129,Z4795,Z7844,Z1129⟩,⟨Z2248,Z5316,Z2248,Z2248⟩,⟨(R Z2987 u26 26),(R Z6504 u94 94),(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u1 Z426 1),Z3980,Z7392,(R u1 Z426 1)⟩,⟨Z1470,(R Z4939 u76 76),Z1470,Z1470⟩,⟨(R u102 Z2379 102),Z5484,(R u102 Z2379 102),(R u102 Z2379 102)⟩,⟨Z3188,Z6722,Z3188,Z3188⟩⟩,⟨⟨Z696,Z4243,(R (R Z7556 u88 88) u122 122),Z696⟩,⟨(R u36 Z1822 36),Z5068,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨Z2594,Z5843,Z2594,Z2594⟩,⟨Z3323,Z6853,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3616,Z7014,(R u1 Z44 1)⟩,⟨Z977,Z4712,Z7754,Z977⟩,⟨Z2142,Z5211,Z2142,Z2142⟩,⟨(R u63 Z2815 63),(R (R Z6168 u74 74) u122 122),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u102 Z277 102),Z3817,(R Z7137 u74 74),(R u102 Z277 102)⟩,⟨Z1186,Z4838,Z1186,Z1186⟩,⟨Z2271,Z5352,Z2271,Z2271⟩,⟨(R u127 Z3056 127),Z6540,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 Z518 15),Z4040,(R (R Z7443 u94 94) u122 122),(R u15 Z518 15)⟩,⟨Z1516,(R Z4964 u76 76),Z1516,Z1516⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5607,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R (R Z3229 u94 94) u122 122),(R Z6745 u74 74),(R (R Z3229 u94 94) u122 122),(R (R Z3229 u94 94) u122 122)⟩⟩,⟨⟨(R u15 Z741 15),Z4303,(R (R Z7586 u89 89) u94 94),(R u15 Z741 15)⟩,⟨(R Z1896 u38 38),Z5087,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2647,Z5867,Z2647,Z2647⟩,⟨Z3412,Z6881,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3665,(R Z7062 u74 74),(R u65 Z126 65)⟩,⟨Z1025,Z4751,Z7772,Z1025⟩,⟨Z2163,Z5254,Z2163,Z2163⟩,⟨Z2859,Z6288,Z2859,Z2859⟩⟩,⟨⟨(R u15 Z318 15),Z3860,(R Z7163 u74 74),(R u15 Z318 15)⟩,⟨Z1202,Z4888,Z1202,Z1202⟩,⟨Z2318,Z5396,Z2318,Z2318⟩,⟨Z3105,Z6592,Z3105,Z3105⟩⟩,⟨⟨(R Z588 u28 28),(R Z4116 u76 76),(R (R (R Z7490 u88 88) u89 89) u94 94),(R Z588 u28 28)⟩,⟨(R Z1627 u28 28),(R Z5010 u76 76),(R Z1627 u28 28),(R Z1627 u28 28)⟩,⟨Z2503,Z5703,Z2503,Z2503⟩,⟨(R u127 Z3257 127),(R Z6797 u88 88),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z758,Z4440,(R (R Z7629 u89 89) u122 122),Z758⟩,⟨(R u102 Z1968 102),Z5127,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨Z2686,(R Z5976 u88 88),Z2686,Z2686⟩,⟨Z3460,Z6930,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3719,(R (R Z7089 u74 74) u88 88),(R Z188 u76 76)⟩,⟨Z1078,Z4773,Z7809,Z1078⟩,⟨Z2217,Z5297,Z2217,Z2217⟩,⟨Z2912,(R (R Z6408 u89 89) u94 94),Z2912,Z2912⟩⟩,⟨⟨(R Z377 u40 40),Z3883,(R Z7344 u94 94),(R Z377 u40 40)⟩,⟨(R u92 (R u90 Z1424 90) 92),(R Z4917 u76 76),(R u92 (R u90 Z1424 90) 92),(R u92 (R u90 Z1424 90) 92)⟩,⟨Z2348,Z5417,Z2348,Z2348⟩,⟨(R u63 Z3139 63),(R Z6686 u122 122),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R u79 Z656 79),Z4188,(R Z7525 u88 88),(R u79 Z656 79)⟩,⟨(R Z1737 u38 38),(R Z5048 u76 76),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2535 113),Z5742,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u63 Z3274 63),(R Z6834 u94 94),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u79 Z794 79),Z4524,(R Z7703 u94 94),(R u79 Z794 79)⟩,⟨(R u104 (R u102 Z2059 102) 104),Z5172,(R u104 (R u102 Z2059 102) 104),(R u104 (R u102 Z2059 102) 104)⟩,⟨(R u113 Z2733 113),Z6024,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3528,(R Z6957 u88 88),Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3579,Z6993,(R u65 Z25 65)⟩,⟨Z949,Z4664,(R (R Z7732 u94 94) u122 122),Z949⟩,⟨Z2121,Z5196,Z2121,Z2121⟩,⟨(R u102 Z2789 102),(R Z6132 u74 74),(R u102 Z2789 102),(R u102 Z2789 102)⟩⟩,⟨⟨Z247,Z3765,(R (R Z7124 u74 74) u94 94),Z247⟩,⟨Z1153,Z4800,(R Z7848 u122 122),Z1153⟩,⟨Z2252,Z5323,Z2252,Z2252⟩,⟨(R Z2991 u26 26),(R Z6519 u94 94),(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨Z460,Z3988,(R (R Z7400 u88 88) u94 94),Z460⟩,⟨(R (R Z1494 u89 89) u94 94),(R Z4945 u76 76),(R (R Z1494 u89 89) u94 94),(R (R Z1494 u89 89) u94 94)⟩,⟨(R u102 Z2385 102),Z5503,(R u102 Z2385 102),(R u102 Z2385 102)⟩,⟨Z3197,Z6729,Z3197,Z3197⟩⟩,⟨⟨(R (R Z720 u74 74) u94 94),Z4256,(R (R Z7560 u88 88) u122 122),(R (R Z720 u74 74) u94 94)⟩,⟨(R u36 Z1832 36),Z5072,(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨(R u49 Z2607 49),Z5849,(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3327,Z6860,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3620,Z7029,(R u82 (R u65 Z67 65) 82)⟩,⟨(R (R Z994 u18 18) u28 28),Z4728,(R Z7758 u122 122),(R (R Z994 u18 18) u28 28)⟩,⟨Z2146,Z5219,Z2146,Z2146⟩,⟨(R u63 Z2824 63),(R Z6250 u94 94),(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u102 Z288 102),Z3828,(R Z7142 u74 74),(R u102 Z288 102)⟩,⟨Z1190,Z4848,Z1190,Z1190⟩,⟨(R Z2291 u76 76),Z5360,(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨(R u127 Z3063 127),Z6556,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4056 u76 76),Z7450,(R u15 Z531 15)⟩,⟨(R Z1526 u26 26),(R Z4988 u76 76),(R Z1526 u26 26),(R Z1526 u26 26)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z5647,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3238 63),Z6777,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z745 79),Z4311,(R Z7593 u89 89),(R u79 Z745 79)⟩,⟨(R u104 (R u102 Z1952 102) 104),Z5095,(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨Z2658,Z5872,Z2658,Z2658⟩,⟨Z3420,(R (R Z6888 u74 74) u89 89),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3680,(R (R Z7068 u74 74) u88 88),(R u65 Z130 65)⟩,⟨Z1051,Z4756,Z7784,Z1051⟩,⟨(R Z2183 u122 122),Z5261,(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R Z2880 u40 40),Z6310,(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R u79 Z334 79),Z3864,(R Z7167 u74 74),(R u79 Z334 79)⟩,⟨Z1207,Z4895,Z1207,Z1207⟩,⟨Z2327,Z5401,Z2327,Z2327⟩,⟨(R u92 Z3115 92),Z6612,(R u92 Z3115 92),(R u92 Z3115 92)⟩⟩,⟨⟨Z618,Z4132,(R (R Z7499 u88 88) u89 89),Z618⟩,⟨(R (R Z1656 u88 88) u94 94),(R Z5035 u76 76),(R (R Z1656 u88 88) u94 94),(R (R Z1656 u88 88) u94 94)⟩,⟨(R u49 Z2514 49),Z5707,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3261 127),(R Z6804 u88 88),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z762 15),Z4456,(R Z7688 u94 94),(R u15 Z762 15)⟩,⟨Z1989,Z5135,Z1989,Z1989⟩,⟨Z2695,(R Z5988 u94 94),Z2695,Z2695⟩,⟨Z3465,Z6936,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),Z3733,(R (R Z7093 u74 74) u88 88),(R (R Z192 u76 76) u100 100)⟩,⟨Z1085,Z4779,(R Z7814 u122 122),Z1085⟩,⟨Z2224,Z5302,Z2224,Z2224⟩,⟨(R u49 Z2921 49),(R Z6430 u89 89),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u104 Z386 104),Z3894,(R Z7350 u94 94),(R u104 Z386 104)⟩,⟨(R u92 (R u90 Z1431 90) 92),(R Z4921 u76 76),(R u92 (R u90 Z1431 90) 92),(R u92 (R u90 Z1431 90) 92)⟩,⟨Z2354,Z5450,Z2354,Z2354⟩,⟨(R u127 Z3153 127),(R Z6697 u122 122),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z660 79),Z4196,(R Z7529 u88 88),(R u79 Z660 79)⟩,⟨(R u36 Z1770 36),(R Z5052 u76 76),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u49 Z2542 49),Z5746,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3294 127),(R (R Z6838 u94 94) u122 122),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4540,(R Z7709 u94 94),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u104 Z2066 104),Z5177,(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R u113 Z2744 113),Z6040,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3543,(R Z6965 u89 89),Z3543,Z3543⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3595,Z6998,(R u65 Z32 65)⟩,⟨Z963,Z4680,Z7737,Z963⟩,⟨Z2134,Z5202,Z2134,Z2134⟩,⟨Z2794,(R Z6150 u74 74),Z2794,Z2794⟩⟩,⟨⟨Z259,Z3774,(R Z7128 u74 74),Z259⟩,⟨Z1174,Z4808,(R Z7852 u122 122),Z1174⟩,⟨(R u36 Z2256 36),Z5340,(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨(R u63 Z3024 63),(R Z6525 u94 94),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z474,Z4003,(R Z7413 u89 89),Z474⟩,⟨Z1502,(R Z4949 u76 76),Z1502,Z1502⟩,⟨(R u102 Z2389 102),Z5507,(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨Z3203,(R (R Z6735 u74 74) u89 89),Z3203,Z3203⟩⟩,⟨⟨(R u15 Z726 15),Z4284,(R Z7564 u88 88),(R u15 Z726 15)⟩,⟨(R (R u36 Z1839 36) u40 40),Z5077,(R (R u36 Z1839 36) u40 40),(R (R u36 Z1839 36) u40 40)⟩,⟨(R u113 Z2623 113),Z5857,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3378,(R Z6873 u122 122),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3637,(R Z7033 u122 122),(R u1 Z91 1)⟩,⟨(R u92 Z1004 92),(R Z4735 u76 76),(R Z7762 u122 122),(R u92 Z1004 92)⟩,⟨Z2150,Z5236,Z2150,Z2150⟩,⟨(R u127 Z2840 127),Z6260,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u102 Z293 102),Z3832,(R Z7148 u74 74),(R u102 Z293 102)⟩,⟨Z1194,Z4854,Z1194,Z1194⟩,⟨Z2295,Z5367,Z2295,Z2295⟩,⟨Z3082,Z6564,Z3082,Z3082⟩⟩,⟨⟨(R u79 Z556 79),(R Z4076 u76 76),Z7463,(R u79 Z556 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z4999 u76 76),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R Z2475 u40 40),Z5655,(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨(R u127 Z3249 127),Z6783,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z749 79),Z4340,(R (R Z7604 u89 89) u122 122),(R u79 Z749 79)⟩,⟨(R u102 Z1958 102),Z5100,(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R u36 Z2664 36),Z5956,(R u36 Z2664 36),(R u36 Z2664 36)⟩,⟨Z3437,(R Z6896 u74 74),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u36 Z150 36),Z3688,(R Z7078 u74 74),(R u36 Z150 36)⟩,⟨Z1058,Z4764,(R Z7790 u122 122),Z1058⟩,⟨(R (R Z2188 u74 74) u122 122),Z5266,(R (R Z2188 u74 74) u122 122),(R (R Z2188 u74 74) u122 122)⟩,⟨(R Z2885 u40 40),Z6340,(R Z2885 u40 40),(R Z2885 u40 40)⟩⟩,⟨⟨(R u79 Z343 79),Z3874,(R (R Z7171 u74 74) u122 122),(R u79 Z343 79)⟩,⟨Z1356,Z4902,Z1356,Z1356⟩,⟨Z2339,Z5408,Z2339,Z2339⟩,⟨Z3124,Z6664,Z3124,Z3124⟩⟩,⟨⟨(R u15 Z632 15),Z4160,(R (R Z7516 u88 88) u94 94),(R u15 Z632 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5039 u76 76),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2525 113),Z5731,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3266 63),(R Z6813 u89 89),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z766 15),Z4472,(R Z7693 u94 94),(R u15 Z766 15)⟩,⟨(R Z2001 u40 40),Z5142,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R Z2699 u100 100),Z5996,(R Z2699 u100 100),(R Z2699 u100 100)⟩,⟨Z3501,(R (R Z6948 u88 88) u94 94),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3739,(R (R Z7098 u74 74) u89 89),(R u1 Z200 1)⟩,⟨Z1092,Z4783,Z7834,Z1092⟩,⟨Z2238,Z5307,Z2238,Z2238⟩,⟨(R u113 Z2952 113),(R Z6440 u89 89),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R Z400 u88 88),Z3922,Z7357,(R Z400 u88 88)⟩,⟨(R u92 (R Z1445 u76 76) 92),(R Z4929 u76 76),(R u92 (R Z1445 u76 76) 92),(R u92 (R Z1445 u76 76) 92)⟩,⟨Z2361,Z5457,Z2361,Z2361⟩,⟨(R u127 Z3164 127),(R Z6708 u122 122),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z678,Z4224,(R Z7536 u88 88),Z678⟩,⟨Z1785,(R Z5056 u76 76),Z1785,Z1785⟩,⟨(R u49 Z2547 49),Z5750,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u127 Z3298 127),Z6844,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u90 (R u82 Z907 82) 90),Z4548,(R Z7720 u94 94),(R u90 (R u82 Z907 82) 90)⟩,⟨(R u104 Z2076 104),Z5183,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨Z2755,Z6064,Z2755,Z2755⟩,⟨Z3550,(R Z6969 u89 89),Z3550,Z3550⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3559,(R Z6986 u94 94),(R u1 Z15 1)⟩,⟨Z922,Z4636,(R Z7725 u94 94),Z922⟩,⟨Z2102,Z5188,Z2102,Z2102⟩,⟨(R Z2776 u38 38),Z6090,(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R u1 Z213 1),Z3758,(R (R Z7104 u74 74) u89 89),(R u1 Z213 1)⟩,⟨Z1112,Z4791,(R Z7841 u122 122),Z1112⟩,⟨(R u36 Z2244 36),Z5312,(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨Z2976,(R Z6500 u94 94),Z2976,Z2976⟩⟩,⟨⟨(R u1 Z415 1),Z3962,Z7388,(R u1 Z415 1)⟩,⟨Z1457,(R Z4935 u76 76),Z1457,Z1457⟩,⟨(R u102 Z2376 102),Z5462,(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨Z3182,(R Z6718 u89 89),Z3182,Z3182⟩⟩,⟨⟨Z693,Z4236,(R Z7552 u88 88),Z693⟩,⟨Z1817,Z5062,Z1817,Z1817⟩,⟨(R u113 (R u82 Z2571 82) 113),Z5834,(R u113 (R u82 Z2571 82) 113),(R u113 (R u82 Z2571 82) 113)⟩,⟨Z3319,Z6850,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3613,Z7006,(R u1 Z39 1)⟩,⟨(R Z969 u81 81),Z4700,Z7745,(R Z969 u81 81)⟩,⟨Z2139,Z5207,Z2139,Z2139⟩,⟨Z2806,(R Z6162 u74 74),Z2806,Z2806⟩⟩,⟨⟨(R Z271 u38 38),Z3813,(R Z7134 u74 74),(R Z271 u38 38)⟩,⟨Z1183,Z4826,Z1183,Z1183⟩,⟨Z2261,Z5349,Z2261,Z2261⟩,⟨(R u127 Z3049 127),(R (R Z6532 u94 94) u122 122),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R Z485 u26 26),Z4028,(R Z7440 u94 94),(R Z485 u26 26)⟩,⟨Z1510,(R Z4960 u76 76),Z1510,Z1510⟩,⟨Z2397,Z5604,Z2397,Z2397⟩,⟨(R (R Z3226 u94 94) u122 122),(R Z6742 u74 74),(R (R Z3226 u94 94) u122 122),(R (R Z3226 u94 94) u122 122)⟩⟩,⟨⟨(R u15 Z735 15),Z4299,(R (R Z7583 u89 89) u94 94),(R u15 Z735 15)⟩,⟨Z1885,Z5084,Z1885,Z1885⟩,⟨(R u113 Z2635 113),Z5863,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3395,Z6878,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3656,(R (R Z7055 u74 74) u89 89),(R u65 Z116 65)⟩,⟨(R u82 Z1012 82),(R Z4747 u76 76),(R Z7767 u122 122),(R u82 Z1012 82)⟩,⟨Z2155,Z5246,Z2155,Z2155⟩,⟨(R u127 Z2850 127),Z6282,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u15 Z309 15),Z3849,(R Z7159 u74 74),(R u15 Z309 15)⟩,⟨Z1199,Z4880,Z1199,Z1199⟩,⟨Z2313,Z5393,Z2313,Z2313⟩,⟨(R Z3095 u28 28),Z6584,(R Z3095 u28 28),(R Z3095 u28 28)⟩⟩,⟨⟨Z576,(R Z4104 u76 76),(R Z7485 u122 122),Z576⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5007 u76 76),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u104 Z2491 104),Z5662,(R u104 Z2491 104),(R u104 Z2491 104)⟩,⟨(R u127 Z3254 127),(R (R Z6793 u88 88) u89 89),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z754 79),Z4368,(R (R Z7626 u89 89) u122 122),(R u79 Z754 79)⟩,⟨(R u104 (R u102 Z1964 102) 104),Z5123,(R u104 (R u102 Z1964 102) 104),(R u104 (R u102 Z1964 102) 104)⟩,⟨Z2678,Z5970,Z2678,Z2678⟩,⟨Z3455,(R Z6921 u94 94),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3710,(R (R (R Z7084 u74 74) u88 88) u94 94),(R u36 Z161 36)⟩,⟨(R Z1074 u81 81),Z4769,(R Z7795 u122 122),(R Z1074 u81 81)⟩,⟨Z2209,Z5294,Z2209,Z2209⟩,⟨(R u104 Z2899 104),(R Z6388 u88 88),(R u104 Z2899 104),(R u104 Z2899 104)⟩⟩,⟨⟨Z356,Z3880,(R (R Z7319 u88 88) u122 122),Z356⟩,⟨(R Z1393 u89 89),(R Z4914 u76 76),(R Z1393 u89 89),(R Z1393 u89 89)⟩,⟨Z2344,Z5414,Z2344,Z2344⟩,⟨(R u63 Z3136 63),Z6682,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u79 Z646 79),Z4176,(R (R (R Z7521 u88 88) u94 94) u122 122),(R u79 Z646 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5045 u76 76),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2531 113),Z5737,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3271 63),(R Z6830 u94 94),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z788 79),Z4504,(R Z7700 u94 94),(R u79 Z788 79)⟩,⟨(R u104 Z2010 104),Z5147,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u49 Z2719 49),Z6016,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3517,(R Z6954 u88 88),Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3574,(R Z6990 u94 94),(R u65 Z21 65)⟩,⟨Z937,Z4652,(R (R Z7729 u94 94) u122 122),Z937⟩,⟨Z2112,Z5192,Z2112,Z2112⟩,⟨Z2781,(R (R Z6116 u74 74) u88 88),Z2781,Z2781⟩⟩,⟨⟨(R u65 Z237 65),Z3762,(R (R Z7119 u74 74) u94 94),(R u65 Z237 65)⟩,⟨Z1130,Z4796,(R Z7845 u122 122),Z1130⟩,⟨Z2249,Z5319,Z2249,Z2249⟩,⟨(R Z2988 u26 26),(R Z6512 u94 94),(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨(R u65 Z447 65),Z3981,Z7393,(R u65 Z447 65)⟩,⟨Z1471,(R Z4940 u76 76),Z1471,Z1471⟩,⟨Z2381,Z5491,Z2381,Z2381⟩,⟨Z3194,Z6726,Z3194,Z3194⟩⟩,⟨⟨Z697,Z4244,(R Z7557 u88 88),Z697⟩,⟨(R u36 Z1826 36),Z5069,(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨(R u49 Z2595 49),Z5846,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3324,Z6854,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3617,Z7025,(R u65 Z62 65)⟩,⟨Z980,Z4716,Z7755,Z980⟩,⟨Z2143,Z5214,Z2143,Z2143⟩,⟨(R u63 Z2820 63),Z6234,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u102 Z283 102),Z3823,(R Z7139 u74 74),(R u102 Z283 102)⟩,⟨Z1187,Z4841,Z1187,Z1187⟩,⟨Z2274,Z5355,Z2274,Z2274⟩,⟨(R u127 Z3057 127),Z6548,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u15 Z519 15),Z4044,Z7444,(R u15 Z519 15)⟩,⟨Z1520,(R Z4965 u76 76),Z1520,Z1520⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5635,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3233 63),(R Z6746 u74 74),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z742 79),Z4304,(R (R (R Z7587 u89 89) u94 94) u122 122),(R u79 Z742 79)⟩,⟨(R u102 Z1899 102),Z5090,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2652,Z5869,Z2652,Z2652⟩,⟨Z3415,(R Z6882 u122 122),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3666,(R Z7063 u74 74),(R u65 Z127 65)⟩,⟨Z1044,Z4752,Z7773,Z1044⟩,⟨Z2164,Z5255,Z2164,Z2164⟩,⟨Z2860,(R Z6290 u122 122),Z2860,Z2860⟩⟩,⟨⟨(R u15 Z320 15),Z3861,(R Z7164 u74 74),(R u15 Z320 15)⟩,⟨Z1203,Z4890,Z1203,Z1203⟩,⟨Z2319,Z5398,Z2319,Z2319⟩,⟨(R u92 Z3106 92),Z6596,(R u92 Z3106 92),(R u92 Z3106 92)⟩⟩,⟨⟨(R Z589 u28 28),(R Z4120 u76 76),(R (R Z7491 u88 88) u89 89),(R Z589 u28 28)⟩,⟨(R Z1629 u28 28),(R Z5011 u76 76),(R Z1629 u28 28),(R Z1629 u28 28)⟩,⟨(R u49 Z2509 49),Z5704,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3258 127),(R Z6801 u88 88),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 Z759 15),Z4444,(R Z7630 u89 89),(R u15 Z759 15)⟩,⟨(R u102 Z1970 102),Z5130,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨Z2688,(R Z5980 u89 89),Z2688,Z2688⟩,⟨Z3462,(R Z6931 u122 122),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z3721,(R (R Z7090 u74 74) u88 88),(R (R Z189 u76 76) u100 100)⟩,⟨Z1079,Z4776,(R Z7811 u122 122),Z1079⟩,⟨Z2218,Z5299,Z2218,Z2218⟩,⟨(R u49 Z2914 49),(R Z6410 u89 89),(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R Z378 u40 40),Z3884,(R Z7345 u94 94),(R Z378 u40 40)⟩,⟨(R u92 Z1425 92),(R Z4918 u76 76),(R u92 Z1425 92),(R u92 Z1425 92)⟩,⟨Z2349,Z5432,Z2349,Z2349⟩,⟨(R u63 Z3140 63),(R Z6688 u122 122),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z657 79),Z4189,(R Z7526 u88 88),(R u79 Z657 79)⟩,⟨(R u102 Z1755 102),(R Z5049 u76 76),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u113 Z2537 113),Z5743,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3291 127),(R Z6835 u94 94),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R Z810 u76 76),Z4528,(R (R Z7704 u94 94) u122 122),(R Z810 u76 76)⟩,⟨(R u104 (R u102 Z2060 102) 104),Z5173,(R u104 (R u102 Z2060 102) 104),(R u104 (R u102 Z2060 102) 104)⟩,⟨(R u113 Z2738 113),(R Z6028 u122 122),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3536,(R (R Z6958 u88 88) u122 122),Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3589,Z6995,(R u65 Z27 65)⟩,⟨Z950,Z4668,Z7733,Z950⟩,⟨Z2130,Z5197,Z2130,Z2130⟩,⟨Z2790,(R Z6136 u74 74),Z2790,Z2790⟩⟩,⟨⟨Z249,Z3769,(R (R Z7125 u74 74) u94 94),Z249⟩,⟨Z1154,Z4801,Z7849,Z1154⟩,⟨(R u36 Z2253 36),Z5324,(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨Z3018,(R Z6520 u94 94),Z3018,Z3018⟩⟩,⟨⟨Z463,Z3992,(R Z7406 u88 88),Z463⟩,⟨(R (R Z1495 u89 89) u94 94),(R Z4946 u76 76),(R (R Z1495 u89 89) u94 94),(R (R Z1495 u89 89) u94 94)⟩,⟨Z2386,Z5504,Z2386,Z2386⟩,⟨Z3198,(R Z6730 u122 122),Z3198,Z3198⟩⟩,⟨⟨(R Z721 u94 94),Z4264,(R Z7561 u88 88),(R Z721 u94 94)⟩,⟨(R u36 Z1833 36),Z5073,(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R u49 Z2610 49),Z5850,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3372,(R Z6862 u122 122),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3632,(R Z7030 u122 122),(R u82 (R u65 Z71 65) 82)⟩,⟨(R u92 (R u82 Z998 82) 92),Z4732,Z7759,(R u92 (R u82 Z998 82) 92)⟩,⟨Z2147,Z5220,Z2147,Z2147⟩,⟨(R u63 Z2826 63),(R Z6252 u94 94),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u102 Z289 102),Z3829,(R Z7143 u74 74),(R u102 Z289 102)⟩,⟨Z1191,Z4851,Z1191,Z1191⟩,⟨(R (R Z2292 u76 76) u100 100),Z5361,(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,⟨Z3068,Z6558,Z3068,Z3068⟩⟩,⟨⟨(R u79 Z550 79),(R Z4060 u76 76),Z7451,(R u79 Z550 79)⟩,⟨Z1553,(R Z4990 u76 76),Z1553,Z1553⟩,⟨(R u127 (R u79 Z2446 79) 127),Z5649,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3241 63),(R Z6778 u122 122),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z746 79),Z4312,(R Z7594 u89 89),(R u79 Z746 79)⟩,⟨(R u104 (R u102 Z1953 102) 104),Z5096,(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨(R u36 Z2659 36),Z5935,(R u36 Z2659 36),(R u36 Z2659 36)⟩,⟨Z3432,(R (R Z6890 u74 74) u94 94),Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z139,Z3683,(R (R Z7069 u74 74) u89 89),Z139⟩,⟨Z1052,Z4757,Z7787,Z1052⟩,⟨(R (R Z2185 u74 74) u122 122),Z5262,(R (R Z2185 u74 74) u122 122),(R (R Z2185 u74 74) u122 122)⟩,⟨(R Z2882 u40 40),Z6312,(R Z2882 u40 40),(R Z2882 u40 40)⟩⟩,⟨⟨(R u79 Z335 79),Z3866,(R Z7168 u74 74),(R u79 Z335 79)⟩,⟨(R Z1259 u26 26),Z4898,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2328,Z5402,Z2328,Z2328⟩,⟨(R u92 Z3116 92),Z6616,(R u92 Z3116 92),(R u92 Z3116 92)⟩⟩,⟨⟨(R u15 Z619 15),Z4140,(R (R Z7512 u88 88) u94 94),(R u15 Z619 15)⟩,⟨Z1659,(R Z5036 u76 76),Z1659,Z1659⟩,⟨(R u49 Z2515 49),Z5725,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3263 127),(R (R Z6805 u88 88) u122 122),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z763 15),Z4460,(R Z7689 u94 94),(R u15 Z763 15)⟩,⟨Z1990,Z5136,Z1990,Z1990⟩,⟨(R Z2696 u100 100),Z5990,(R Z2696 u100 100),(R Z2696 u100 100)⟩,⟨Z3467,Z6937,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),Z3735,(R (R (R Z7094 u74 74) u88 88) u122 122),(R (R Z193 u76 76) u100 100)⟩,⟨Z1086,Z4780,(R Z7816 u122 122),Z1086⟩,⟨Z2229,Z5303,Z2229,Z2229⟩,⟨(R u49 Z2926 49),(R Z6432 u89 89),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u104 Z392 104),(R Z3898 u76 76),(R Z7351 u94 94),(R u104 Z392 104)⟩,⟨(R u92 (R u90 Z1433 90) 92),(R Z4922 u76 76),(R u92 (R u90 Z1433 90) 92),(R u92 (R u90 Z1433 90) 92)⟩,⟨Z2355,Z5451,Z2355,Z2355⟩,⟨(R u127 Z3154 127),(R Z6700 u122 122),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z669,Z4204,(R (R Z7530 u88 88) u122 122),Z669⟩,⟨(R u36 Z1771 36),(R Z5053 u76 76),(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R u49 Z2543 49),Z5747,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3295 127),Z6840,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u90 (R u82 Z901 82) 90),Z4541,(R Z7710 u94 94),(R u90 (R u82 Z901 82) 90)⟩,⟨(R u104 (R u102 Z2070 102) 104),Z5179,(R u104 (R u102 Z2070 102) 104),(R u104 (R u102 Z2070 102) 104)⟩,⟨(R u113 Z2745 113),(R Z6059 u94 94),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3545,(R Z6966 u89 89),Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3596,Z6999,(R (R u65 Z34 65) u81 81)⟩,⟨(R Z964 u81 81),Z4684,Z7738,(R Z964 u81 81)⟩,⟨Z2135,Z5203,Z2135,Z2135⟩,⟨(R u102 Z2795 102),(R Z6152 u74 74),(R u102 Z2795 102),(R u102 Z2795 102)⟩⟩,⟨⟨Z261,Z3778,(R Z7129 u74 74),Z261⟩,⟨(R Z1176 u88 88),Z4809,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u36 Z2257 36),Z5341,(R u36 Z2257 36),(R u36 Z2257 36)⟩,⟨(R u63 Z3025 63),(R Z6526 u94 94),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R Z480 u26 26),Z4004,(R Z7417 u89 89),(R Z480 u26 26)⟩,⟨Z1503,(R Z4950 u76 76),Z1503,Z1503⟩,⟨Z2390,Z5595,Z2390,Z2390⟩,⟨Z3211,(R (R Z6737 u74 74) u94 94),Z3211,Z3211⟩⟩,⟨⟨(R u15 Z727 15),Z4288,(R (R Z7565 u88 88) u122 122),(R u15 Z727 15)⟩,⟨(R (R u36 Z1840 36) u40 40),Z5080,(R (R u36 Z1840 36) u40 40),(R (R u36 Z1840 36) u40 40)⟩,⟨(R u113 Z2624 113),Z5858,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3380,Z6874,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3639,Z7034,(R u1 Z92 1)⟩,⟨(R u92 Z1005 92),(R Z4736 u76 76),Z7763,(R u92 Z1005 92)⟩,⟨Z2151,Z5240,Z2151,Z2151⟩,⟨(R u127 Z2841 127),Z6264,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z294,Z3842,(R Z7149 u74 74),Z294⟩,⟨Z1195,Z4855,Z1195,Z1195⟩,⟨Z2300,Z5369,Z2300,Z2300⟩,⟨Z3085,(R Z6566 u122 122),Z3085,Z3085⟩⟩,⟨⟨(R u79 Z557 79),(R Z4080 u76 76),(R Z7478 u122 122),(R u79 Z557 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5001 u76 76),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R Z2476 u40 40),Z5656,(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨(R u127 Z3250 127),Z6784,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z750 79),Z4344,(R (R Z7611 u89 89) u122 122),(R u79 Z750 79)⟩,⟨(R u102 Z1959 102),Z5101,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨Z2665,(R Z5958 u74 74),Z2665,Z2665⟩,⟨Z3439,(R Z6897 u74 74),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u36 Z157 36),Z3697,(R Z7079 u74 74),(R u36 Z157 36)⟩,⟨Z1064,Z4765,Z7791,Z1064⟩,⟨Z2189,Z5267,Z2189,Z2189⟩,⟨Z2886,(R Z6362 u88 88),Z2886,Z2886⟩⟩,⟨⟨(R u79 Z344 79),Z3875,(R (R Z7172 u74 74) u122 122),(R u79 Z344 79)⟩,⟨(R Z1364 u28 28),(R Z4904 u76 76),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2340,Z5409,Z2340,Z2340⟩,⟨(R u63 Z3125 63),(R Z6672 u122 122),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u15 Z633 15),Z4164,(R (R Z7517 u88 88) u94 94),(R u15 Z633 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5040 u76 76),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2526 113),Z5732,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3267 63),(R Z6814 u89 89),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u15 Z767 15),Z4484,(R Z7694 u94 94),(R u15 Z767 15)⟩,⟨(R Z2002 u40 40),Z5143,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z2700,Z6000,Z2700,Z2700⟩,⟨Z3503,(R Z6949 u88 88),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3741,(R (R Z7099 u74 74) u89 89),(R u1 Z201 1)⟩,⟨Z1096,Z4784,Z7835,Z1096⟩,⟨Z2240,Z5308,Z2240,Z2240⟩,⟨(R u113 Z2955 113),(R (R Z6446 u89 89) u122 122),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z406,Z3930,Z7360,Z406⟩,⟨Z1447,(R Z4930 u76 76),Z1447,Z1447⟩,⟨Z2364,Z5458,Z2364,Z2364⟩,⟨(R u127 Z3165 127),(R Z6712 u122 122),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z688,Z4225,(R Z7537 u88 88),Z688⟩,⟨(R Z1812 u100 100),Z5057,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u49 Z2549 49),Z5751,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u127 Z3299 127),Z6845,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u90 (R u82 Z908 82) 90),Z4552,(R Z7721 u94 94),(R u90 (R u82 Z908 82) 90)⟩,⟨(R u104 (R Z2081 u100 100) 104),Z5184,(R u104 (R Z2081 u100 100) 104),(R u104 (R Z2081 u100 100) 104)⟩,⟨Z2762,Z6068,Z2762,Z2762⟩,⟨Z3551,(R (R Z6970 u89 89) u122 122),Z3551,Z3551⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35444 ok35444)
