import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1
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
private def s28755 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3522881) (lf 57349) (lf 57349)) (node (lf 4362346521) (lf 10939727968) (lf 4362346521) (lf 4362346521)) (node (lf 127557309087880) (lf 1135026961187274842) (lf 127557309087880) (lf 127557309087880)) (node (lf 7584210991) (lf 93467883945996) (lf 7584210991) (lf 7584210991))) (node (node (lf 1677795333) (lf 3506545) (lf 1677795333) (lf 1677795333)) (node (lf 15906349221) (lf 1080943082923016208) (lf 15906349221) (lf 15906349221)) (node (lf 16174948497) (lf 122605479165972) (lf 16174948497) (lf 16174948497)) (node (lf 13724936101522781798452) (lf 7674647265562168016932) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 44531361882121) (lf 3489947672) (lf 44531361882121) (lf 44531361882121)) (node (lf 135802102669491) (lf 8855220867485170778140) (lf 135802102669491) (lf 135802102669491)) (node (lf 794719) (lf 13288333382) (lf 794719) (lf 794719)) (node (lf 9445872513900345131196) (lf 129754720993336) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 6107144219) (lf 10939531316) (lf 6107144219) (lf 6107144219)) (node (lf 12953559227) (lf 1135009369000722484) (lf 12953559227) (lf 12953559227)) (node (lf 15638257863) (lf 1004418179181199434) (lf 15638257863) (lf 15638257863)) (node (lf 3440913) (lf 8560199080687033729084) (lf 3440913) (lf 3440913)))) (node (node (node (lf 1597575) (lf 3440975) (lf 1597575) (lf 1597575)) (node (lf 1400995) (lf 981863889643962384) (lf 1400995) (lf 1400995)) (node (lf 14832771275) (lf 1004379691844468744) (lf 14832771275) (lf 14832771275)) (node (lf 62129856946281) (lf 8560027921910960783380) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10403029131) (lf 3375485) (lf 10403029131) (lf 10403029131)) (node (lf 131403384971407) (lf 1080949679992307736) (lf 131403384971407) (lf 131403384971407)) (node (lf 14832787605) (lf 1004400584444756004) (lf 14832787605) (lf 14832787605)) (node (lf 70926621122617) (lf 9002947946860493013028) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 3422724115) (lf 783715955829489692) (lf 3422724115) (lf 3422724115)) (node (lf 66524816023607) (lf 864776896805077020) (lf 66524816023607) (lf 66524816023607)) (node (lf 843811) (lf 15839518828) (lf 843811) (lf 843811)) (node (lf 2105591) (lf 15570108484) (lf 2105591) (lf 2105591))) (node (node (lf 51129505521677) (lf 107214866661434) (lf 51129505521677) (lf 51129505521677)) (node (lf 1564855) (lf 138546787303476) (lf 1564855) (lf 1564855)) (node (lf 16175145189) (lf 6124949611188743929864) (lf 16175145189) (lf 16175145189)) (lf 3244315))) (node (node (node (lf 4630683653) (lf 3391835) (lf 4630683653) (lf 4630683653)) (node (lf 1035927981061849222) (lf 783705503489703952) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1695823) (lf 945830694914506760) (lf 1695823) (lf 1695823)) (node (lf 1085498367919587536) (lf 7674647256766074994708) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 1206980094371930116) (lf 13087014947) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 133602945163411) (lf 6442876952) (lf 133602945163411) (lf 133602945163411)) (node (lf 67626206978123) (lf 12819152934) (lf 67626206978123) (lf 67626206978123)) (node (lf 16980599019) (lf 9002812839971183280166) (lf 16980599019) (lf 16980599019))) (node (node (lf 15944596496403) (lf 107212853674012) (lf 15944596496403) (lf 15944596496403)) (node (lf 12886417590) (lf 1134992876326617116) (lf 12886417590) (lf 12886417590)) (node (lf 1990851) (lf 1004417078461595704) (lf 1990851) (lf 1990851)) (node (lf 8658067569) (lf 127557308317776) (lf 8658067569) (lf 8658067569))) (node (node (lf 8117414157133615939732) (lf 1080969474624847936) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1153027620231119008) (lf 1080963974181027894) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 16040943787) (lf 738665110243147784) (lf 16040943787) (lf 16040943787)) (lf 3424553))) (node (node (node (lf 2617434119) (lf 3342691) (lf 2617434119) (lf 2617434119)) (node (lf 32438747488267) (lf 1134986279256490000) (lf 32438747488267) (lf 32438747488267)) (node (lf 1712209) (lf 1004411577950584844) (lf 1712209) (lf 1712209)) (node (lf 16443662515) (lf 93469494558756) (lf 16443662515) (lf 16443662515))) (node (node (lf 5301723143) (lf 927848735286345744) (lf 5301723143) (lf 5301723143)) (node (lf 33538930286613) (lf 113256140750872) (lf 33538930286613) (lf 33538930286613)) (node (lf 53332555816989) (lf 122606955561002) (lf 53332555816989) (lf 53332555816989)) (node (lf 68727329235005) (lf 103366038880306) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 5838675991) (lf 95668451344430) (lf 5838675991) (lf 5838675991)) (node (lf 9224227824150620029082) (lf 1080959575597514798) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 15638241445) (lf 122609640030276) (lf 15638241445) (lf 15638241445)) (node (lf 3227907) (lf 8560136024794692288562) (lf 3227907) (lf 3227907))) (node (node (lf 1319055) (lf 1135020366734786638) (lf 1319055) (lf 1319055)) (node (lf 47834057990151) (lf 1135012667536113728) (lf 47834057990151) (lf 47834057990151)) (node (lf 16980484331) (lf 129751499767816) (lf 16980484331) (lf 16980484331)) (lf 3359031)))) (node (node (node (node (lf 155655) (lf 3227973) (lf 155655) (lf 155655)) (node (lf 6510092321) (lf 131954482544752) (lf 6510092321) (lf 6510092321)) (node (lf 12175328519692063694914) (lf 1135039055815180400) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 110620845065368920025317422) (lf 9395798028) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 9731907717) (lf 3309941) (lf 9731907717) (lf 9731907717)) (node (lf 129754989936804) (lf 1080943082923098128) (lf 129754989936804) (lf 129754989936804)) (node (lf 63228026183699) (lf 1004418175557320724) (lf 63228026183699) (lf 63228026183699)) (node (lf 138554908754148) (lf 6936804524210208047140) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 10035389081661512712200) (lf 107214866432024) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 7010591510958326464662) (lf 927827290380206108) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1827035) (lf 13959299135) (lf 1827035) (lf 1827035)) (node (lf 9445872510601273245884) (lf 111063291478076) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 10537361555) (lf 131948912074804) (lf 10537361555) (lf 10537361555)) (node (lf 16980091067) (lf 105559559241780) (lf 16980091067) (lf 16980091067)) (node (lf 16577781959) (lf 1004418179583852624) (lf 16577781959) (lf 16577781959)) (node (lf 3490067) (lf 990906273405468740) (lf 3490067) (lf 3490067)))) (node (node (node (lf 1335443) (lf 3211601) (lf 1335443) (lf 1335443)) (node (lf 10773348927598900822020) (lf 1134986279256260624) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 14832722061) (lf 1004392885984198664) (lf 14832722061) (lf 14832722061)) (node (lf 62129722695761) (lf 101165002326036) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 13624270987) (lf 3506557) (lf 13624270987) (lf 13624270987)) (node (lf 1071961176664260750) (lf 819750793317302296) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 2007189) (lf 1004411579561197604) (lf 2007189) (lf 2007189)) (node (lf 13872528070710259515448) (lf 9003074047650059616292) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 5570256915) (lf 837759151358033948) (lf 5570256915) (lf 5570256915)) (node (lf 4362543157) (lf 927827290917290012) (lf 4362543157) (lf 4362543157)) (node (lf 1892581) (lf 1004403883919212594) (lf 1892581) (lf 1892581)) (node (lf 2056431) (lf 115462009143366) (lf 2056431) (lf 2056431))) (node (node (lf 51131384569869) (lf 1080971125435793466) (lf 51131384569869) (lf 51131384569869)) (node (lf 11806492703664705601592) (lf 1135026961187029044) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 8255283307) (lf 6051198663690790535176) (lf 8255283307) (lf 8255283307)) (lf 3490077))) (node (node (node (lf 11074084997) (lf 3244381) (lf 11074084997) (lf 11074084997)) (node (lf 7046750245) (lf 8855220860888101011472) (lf 7046750245) (lf 7046750245)) (node (lf 43435743043599) (lf 1062972116733624328) (lf 43435743043599) (lf 43435743043599)) (node (lf 1990771) (lf 7674692292762348781588) (lf 1990771) (lf 1990771))) (node (node (lf 9731940485) (lf 107212047581200) (lf 9731940485) (lf 9731940485)) (node (lf 1089973376418857106) (lf 864791188308672536) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 104576584825608357357895706) (lf 122606687125542) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16846315707) (lf 101166478721066) (lf 16846315707) (lf 16846315707))) (node (node (lf 29138736029701) (lf 107214061076526) (lf 29138736029701) (lf 29138736029701)) (node (lf 33539064487979) (lf 819750793317351470) (lf 33539064487979) (lf 33539064487979)) (node (lf 7315726437) (lf 103358656929852) (lf 7315726437) (lf 7315726437)) (node (lf 8658034785) (lf 129756465823826) (lf 8658034785) (lf 8658034785))) (node (node (lf 270363) (lf 1135012670153392192) (lf 270363) (lf 270363)) (node (lf 614467) (lf 9298239979323086733370) (lf 614467) (lf 614467)) (node (lf 1941613) (lf 6936723444023752441864) (lf 1941613) (lf 1941613)) (lf 3244331))) (node (node (node (lf 10134560903) (lf 3309929) (lf 10134560903) (lf 10134560903)) (node (lf 12550791339) (lf 8855274904083629555728) (lf 12550791339) (lf 12550791339)) (node (lf 62128917192721) (lf 1044912086343999500) (lf 62128917192721) (lf 62128917192721)) (node (lf 16846315699) (lf 11006410788) (lf 16846315699) (lf 16846315699))) (node (node (lf 11745239183) (lf 981891930814890000) (lf 11745239183) (lf 11745239183)) (node (lf 64325255864341) (lf 131948912230424) (lf 64325255864341) (lf 64325255864341)) (node (lf 1567305453124927516) (lf 1004423674591936554) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 114852675792889672658288700) (lf 120958225186866) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 13745439023113) (lf 102265520603188) (lf 13745439023113) (lf 13745439023113)) (node (lf 35738222026805) (lf 9298239972726016966702) (lf 35738222026805) (lf 35738222026805)) (node (lf 1099008067021611172) (lf 129749620613188) (lf 1099008067021611172) (lf 1099008067021611172)) (node (lf 3318163) (lf 9002947954557074407474) (lf 3318163) (lf 3318163))) (node (node (lf 1564827) (lf 13087014998) (lf 1564827) (lf 1564827)) (node (lf 12027736550504384708614) (lf 1080977167783559246) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16175177957) (lf 6936804508817045258248) (lf 16175177957) (lf 16175177957)) (lf 3391803)))) (node (node (node (node (lf 1106053) (lf 3162439) (lf 1106053) (lf 1106053)) (node (lf 105563922071696) (lf 702640708586242064) (lf 105563922071696) (lf 105563922071696)) (node (lf 99740291233317385788735498) (lf 122606687084582) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16175194287) (lf 129751768203276) (lf 16175194287) (lf 16175194287))) (node (node (lf 1812045835) (lf 3408249) (lf 1812045835) (lf 1812045835)) (node (lf 1433647) (lf 9298239956233342550032) (lf 1433647) (lf 1433647)) (node (lf 16309248211) (lf 1062972117538930708) (lf 16309248211) (lf 16309248211)) (node (lf 7986896983) (lf 7674692301558441803812) (lf 7986896983) (lf 7986896983))) (node (node (lf 7674566190327676371080) (lf 10939449368) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 9076653868811560468630) (lf 1080949679992504348) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12987084341976450695200) (lf 14764728412) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 1007735) (lf 127555966140476) (lf 1007735) (lf 1007735))) (node (node (lf 14698111123) (lf 8053612596) (lf 14698111123) (lf 14698111123)) (node (lf 16980091037) (lf 113255469662260) (lf 16980091037) (lf 16980091037)) (node (lf 1908841) (lf 1062964968028889170) (lf 1908841) (lf 1908841)) (node (lf 3293461) (lf 1099005860212703300) (lf 3293461) (lf 3293461)))) (node (node (node (lf 872488965) (lf 3277139) (lf 872488965) (lf 872488965)) (node (lf 6912598055) (lf 7084252365015470014480) (lf 6912598055) (lf 6912598055)) (node (lf 15906513037) (lf 9127583752) (lf 15906513037) (lf 15906513037)) (node (lf 13577312605488510992464) (lf 111060607123476) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1155085) (lf 3408255) (lf 1155085) (lf 1155085)) (node (lf 32439284441139) (lf 1080959575597105176) (lf 32439284441139) (lf 32439284441139)) (node (lf 47834326425623) (lf 945846088077295652) (lf 47834326425623) (lf 47834326425623)) (node (lf 2056315) (lf 103365233573926) (lf 2056315) (lf 2056315))) (node (node (lf 10403094675) (lf 927848736091652124) (lf 10403094675) (lf 10403094675)) (node (lf 8120639541) (lf 85768350122012) (lf 8120639541) (lf 8120639541)) (node (lf 1876131) (lf 1004417078058942514) (lf 1876131) (lf 1876131)) (node (lf 2023647) (lf 134153707094086) (lf 2023647) (lf 2023647))) (node (node (lf 86322065875085) (lf 927847087293972544) (lf 86322065875085) (lf 86322065875085)) (node (lf 106115557171361) (lf 131949449314356) (lf 106115557171361) (lf 106115557171361)) (node (lf 8255266891) (lf 6936642379230459625480) (lf 8255266891) (lf 8255266891)) (lf 3473695))) (node (node (node (lf 738671712145571973) (lf 3408225) (lf 738671712145571973) (lf 738671712145571973)) (node (lf 3825508361) (lf 837748699420852240) (lf 3825508361) (lf 3825508361)) (node (lf 114912858300615) (lf 738667311078342668) (lf 114912858300615) (lf 114912858300615)) (node (lf 7986896979) (lf 9002947938064399990804) (lf 7986896979) (lf 7986896979))) (node (node (lf 10537246853) (lf 89619861766160) (lf 10537246853) (lf 10537246853)) (node (lf 64325255864371) (lf 100063611633688) (lf 64325255864371) (lf 64325255864371)) (node (lf 138003407790235) (lf 1004423674323501094) (lf 138003407790235) (lf 138003407790235)) (node (lf 2072701) (lf 114360618450986) (lf 2072701) (lf 2072701))) (node (node (lf 10182836929063844724740) (lf 878307492130979886) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 103916399648939) (lf 1080959575597154350) (lf 103916399648939) (lf 103916399648939)) (node (lf 7852630117) (lf 1004417078730031164) (lf 7852630117) (lf 7852630117)) (node (lf 8657838145) (lf 134155183489116) (lf 8657838145) (lf 8657838145))) (node (node (lf 221207) (lf 981897981551394894) (lf 221207) (lf 221207)) (node (lf 1728707) (lf 927847084408291392) (lf 1728707) (lf 1728707)) (node (lf 13429788193594314408036) (lf 103363220307976) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3359023))) (node (node (node (lf 13355835527) (lf 3309933) (lf 13355835527) (lf 13355835527)) (node (lf 8633913991695749628042) (lf 864770299735310352) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1513271053890756624) (lf 1004392886789505044) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 68727597867123) (lf 115459727441956) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 11745222791) (lf 1080971122617221136) (lf 11745222791) (lf 11745222791)) (node (lf 64324987297813) (lf 1135026961187029016) (lf 64324987297813) (lf 64324987297813)) (node (lf 14832853149) (lf 14966734898) (lf 14832853149) (lf 14832853149)) (node (lf 139105067245789) (lf 103366441533496) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 10330428900450345598996) (lf 113254932578339) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 68723570860085) (lf 100063611633716) (lf 68723570860085) (lf 68723570860085)) (node (lf 7047274567) (lf 1004417079401119814) (lf 7047274567) (lf 7047274567)) (node (lf 3440907) (lf 8117414170323392626744) (lf 3440907) (lf 3440907))) (node (node (lf 1826959) (lf 119859854442586) (lf 1826959) (lf 1826959)) (node (lf 1712327) (lf 9298239990318203011150) (lf 1712327) (lf 1712327)) (node (lf 16980484325) (lf 1062924286098440200) (lf 16980484325) (lf 16980484325)) (lf 3309885)))) (node (node (node (node (lf 1597573) (lf 3244363) (lf 1597573) (lf 1597573)) (node (lf 352291) (lf 837748699420622864) (lf 352291) (lf 352291)) (node (lf 15772377291) (lf 14965833791) (lf 15772377291) (lf 15772377291)) (node (lf 16040911023) (lf 6936714443421567451156) (lf 16040911023) (lf 16040911023))) (node (node (lf 5033385995) (lf 3506553) (lf 5033385995) (lf 5033385995)) (node (lf 11142328850567594852366) (lf 864776894657298456) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1810643) (lf 11006369828) (lf 1810643) (lf 1810643)) (node (lf 135805928259766) (lf 1062939679261229092) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 936836693155217544) (lf 13087014936) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 31339772813337) (lf 837755298369716252) (lf 31339772813337) (lf 31339772813337)) (node (lf 876645) (lf 15570108511) (lf 876645) (lf 876645)) (node (lf 974943) (lf 13556596804) (lf 974943) (lf 974943))) (node (node (lf 8043618171440365453450) (lf 864793393975787578) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 516151) (lf 1135020364117164084) (lf 516151) (lf 516151)) (node (lf 8121032805) (lf 1062972122370768988) (lf 8121032805) (lf 8121032805)) (lf 3424537))) (node (node (node (lf 1409392645) (lf 3424599) (lf 1409392645) (lf 1409392645)) (node (lf 127005875364007) (lf 702640713149677584) (lf 127005875364007) (lf 127005875364007)) (node (lf 129756332376204) (lf 1004406080123928584) (lf 129756332376204) (lf 129756332376204)) (node (lf 132507192107241) (lf 127553281785876) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 9887580933094851559428) (lf 13086654499) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 92487031319405306755432466) (lf 102258474123288) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 12618104422856248573974) (lf 1062939679261450276) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 8389615675) (lf 120957419880486) (lf 8389615675) (lf 8389615675))) (node (node (lf 12013756563) (lf 89620667432988) (lf 12013756563) (lf 12013756563)) (node (lf 66524816023577) (lf 8855419025868775440412) (lf 66524816023577) (lf 66524816023577)) (node (lf 1892515) (lf 1004406083345154104) (lf 1892515) (lf 1892515)) (node (lf 1827007) (lf 129755928952906) (lf 1827007) (lf 1827007))) (node (node (lf 121506572181645) (lf 981890282822516800) (lf 121506572181645) (lf 121506572181645)) (node (lf 869299194305118368) (lf 864791190456238134) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 16846266603) (lf 90169080578056) (lf 16846266603) (lf 16846266603)) (lf 3309861))) (node (node (node (lf 2617319431) (lf 3514795) (lf 2617319431) (lf 2617319431)) (node (lf 1333096278577676296) (lf 981863889644191760) (lf 1333096278577676296) (lf 1333096278577676296)) (node (lf 8191291231262545068174) (lf 14966423564) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 7718199347) (lf 6567788577942053109796) (lf 7718199347) (lf 7718199347))) (node (node (lf 3154255887) (lf 878304191582781456) (lf 3154255887) (lf 3154255887)) (node (lf 29140480991253) (lf 927847081589604376) (lf 29140480991253) (lf 29140480991253)) (node (lf 9224371956933029609626) (lf 11409285162) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 70926889558109) (lf 134151828045866) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 10537312389) (lf 981880387217866798) (lf 10537312389) (lf 10537312389)) (node (lf 102816351084699) (lf 837765196256067630) (lf 102816351084699) (lf 102816351084699)) (node (lf 7852564517) (lf 1099000917242314812) (lf 7852564517) (lf 7852564517)) (node (lf 141304157569216) (lf 6936804531906789441586) (lf 141304157569216) (lf 141304157569216))) (node (node (lf 778255) (lf 1080977171206242382) (lf 778255) (lf 778255)) (node (lf 1459221259480481796) (lf 1080969471202164800) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 1639378441600868452) (lf 114358336749576) (lf 1639378441600868452) (lf 1639378441600868452)) (lf 3162419))) (node (node (node (lf 13745036271623) (lf 3375473) (lf 13745036271623) (lf 13745036271623)) (node (lf 12684976269) (lf 927820694518611984) (lf 12684976269) (lf 12684976269)) (node (lf 16174948559) (lf 14966489108) (lf 16174948559) (lf 16174948559)) (node (lf 68727597867061) (lf 134151425392676) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1187857) (lf 1135014318145765392) (lf 1187857) (lf 1187857)) (node (lf 93696104730989123407855638) (lf 131949449314328) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1810589) (lf 12616982588) (lf 1810589) (lf 1810589)) (node (lf 141304224719037) (lf 114361557975096) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 1269787) (lf 10939449396) (lf 1269787) (lf 1269787)) (node (lf 68723839311901) (lf 981886979388424244) (lf 68723839311901) (lf 68723839311901)) (node (lf 6912794663) (lf 1004423676470984774) (lf 6912794663) (lf 6912794663)) (node (lf 3293453) (lf 9003002001051137835064) (lf 3293453) (lf 3293453))) (node (node (lf 2214830097) (lf 1135026965952036954) (lf 2214830097) (lf 2214830097)) (node (lf 15637995657) (lf 1135039055815114838) (lf 15637995657) (lf 15637995657)) (node (lf 1957999) (lf 90169349013516) (lf 1957999) (lf 1957999)) (lf 3408193))))) (node (node (node (node (node (lf 90117) (lf 3547567) (lf 90117) (lf 90117)) (node (lf 6509830169) (lf 13087211616) (lf 6509830169) (lf 6509830169)) (node (lf 1663051) (lf 131949449314400) (lf 1663051) (lf 1663051)) (node (lf 7449960527) (lf 97865930522636) (lf 7449960527) (lf 7449960527))) (node (node (lf 1677860873) (lf 3539313) (lf 1677860873) (lf 1677860873)) (node (lf 15906152589) (lf 1134986279256768528) (lf 15906152589) (lf 15906152589)) (node (lf 1728595) (lf 1004411578487455764) (lf 1728595) (lf 1728595)) (node (lf 13724936103172250566708) (lf 8117369123332002562084) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 10035172900632860393480) (lf 10939170840) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 101717107859607) (lf 783712105122873372) (lf 101717107859607) (lf 101717107859607)) (node (lf 778331) (lf 14966898758) (lf 778331) (lf 778331)) (node (lf 9445872513900345000124) (lf 134152767569976) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 6107127819) (lf 13087014964) (lf 6107127819) (lf 6107127819)) (node (lf 106115557187741) (lf 927847081589604404) (lf 106115557187741) (lf 106115557187741)) (node (lf 15638257831) (lf 1044946171204460618) (lf 15638257831) (lf 15638257831)) (node (lf 3457297) (lf 9002947960054632546364) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1204363) (lf 3457359) (lf 1204363) (lf 1204363)) (node (lf 1466531) (lf 79171279847440) (lf 1466531) (lf 1466531)) (node (lf 15906513099) (lf 666607518017028104) (lf 15906513099) (lf 15906513099)) (node (lf 62129856946257) (lf 91269397528596) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 11476770955) (lf 3391869) (lf 11476770955) (lf 11476770955)) (node (lf 131403384938639) (lf 85769960259608) (lf 131403384938639) (lf 131403384938639)) (node (lf 16443400341) (lf 1004403882979688484) (lf 16443400341) (lf 16443400341)) (node (lf 66528306077753) (lf 9003001990056021557284) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 5570207763) (lf 878297595318222876) (lf 5570207763) (lf 5570207763)) (node (lf 3825655833) (lf 8855301932278463594524) (lf 3825655833) (lf 3825655833)) (node (lf 942187) (lf 16375513151) (lf 942187) (lf 942187)) (node (lf 2105583) (lf 15838576708) (lf 2105583) (lf 2105583))) (node (node (lf 33537050976269) (lf 102265520914490) (lf 33537050976269) (lf 33537050976269)) (node (lf 1564847) (lf 119853210615860) (lf 1564847) (lf 1564847)) (node (lf 131957033582820) (lf 76974940848136) (lf 131957033582820) (lf 131957033582820)) (lf 3375389))) (node (node (node (lf 4630814725) (lf 3440987) (lf 4630814725) (lf 4630814725)) (node (lf 8486322024707295297670) (lf 7600842263873569800208) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 44535523139655) (lf 1004418174752014344) (lf 44535523139655) (lf 44535523139655)) (node (lf 1153054011731837136) (lf 8560090972305744085012) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 9731940491) (lf 10939531331) (lf 9731940491) (lf 9731940491)) (node (lf 837769598262853778) (lf 131948911951896) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 67626072694811) (lf 14966636582) (lf 67626072694811) (lf 67626072694811)) (node (lf 16980599003) (lf 6936804525309719674918) (lf 16980599003) (lf 16980599003))) (node (node (lf 29139004465171) (lf 1134996726765027356) (lf 29139004465171) (lf 29139004465171)) (node (lf 1515702) (lf 1080949680529866780) (lf 1515702) (lf 1515702)) (node (lf 1990819) (lf 1004418177973239864) (lf 1990819) (lf 1990819)) (node (lf 8658067553) (lf 129756331606096) (lf 8658067553) (lf 8658067553))) (node (node (lf 8117414157133615939724) (lf 1080971125838446656) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1597507) (lf 864793391090106426) (lf 1597507) (lf 1597507)) (node (lf 16846250187) (lf 9002749773083725561864) (lf 16846250187) (lf 16846250187)) (lf 3457321))) (node (node (node (lf 4764917767) (lf 3424615) (lf 4764917767) (lf 4764917767)) (node (lf 10994736881380318601250) (lf 7084369458605781860368) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 62128917192783) (lf 945832893937762316) (lf 62128917192783) (lf 62128917192783)) (node (lf 16577880275) (lf 97867541135396) (lf 16577880275) (lf 16577880275))) (node (node (lf 5301985295) (lf 89619862044688) (lf 5301985295) (lf 5301985295)) (node (lf 64325524332597) (lf 1080977167783411736) (lf 64325524332597) (lf 64325524332597)) (node (lf 68725718605853) (lf 1004411579963850794) (lf 68725718605853) (lf 68725718605853)) (node (lf 68726792364093) (lf 11945934898) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 5838659603) (lf 107214061633582) (lf 5838659603) (lf 5838659603)) (node (lf 9224227824150619963546) (lf 95665565466670) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 16443613413) (lf 122610311200836) (lf 16443613413) (lf 16443613413)) (node (lf 3260675) (lf 9002857882564526833714) (lf 3260675) (lf 3260675))) (node (node (lf 1826977) (lf 1135020368882270286) (lf 1826977) (lf 1826977)) (node (lf 12027736550504854511682) (lf 113256140816462) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16980484331) (lf 134149546344456) (lf 16980484331) (lf 16980484331)) (lf 3424567)))) (node (node (node (node (lf 155659) (lf 3260741) (lf 155659) (lf 155659)) (node (lf 10805813393) (lf 1135039058432458864) (lf 10805813393) (lf 10805813393)) (node (lf 12175256455500754599946) (lf 122604673818632) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16175194347) (lf 114358605185036) (lf 16175194347) (lf 16175194347))) (node (node (lf 79174032212100) (lf 3342709) (lf 79174032212100) (lf 79174032212100)) (node (lf 129753781928076) (lf 79172891050000) (lf 129753781928076) (lf 129753781928076)) (node (lf 12470512453668972421186) (lf 1004423673115541524) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 8121147507) (lf 8117396144929766834212) (lf 8121147507) (lf 8121147507))) (node (node (lf 114908697059469) (lf 107215269134360) (lf 114908697059469) (lf 114908697059469)) (node (lf 9076653869361651925158) (lf 85767678754844) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1827023) (lf 13959422032) (lf 1827023) (lf 1827023)) (node (lf 1056887) (lf 114361826410556) (lf 1056887) (lf 1056887))) (node (node (lf 10537361547) (lf 131954482479156) (lf 10537361547) (lf 10537361547)) (node (lf 12953559197) (lf 1080969471201902644) (lf 12953559197) (lf 12953559197)) (node (lf 16577781927) (lf 1099000918584492112) (lf 16577781927) (lf 16577781927)) (node (lf 3178773) (lf 1062970465587003460) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1597587) (lf 3244369) (lf 1597587) (lf 1597587)) (node (lf 125355399856260) (lf 6420169578360718196752) (lf 125355399856260) (lf 125355399856260)) (node (lf 15906463885) (lf 1004393985495842824) (lf 15906463885) (lf 15906463885)) (node (lf 70926084186193) (lf 103364025614356) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 11476885643) (lf 3539325) (lf 11476885643) (lf 11476885643)) (node (lf 1071961176664227982) (lf 837765192095219736) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 16443482261) (lf 909817291058266148) (lf 16443482261) (lf 16443482261)) (node (lf 13872496543863466164280) (lf 93469628776486) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 5570453523) (lf 864780749122306076) (lf 5570453523) (lf 5570453523)) (node (lf 35737953542169) (lf 927827291588378652) (lf 35737953542169) (lf 35737953542169)) (node (lf 1925349) (lf 1004406082942500914) (lf 1925349) (lf 1925349)) (node (lf 2056415) (lf 120959567364166) (lf 2056415) (lf 2056415))) (node (node (lf 85835946946058649289785356) (lf 107214866939962) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 96718788228421268288241696) (lf 131948912312372) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7315742795) (lf 6124985639985762959368) (lf 7315742795) (lf 7315742795)) (lf 3522845))) (node (node (node (lf 10000375941) (lf 3277149) (lf 10000375941) (lf 10000375941)) (node (lf 3825524745) (lf 783705508053106704) (lf 3825524745) (lf 3825524745)) (node (lf 61028197523471) (lf 1099000913752653832) (lf 61028197523471) (lf 61028197523471)) (node (lf 7986913395) (lf 9002857866071852417044) (lf 7986913395) (lf 7986913395))) (node (node (lf 10537279629) (lf 734172510832263184) (lf 10537279629) (lf 10537279629)) (node (lf 33538930286643) (lf 927841584031383576) (lf 33538930286643) (lf 33538930286643)) (node (lf 121510733439179) (lf 1004411579695415334) (lf 121510733439179) (lf 121510733439179)) (node (lf 16846250203) (lf 103365502009386) (lf 16846250203) (lf 16846250203))) (node (node (lf 29139004465157) (lf 819750800632234030) (lf 29139004465157) (lf 29139004465157)) (node (lf 94905178124558541550665754) (lf 927837185984856110) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 7852597349) (lf 122608163520572) (lf 7852597349) (lf 7852597349)) (node (lf 8658034753) (lf 134154512400466) (lf 8658034753) (lf 8658034753))) (node (node (lf 270359) (lf 1135014321366990912) (lf 270359) (lf 270359)) (node (lf 680003) (lf 1135009369001230394) (lf 680003) (lf 680003)) (node (lf 68727060930667) (lf 93467615510536) (lf 68727060930667) (lf 68727060930667)) (lf 3260715))) (node (node (node (lf 11208302727) (lf 3506539) (lf 11208302727) (lf 11208302727)) (node (lf 11745452171) (lf 7600923328666862616592) (lf 11745452171) (lf 11745452171)) (node (lf 1513271053890756686) (lf 1062926485121916940) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 16309182643) (lf 108862657576996) (lf 16309182643) (lf 16309182643))) (node (node (lf 13892722831) (lf 89619862126608) (lf 13892722831) (lf 13892722831)) (node (lf 33538661720085) (lf 119853210615832) (lf 33538661720085) (lf 33538661720085)) (node (lf 1567320846287716380) (lf 1062972119015325738) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 114852675792889672121417788) (lf 127555295051826) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 18143619751945) (lf 107214866432052) (lf 18143619751945) (lf 18143619751945)) (node (lf 35738222026781) (lf 1135002771931463726) (lf 35738222026781) (lf 35738222026781)) (node (lf 1892455) (lf 129757338239044) (lf 1892455) (lf 1892455)) (node (lf 3326211) (lf 9003001997752602951730) (lf 3326211) (lf 3326211))) (node (node (lf 1826971) (lf 131954482479190) (lf 1826971) (lf 1826971)) (node (lf 15503843527) (lf 113257751511118) (lf 15503843527) (lf 15503843527)) (node (lf 16980517101) (lf 846751501300236296) (lf 16980517101) (lf 16980517101)) (lf 3440955)))) (node (node (node (node (lf 1138821) (lf 3211591) (lf 1138821) (lf 1138821)) (node (lf 1335331) (lf 783705503086870544) (lf 1335331) (lf 1335331)) (node (lf 14698537163) (lf 1826879) (lf 14698537163) (lf 14698537163)) (node (lf 16040943823) (lf 134149814779916) (lf 16040943823) (lf 16040943823))) (node (node (lf 2885787659) (lf 3424633) (lf 2885787659) (lf 2885787659)) (node (lf 61026049810471) (lf 1134986279257047056) (lf 61026049810471) (lf 61026049810471)) (node (lf 14698569875) (lf 1099000914557960212) (lf 14698569875) (lf 14698569875)) (node (lf 7986798647) (lf 8117414159328276348964) (lf 7986798647) (lf 7986798647))) (node (node (lf 936828446616682632) (lf 13086933016) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 1515577) (lf 85769960456220) (lf 1515577) (lf 1515577)) (node (lf 106390194929471084095471648) (lf 14967079004) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 1007727) (lf 129754989428796) (lf 1007727) (lf 1007727))) (node (node (lf 12550627467) (lf 13087211572) (lf 12550627467) (lf 12550627467)) (node (lf 1135012671898730652) (lf 113256140750900) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 66528037642343) (lf 1062972121699680338) (lf 66528037642343) (lf 66528037642343)) (node (lf 3326229) (lf 1099008059235991620) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1409359877) (lf 3293523) (lf 1409359877) (lf 1409359877)) (node (lf 56628540137479) (lf 7600761199080276983824) (lf 56628540137479) (lf 56628540137479)) (node (lf 15906611341) (lf 14966390792) (lf 15906611341) (lf 15906611341)) (node (lf 13577380161132323242064) (lf 114359142055956) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 15944059559947) (lf 3441023) (lf 15944059559947) (lf 15944059559947)) (node (lf 32439150206995) (lf 95665565057048) (lf 32439150206995) (lf 32439150206995)) (node (lf 65426780905495) (lf 1004418176631062564) (lf 65426780905495) (lf 65426780905495)) (node (lf 8389615731) (lf 11140628518) (lf 8389615731) (lf 8389615731))) (node (node (lf 12013707411) (lf 107212853395484) (lf 12013707411) (lf 12013707411)) (node (lf 66524279119897) (lf 1080949679992782876) (lf 66524279119897) (lf 66524279119897)) (node (lf 1925351) (lf 1004418177570586674) (lf 1925351) (lf 1925351)) (node (lf 2023615) (lf 114362765934666) (lf 2023615) (lf 2023615))) (node (node (lf 103914386186389) (lf 927848738507571264) (lf 103914386186389) (lf 103914386186389)) (node (lf 141300197728441) (lf 1135039055815114804) (lf 141300197728441) (lf 141300197728441)) (node (lf 7181262891) (lf 666607516205088776) (lf 7181262891) (lf 7181262891)) (lf 3490079))) (node (node (node (lf 1105927) (lf 3440993) (lf 1105927) (lf 1105927)) (node (lf 7046897701) (lf 864770297587728400) (lf 7046897701) (lf 7046897701)) (node (lf 131405666967755) (lf 1004392886252634124) (lf 131405666967755) (lf 131405666967755)) (node (lf 7986896947) (lf 8707854076080038838292) (lf 7986896947) (lf 7986896947))) (node (node (lf 1155205) (lf 79169333919760) (lf 1155205) (lf 1155205)) (node (lf 33538661834789) (lf 102261024309272) (lf 33538661834789) (lf 33538661834789)) (node (lf 9224371956933029675210) (lf 1062972118746890278) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 68727732084845) (lf 120957688315946) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 10182836931262867980292) (lf 927837191689322542) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 103916399648923) (lf 95665565106222) (lf 103916399648923) (lf 103916399648923)) (node (lf 7315693637) (lf 1004418178241675324) (lf 7315693637) (lf 7315693637)) (node (lf 17249050865) (lf 129757942218856) (lf 17249050865) (lf 17249050865))) (node (node (lf 778267) (lf 113260637192270) (lf 778267) (lf 778267)) (node (lf 178127595151426) (lf 105561170034752) (lf 178127595151426) (lf 178127595151426)) (node (lf 1639371844329750628) (lf 9127362568) (lf 1639371844329750628) (lf 1639371844329750628)) (lf 3440943))) (node (node (node (lf 11208417415) (lf 3342701) (lf 11208417415) (lf 11208417415)) (node (lf 12684976293) (lf 8855301925681393827856) (lf 12684976293) (lf 12684976293)) (node (lf 1712335) (lf 1004393986301149204) (lf 1712335) (lf 1712335)) (node (lf 66528306159669) (lf 120957285662756) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 13892706439) (lf 89619862323216) (lf 13892706439) (lf 13892706439)) (node (lf 93089501971846011145191444) (lf 131948912312344) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 16980353243) (lf 12348547128) (lf 16980353243) (lf 16980353243)) (node (lf 139105067245757) (lf 12348588088) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 10330428896601853558792) (lf 113260637044788) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 68723570860061) (lf 864793387331960884) (lf 68723570860061) (lf 68723570860061)) (node (lf 7047274535) (lf 945864779774967878) (lf 7047274535) (lf 7047274535)) (node (lf 3178765) (lf 8707709980683172020280) (lf 3178765) (lf 3178765))) (node (node (lf 8191210140627507527822) (lf 1080983770423492698) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 15638077639) (lf 119853210615894) (lf 15638077639) (lf 15638077639)) (node (lf 16980484325) (lf 1098953083654275080) (lf 16980484325) (lf 16980484325)) (lf 3326269)))) (node (node (node (node (lf 1138823) (lf 3260747) (lf 1138823) (lf 1138823)) (node (lf 417827) (lf 864770297587499024) (lf 417827) (lf 417827)) (node (lf 14698504331) (lf 122608834625599) (lf 14698504331) (lf 14698504331)) (node (lf 16040714415) (lf 738671707312914452) (lf 16040714415) (lf 16040714415))) (node (node (lf 5033517067) (lf 3539321) (lf 5033517067) (lf 5033517067)) (node (lf 11142328850567594819598) (lf 927827290380009496) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 2007251) (lf 12819136548) (lf 2007251) (lf 2007251)) (node (lf 66528440393833) (lf 1098968476817063972) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1204243) (lf 131954482479128) (lf 1204243) (lf 1204243)) (node (lf 66524279136309) (lf 837755299040804892) (lf 66524279136309) (lf 66524279136309)) (node (lf 876647) (lf 15571083368) (lf 876647) (lf 876647)) (node (lf 909407) (lf 13959299140) (lf 909407) (lf 909407))) (node (node (lf 1286173) (lf 878307492936286266) (lf 1286173) (lf 1286173)) (node (lf 516143) (lf 6443155508) (lf 516143) (lf 516143)) (node (lf 8121098345) (lf 1099000919389798492) (lf 8121098345) (lf 8121098345)) (lf 3473689))) (node (node (node (lf 2483134469) (lf 3490135) (lf 2483134469) (lf 2483134469)) (node (lf 819750800901554310) (lf 8855139796094808195088) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1062970472298791052) (lf 122604673859592) (lf 1062970472298791052) (lf 1062970472298791052)) (node (lf 141303419347177) (lf 129752305074196) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 1206973497100812292) (lf 10939293748) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 92487031319406406267060242) (lf 105557411659800) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 1794139) (lf 1062972118612672548) (lf 1794139) (lf 1794139)) (node (lf 8255266907) (lf 127554489745446) (lf 8255266907) (lf 8255266907))) (node (node (lf 14161436819) (lf 107212853477404) (lf 14161436819) (lf 14161436819)) (node (lf 8120639513) (lf 981870488727535644) (lf 8120639513) (lf 8120639513)) (node (lf 1990891) (lf 122607895085112) (lf 1990891) (lf 1990891)) (node (lf 9445859000902036996286) (lf 134153975529546) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 121508719730837) (lf 981891934036115520) (lf 121508719730837) (lf 121508719730837)) (node (lf 1153027620231151800) (lf 864791192066850870) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15906726091) (lf 6567779555349635563528) (lf 15906726091) (lf 15906726091)) (lf 3326245))) (node (node (node (lf 4764803079) (lf 3539297) (lf 4764803079) (lf 4764803079)) (node (lf 1333122668064718884) (lf 79171280076816) (lf 1333122668064718884) (lf 1333122668064718884)) (node (lf 8781650092566125297806) (lf 1004400582834143244) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16577896691) (lf 6789149506826970382372) (lf 16577896691) (lf 16577896691))) (node (node (lf 5301739535) (lf 864780748316999696) (lf 5301739535) (lf 5301739535)) (node (lf 64324987412517) (lf 105559559241752) (lf 64324987412517) (lf 64324987412517)) (node (lf 9224371956382669815962) (lf 14966669354) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 70926889492573) (lf 8560136020396645777450) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 85771907383428) (lf 95668451147822) (lf 85771907383428) (lf 85771907383428)) (node (lf 138001260109995) (lf 864786794020339758) (lf 138001260109995) (lf 138001260109995)) (node (lf 6778560549) (lf 122608834625604) (lf 6778560549) (lf 6778560549)) (node (lf 3162371) (lf 9002839868166017318962) (lf 3162371) (lf 3162371))) (node (node (lf 86441664369572614215221262) (lf 1080977173353726030) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1459221259480481796) (lf 105561170116672) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 139104396091627) (lf 115457848393736) (lf 139104396091627) (lf 139104396091627)) (lf 3309875))) (node (node (node (lf 1140924423) (lf 3441009) (lf 1140924423) (lf 1140924423)) (node (lf 15906349227) (lf 927820696129224720) (lf 15906349227) (lf 15906349227)) (node (lf 132505178595473) (lf 1004400583371014164) (lf 132505178595473) (lf 132505178595473)) (node (lf 68727329300533) (lf 6789203550022498926628) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 9346855575561) (lf 107212852920344) (lf 9346855575561) (lf 9346855575561)) (node (lf 93696104730989123407757334) (lf 1135039055815114776) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 16980353181) (lf 14966816828) (lf 16980353181) (lf 16980353181)) (node (lf 139104664527037) (lf 115461069619256) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 1946378259) (lf 13086933044) (lf 1946378259) (lf 1946378259)) (node (lf 68723570810909) (lf 102261024309300) (lf 68723570810909) (lf 68723570810909)) (node (lf 108203214782563847118569510) (lf 1062958370959122502) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3326221) (lf 9003056044246666379320) (lf 3326221) (lf 3326221))) (node (node (lf 4362346525) (lf 131948912312355) (lf 4362346525) (lf 4362346525)) (node (lf 1908945) (lf 1080983764853325914) (lf 1908945) (lf 1908945)) (node (lf 7584211051) (lf 6789140486433576091660) (lf 7584211051) (lf 7584211051)) (lf 3440961))))) (node (node (node (node (node (lf 155653) (lf 3178821) (lf 155653) (lf 155653)) (node (lf 4362346513) (lf 138549404860512) (lf 4362346513) (lf 4362346513)) (node (lf 58829979639883) (lf 1135039055815114848) (lf 58829979639883) (lf 58829979639883)) (node (lf 7449927727) (lf 101164465455116) (lf 7449927727) (lf 7449927727))) (node (node (lf 9739988966106397196292) (lf 3178869) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 15906349197) (lf 981863890047156240) (lf 15906349197) (lf 15906349197)) (node (lf 63228026216531) (lf 1004413777510744084) (lf 63228026216531) (lf 63228026216531)) (node (lf 16980549875) (lf 8560090981101837107236) (lf 16980549875) (lf 16980549875))) (node (node (lf 10035389081661512728588) (lf 4496719896) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 135802102669479) (lf 837755296490618908) (lf 135802102669479) (lf 135802102669479)) (node (lf 778327) (lf 13556768842) (lf 778327) (lf 778327)) (node (lf 9445872513899808129212) (lf 12617023548) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 6107389979) (lf 131948911951907) (lf 6107389979) (lf 6107389979)) (node (lf 139101174472891) (lf 105558888153140) (lf 139101174472891) (lf 139101174472891)) (node (lf 16040911047) (lf 1062972121162809418) (lf 16040911047) (lf 16040911047)) (node (lf 3490065) (lf 8560235109484052758588) (lf 3490065) (lf 3490065)))) (node (node (node (lf 1335435) (lf 3490127) (lf 1335435) (lf 1335435)) (node (lf 1351717) (lf 1080943082922508304) (lf 1351717) (lf 1351717)) (node (lf 14027415693) (lf 1004384089891045384) (lf 14027415693) (lf 14027415693)) (node (lf 62129856913489) (lf 93468420816916) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 13624254603) (lf 3416479) (lf 13624254603) (lf 13624254603)) (node (lf 855780147877691534) (lf 1134992876326060056) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 2007261) (lf 1004406082002976804) (lf 2007261) (lf 2007261)) (node (lf 13872528070710259515496) (lf 8707908128071660404772) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 5570224147) (lf 89620667072540) (lf 5570224147) (lf 5570224147)) (node (lf 8120639543) (lf 864776898415689756) (lf 8120639543) (lf 8120639543)) (node (lf 876579) (lf 16375513183) (lf 876579) (lf 876579)) (node (lf 2105567) (lf 16375513156) (lf 2105567) (lf 2105567))) (node (node (lf 51129237020685) (lf 107214866743354) (lf 51129237020685) (lf 51129237020685)) (node (lf 1581121) (lf 1080983764853276724) (lf 1581121) (lf 1581121)) (node (lf 1925227) (lf 6789032397843495747592) (lf 1925227) (lf 1925227)) (lf 3391773))) (node (node (node (lf 9463472261) (lf 3490139) (lf 9463472261) (lf 9463472261)) (node (lf 3825524773) (lf 8043564121643404345360) (lf 3825524773) (lf 3825524773)) (node (lf 44535523106831) (lf 1044909887320743944) (lf 44535523106831) (lf 44535523106831)) (node (lf 1153054011731804368) (lf 9002812830075578630164) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 10537246859) (lf 138549404860483) (lf 10537246859) (lf 10537246859)) (node (lf 1089973376620322978) (lf 8053489688) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 104576584825608357357961290) (lf 1004400584578973734) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 16980598971) (lf 9002857875967457067046) (lf 16980598971) (lf 16980598971))) (node (node (lf 15944596496389) (lf 1135014318951071772) (lf 15944596496389) (lf 15944596496389)) (node (lf 1573049) (lf 9298239962830412316700) (lf 1573049) (lf 1573049)) (node (lf 8929278100447367282850) (lf 1062972119954849848) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 8658067521) (lf 134154378182736) (lf 8658067521) (lf 8658067521))) (node (node (lf 8117414155484147122316) (lf 105564055994432) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 565315) (lf 9298023806540972556346) (lf 565315) (lf 565315)) (node (lf 15772246187) (lf 91268592222216) (lf 15772246187) (lf 15772246187)) (lf 3506473))) (node (node (node (lf 4765048839) (lf 3506535) (lf 4765048839) (lf 4765048839)) (node (lf 10994736874783047434250) (lf 819734305072136208) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 53331750412305) (lf 1004418175020449804) (lf 53331750412305) (lf 53331750412305)) (node (lf 16577880243) (lf 101166076067876) (lf 16577880243) (lf 16577880243))) (node (node (lf 9731956875) (lf 107212048089104) (lf 9731956875) (lf 9731956875)) (node (lf 31339638464533) (lf 113257751363608) (lf 31339638464533) (lf 31339638464533)) (node (lf 68725987057693) (lf 1004413778987139114) (lf 68725987057693) (lf 68725987057693)) (node (lf 114852675792889672658419804) (lf 111062620389426) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 12282159251) (lf 1135002774548742190) (lf 12282159251) (lf 12282159251)) (node (lf 9224227823600260169882) (lf 1135002771931267118) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15906676901) (lf 127550328922180) (lf 15906676901) (lf 15906676901)) (node (lf 3285391) (lf 1044932977064706098) (lf 3285391) (lf 3285391))) (node (node (lf 1269911) (lf 119859854393430) (lf 1269911) (lf 1269911)) (node (lf 12027664488512300269574) (lf 1135020364117229646) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1941739) (lf 6936777487219280986120) (lf 1941739) (lf 1941739)) (lf 3506487)))) (node (node (node (node (lf 286739) (lf 3293509) (lf 286739) (lf 286739)) (node (lf 12953329821) (lf 1135039060579942512) (lf 12953329821) (lf 12953329821)) (node (lf 12175328513094792527882) (lf 122605479125012) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16175194343) (lf 120955675049996) (lf 16175194343) (lf 16175194343))) (node (node (lf 1138699) (lf 3252619) (lf 1138699) (lf 1138699)) (node (lf 129754989936780) (lf 1134986279256850448) (lf 129754989936780) (lf 129754989936780)) (node (lf 12470512451469747699730) (lf 1044916484390510612) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 8121147479) (lf 9002839860469435924516) (lf 8121147479) (lf 8121147479))) (node (node (lf 114909770817677) (lf 113260637044760) (lf 114909770817677) (lf 114909770817677)) (node (lf 9076653869361651925142) (lf 981870486713958428) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 70925010313249) (lf 14966980688) (lf 70925010313249) (lf 70925010313249)) (node (lf 1056879) (lf 115461338054716) (lf 1056879) (lf 1056879))) (node (node (lf 12550643867) (lf 8053489699) (lf 12550643867) (lf 12550643867)) (node (lf 16980123837) (lf 105561169854516) (lf 16980123837) (lf 16980123837)) (node (lf 15503777959) (lf 1004423677276291154) (lf 15503777959) (lf 15503777959)) (node (lf 3195157) (lf 1098999263142838340) (lf 3195157) (lf 3195157)))) (node (node (node (lf 7158066364012550996100) (lf 3293521) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1368103) (lf 702640710196887568) (lf 1368103) (lf 1368103)) (node (lf 15906611409) (lf 1004396184519131144) (lf 15906611409) (lf 15906611409)) (node (lf 111225898279995991999184976) (lf 9932668948) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 13624369291) (lf 3359103) (lf 13624369291) (lf 13624369291)) (node (lf 8781505959233624260750) (lf 927837185984806936) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 134155184259220) (lf 1004413778584485924) (lf 134155184259220) (lf 134155184259220)) (node (lf 13872528070710259417144) (lf 97867675353126) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 82814444134824463330082835) (lf 878307490923020316) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 66524816023605) (lf 8855364982673246896156) (lf 66524816023605) (lf 66524816023605)) (node (lf 1990885) (lf 122607492431922) (lf 1990885) (lf 1990885)) (node (lf 2056383) (lf 127556637229126) (lf 2056383) (lf 2056383))) (node (node (lf 85837127663781805736280084) (lf 1135009371618508858) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 11806492703664705601568) (lf 8053850164) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 7315742763) (lf 81372987424776) (lf 7315742763) (lf 7315742763)) (lf 3359007))) (node (node (node (lf 11074117765) (lf 3318163) (lf 11074117765) (lf 11074117765)) (node (lf 7046897703) (lf 9297942718657935556624) (lf 7046897703) (lf 7046897703)) (node (lf 100949364644900102929465358) (lf 666609717040283660) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7852679251) (lf 1062930883168206868) (lf 7852679251) (lf 7852679251))) (node (node (lf 10537279629) (lf 878287698908119056) (lf 10537279629) (lf 10537279629)) (node (lf 31339638579237) (lf 100062001020952) (lf 31339638579237) (lf 31339638579237)) (node (lf 138003542139091) (lf 1004413778718703654) (lf 138003542139091) (lf 138003542139091)) (node (lf 16846119099) (lf 11409063978) (lf 16846119099) (lf 16846119099))) (node (node (lf 10182728842672787832836) (lf 837765199141748782) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 94905178124558541550600218) (lf 981880382318608430) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 7047258181) (lf 1004411581171810364) (lf 7047258181) (lf 7047258181)) (node (lf 8657969249) (lf 127558113624156) (lf 8657969249) (lf 8657969249))) (node (node (lf 516129) (lf 113262784593998) (lf 516129) (lf 516129)) (node (lf 1630403) (lf 927847082797678656) (lf 1630403) (lf 1630403)) (node (lf 68727060930661) (lf 97865662087176) (lf 68727060930661) (lf 68727060930661)) (lf 3309867))) (node (node (node (lf 13355786375) (lf 3178861) (lf 13355786375) (lf 13355786375)) (node (lf 15772016811) (lf 864770299064221712) (lf 15772016811) (lf 15772016811)) (node (lf 1513262256791076880) (lf 1062972117002059788) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 9224480056519836713138) (lf 111061680865316) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 11745222795) (lf 107212048171024) (lf 11745222795) (lf 11745222795)) (node (lf 64325524299813) (lf 1080983764853276696) (lf 64325524299813) (lf 64325524299813)) (node (lf 1810651) (lf 1099000916034355242) (lf 1810651) (lf 1810651)) (node (lf 114852675792886373586534460) (lf 129754318340146) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 31337759285257) (lf 105564055535668) (lf 31337759285257) (lf 31337759285257)) (node (lf 68723839311931) (lf 864791188308672564) (lf 68723839311931) (lf 68723839311931)) (node (lf 7449944167) (lf 134155384815684) (lf 7449944167) (lf 7449944167)) (node (lf 3211529) (lf 9003056040948131495986) (lf 3211529) (lf 3211529))) (node (node (lf 1237135) (lf 138551552344150) (lf 1237135) (lf 1237135)) (node (lf 13893165191) (lf 1135020364117311566) (lf 13893165191) (lf 13893165191)) (node (lf 16980517101) (lf 8560136001704948105224) (lf 16980517101) (lf 16980517101)) (lf 3506491)))) (node (node (node (node (lf 1204357) (lf 3162443) (lf 1204357) (lf 1204357)) (node (lf 303139) (lf 79168327057424) (lf 303139) (lf 303139)) (node (lf 15772278987) (lf 122607895044152) (lf 15772278987) (lf 15772278987)) (node (lf 16040943791) (lf 1098955282677530636) (lf 16040943791) (lf 16040943791))) (node (node (lf 5033271307) (lf 3449251) (lf 5033271307) (lf 5033271307)) (node (lf 61026049777679) (lf 783712100156669976) (lf 61026049777679) (lf 61026049777679)) (node (lf 16309182611) (lf 1004393987374891044) (lf 16309182611) (lf 16309182611)) (node (lf 16577880247) (lf 9002857874867945439268) (lf 16577880247) (lf 16577880247))) (node (node (lf 936836693155233932) (lf 119859854393368) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 35737953558581) (lf 1134992876326256668) (lf 35737953558581) (lf 35737953558581)) (node (lf 12987084341976450596896) (lf 15570108479) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 1007711) (lf 134153036005436) (lf 1007711) (lf 1007711))) (node (node (lf 14698111115) (lf 138549404860468) (lf 14698111115) (lf 14698111115)) (node (lf 532543) (lf 1080977167783411764) (lf 532543) (lf 532543)) (node (lf 7584161895) (lf 1099000918718709842) (lf 7584161895) (lf 7584161895)) (node (lf 3375385) (lf 9003002008747719229510) (lf 3375385) (lf 3375385)))) (node (node (node (lf 2483101701) (lf 3359063) (lf 2483101701) (lf 2483101701)) (node (lf 88859811120685952352403462) (lf 702640712478588944) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 129757137731786) (lf 1004400582565707784) (lf 129757137731786) (lf 129757137731786)) (node (lf 13577380161132323209296) (lf 115458653700116) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 15944059559941) (lf 3506559) (lf 15944059559941) (lf 15944059559941)) (node (lf 63225878470707) (lf 1135002771930857496) (lf 63225878470707) (lf 63225878470707)) (node (lf 12618104422856248672326) (lf 1004423674189283364) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 8389615723) (lf 114360350015526) (lf 8389615723) (lf 8389615723))) (node (node (lf 14161191059) (lf 981874339434151964) (lf 14161191059) (lf 14161191059)) (node (lf 4362543129) (lf 85769960734748) (lf 4362543129) (lf 4362543129)) (node (lf 1990887) (lf 1062972119552196658) (lf 1990887) (lf 1990887)) (node (lf 1958111) (lf 120959835799626) (lf 1958111) (lf 1958111))) (node (node (lf 121506572230805) (lf 105564055715904) (lf 121506572230805) (lf 121506572230805)) (node (lf 141300197728417) (lf 138546787582004) (lf 141300197728417) (lf 141300197728417)) (node (lf 109412288176133265261412394) (lf 8707529810309797806088) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (lf 3522847))) (node (node (node (lf 1006706695) (lf 3473761) (lf 1006706695) (lf 1006706695)) (node (lf 7046733833) (lf 927820693310439440) (lf 7046733833) (lf 7046733833)) (node (lf 113813078204559) (lf 1004396184787566604) (lf 113813078204559) (lf 113813078204559)) (node (lf 8255332435) (lf 9003056024455457079316) (lf 8255332435) (lf 8255332435))) (node (node (lf 1286285) (lf 107212047810576) (lf 1286285) (lf 1286285)) (node (lf 33538661834773) (lf 102262634922008) (lf 33538661834773) (lf 33538661834773)) (node (lf 8191345281055680184474) (lf 1099000915765919782) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 68727732019293) (lf 127554758180906) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 10182836931263069331460) (lf 95668451065902) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 138001394393267) (lf 1135002771930906670) (lf 138001394393267) (lf 138001394393267)) (node (lf 7315693605) (lf 1004423675799896124) (lf 7315693605) (lf 7315693605)) (node (lf 17249050817) (lf 134155988795496) (lf 17249050817) (lf 17249050817))) (node (node (lf 188431) (lf 113262784675918) (lf 188431) (lf 188431)) (node (lf 178125514752004) (lf 8855419045659984740416) (lf 178125514752004) (lf 178125514752004)) (node (lf 1639378441600868458) (lf 108860778528776) (lf 1639378441600868458) (lf 1639378441600868458)) (lf 3506479))) (node (node (node (lf 13356032135) (lf 3211631) (lf 13356032135) (lf 13356032135)) (node (lf 11476967565) (lf 864770301345923088) (lf 11476967565) (lf 11476967565)) (node (lf 16174948559) (lf 1004396185324437524) (lf 16174948559) (lf 16174948559)) (node (lf 68727329415221) (lf 127554355527716) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 13892968591) (lf 107212048367632) (lf 13892968591) (lf 13892968591)) (node (lf 93091568025198314593222676) (lf 8053850136) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 14832853149) (lf 12819300408) (lf 14832853149) (lf 14832853149)) (node (lf 141304224719085) (lf 108863999754296) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 10330428900450345598984) (lf 113262784528436) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 35738221977629) (lf 927843783054671924) (lf 35738221977629) (lf 35738221977629)) (node (lf 7449927751) (lf 1004418178912763974) (lf 7449927751) (lf 7449927751)) (node (lf 3244301) (lf 9002857885863061717048) (lf 3244301) (lf 3244301))) (node (node (lf 1318945) (lf 119859854639194) (lf 1318945) (lf 1318945)) (node (lf 1908935) (lf 8053850198) (lf 1908935) (lf 1908935)) (node (lf 1941733) (lf 8707854069482969071624) (lf 1941733) (lf 1941733)) (lf 3350935)))) (node (node (node (node (lf 1204359) (lf 3293515) (lf 1204359) (lf 1204359)) (node (lf 1351843) (lf 927820693310210064) (lf 1351843) (lf 1351843)) (node (lf 129207314800843) (lf 122609103093823) (lf 129207314800843) (lf 129207314800843)) (node (lf 8855513644349823500462) (lf 7305649324896429572116) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 80396297311661228071944203) (lf 3187075) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 96218744414351) (lf 981870486713761816) (lf 96218744414351) (lf 96218744414351)) (node (lf 1728661) (lf 11006631972) (lf 1728661) (lf 1728661)) (node (lf 66528440393785) (lf 9002902910864219226148) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 1543675923) (lf 13087211544) (lf 1543675923) (lf 1543675923)) (node (lf 4362543159) (lf 837755300651417628) (lf 4362543159) (lf 4362543159)) (node (lf 942183) (lf 15838576703) (lf 942183) (lf 942183)) (node (lf 115457138689183988937637950) (lf 14093533252) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 15944730714125) (lf 927843788759089210) (lf 15944730714125) (lf 15944730714125)) (node (lf 1581247) (lf 131948912230452) (lf 1581247) (lf 1581247)) (node (lf 13282196226605860044900) (lf 1062977062656868447) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3490073))) (node (node (node (lf 4630618117) (lf 3539287) (lf 4630618117) (lf 4630618117)) (node (lf 1035927981531652258) (lf 702640714760290320) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 129757137682572) (lf 1004411577682149384) (lf 129757137682572) (lf 129757137682572)) (node (lf 9445818464107210014928) (lf 134150351650836) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 1206980094371930122) (lf 102265520676922) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 102816619585683) (lf 113254932578328) (lf 102816619585683) (lf 102816619585683)) (node (lf 51133398278219) (lf 1099000915631702052) (lf 51133398278219) (lf 51133398278219)) (node (lf 8255135803) (lf 129753513033766) (lf 8255135803) (lf 8255135803))) (node (node (lf 7748434236364146507923) (lf 1080953531236483100) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12886417590) (lf 1080949679992864796) (lf 12886417590) (lf 12886417590)) (node (lf 1925315) (lf 1004411580903374904) (lf 1925315) (lf 1925315)) (node (lf 2105473) (lf 115462680232016) (lf 2105473) (lf 2105473))) (node (node (lf 6936696433977169445004) (lf 105564055797824) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 9445602264933595545760) (lf 927841586850152502) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 15906726059) (lf 6789140484234552836104) (lf 15906726059) (lf 15906726059)) (lf 3162407))) (node (node (node (lf 2617368583) (lf 3162467) (lf 2617368583) (lf 2617368583)) (node (lf 1333122668064702472) (lf 1080943082922737680) (lf 1333122668064702472) (lf 1333122668064702472)) (node (lf 8781650092566125265038) (lf 1004403881369075724) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16846332147) (lf 6936723459416915230756) (lf 16846332147) (lf 16846332147))) (node (node (lf 3154239499) (lf 878307490117713936) (lf 3154239499) (lf 3154239499)) (node (lf 64324987412501) (lf 1080969471201902616) (lf 64324987412501) (lf 64324987412501)) (node (lf 1810525) (lf 1004403883382341674) (lf 1810525) (lf 1810525)) (node (lf 68727329366109) (lf 1044928579018194986) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1237015) (lf 107214061436974) (lf 1237015) (lf 1237015)) (node (lf 7010609527555859234970) (lf 927837187193028654) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 15906709733) (lf 122609103093828) (lf 15906709733) (lf 15906709733)) (node (lf 3187075) (lf 7674692309255023198258) (lf 3187075) (lf 3187075))) (node (node (lf 1319067) (lf 113260637388878) (lf 1319067) (lf 1319067)) (node (lf 1630279) (lf 1080969471739166784) (lf 1630279) (lf 1630279)) (node (lf 16175177963) (lf 120955406614536) (lf 16175177963) (lf 16175177963)) (lf 3375413))) (node (node (node (lf 1677795335) (lf 3457393) (lf 1677795335) (lf 1677795335)) (node (lf 15906201741) (lf 9298086833846011674640) (lf 15906201741) (lf 15906201741)) (node (lf 1974481) (lf 1004403881905946644) (lf 1974481) (lf 1974481)) (node (lf 13724936103172250681444) (lf 6936777502612443775012) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 44531361898505) (lf 95668450738200) (lf 44531361898505) (lf 44531361898505)) (node (lf 101717107957927) (lf 138546787581976) (lf 101717107957927) (lf 101717107957927)) (node (lf 16980353181) (lf 778308) (lf 16980353181) (lf 16980353181)) (node (lf 139104664395965) (lf 120958627840056) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 1946378251) (lf 119857706909748) (lf 1946378251) (lf 1946378251)) (node (lf 11658630518499585720348) (lf 1080966172666970164) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 16040927463) (lf 1062972120894373958) (lf 16040927463) (lf 16040927463)) (node (lf 3375377) (lf 9003074058645175894072) (lf 3375377) (lf 3375377))) (node (node (lf 6509830173) (lf 131952334995552) (lf 6509830173) (lf 6509830173)) (node (lf 1712265) (lf 119854821277786) (lf 1712265) (lf 1712265)) (node (lf 7584211047) (lf 9002749775282748817420) (lf 7584211047) (lf 7584211047)) (lf 3473729))))) (node (node (node (node (node (lf 90119) (lf 3195205) (lf 90119) (lf 90119)) (node (lf 6509830161) (lf 138551552344160) (lf 6509830161) (lf 6509830161)) (node (lf 50033081278475) (lf 138546787582048) (lf 50033081278475) (lf 50033081278475)) (node (lf 7449731119) (lf 103363488743436) (lf 7449731119) (lf 7449731119))) (node (node (lf 9731907719) (lf 3277173) (lf 9731907719) (lf 9731907719)) (node (lf 103365502861452) (lf 9298140877041540218896) (lf 103365502861452) (lf 103365502861452)) (node (lf 50033618214931) (lf 1004417076045676564) (lf 50033618214931) (lf 50033618214931)) (node (lf 16980549861) (lf 9002812838871671652388) (lf 16980549861) (lf 16980549861))) (node (node (lf 10035389081661512728584) (lf 13086654488) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 135801968418983) (lf 864776894657495068) (lf 135801968418983) (lf 135801968418983)) (node (lf 778319) (lf 14966931530) (lf 778319) (lf 778319)) (node (lf 9335178535360133824700) (lf 108864268189756) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 85232590957988797898440714) (lf 131952334995508) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 12685107357) (lf 981890277923356724) (lf 12685107357) (lf 12685107357)) (node (lf 16040911015) (lf 1099000918181838922) (lf 16040911015) (lf 16040911015)) (node (lf 3522833) (lf 9003002003250161090620) (lf 3522833) (lf 3522833)))) (node (node (node (lf 1597579) (lf 3539279) (lf 1597579) (lf 1597579)) (node (lf 3557072901) (lf 79172890460176) (lf 3557072901) (lf 3557072901)) (node (lf 15906611403) (lf 738665112055087112) (lf 15906611403) (lf 15906611403)) (node (lf 70926084186217) (lf 97866467393556) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 11476787339) (lf 3441021) (lf 11476787339) (lf 11476787339)) (node (lf 1071961176664260774) (lf 95661001654296) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1810581) (lf 122606552907812) (lf 1810581) (lf 1810581)) (node (lf 113643749955258445950943288) (lf 9003056033251550101540) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 3422773267) (lf 107212853116956) (lf 3422773267) (lf 3422773267)) (node (lf 66524279136281) (lf 9298023790048298139676) (lf 66524279136281) (lf 66524279136281)) (node (lf 106994141370981130044981282) (lf 16376389748) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2056439) (lf 114362497499206) (lf 2056439) (lf 2056439))) (node (node (lf 51131384569877) (lf 1080966176089964602) (lf 51131384569877) (lf 51131384569877)) (node (lf 11806208975238779568160) (lf 119854821228596) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 7449976939) (lf 8707493781512778776584) (lf 7449976939) (lf 7449976939)) (lf 3473693))) (node (node (node (lf 10000343173) (lf 3539291) (lf 10000343173) (lf 10000343173)) (node (lf 2617548809) (lf 783705506442493968) (lf 2617548809) (lf 2617548809)) (node (lf 61028197556295) (lf 1062924286098661384) (lf 61028197556295) (lf 61028197556295)) (node (lf 1153054011597586640) (lf 6936804515414115024916) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 1155211) (lf 89619861536784) (lf 1155211) (lf 1155211)) (node (lf 1089971177395601554) (lf 138546787024920) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 104576584825608357357961242) (lf 1004403883113906214) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16846315739) (lf 97867943788586) (lf 16846315739) (lf 16846315739))) (node (node (lf 29139004497941) (lf 95668450787374) (lf 29139004497941) (lf 29139004497941)) (node (lf 1531963) (lf 1134992876326813724) (lf 1531963) (lf 1531963)) (node (lf 1876069) (lf 1099000916973879352) (lf 1876069) (lf 1876069)) (node (lf 8658034801) (lf 127557442535506) (lf 8658034801) (lf 8658034801))) (node (node (lf 8117414157133615890572) (lf 107215269593152) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 581699) (lf 1135009369001033786) (lf 581699) (lf 581699)) (node (lf 9224444023324234301610) (lf 6789149491433807593480) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3162411))) (node (node (node (lf 9597689991) (lf 3211625) (lf 9597689991) (lf 9597689991)) (node (lf 10994736881380117200906) (lf 837748701299949584) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 62127843434513) (lf 1004423672578670604) (lf 62127843434513) (lf 62127843434513)) (node (lf 16846315731) (lf 103365099356196) (lf 16846315731) (lf 16846315731))) (node (node (lf 9731956871) (lf 981874338628845584) (lf 9731956871) (lf 9731956871)) (node (lf 64325255864357) (lf 1135020364117164056) (lf 64325255864357) (lf 64325255864357)) (node (lf 1567320846489067610) (lf 1004418177033715754) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 114852675792889672658419772) (lf 114361155321906) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 12282159239) (lf 1135014320159031342) (lf 12282159239) (lf 12282159239)) (node (lf 1548349) (lf 1080959576134516782) (lf 1548349) (lf 1548349)) (node (lf 16443547813) (lf 129749620391999) (lf 16443547813) (lf 16443547813)) (node (lf 3293443) (lf 9002902918560800620594) (lf 3293443) (lf 3293443))) (node (node (lf 1269903) (lf 10939531350) (lf 1269903) (lf 1269903)) (node (lf 12027736546106338197510) (lf 981897974907617358) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 139104396091621) (lf 9002812823478508863496) (lf 139104396091621) (lf 139104396091621)) (lf 3359035)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342661) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12953329809) (lf 138551552344184) (lf 12953329809) (lf 12953329809)) (node (lf 12175328519691862294538) (lf 122606552866852) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16175194319) (lf 127552744914956) (lf 16175194319) (lf 16175194319))) (node (node (lf 1006739467) (lf 3375481) (lf 1006739467) (lf 1006739467)) (node (lf 129754989887628) (lf 1080943083460100112) (lf 129754989887628) (lf 129754989887628)) (node (lf 12470512453668770955282) (lf 1062930883168428052) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 8121147447) (lf 846766894463025188) (lf 8121147447) (lf 8121147447))) (node (node (lf 720655664502898824) (lf 113262784528408) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 9076653869361651826838) (lf 85768349843484) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12987084341976450695248) (lf 14966997074) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 1056863) (lf 120958896275516) (lf 1056863) (lf 1056863))) (node (node (lf 14698127515) (lf 10939727924) (lf 14698127515) (lf 14698127515)) (node (lf 139101174472861) (lf 1135012667535654964) (lf 139101174472861) (lf 139101174472861)) (node (lf 9076870068535266164902) (lf 1044950569250971730) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3277077) (lf 1062977062656868420) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1089541) (lf 3162451) (lf 1089541) (lf 1089541)) (node (lf 3691372583) (lf 6862891436130552741904) (lf 3691372583) (lf 3691372583)) (node (lf 14832771213) (lf 12818907144) (lf 14832771213) (lf 14832771213)) (node (lf 13577380161132323242088) (lf 108861583835156) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 13624500363) (lf 3383707) (lf 13624500363) (lf 13624500363)) (node (lf 1466419) (lf 95663954444312) (lf 1466419) (lf 1466419)) (node (lf 65426781003847) (lf 1004417077119418404) (lf 65426781003847) (lf 65426781003847)) (node (lf 13872528070710125199416) (lf 101166210285606) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 10134659219) (lf 927831143905607708) (lf 10134659219) (lf 10134659219)) (node (lf 3825639449) (lf 927827293198991388) (lf 3825639449) (lf 3825639449)) (node (lf 1876163) (lf 1004411580500721714) (lf 1876163) (lf 1876163)) (node (lf 2023663) (lf 129755660517446) (lf 2023663) (lf 2023663))) (node (node (lf 85837127663781805736280076) (lf 1135014320964337722) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 11806492703664705568800) (lf 138546787385396) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 7449960523) (lf 6567707497755597504520) (lf 7449960523) (lf 7449960523)) (lf 3440927))) (node (node (node (lf 11074183301) (lf 3375457) (lf 11074183301) (lf 11074183301)) (node (lf 7046750217) (lf 819734300642934800) (lf 7046750217) (lf 7046750217)) (node (lf 100949364644900102929432590) (lf 1004384090159480844) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7852679219) (lf 9002902902068126203924) (lf 7852679219) (lf 7852679219))) (node (node (lf 1187981) (lf 783715955024183312) (lf 1187981) (lf 1187981)) (node (lf 31339638579221) (lf 1080963973643681816) (lf 31339638579221) (lf 31339638579221)) (node (lf 138003407855819) (lf 1004418176765280294) (lf 138003407855819) (lf 138003407855819)) (node (lf 9298289549712696230074) (lf 111062083518506) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 10182836931263069331474) (lf 864786796906020910) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 94905178124557991190806554) (lf 95663954493486) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 7047258149) (lf 1004413780195098684) (lf 7047258149) (lf 7047258149)) (node (lf 8657969217) (lf 129757136912476) (lf 8657969217) (lf 8657969217))) (node (node (lf 778273) (lf 981897979403911246) (lf 778273) (lf 778273)) (node (lf 1663171) (lf 8855365002464456196160) (lf 1663171) (lf 1663171)) (node (lf 13429788193594314408036) (lf 101164197019656) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3326251))) (node (node (node (lf 11208351879) (lf 3244397) (lf 11208351879) (lf 11208351879)) (node (lf 12550758539) (lf 8043645186436697161744) (lf 12550758539) (lf 12550758539)) (node (lf 1513271052884099088) (lf 1099000914021089292) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 2007157) (lf 114360215797796) (lf 2007157) (lf 2007157))) (node (node (lf 13892706443) (lf 1080953530431176720) (lf 13892706443) (lf 13892706443)) (node (lf 64325524299797) (lf 119854821228568) (lf 64325524299797) (lf 64325524299797)) (node (lf 16980353243) (lf 11945893938) (lf 16980353243) (lf 16980353243)) (node (lf 139105067245805) (lf 134152364916786) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 84626873552489231146975240) (lf 107215269134388) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 33539064504349) (lf 1080963973643681844) (lf 33539064504349) (lf 33539064504349)) (node (lf 7986815079) (lf 1004413780866187334) (lf 7986815079) (lf 7986815079)) (node (lf 3326217) (lf 846777889579302968) (lf 3326217) (lf 3326217))) (node (node (lf 1826967) (lf 119857706958938) (lf 1826967) (lf 1826967)) (node (lf 1035941177349128326) (lf 1080977168320561230) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1974509) (lf 9002857859474782650376) (lf 1974509) (lf 1974509)) (lf 3522875)))) (node (node (node (node (lf 1335429) (lf 3195211) (lf 1335429) (lf 1335429)) (node (lf 319523) (lf 819734300642705424) (lf 319523) (lf 319523)) (node (lf 13893197963) (lf 122608163479612) (lf 13893197963) (lf 13893197963)) (node (lf 16040911055) (lf 90169885884436) (lf 16040911055) (lf 16040911055))) (node (node (lf 2885804043) (lf 3473785) (lf 2885804043) (lf 2885804043)) (node (lf 11142112669538808283150) (lf 85765396856856) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 1089990970752647314) (lf 1004396186398179364) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16577781943) (lf 1044925280483311652) (lf 16577781943) (lf 16577781943))) (node (node (lf 936836693155233928) (lf 10939531288) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 3825655861) (lf 7084387479601361141788) (lf 3825655861) (lf 3825655861)) (node (lf 843877) (lf 15570821224) (lf 843877) (lf 843877)) (node (lf 974959) (lf 13288128580) (lf 974959) (lf 974959))) (node (node (lf 14698373275) (lf 138551552344116) (lf 14698373275) (lf 14698373275)) (node (lf 516155) (lf 113257751363636) (lf 516155) (lf 516155)) (node (lf 8121032807) (lf 1062970465587003455) (lf 8121032807) (lf 8121032807)) (node (lf 3408153) (lf 9003074085033454960744) (lf 3408153) (lf 3408153)))) (node (node (node (lf 4630585349) (lf 3408215) (lf 4630585349) (lf 4630585349)) (node (lf 100617059360903) (lf 8043483056850111528976) (lf 100617059360903) (lf 100617059360903)) (node (lf 120960239353996) (lf 1004403881100640264) (lf 120960239353996) (lf 120960239353996)) (node (lf 13577380161132188991568) (lf 120956211920916) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 9887580933094851559428) (lf 3539327) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 92487031301390908245950482) (lf 100059182432280) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 12618104422856248672278) (lf 1044925280483532836) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 8389615707) (lf 115459861659686) (lf 8389615707) (lf 8389615707))) (node (node (lf 12013723795) (lf 981891931620196380) (lf 12013723795) (lf 12013723795)) (node (lf 8120705081) (lf 1134992876326535196) (lf 8120705081) (lf 8120705081)) (node (lf 1892547) (lf 1099000916571226162) (lf 1892547) (lf 1892547)) (node (lf 1958079) (lf 127556905664586) (lf 1958079) (lf 1958079))) (node (node (lf 103914386137229) (lf 107215269314624) (lf 103914386137229) (lf 103914386137229)) (node (lf 141300197695649) (lf 7600923349557583544374) (lf 141300197695649) (lf 141300197695649)) (node (lf 16040960235) (lf 9002677715489687502856) (lf 16040960235) (lf 16040960235)) (lf 3227941))) (node (node (node (lf 1543577607) (lf 3490145) (lf 1543577607) (lf 1543577607)) (node (lf 7046897673) (lf 79170608988176) (lf 7046897673) (lf 7046897673)) (node (lf 8781650092566125297862) (lf 9396019212) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 8255332403) (lf 91270471270436) (lf 8255332403) (lf 8255332403))) (node (node (lf 1171471) (lf 837759150552727568) (lf 1171471) (lf 1171471)) (node (lf 64325524299827) (lf 1135009369000722456) (lf 64325524299827) (lf 64325524299827)) (node (lf 9224371956933029675162) (lf 11409023018) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 70926889558125) (lf 129753781469226) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 10537312403) (lf 107214061355054) (lf 10537312403) (lf 10537312403)) (node (lf 138001394393243) (lf 819750797746552878) (lf 138001394393243) (lf 138001394393243)) (node (lf 7852564549) (lf 1062972120223285308) (lf 7852564549) (lf 7852564549)) (node (lf 17248952513) (lf 134156257230956) (lf 17248952513) (lf 17248952513))) (node (node (lf 778263) (lf 1080977167783411747) (lf 778263) (lf 778263)) (node (lf 1459221259480481796) (lf 981890279936835648) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 1639378441399517284) (lf 111059801817096) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3522863))) (node (node (node (lf 1122313) (lf 3285391) (lf 1122313) (lf 1122313)) (node (lf 15906201765) (lf 9298023783451228373008) (lf 15906201765) (lf 15906201765)) (node (lf 14027448465) (lf 9932890132) (lf 14027448465) (lf 14027448465)) (node (lf 68727597867109) (lf 129753378816036) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 7600842263877932630150) (lf 1134996725959720976) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1499191) (lf 138546787385368) (lf 1499191) (lf 1499191)) (node (lf 2072797) (lf 14966784056) (lf 2072797) (lf 2072797)) (node (lf 141304224719069) (lf 111063023042616) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 10330428900450345582600) (lf 5771788323) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 68723839311925) (lf 102260353220660) (lf 68723839311925) (lf 68723839311925)) (node (lf 7986798663) (lf 990900776048754758) (lf 7986798663) (lf 7986798663)) (node (lf 3260685) (lf 8707854095871248138296) (lf 3260685) (lf 3260685))) (node (node (lf 2214830105) (lf 1135026963804553306) (lf 2214830105) (lf 2214830105)) (node (lf 1630345) (lf 138546787385430) (lf 1630345) (lf 1630345)) (node (lf 2072813) (lf 81373255860236) (lf 2072813) (lf 2072813)) (lf 3375425)))) (node (node (node (node (lf 1335431) (lf 3359055) (lf 1335431) (lf 1335431)) (node (lf 1368227) (lf 79170608758800) (lf 1368227) (lf 1368227)) (node (lf 8634058124478159274122) (lf 122609505796159) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1974385) (lf 7674584206371291693076) (lf 1974385) (lf 1974385))) (node (node (lf 9597722763) (lf 3219847) (lf 9597722763) (lf 9597722763)) (node (lf 131403384971431) (lf 85768349646872) (lf 131403384971431) (lf 131403384971431)) (node (lf 16443482323) (lf 14966620196) (lf 16443482323) (lf 16443482323)) (node (lf 70926621122665) (lf 8117504231320823922724) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 1812111379) (lf 138551552344088) (lf 1812111379) (lf 1812111379)) (node (lf 35737953558553) (lf 9297996768450533867548) (lf 35737953558553) (lf 35737953558553)) (node (lf 843843) (lf 15838576735) (lf 843843) (lf 843843)) (node (lf 2105595) (lf 14764703812) (lf 2105595) (lf 2105595))) (node (node (lf 18143888187405) (lf 927848738104918074) (lf 18143888187405) (lf 18143888187405)) (node (lf 1564859) (lf 8053768244) (lf 1564859) (lf 1564859)) (node (lf 16175145191) (lf 1099008066416705644) (lf 16175145191) (lf 16175145191)) (lf 3522841))) (node (node (node (lf 2483200005) (lf 3359067) (lf 2483200005) (lf 2483200005)) (node (lf 1035923583015338118) (lf 9297861653864642740240) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 129757137731724) (lf 1004413776705437704) (lf 129757137731724) (lf 129757137731724)) (node (lf 1153054011731837160) (lf 7305712375291212873748) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 1206980094170578948) (lf 105564055560256) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 133603213631667) (lf 119852807651352) (lf 133603213631667) (lf 133603213631667)) (node (lf 51133398278171) (lf 1004396186532397094) (lf 51133398278171) (lf 51133398278171)) (node (lf 16980599027) (lf 134151559610406) (lf 16980599027) (lf 16980599027))) (node (node (lf 1220629) (lf 1080971123422527516) (lf 1220629) (lf 1220629)) (node (lf 12886417590) (lf 85769960816668) (lf 12886417590) (lf 12886417590)) (node (lf 1925283) (lf 1004413779926663224) (lf 1925283) (lf 1925283)) (node (lf 8658067577) (lf 120960238452816) (lf 8658067577) (lf 8658067577))) (node (node (lf 8117288054694580748428) (lf 107215269396544) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1153027620231151776) (lf 100063611977782) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 16040943819) (lf 6936714436824497684488) (lf 16040943819) (lf 16040943819)) (lf 3375401))) (node (node (node (lf 4764852231) (lf 3309923) (lf 4764852231) (lf 4764852231)) (node (lf 1400875) (lf 79172890689552) (lf 1400875) (lf 1400875)) (node (lf 8781650092016033906830) (lf 122604942295052) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16443662547) (lf 9002758795676143108132) (lf 16443662547) (lf 16443662547))) (node (node (lf 5301723147) (lf 927831143100301328) (lf 5301723147) (lf 5301723147)) (node (lf 33538930286629) (lf 105561169854488) (lf 33538930286629) (lf 33538930286629)) (node (lf 68725987057755) (lf 846770194809847850) (lf 68725987057755) (lf 68725987057755)) (node (lf 68727329366077) (lf 101167015591986) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 3691192343) (lf 1080959579020197934) (lf 3691192343) (lf 3691192343)) (node (lf 9224227824150620029098) (lf 95663954772014) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 16443580645) (lf 122609505796164) (lf 16443580645) (lf 16443580645)) (node (lf 3219847) (lf 8117414167024857743410) (lf 3219847) (lf 3219847))) (node (node (lf 1319063) (lf 113262784872526) (lf 1319063) (lf 1319063)) (node (lf 56630687948871) (lf 9298239982621621616704) (lf 56630687948871) (lf 56630687948871)) (node (lf 16175177963) (lf 127552476479496) (lf 16175177963) (lf 16175177963)) (lf 3424565))) (node (node (node (lf 13745036271621) (lf 3482023) (lf 13745036271621) (lf 13745036271621)) (node (lf 12684927117) (lf 79171280355344) (lf 12684927117) (lf 12684927117)) (node (lf 1712273) (lf 1004406080929234964) (lf 1712273) (lf 1712273)) (node (lf 13724918087124272316468) (lf 7305712384087305895972) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 18143082815497) (lf 107214061027352) (lf 18143082815497) (lf 18143082815497)) (node (lf 101717107957911) (lf 783712100559470620) (lf 101717107957911) (lf 101717107957911)) (node (lf 1826911) (lf 1826884) (lf 1826911) (lf 1826911)) (node (lf 9445872513900345131228) (lf 127555697705016) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 3959660571) (lf 119859854393396) (lf 3959660571) (lf 3959660571)) (node (lf 11658900734477227950108) (lf 102262634922036) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 16577798375) (lf 1099000917913403462) (lf 16577798375) (lf 16577798375)) (node (lf 3408145) (lf 1044938474622844988) (lf 3408145) (lf 3408145))) (node (node (lf 2214797329) (lf 131954482479200) (lf 2214797329) (lf 2214797329)) (node (lf 1908873) (lf 9298239996915272777818) (lf 1908873) (lf 1908873)) (node (lf 7584211023) (lf 91268860657676) (lf 7584211023) (lf 7584211023)) (lf 3506497))))))
set_option maxRecDepth 524288 in
private def p28755 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x18fa6f4c26906b9369e6d38b8d068a2b146f58b13218637a40de820b218137a65628deb1626264c0c6818916fe42541b68de91ede3dd404090bca1872b1406590c194be37246f9c0831b9d37ae1bc8f6f1eea391c6dac1452179369e1ce83bb06860bf417b8ac5073a410452f8dc9077e020c0ee820d1626369c6db8de707b237ca6d3cda71b6337ac6d883d91bc9369e1b986df16fe0d7413b82751b6a068c6d350bf847608f40088529045536865da8e571d5e36840278345073a410452f8ac501060efc106815b003a022c6e250bd8cfe0f6c85dd05d111142e609090969b432b141a290b51626263c8208a5f010636847588ebd0dbe3afa6d0c565050608ac0248da0a16f40a43df50b5841a3eaa859c7911111179e2ed85e70a890a8e39d82a303e542c603a858d07dd03b607880ed005942be28087510a2138de71b8f0f03463832856c17f035942ae0fe885b035a1eae40187aaa11b082484650a98d8a0d7a853c5010a294296306860b0a89428e4298893912a224a850c0cb0389427e2c185a2a13b01ac84dc04701150f661e2804102820f6415b90998232201284bc3c50082054482983d8a12b012410e806b1b9200b4105818b018a06f2849c7530bda1c02848c91d010623d2847c753200a421c2a2508d8a021d44288900b0759422e1e785c50a890d861cf83609b930124035808a9b5716b4049852704ca21843e7c7f50f9d36866e48dab03463682010c0190042022a844c01d0115421e2c585870e754216134835e856f086c15b50838d8a0d82802c753200942063aa83bca0ff3cc479d84431e8941f610f858304793eee31a87d19f761f4283dc0d905350d8e1cf8362a0f30e7c3628362a0ef06340e150758e7e19e437450738416032c08a42ab87460aaa838c39d041a0ee2837c21700b208d2836c2a720d7186430a8544a0d30864049826688a7107c229843e96e3373c0808e0496db0c54834906b16da0ce45b8506b863e0c9c5c65069862a2b1455b83211575419e027815aa0cb1d0437450639d66093c79043d7807a0f5a830c39f0cba19841af505f8432026c133475d8aa616b41e28219012600f43ae505d909a203282dc5670d111e464268790a0b30cec33f50578ac61bec3445055878a06947ee900320a7203c3c9c7f50f254146295852d0d9d3e9e2c68fa6a09f1d54382504d8c020e6c06c8298a09703a408a5049871e411e3aa8faaa08b1d141d550438a021d342348512a083083c7d5503f878a0f5e2a983d6a07b024c7f94fb78aa23eda81dc1190f1540e61e6850b07dd046644e87d8822704640f08112a06f0874027822aa06b03ac0884e9b9d3615642aa8f929d373a642a88e9aa06739a41238eb2a06304ec24b42f987320be2803c395200d40be01b83d680e30f3403880f507dd40b617e8fa6a0571fdc814c8af0fa1409e70b82471c4540964289023914a1e92810c6351f76207a35fc6c10d7e151280fc20f01d2045a80ece6f1d6a091c6ec501b8b7e187280cc21f047d3e9e10f8fa6a02f0e741e050158abe168a809c3cd041e045c03880eb07dd40460c084c8a01f180431a445b8a1603d422d500d8d8e124426b500b8ffe215e42c8856863b0e6418e9006a0130e34380500784120eba802c60b0e75071e335813b058d07160e281dd038d3fb62938fed0bad400e16e812102a540062bc806507d11db644f876c9fff18443214ffd85da08a27fdc7530dfd3fe643787b69fef20d445787949feb1b742eb4ff38062040405d4ff1902220121e9c3c507a53fbe2938fed90da227442e4feb842a00ec1144fe98c5216ac2e943db878a0f6a7f3c5ad0ba53f9636f85189fc706a42754fe187ae175c7efc80910df223443747c78dbe1a023b2c765110e1a023aec2670f8e1d7440283da902b205444e88049fbb155c02083da9fb718ec31c873a9fb3048c0a94fd78ab20bc41144fd583fa076c28887ad115e213a7e9c3cb0c9a048c2474fd1820e228c452877e8f1f21dc3c74fcf82c21a340ba86ad1f9b1e7442c88989f9711d47e4c60f0c853f1630882aa8bb30e640af868f05f61ab43f088af111d175636184d68a33176428c85d48c8f3f140ad46418c821c8c3234fc78b56175a7e2c131025e07ca7e1c7d9113a221222dc61b08b53f061d182a88e13142c30d845e8e0f1c1c38f87089f7f142c22d4fbd8e3a18d44568fbb915e21e27dcc89d102920463ae8810902f22743e348139026205a7dbc6df0bad20c63b2883090cf15c41f3475f8ebe219a409c75f10253ed63a08634903b381c1408e10854b0e8c15247698ed220723dec89d0f791f2644687c89f671ab433e4fb182123ebe42a878390fe1e0a7d6c16702ca00b27d5c39d077d3ea606c81068c8b190c2ae86449f4f01d41204fa58a1211d4209845a9eb70e0c10683be97771f9c45788a0875b0e541d64ac982660b1a18ac31517760ccc18d8ac897770c545dd831915bd0c56196831506562b42743c54b0d4619f273dc1e103ce070a1a0c2fd06810b2e1658f5b1f4a3a541668f62859739ec17182cb05be3a1a7d1cfa305c60b7c73c4fa585a20b9c73e4fa19cce0b6c7704f5b9f4239ee7ad82d705da39ea7adce8d05a63d6a7d1ce6505da3c0a7d0ce891eb20b6c7ba4f9f9e2618a47884f9d9dda18a47754f9b86560cb448e43d5878a0f527ccc2090755) (ReplayFast.packedGroup 6 0x21660209002875f0e541d7429987360a62131c21904c5099e10c826684cb0864132441187921042426c2051f51144e280851287c70f1c1f143e9878e0fa217dc39905f508d610b823485370e6c14d440d87921032114c21504510aee10d82ba8573086c15c4845872a3e621d5c39507550ea61ca83a8874f0e541d3480380820f52246c3cb09190f961e383e487cf0f1c1f3448b8796122a264c50309911136283844c898b140c262478990061e22400c80310011fbe40187ee8faf200c3eb479f90061e7a3c3c8030f0d076e42c81da825b216409647a990b21ea2412c85910491fd642c88448f0b21643c2479d90b21e72007c7f5001d1fce3fa87f28f771fd43dd477b8fea1dea3b7c7f50edd1d9e4268766905b21344164779909a1de2419c84d1065219643f887c904721fc411457b912a15ea3efc8950fbd20e644a883890c722944514841914a21023f4c8a50fd11ece45787b28ed722bc3b5483f915e20fa41ac8af1069207e457881e8fcf22bc3f347e1915e1f82430c877110d212e43b884a830f22340c34849911a2122415c88d1055206644688188eeb22343ba4609913e1822414c89f1051149e44e85268eb722743ad482f913a20ba38ec8b70e39217e458871c90bb22d438e47b591661c723d9c8ad0e39182643a86088b6b21ac2da457b90c615ea3d8c8650af5149e42e85268f5f218429347ad90be149a0edc7b303b51e863d881da8f131ed40ed47718f5e076a3b5c7ad03b5061e3d08186825b1e24096409d8ee20272007c76b001d1d9e3b3800e8ec71d8c00747618ec2003a3adc75b001d1e960fe85010a26214445287a502fe06b445186b90dd2213c45787e705ba0d2a7fec2150aa23ff21a7c397069d0d2e1cb834a869b0e5c1a644c78a06131a25ac505096912de28284b68973141425c444f8a0e113a205c3c90815103e1e4840e88130f24204448f8796123a288c5010a21143e280850ea0870824857503b873e42a22eac5090ba940c61ce9080a05b0884845500d873e420a803c58d2059400610390429fbb1d448034fc58b66417a7e1c20f20953e9633590309eb70f147ee4e8f8aaa3faa72dc3c7200136f6284900c95930e8c7e242a787460a9a156c3a3055908ae10e822a88bf142c22f44d38a12134a20fc3cf083d1f0e1118ac888b3142c22c44578a16115a22ec50b08b90c2e1d0830a861f0e84187431187420c421b2c39f06c90d7e1cf835e86bb0e7c1ae4241843e090211ec21f0479090e10f82428587088c16142c784460b1a24bc3d1092d08ee10f823a86130e84184430d87420c323e0c39f1eb50b1611182c48593088c1644271844209c21f7c3cd07dd0eee1ce83ba877b0e741de43b9873a0ee23ccc60f1f49136e28484da89af142426b44d58a12135226cc50909b114561e690b08837159c81b43d9841a41220e3c223038d0f062af8688847f1f047328bb5047e1f0474783c1158a0d0c70b83d901032eb45cf820302c2020403b81750f3621fc3e1825881030bdc72b8db905fa02047318121056e40ec0a943d983ee0bdc5d68b9f0a021d0c27281610a22214c44a879902e2395c17e8e6307b239a21e0c39d0836396c28a820f078114566de8ac488372b141ce83430762430c1c181bb836e06ec0d9813f1326263c24e815702b22eb45cf85010e86080c0b081710f3e200c42d85150a22118426f8ba7086e142480684d708360b243938fad005a3f0c18850c3827e2b1458981f7175a2e7c280874309ca058428890b782e242864299095912a1e62154c23b0482161c1544e8f8f82425270cce790dba39ca3e0c23f1c321f041ce8ac50782083c52f80831d5e37246e747c1847e2b141b38bb5171a0e543a2820107561fec44a87c104fe096403b808314be397623f81129c332b145da83450762043e13f838107162dfc589839702fe07dc5d68b9f0a021d0c27281610a223f5442980d7112a1e640ba80770106043a406c2a501e203a404547d988fa3ffa14bc161173d043e0878a5e847f08fc84a839d07761f6411f84a9212a2b145da8343101a431414b82fd1cad203617b8e5d1c320bf473e8121056e1f6c426880d1d1e3b0e02083da9b8f054c6d8d05307b5369e09190969b43157c2d183bf8a6a1a2211fc7d9131e2ed482d85670a6a196c330865d045640dc008804d00922b1411f839d2082297c1dd83bf01060d0c0ee820d05ee0d845898b7f06e636c211fcac5171a0d1411f8dc71d86020c1bc8a5f16261294850423f931e090411f82f7074242141868b7f03ca077c1b681bd1ede391c7ac83d916251f665da8da11b4e430c84a839d07764254562834305ee0bf43ec90c5052f0e741b98b7f2082297c1df808303ba37a41ae8b5304be0e6c06c8297216e09623ecce951c3239f409082b70fb22274442867ea18f22543e04dbda13a297c0418dbca187430c84a50c5a16a2c4a861cac520824274860ca5f010636e284ac3451cc920ee42c883a8fc722543f14fc380de07ca6d3cda1131e2ed46d3804f0456159484a8b8d068a3f0c8608f751ee61b7427c8f709f87263c027822b0a522c4c8338379023600740998f7504823d6433f82f71f860ada860cf010dbe3c0a84ac98f009e08ac294839d20822b1484e8a5f01060eec1df834303ba083417e815b1626007411f8de916fe0dcc6e84deb8c22)) (q (ReplayFast.packedGroup 6 0x442c06788771ffe0394145860b04e11c3623490a6876b1c4c38683b507221d62389c38b076b2eb438687230e7a2ec41da836716262e3488387ff10ae07f438990a6916f17fc226471396261184234846314be2e5c89080eb1f7e104c88143b596262eb43868755176a13940fe873d17620ed4289884f0e2620fc2e4838121162dfc13f86b9116e10e421f840310ea444245bc47f14be22dc87343b58e1a0ed45d68bb108c211a42318a5f22532e5c075910aa24b0604271911b8d6e1322389c3670e251c36386839117621c3488d8b8d0e9e0d9c5899107175a07ec8929127a22e1ffa892c46108d2297c27b90e0a2432e341b3908ca23b104c26c511b871a1c32881c4e1174d1c365d88367176a1d043868bad22422e3410483ad0ffe209488190ed09ba137c5d3912514be1d0406a911d087e10dc2e4841322354476239911d172e172406d85ff21ee1132892cb8d08fe448e5628345066a3be2881cbb108c211a42318a5f172e03341059102a2430e2c386511f8826116a88ec47f08e6297c88dcb97040e17fc88cd0d50c65445e42b90a68e1b02041128bb1176a1d041b38b130e1a2eb427281fd0a2643b48458b8ca22b104c889c1970d9a1362888c4ed174d443e45488570a211c365898bb106ce1c345c691070ffe215c5da8bad221b1394821510b819e0452386c70d14be44262348bac8f3f1e7c423470d88c2083c067811501d62e5c31bc463175918c631b870d0c61441e0fd91048e27214442a886310ca1bac3898632a20b1d3c1d6510381d6045286dc5c908790206040839121b5440623f8114a1ff1e143ff50fd8ea20eb220cd0a508fa10d431e84190b3e151287dc049045543e605890f7880610f22f8c5f10d0e1bfa87ac1a51c7143ce81281aea1e317ac7e550ef8a26215c3ea50ed8ea20eb4871d00b0a25437606d844ca1b72c4c5d690dd09c22e9c26e90db14be2b1404181fd21d602042fb90e2a1d7118423e847317622e5c3a680db21d3041c3c18855214d43760408b13175a2b1486d8a5f09ee020c0fe90dd21cf118423e847317622e5c80080db211d43964328634a1b7020486d847f21c11a0e85d8682a1c702043618993131e10fc37f843504fe1a1c34284131cde2e5c2318bb1214a190a870c5f721bf033c21f50dd9ce609fc2fb843ea1b713dc040507ba0f60412441c801110543660249082a1af408c3cb50d5a19a429a869c79d0ffd43462ff8634a19f144c866c8571101432e0748269219318447e050c58c363f02861c6070535422e42888632046213c3f3836707022dfc0bf86b9069a06bc375825f01621724145502f820e2e7e8178634875320c44054081958a2e7c5c68bb50e8a02041b3908b066a080410583a914be1fec0419095052f0a5c0ba4b9f871602065898bad176a020456281fd09ca0d9c359c7430d66144442988511072218c374864d0c962e7c0b084b6a1831444858c6eb215f218c42850a9a002423e7d781069faf093c73a4db588fa190212cc47f1f8502065628fd7176a36d45c6874501020d9c4c8898d04020cd41d587fb0ff2431c431908b0416297c041825904ba15cc77986b58a9a0f4c402880b100e149c430875f0d6a19fc2ce85cb0dcd422e5d68367176a1d14100833507561ffc42b87fb212a410c26e84df174e063c5cf816102ea05c4041813f14be03340df507b81b62e5a7ebcdb5171a02041c9834720f51e6630787991fae3efa3e7d05d0f591ebe3e787aea0f741ec5625085809e420e2b0822aa0f70cd4732827f050209cc7facf011d923bcc3ae8e049b6b02045da8ff520f636d2840c7b3109d3ea60c78ba69b6b2c4c80b81f503c2083c5d68a5f158a1d0c27280830a2221543c18db500920ffc1fe8dc9045615941398641054a2ec45a984691f5136d65628b131ba637742528de30aae129c6da8daca0f7083480b506d80ce01a40f9505f82ae00b282ac7670f59412e2ae85a29f6311a47d89000a093076c42e5045820a18cc817c78711053fd60408ff5202e07841078bad14be0fdc1fe8e6f08ca11a45cb8bb12023183c22e50058036022a7facac501023fd480b50038aae42f27fac20f21813f862ae909e810302041a24fd7974e100c35b88749933036c08340818716020245bc083158902061d88313176a020445b8b13176a2eb42728e731cd2129464c4fd59cd232662ab8e7882fb1d0c087c4e50a2102060408bb516260ec41898ac52186043c0be83f707fe0ff470b8e691cd639d4737814507b615c40328805100e20443af8bad07ce118c2ce417d9322263464c8e171b7205140a08169010601641278a5f1cea0fec5d68e69022e1d0c27283db01ae2014457817d0eb53e662f78ffe9bd318441534dab8fde216a11fc13b0cd60b22040c3b106262ed411f8081116f043c56241bb9bc2154c6e94081976a22dc1a18ac50706066c1d8839d062602040dd8e16916f2c4c1b38ac503ee2eb43a184e50a22214443188b50d720e045bf48b58dd2154437548b3843e423a151c3a3054522c610c8daa88a70f3c22948af8a023f52456c3c51fc10aa610f82a8914b0e8c83648a38aa23fd22ecc3270bb1227e1cf8de8913b1b048024895873641ea446c3a32109221e1ca904490ff0f14817487d8082415243bc7570c8521d6281901090cf0f1c433486b807e3f5a18ec7510639) (ReplayFast.packedGroup 6 0x4112084c10914be227c0c94ac586c62dfa44fc0d5175a26340408f0b171a264c4c78ac516a6227c5bf836d176a26342fb84fd087d2b165c68751131a382c8b1808101b245845d88ac50ea617b4321828d0bf21ca412f8705053213748774ac5931a382c8b19161176202047858bb50bde3d0c3718ac4974f1d4c2f68ffe83272c4c0848b8d14be458c4c680811e160de41b58bb516fe3ea4058907b16a609a4768907903ce065c0c98fc1174e17e430886150c362ec420f8b970e9e3ccc06d84051f8a041482288170f0a21b444085d70a9218d283dca5f162604245c68081131a3c2c1bc8bb51f5202c48b191550f0621545d68081131a3c2c1b58b7f06f22ed43a8851309ba13840d38ba71c6617dc0cb85d509461c1a7d4c081131a3c2c5898e0b0352456a084c109041a0f645d680d5176a3ea44c68ac589f23cfa084ca5f162641ec5d89163175a1d5c562909310aa1e0c8ae80b101060422849c98d0102264c4c79153176a17b432086430e52424c2af868521494576040898d1e16382c0d18e330bde1904842828ea0f741ec52f515b89ee3cfa8a3c729115541ee589915b16a62eb48ae915b16a62eb483d84e5176a17dc8a3507b8162458c4c690011e7e2154214878308b641ea8aec081131a3c2c3a68b131c1606a4800884f10aa207c41f886522ba2e5c2ff80db089a18cc20185c90871457622d861b01ea100c20988ab174e2dfc35e8874a2b702045d6874d22c6263406c915d016204148ad87830b9221548009153176a451e3aa9146a2bb3c2c3a68e0b22ba06a48005173906a213c85351418eae41020c5c17f228106260c4818b0059263623f898ca2830dcc8a05171841e411a8b7c18f03851e863c187a0a2db429c8508176a28b1dec439489fa28a07840c6889f04d245140de8133050e013c076516b8c0e1132332c6650e7545a61069166931b11f44c651678eae3eaa8afc607053143ae1069076931b26345da90eb0102264606a9166931b26345d68bb10e9a297c8b1915f21d603544c88b8d041a3ea427c8e0ca1b702c486d498d81622eb45d8874d14be458c8af90eb010226345c68991176a459e27e85f7038a0a3c20d8706a2cb1c8c15549918102264473d914516fe0db48a7d12721f945160c691449323020426e842d21da0a341b6826916fd26360588bb10e9a297c8b1915f21d602044c8898d041a0f647d58bb50e46453c7d48b7f20021ae4427885110aa1f9c41f886310ca13e40e181c51cf605e40c78fc1174e097c26384c9069e196404a91650c661b9431885fb0bfe17f42a5840d0ed21eb28b2cf0f0b921b7c147841b1ea1458e1038baca2bf2d4c5d88a5f21d62eb406a915ea2c302c48afc74d010245748534fa98102137426f8fa903854576300884f10aa40a4432904d0c66097c2e4828ca2b703643009044a2b30de43a283aca2af07e48a9860586e618128aac0d90209454e27287430a2543ae5d68a5f16262b1404181f921d54546134914f1f560eec0ee81e10686227c17e82a4a29f09a438f872306c6079c455514d90aa21943c1884f20520364300914ba01e452644a824f020d440e1bc9102a28f020426e84e10e0a1b0c5d3514584d222ac3948362a28705fc8a0c6b9069944fe1d686eb227b218c3fc513b904a217289cc18f223944de239911ea26b429c899d0a102e903460688159037d44c63dd880ea25f4134896d0290ef944ae13685c6a2473eb4187512181c6113a881c1fb09ca440a883c6cd09b505ee0bd81ac8d2717bc32046058d7205fc1cb84e50e8607f4280884f10a21f9c8118863069a0d2c0d681af0dd61ba445a80930b5a193c09085d310da205c08c852704ca0adc34986050f65440e23490eca1bb17fc86e50ff81b2431e1d690ff020922ae1348fc08f5742540b84419883e10e21dac6eb052f1eac455425d830a1af41a6408184ba431c12e83b50bd61d4c5d68993131e020426e84e1174e1b0c14b85f1083102065d681fd04ba02041b390ed071a2e32040c25d0102431e1c88b12810311841da825d0ea617ac7ff8b531f962e5c0718993131e190c5d686410b42429439485f901020d9c0fe8297218e2e3487e87f720520a6c12284f7068a3bf2863c38d04b90a5e26e86850dfd097612e8297076a11f4881508b830a132212ec367175a0a5c5c6820908c2441c87e87f720521fec86383b5176a03542f786410b22097452f8465172e422c26e84df0876104c5d3508b852e422a888d08d17590976839811301d201dc5a9825d0d66089412f828aa20f2eb414b8bb516261394845c367175a42345c646b381ae03ac14c8607172d097612e833515890a5e1c586b3176a2c4c845829714bd407e1f585448e2701ac80c46b3876a2eb43598a5f08ca2e5c3ab85ef1f951ad67f883e68d67441c1da8757010208941078712852f0ed43ab8081220e2ed45d683671626139414b901f1bba2c4c27281fd0e8626444c68ac50d660fdc1ff85111e563c7c7a688510ae2218c35a501f841e01dc12a8247203e045c7a68eb901ce167c80c429789ca07f43ab820f202e0c4c3a18ac50a22214c427909520520a5c107875700ee091c80f8113022e2d4c21980d7053617e4321510788fa0ed2858d0b10a25422e5d68207076a1d5c04082250e8613948458512a207448c5c650e78b064062389c3810bde))) (q (q (ReplayFast.packedGroup 6 0x36ea3bbc78f0eed490e41987daa4830d4417e82c2a47f123400483e8a47b0bbc0d18fd8a4771b0c26952398202030291bc095017548ce04a9232a46b15c402d83e6a46716ac206488985de1f1c0d188890f223f62834c5ad20d148c617e8240a45f1b14380522d85fa0b1a915c79302a148a60218228a44f0ea41ed522590c2488e15c885924430dcc340521fa4261aa283cc1fb20f148760958659091d486e00582b8a433156c90bc04307b548562d685d6a427200444d52118aa60104456405d842e025c02e800ea41f1d6c3c5520ba41621c42eb520d87b63f7c2e9520ba0ba3d6a904c0230585475e2d685d706e63f123e3c64d0f8d46e6351867e8f3f1e7c0ba4d178b5a228a660c095097a103a64dcc9b1a2e095466091b9185d345e8eb8d16a40f41741e952058aca40da409c813081942fe10f90be9937326c9028cc0a3af33041d083a320f916f614782870b7a09c23d7c5b30f5e3f12434d1d710d1481610f83a1074642fa901c1232403069c0a951ff82c246248fecfcd02e11f4680887d1112947ee3518108a3f314ec34451f7807a0f6c3cc91d8a3eb028c13851f3812602ea8f8c5c5015e09c28f7c5ad0a4d445e2d9840c8fcb445c3f251ed87420e7419e51eb8a0e038c0ed51e9942e0c8450d489f8ab6010c44f51e78ae20f8a8f2c6290ba5478e04d85b3081d478604a8ff2913f227c11450b38e7e176282cc7b701750c8e327812106460adc3ed81190f22221482c815086470c8c1928151216619fa8efc661058947761b58b80a3b7193c34051d9812602fa3dbc7750f6d475e82e83daa3ab2c1c582836d1629474e0d28152a3a315c48e7c05b07d1473632c812b0919472e55f84df158d47260808a14a38f066c1c951c5873e0e8416282c30a5a470e00a822aa383193c33f51bf90c219fa8dec0492377159c11551b987420e8c8dbc06b04754046300863288f711ec80851b586ee221a8d9c3970d721eca863c74f040a431a8d8c221043e0a9a332c6690cc946be35c86ea84d700b4076826aa35b1a14343906aa357038c8b541c990ae1fd428981c90991456e26f86b70e8607f48a9837b22b502a6054809f087145e610380db22f2429a8d4c68d02c21d2410181710f2a42543ce883510a6226425c90a70d5a0f7423085910801469e0cb86cd09ad45763a1915c81cf0394073802ca34b05fc35c834aa34717dc1c48704a3431a5c188519f87163eaa8cec20708ca2dfa8cdc1610d1a12da857c2511ce91bb685786ec876b0dcc1da51999b9e3bfc12a8e64a32f214c42a889310ca1ab438b862ca32b21943d350f383fa060427090f30a21464e193815f0d1e0bea868c59b21a1464626f8aa4a31f0dcc858518d8d6e42c28c5c20302e9462634686a8a30f1d2489ac2032269461610083770e8a0cac1d54bef831a0d8a53dca7b18062a3c2328bee94f729ec234846717d529ee545846314f543f630d80f508b9422e2ab83db217619f280fc20921f93ea635e908a8be30814826874f20521fdc1d745e189ee1b0c2098fa90be2134c21a81e70922178480f84588f47180406c87a30f4e40a43c188652295460e06d81f908ca454c7d7cfaf0209064e3a6820703254606078823705551e863d08104a1d3081c874517f8ac61a228a0c61b228145f635b86eaa1c343840d6517b85b6378a8bcc44d1047208c42a517781aa0e1c83b51758906458e33784aca2c304cc161515d8a22456e85786e8a1631d0c8585155855608dc1a1515187a20f3c26a514181ea0aaa894c01d02b54476209910aa1af43140ba4821a1ae06aa3d5c1610f562082888c789104d44360c881f2a2171c7c39184d92213079c7df50ed852e06ba870c7a90fd90ed60bf86b9076a06ba862d0950ee141ce2a683daa0db100c0588438a06b0e0478547a589ca1e92135c26b1f812ed60f384d897630b1416181391b792e5e1c0915094bf03d4862499381761e663bd880e8c6f203c1ed417b828605ea084c10908c21e645da86370bde035421f498f8bde21da4c6c4df208518de5d8898d14be18dc5cb879904162ed408484610102264c4c780cd206a07140e18047010e062231bc63702112ed627c8798975b011c836802c96a7011c562d06d01151e665d68b53176a1e64562810908c243825c6d09516271fec1d7479989ee2c4c3cc8b8d176a0de426e91109f531b0c88e4ac59f522b1452f505f8bda190a562c109175a11a45d8875315893ea65da8bad16a72c4c3cc8b8d03f645643ff885722191e665d6810908c21e6404091411762083c23191288f332c4c52f8b530f322ed25a9c98d17621d5c5d68ac5821211840408993131e11945cb860f0bd618f42cf85a10d7e13dc3824799931a2ec40fc810908c22b140f08bad08ca1d0c2728b970f3220fc4278510958b26345d8875701023eaa4c6d10902111ace10490ec8213020435981090196082c4c6907303ce06f44c9898f01ce0394089804720bd1ace3598109019e3ea2359cbb50d66079c0ee898d22160422359cb1316a62b143594b5383fa2eb2562c0cf02111ace58986b322a62eb2359c109131a213c42d9029100245645c68fc316a60424107898d0102442c8208f0b0d661c7c1b9825f158943be4328630a1272104428507b8106041a83cc3ad208b06bc3d487fe96ff036c082489fa2620f6a0c9c5ff01b6) (ReplayFast.packedGroup 6 0x346c2a49267093a12a43458ce11ac24a446b18d6d043216b436dc3cb0dba19347f6468ba4ce100c66d803d199a32542d68093007a152427f85090a1622b460683db0db61b543458805101e202440b877b10de41a413291d923e647942e9839709c6139406c862117ce44ec8b54c95992a366a666c03d093a33046c6864d181933061e292691a2d32562d68549115a3034368864920b530362d682190a920f141ed88051012149c43785930ba516d668d85b50a9a35aa2dac5b5007a35aa2dacd1b024a1a6c2da8c911976303420d8d9e981b20146068d930796499c675821907c21424285864d0a4e169420f8023101e1dec02791d91917066c0ad4c0d809e49445ffc52d04550f8628585730ae20f8234dc12524ce1a6c11280b105151ed6407877b23e51da65ff84e118091a6e01d8d1b0a9e1a6c40783db19fd1a6e28481250a1616ec20f8023011a004c01d877b017e066c0ad8c788b6b0f6c6b545b184aa30ca2d7c13302b5143601e8cfe89d3110c42144c186de4882244c4ab1a4d10169418806824b04941f4c4a718f10f866be851519a506862b9857102c7325428a8ca8824f1d6c2448526824b346c2859287024a32140938c830a2a0fdc639824f1849049e6498c8b1902152c01e83db100a3ee404a80b103c607ac0df8405081e16ac64885b10b5e1494291840b183a20441e484430892321c0b1812707d2016c1fe8c24824f152c01e83db100a0f84093875a82c7120c256412782c6152c01e83db1016212c4308c0d09fe142464483d11f4a31ec09381a10d1a19f433f86e105b616d20d0c4b7107a20e43c487b5034214342744405983a152c01e83db1016218440288110792303427f8509097a130464483d11f4a31ec10d864f0ed21a6c34f85270b5e101442e883b198212d425b806307cd33062858be309c22ca260ec50b0ae615c4639881b8a2a320a3b4c64f0cfa19fc36e86e105b632442dacc7f050231c2092cd13250e02c468d849d0ed20f142a6803d024a16d46c08d870c9a0f6c40286bb0a4e085410c8cad19ca09dc21e46bb8a1615cc2b88ccd0a2a35ba2dacd1b0a9a12749404129902a0f6a092c125093a343a092c5231a264a1c3b4803d1a36153405884ff07b620144078811105e1dec40d8c1d198230fc2da848f0016049409486bb0c0635e485e911101f602ea888d111089942f601e81a101fe02e26bcc0b108c210da35dd235247d16d601e854d07b62014408850b0b6a48d46b78515049e33322dac6bb007a15341ed8805105e20444078525078a02c46bc8487217a037c04985b49af335e491fd2891add42f6285848715da003c6b780590a2a33322dac0b10c0610f421b85c908c216d26bcc5230a3648fa576c48707c21d6a40dcd13250e1da401e8d1b0a9a0f6c4028fb9012a16ac2d984bd0816206c6cf8ced04ee32f412a8c4b07ee0ff46bf84431b15206e29192871a261da401e8d1b0a9a0f6c402882f097a122c2d985ab10162184058881b19822bb433e86e104aa30e4616827b18912bb63518509086e11f4576859b17f52bb628491a90b362bb2660c0b11af12bbe23280db21d1206e29192871a261da401e8d1b0a9a0f6c402882f097a123c08d8fb9012a102c0588aef10360fdc1fe8ca9088632ba577d2871a261da4291803d1a3615341ed8805105e12f4245848f02c63ee404a840b100e1d7c4058861101e1dec28d8cc1217a19f42ce86d90a122ff457784e508c60cbc89a928d810602e2660cd1b0d46148c25e848f02364a14058881b1942328c614824f06860bf464a481b83c607ac83381c3050210f23b4c49d0162346c6ae8d6d1ac2152c3268d7925221da42d585b3251a35ac6708277194d1da625e83c91982206c3b488310f5a003424752918a1615cc2b8928f999214546ad528d9a36095461d476387924a140958762a517142c66a85151afd49462849250a5130fc421b4d7987fa10da668c50b0ae615c466885151af118de01e80bf0ef618da2dac44d104a16d27f5c54f1fd54a1e2548c78a50b12f490e52838ebe1672940c03d07b620147dc8cc11a1d49fe09982c8a4fb0ea490e527b8ab648a293cd1d90f3240fa8a1c6a5108f224c3da484380ca15e41f3476390621d8a3f7c7490a22195e85186ac80bb193c3c98557078a0b7442c81210d0219fc0fb81810cae0ae415b84e3098e0dcc0af8843108e1f8c3f78789232601748a1527782c2080c3a190b70a213f3e19d8fcea4eb01b481c47658eca202a939c557212d49c62238150a4df14ec24b526d868e0e4a935c553115949a6438905d07ad499e284850b24cb02bc2e2841ea4c704cc930c6610591111e3c7880b07a9038625884af0892111c82440df81be03843ad525f895a2bc6284924c95d7106c37f4a9d953a497c57584e515e1497e27084e315ed49762ab82e9212d457e071915ea4b74934256525983fa43342895257a0a6053292ac1230c9a4152872d0e5075d494e3a68469200243368668634a1cb43943fe5251826a125a62dc5090236048c0908c6518b619ac24b524f8266419a912c64f02420f6c402880f101604643c99224a49b0f447d2524b8aca43ea924c6cd032e0d8a89fc7450d6e44fa923c5ab248b154c90646578cae1ae415c5191a14614426ddd0a30d512a7654e9191153d36be6d782db05ba36a26d7cdaf05e2)) (q (ReplayFast.packedGroup 6 0xdc43d24d638272358a489c1fd1225345e1038d1699a3138466851398a9a3b0a886c0392479434e01e83da9fd315247f450bd873647aa068c4f901a142be3ab9016a0730dcc8d24fed83f645627e3c1fd22a53ec627a913887af0f141eb486b842a21aa422c751108922b609f88ac88f703ac23d4fa583ba079c08a4f678a9a21fa132c0930b5a099272ac55707b5393e2be857f0e75390e106919e85f31a3c17c444f8a26208c2274e3f831e135a6cdc72f0e5219b48524d998b7e107a6c6c257215d35e66bc82db05b2393a6bcce3f05e23d9a6b7cd6f1eda0bc47214d6f85b60b6472a4d6383d607a46aac665059134ce10081709227138428849119222244c2a24d2b871a45c2309c6130a89345e06c84691f5e4002686c0db08ce17fc2274ced8a124432674c5ff24a52ca65948463166533460c08cd099cb07f40d64cd183fa06ba666c321063e2bd2665c7492311331e42d88011fb933166c3926719d932fe32782b6996b1d2410191732335325617882dd194130ae09181211a6515ae09082d9212d14867e0901885531984344408199fe0aa412b856b0552094c29080810a9a164462981250072048c1ed880f0f2630ac0a6832f02a530ae2528c94855333dc1a28cc319ee30ac15484a5095231e4020854d07b6203c3c985210246020465a8c9f0c7e31648e98d12996b1cd40f891bb002209cc1c68fc120b614d480c4caf84e63f0264acc53034a32d2154c66105fa0b1c162801d055130ae67b8c1d83c61c947d58344903720d444740818102148624d8d0e81034a1c0408d2100820f842a683db100a20bc7dc81230d76148440d84331969206e2158cad097a123c2918409088610c46574521885601042a683db100a20bc66182530b6210cc6838d1319ee4a142908cf08103020435dc5670b2b013411540818b2a12a463c804107c215341ed880f0f26201441781230162330c1e381a10d761294040834305fa18fc65a8ca1250a086c32c8cad0a4e169440d463f85b233c2040c3670b92164439a87250c7e14240a980810b362e945d58c118e9243ca35dc4a918f201042a683db101e1eec3c9872503c63eac60886bb02a61294914883c98230d04661483d996a069c65246bb8d7632841758d2a8d770b6416a8ca48b2b33dc1298257193e15ae8de8c328a431c940f1806b05fa48c419f8535058a3eac154c2fd0e7207c415441638a16058a28fc50b251d0f861f08d0285530d4415443e18a161454661424385d247ea0d0c5910ad615cc2b88d0d07c230ac93a8243094631e40d0851f0a420b6c64a451f8b2215ac2b9857107c230ac93a824309460684663927519d1090e2b9857107c230ac686856b1996147c0d090fb237a14b494582e905de0b7463382430a41147e16c82e50a4233946334517803a0b1a121c73503e2332c6a682fd058e0b1400e83511f82090a1f0c59107c2128c12a81a087c315c42b9851f2516345c94880371a1a145c2b5851b05e20b741ed81a1101221bc29085950d76004411585650ba60f8235dd0392462332a290c50b1989147e2b88573252200dc608856f0a2e147428f852109fe142c2548c1d094a126c1ed8cd1199a2014091882f091a123c25e84bf0d76499c6aa816b02d212e441e878900aa1d6c04b8cbe9aab15cc2b8849b199a1294668851d095230740919291006e145c1ed8805105e123c4078793029a13842cb8af49a2f15c42b9825718cd34362cb8108983701041ed88050232048415b9193212d30462858c1b0a2a3042674cccb19cb01ac9184ccf807e0542662cd2f0a2a3312666c50b199e14546ba4cc784a6319a615c50b187a14546154c678a1634f428a8cc68343142c0d04aeb8946327a4ebc6290b9d206e284850b0ed3029420f44a38ed201348dd88ad192622b45758d1b0a9630743b484a30e6a1c942148433085e32146408c910c7a321c1e485ab0c52319c285821713ae31cc221881a98cf481c3d64aeb8a1219343278c89249a31ea456c4a709451da60928c588db7081c7d845b5843215248f744a38e561c942518c7915d631e425181250b6a22b413f86db08361da2456cc6718da1b7420d8c6e8ed3367c6cd86e31ab11b6e36d86dd0dc231b413f8d568db7319c6cc86df04fe35522dac4a3024a346c39a87250c7e16d234dc32b0d1705c486983aa8b6b142462c8d211a2609fc13a854919f6336c3458d07084a03542da8d0c8d1716b47e3809b10da205c7dc8fc5081e0d2425e8cf115e2343a2dac6290a1b1da45a244a3824a0a0c62c4125824a1a6c251850d0a12142c2dd841f011a109c68d8cff20e6203c3bd8c9f050202fc67d81a91a25128e63c85b50d3604949338d1b0d16325c36d8cb5194e330465e803d0b5a024c2a488ad07b61d74402880f068e20bc3bd9263017e3284271921d094632ca36dd267192e16b42a48ca7007a0f6c404886f08424794657468b824a16d42538d1b24ce1a2c36d8ce1007a33a42a483db101621846668cd3083633b265fcce30a2a32fa669c6dd0cf93336324925119ce106c3268d26981b0d1c3ae46db99fe346c24e86db199a152460686490952365432c875d1a6e0d1c93f4ccd9a3615cc2b88c9589524a2a606c3c50b5a08643e746db8b5a08642a486db078a33046688d8d0c9a1f3e3e783d68db716b410c85491ac24a4436d8d628d17) (ReplayFast.packedGroup 6 0x2a6654c8b20999b1d2c97983ae977f33345df8339159933960c084e119c94bf63a783aea5f71d3c31952f9a0520a6a8d2c74d223118be8d2862ea29f08243a8914ea5ef104c22c40c991064412061c0c3019112d634684b4a5eb2a6410081fb153d4b760678438a5271ae40bf92930dd536ae7e38dab03152efe6668bbe86d70dac1b6837916390dae5a3836b1795474e2b182a881331d2404c47378cf217063a491d319950be639b87350b8209c496e80a703e5074617c81d106954bce90986aaa5e3484c93a52ef8bde4b0a976c221043a0a1a975ca7706f6294a03cc3330d1a058403c4db782c236dc8c452e989c22a1a087c73f021d22be27288ae97772eec0c54b2786de0dc45934bc786f62f1a7acc2eb1ca1391e7238f5905b23a22973c209214d4b961c692e48be717cc2a252e58bee413a8f4c38d0bee13dc82740c18e921a340604a6594ca47a453a8333143547a6195832d144d29960848a5306722852531ca6523d20ce41938a6294cb29d4513831f14c9113e3a1844ea5c74b8c1bb837914594b8e51f837514c14026394872320114b8680b81df061d2bf60e184a703792b5657e87a515a94b7e2408438a21f139488752dd81564b2296dc74b07554b667b482d31d413d767488f5d05b63e0a840c39721014b5e2c283eea5ab11fc96052d38cc20b1a968c0eb08b14b3e3a4874b17b12f5e2708bd6a59b1ca413c836125914b2e199929c953308240fe820315314b262e08270a57f14a495f52c7a58e3e6c0848339120d4b1e4b789c70666242a962c96f138e19e44e54b1f86d20dd41bb8b1e822f077c08b4b2195b607dc590468b82c21a2a961c221043a0a2a960c0cf02254afe295861ca08b07ec1ba904525650286330905a813f028404f81f2a57b129424c8d9a9b87088411189b91b862662957c1df255d2eee5dd91aea10314048408912852f1adc2718181052d4a5633c874925294aee2708181115d2d261938b48907720ec3ff51fd8d1a05848fe86aca57319e431652b789ba12b295ac343202d4ace0fd837507554ac61038465214d4aae29a853b0c394a0e0a3837503ee0eac3fd87ff212a1ea49414297835a0a5c83a48b38e6e1ca439a872f214a22cc11082232555059e186830b02ce406294fc743028e139494f411783da045a957c1ed02294aae9558310a43f0ce48c28679243d4ab60ee8faaa53b1cfc94e501ba03610d294ec1fd253942868508510a55707941b252a98922104c26952a78096056a952c4f903894636337918ca547087c111830aa543428c355529d86f64a7294fc1f70a22214c428909520464a0e9418170a53b139433c9295a52a14422bec57d0b45438681c837302fe4382309c6170c251a2e100814706ea1a2a8cfc22307a219ac2a241858d7a0614263470b85b2227a357c221043e467a355c6af0e161aaa94dc2bf0cd94a6604190aaa52f03dc0f9529590a6214444988630d521c4483a4ff79fee462a949c29703594a4627c843ea51f0f74200510fa21e46ba945c89310c644d2893c339224d44d633c928aa1571d0c89a4fcda3fa1aa2753c749214d3a1639f91b28ddb1d2433c84e51f8e0dec3764e1da156144a6b7cd6f1c3a3a1475341878b363f320bbc177030d1e5e33c873f0f2e1e74431889925171b9c38886a8904305fc410462d8c5a4694357528980da1162742c2dd05e23a12423c6b7108d4a1e7fb8174a32713941bc91ea9f9b118c1018fcca31b04fc25650e38ea2438c42247e58e921f92410c147104112e634684b88fcb080c3f24e2182be05c270ecd6f1c4135e66bc8e1c904307dc41081708fcb1f948c940c981923eb2862c68f064e1ab27e6c74d231a429a7bcd0c502e136de7e681749b5f1b8c36f8f7886a71d240ba8fcd0d51072e09c835282ef08946d78db705b2379a0b9c177039605ca941c1d103592f06178889e8f4b1d0c3d24b958a2a01c41524b6f972a29742328baa949f13e421e4a1796de293c50a831b142d293e1938333149d2dbe53281090632289a567cacf02122dbc1938ac2959f2f04199831b159d2f065e0831915f13a7619d8adc9cff426465f4e1d9d3a387416e8e7ea50313cc37f52298da21a026e1c19706c936ee03a9018979f01cc914444d8a2a10020c3cdaf1b8505265e7846517b1026633c8dbb214d01e633c873f01b6141c0ff86a91132223c3ce882503b646cc3d9817102ea113408f80990d6e051c0a48079030e1d821a9c353059149d639f86790d5149a6252843ea4c71a3c0af9048a4a301ac0348310a47f1d2410190a69cb30b7472c523d8cf207dc0a391fea4733f7c81f522986060902910c03724d537060198dc0a40f037c44251278402449a8fdc5ad24d542de85b90a6a3df02f43cc83d2a3d7410c8058844a24f1d448938844a3cb083c80b50818d7a4202060c657214d02f606080030179474e85190a6a373211c35651a5912621ea8cfc0e90549463642a88650c5945e62b888b0a2e7058489a42b98c9e048415c51718b5649aa8b6c153001602fa3d7c121197d145e17e851724611d8e10d876287930f243d7432385d20c8a135d1b104d54556101916c81e303c48aa44538b7e114a8b5c54b2371334e2a88cd28f8f0bbc3e348898aa222228acc0312471454e26f918ca27711948bc47d18c021f420c9c467032543fe10290fe8f4b)))) (q (q (q (ReplayFast.packedGroup 6 0x48ea001c2630006074c282850108c227a44f38bf709de442c2f0400383a602740018d250a0e140c282850108c227a45f98be313ce2fd433b81d90e52184c24881d709b6079c22c41d98a0a14044f3850717c6140c5f989e903a602740018d2508c23efc22b81e707d6075c25081d9092213642dc85448943027469283f507ee075c6b28c691889102636386cb0a890ea6075845c83af0fdc1fa8c451aca363c01b8557075104a63a98642813b349404e8cfd0a96075a04ecd25013a152c6b4846107a6201441793651b22098c24c81d8813b04a467e842b1a0a027469241299a4a152c67e83d3100a20448f38d011a4a315c2a5936302020fdc618409d8a960274141827d02520f6c4028fb908123362094c043193902762a58c57007a04a404e441185da227a204c5070a06026c2d98410801f0ba48b5400399fa349400780030811075e9b081d68813118413181d9886a104c09641d78a0e14049ad40038a8e141c28183d3100a203c7dc87bb03ae0274205800301360ea40ec886b24f63134176828504fa337a131c5030a0a14045f941d98aca32720ebcd0503a7140c2828501025a104c5f9412d8a0e14142808be2801f003c69285470a0e140409681d3007a0ea41ed8807105211ac31481d90aca126465841d39a4a151c0e993651062202c1e941d3801e04b40e984331a4a003c283850103ae3d6c403882908d618a40ecc4991b21075e2a385070a020f4c403882908d618a46c8849d191d074e2a385070a0231442b28c6b0c524d84235412d801e16441128569025a10cc62b412d8a8e010c1ed88051f7202742138d04813b141c281935c801f349463b8d190aba1584646880f09ce1eec0078c47184e010c9af8c41094221ac611400f900e20a44028fb90a0e140468f840908da11ac080800f18a210a4655400f80f6203c3dd886b100a00dc4058861101e15ec12882470f76003c16d927a801f1f4c0ec871b05361fac28288110a0e0f943dd8ffd042a3ee420485470752205c1e2871503a6075c1a5870f025a003c04e85ad04c51c3e38d871911321ec4387457b91261414408850707ca00dc3dd871b0e320944123857b0e1d3136631849d18991c3e10a8547078a49ec65b85270b961c643878fb2996f148c33a926a991b151c43f8c47184e010c81f44e79016212c68f84e71a2131a628385030996360c43f88051f7210242058d9d012a10cc6344c779a4a346464685470a0e141465b805300da0f4c402880b102220bc42583e526ca139c6b98d77094231da65bd367213631de2b08c9d2432203c3dd886b18ed32369b38cb72432201440787bb102232342ae8cb9213621ac6474cb98a0e1414029806d07ca35ea646ccb72432203c3dd886b191a151c02183a9093a363a65bccb91b3a159465b536781f2151c9b143a987b60ea49b2c5030a0a19342454cb98aba158465c53638a0e1404236936190560f4a273c5030a02139a9afc5030a0a19349af903e89cf1b74273535f8752122a204c5070a0616ac20451e78a0e14148f3535d812a102a9adc62908d54d6609a802ca3a320448e853578cb20ada99ec4fd26794d563aa83baa6a716ac20753518e9a144a2e8c6df0aa217429a7d0fb0a521c4a9a6c46908ce2e4a871c20921c53f3e0ff80831f9d4d2e33282c48ccf020c0bb46638cce198c39d534988e220ae4158808a553197432d873aa1871b1c95445f381c6430a2f1c5e30be54d1e2ff84670c654d1634686ac8973058425c470d8e9a1c32994c74708d21c3442988551126219435287170c691c36103870ca0f30ce47ee484986f241e2275cf5b109213aa747d3291d1e094c1268e568b7716ec20f45898b121cea8d8cefd1e021b7478140eda36200b4076806b05550ab610f82aca20b08148825343879e10f21d6c20507594d061028ccca67f18043d9533d872217dc383533b8b3e168435f533989ee1c1a99bc0d503893e7e7cf8f0aa66b1ca438f864282ab020468d414f82aa00140a753338aba14cc2d152598e9a4962998c1a5035238aa87ad0f51c1d4b3e14f930697f72fec60284e316791f1e2a887c6911300e44444ea58ab63a925dbc5c9176d44c63a392cea243181c8904dbb8b1a36ea093c3cb024d038628380e0a223141c8884aed878e2bb22f0c4730bc13a3e75d82451ce937ee7808ef31c0a39942a98dfb22623a3a6fdc3db243200f46fd532f8e9214422e7c5cf265b3f7c1e9532b807a1ed63da83daa6533bfc73282491d5d4c9e737889f1e354c1e03593069093212440446838aae010434153259c1e09246ff5321a6423c42991ce6f1e82092475a53219cce0924758531f8ef621cc28c531d866e2bd22c3c5870479433e3a690cf0c654c6e6e78eff049e3aba98cc5610af94c5e1328ed8a62b3d4c97dcde104aa39da882d10511064bea88bc09b222d1a0e34183daa0ab019482a5313844208741445311824649ca987c2511b894c3643087caa61715647ab4ea58aa6153475253098a9e15542ad8f8ea60f161c80c4fd59faa15642ad8f24a60718a46f04fd79fae377c9818db89faf4c1c7eb8e56a60f09541238ebaa60b377c1298db8a60709541248dc4a603193434052ff902a103297aceaf1b9e091c7324acb9e42227c73a432186422b2a979c041200536ce01f8db2976f154c74d4a99a5ea2a62590c327176d) (ReplayFast.packedGroup 6 0x1d5c72188f511920cec472802111da233446a84b3828e46a20c9c8f511e2166c47a88f1220e2384476846311922394101833b018101e6485819307b201e20c3c18714061d3450441878e8e1d244ff409981aa0a3a03cc4d51ec60c4c883838b1c862e5c39e90cd079e035421b8d0d087a07142e4813f07fa12cc03c8a0d13c6281c507891f0bfe061a03cc3c30c66026446089d5134a280c48c89e90bfe0e5c03c4099840e446438b85ff0132277a319c9f313523fdc4ff44b393060424483897b067646a21c7c20d071e40c20c9c90b096618cc8838d0d032607e405887a7133e48ec06d87d916fe04143c087831126215479a866f0e1a24644f48a0306761d1c8c44f358e1a281c2fb838d0e0d2dfe4ff84e113e5267e48584b3016200640c986330f4e441c686852f1e7e10c4010822b079e377479a8f1f1e9e39cc01a91708f4f441c6868b9723f21e9a319d2db04f218ca3ecc7570bde1f623d3c1f90f4e2c5c4d29183133d1e9e0fc87a720461e0c4288fc716fe2752686c3cf08c210d42f789db13fe119c4ea49db88ca11a44ed4193a20e24c425983cf032610d423e80b1126224fc49d89d1a21646720c9c0b10b9217bc49f8193127512ce1e79343086e12cc883893108c217242f7893f0bfe24ec10391a489670f3c21b847d03f248bc1e7843708c24d0c2e49107172e3ecc13d863325fe27442594633879e0f448a884d303ce1ca47e044b383f2275450389a50a0e036c2ff8741072e05fc319888110f220940ed91b31a1a12cc4f44fb3a5b63eca4e8d28b133e278c4e8837322a53ece0fc852f003208ac143825f1f654bfe506898b13521e944ff52db879e0f448a884d303ba4a5e38f8faa9f674a5c7d9928b141a262c3d289a8a51717fc9454fb3933e278c1b98fb2a52f281c4c191f906f63c3a945d0cf09ca13844fc52878e8e166c7e74e8b9d463a0c1688e8aa477275427089d0a45f17dc9a1521b9dd23d4416d8e72a4270f3c1e8923aa3f717fc8d2500d8eaa0e14956900c9fef081c7fb51f9a3f2138c27289f0a3f324ec26f8936a3cf13e44964ba789ee272a4dbc68d136d242e48583cf174e17bc8eec47d086945ae86689ba974f242c2f784f909ba441c4d988dd121626fc2328207125a47747ff8ba70e7a272c2898851204645aa8eec47d121545ae27283cf07a245ac21c51d589ee10d28b5c0b1162e266c0e989bb12de0dec668515d86e646ba89ec09d1375242e46e890b1386441c4d9846701b626fc103810722171e0c42a870c813b0f3c1e8809ca20f186c883510993361adc0e989baa20f0f341e780f508bd242e46e80831215440606a843ca1db183c22b50cd831e454223ac47508ad430e8ce912d22bd1c2607a8708a163498411f81390ba92eee1bc8718963f1c6458f91dc90570dcc5dd446f905611ba70ec1fd09c2387284dc4e503fa42c2056c0ad083d16de2db85b90e7541560af83272315027e04f9296a09f0af41a14e3f9c7e3eaa7fec4f9086d3fde1b891529f7717d42f285449f671d0c2728bba9f2f14ac8fc4ea583c21c8c7e04e9988b636ea74bd3091d4a3a642a48e969ec70e2c8384b5788d21e9218cc31916ad2f161bd8bc49d4f1d549174e9d836e4a9a725c3ef0a66107a722d32d0a31229629d88a49c7f07841554dc7852236ea1a4c5ed0511099e1a4921b04cd36c66dd8a5f0a2936760208dc69b2311945714d8f82c24a1c25c4d83867605847fb84b89af71b7c8fd4d77819a44026b9c1fd09c2144a6b4c2071d4d35966d8814e9a4b3bbc16c8e3c914b09b44524d1f848241f40378fc09a23344416c82eb1ec5344672582d31c8934167dd904c962f05fc1b981ae8e33475458f8b27162d08ce08c82170c9e0484293875b046632fa26ac20d0e3106460c8849309a934067648edf06923bc267ec04726b1337e1cc815f0f111b9633b85cd0dc9336634a8345061d13262899093099132e63ab83ba996f1b148274cb1871a4d52655c2dd1cf107461b881d0993b09141238dce991f4c3c7574c8d8c021d343868469219931de299853b0592059a635c12b26ad31a63979307061d318e3cc80b898af10dc2dd843e8f6f154c2a685571f2d02de01d82290f6e02da628c3371d393136299852b0b4521062218840988f14e429885a2855b08841564c458072068c05f4c41804630c6009815a984f08041028a228bc7178c3804c23a66237dc0d38e0697eb118421f4bb58432024c3ad4887849e05523bbc77702a121ae10b90549093264c43f4841a5fe486241bd0d321764c02418c745065a221c3fd928b0ff11f86326848e8563064409e41d186360ac434786b903a2223c93a41d18fc21f9c0e847d389ca07f48ae47b183be405a38dc841106d0e8e1d186190e75000e001812c89cf02c44244195832a139a38cc38b22cd1c5687686e8883b083c1dc41d98dd244f496d40038e2a140428289e713d2140c5f9800308c207648618413086a158c30991090839076628185010a0a2fcc20985030a0214145f9846107d6076220ec4090a8a107426c47158a0a140428184ed17e51c3e20984348cbf197432f8e3e8d97065c36683608d8f484c353457b90da3f9a250c3cf0941139e0c8802c894310542a242638d86136a0ecc45708b21ca45da41d7819a10da0e9c197220d000e28385050a02000c5f1409d89de)) (q (ReplayFast.packedGroup 6 0x267c4704677862619e419989191ec623ec1bd87d30d721adc3c0460383a6180c7cd802111fe0ccc4b1460383a6150429786890c0624744b180210e8a2632338c4f113ea280c26f91ea8c07074c2a0852f0d121cfc33c860306ee19c43469189243e226c4008845123119c62a0852f0a7a14dc48881d986ee19e439f83cf243e270c1008711126620c40ec85c909ba4402301c6790e7e0f4401088ff12ba255c10192cb23fe248c09f88f883a7042439f88dd120e19c401081b51292260c301831312f6058439b81d312fe4aec7b189268c07241c33b81090e7e22e446e8983040625ec0b0873703a625fc26f92bb0a22214c42b90951072224c30141d391ba0f3c1e881d309e225ac493817f115d19de1e783d10d721adc4b581d312fd19c608483391306331c4e346038a021cfc1e1868d02c2332c93b919b268a21748c586770ce2180a4e3d04309be464c4bf84f1124d26368c287ff10ae270c4a084f1140626344fa49c3805600641e8819b2506056c95b49bf82c234ca4ddc5410a5e14f429b868d122126de4d9891d0662241a4d9c32f06760422498c657126126a627684ac89e313c486649a58d1a27a24d0c7410e7e2822478c0db01b223c23c0c3cf07a21e024cfc3732159180e019856d02463f643c58811105e149c2468603246a12e247cc4f90959038e1cd876b01b2038c47c499b82c227b24b7cccb13d924ce346893292a347fc4f2492d87b206d247cc8f901d2278a487c457121d0e561ca839b00422572485c28f05160e0413849098e9e18d2478c9d5220e2572474c4f909ee2512470c9ab03a627d20d6c1fb030206b246ec395073600844a448d98086156c9139284902b110c8698815246523060c6835c914f036c39b8975220e25223eccbbb163d1e9e3a192ba8e6f036407188d501d225d227ec469229911d68e8880484b3154c2e98fdf10fd082e12c89f083af1c9c38041b5937e11d40eb89cb079e03a44d9847f0416009c49681fd0369009e04e802709fa033462b420b83ae272c013847501d202744dd847f137e1374270820b18ad06d60da91d481d30f341e780e888eb26fc0eb89cb0f4e484c4dd87370162008423a89c312a2237468b84e101aa24b23d3c737016211d44e188dd0042254426e8d17137d1cde4df873711ba1e9c103802112a211d44e18601268617248d2473783ae2e9a23ac1d71396098e2f583cf09ee477212cc3cf07a2098a0ebc1d70e6e26fc12c892d09ba137c8b541d783ae17244df83cf08c21e9c46e847508711e9e230846908ca270c32b89b28e6f096449684f903ae17244df8743004225449a180b108ea237406c8477840e3ebc289447584b2082e066892c83af26fc12c892d08ea00844a8839b0416075c23b90cd1376137c39b89b7138d1cde3a1850110ba215c28741d783ae270c4df8259125a0f3c23086571366119446e80cd1ff9195e1e683cf21d9075e0eb847784b2479a0ebc9bf04b224b486689bb09be11dc12c892d08fe0f3c0eb44778042254430088dd040e11a4867425984b226fa23ac3cf07a21ae488442598416271c39f89b7004225441cd83cf07a214040fe84e50a22213c42b885d23664422105c02112a20f341e785f90c02181c4e18475136503a623b92d08043008410580e912dd064e067828681d300841059107136609644df80e908c6432c4e140e9804203a40c9820b125a0f441e7825903a626ec4e589bf258a456a12cc02101d2064c105899b139624b488389b3079e26fc3d2846108c6270c2f792dc8417033c12c4193804234ac89e80e9125a26fc27081fd0326441c4d981b58b9217ac4e185ff08c6433a0c9c021079e13dc23f843481d3008410580e91aed05de0ff907a80f31d1c0c9402182ee242c01080788327036c23385ff0b3640ba010c193004206d447d86571ec5199e18282408caf441c48384d51232081c4ed83130a8214bc29e85371222247c39b891c836b00841ec88fa804300840da83d9128106d6010819303fe13741ec892712660ccc0b0808302ea4254429932f127500860c991070042265c4ba897b02120584041833b130611948554021972e064c0ff8021135e26844d5867902c21a34041832f06a62692010c5410a5e00ac5cb82c90d1200641158021036a2504507909107160dc46f78de505b636fa0dac5410a5e00ac5cb82c903261a2432b89450cce08341c581b9036a2bf232bc33309ba0dc435c873f0cf241d445388930cae4624499465787163c520bbc90b00f2064c32b8b970f4e1504883852f00421a24041852f003208ac0cd802b02b6150416481f902ee25d44b5897b0212141c06d839702fe058419d90d68ccf15042978019132e008411586890ccd1e9e5cb891f03361504015852f00320b240ad89070456247434486791a4a39e23c0c91503a6242232bc4f700f118ce0b089e8832723b426e8193119a07f431988f10eae2e5c46c86570f021e9c6f585910fb223e4658831311ca030447a47d98eae1e045cb88d90f4a23523d3c1fd0b9217b48c788f88f0311847cc46338c6623d232bc3cf07a21ac435c86bd11f223a43aa838d255a136a319c4dd0326233488388e108c617fc2cd92588327137447a88d511ca1a343a4910711c20cc40c988f108c6166c32b850e83270cc41ec916911f20d9c4648203252901e648580790326) (ReplayFast.packedGroup 6 0xd220dac1b512ca0f661c6830b843a08842fb8288836b251c185894b036a25340e8896086170f64185896109f6259439f84c3036a253435c89470626255434688fd24ea224443186e70b920584989838b25862484058882089f723f44aa830b12c21a34189816109860e340c988cf03fe020c1a9895a8617088c10f830b06121c843d843d9836a25344a3836f06e20f644b24193843a08840c9416f83fe020c0b744c3928e130c14b89648987130c1ecc3d91241130e4a388fd033600a410e8017028e056c70b822305b6389a1afc2e71d1507661ae81dd252e0d7a0dac2230442076449085430a62251c0da903b06ba25940ee81e703d60dec26184fb0d1213f6111821d1a223a5227dc39d002e191a278cec51d2a091c6f744c3928e0a5e33c8960836b251c111822103b224840cb895906ce0e144b288fd03ee051c14b8960832f065c0da44bf828e251a1e8c59b07a1043e0fe810e864701042ab832287a3082423185ff02f10f3e9a2881b09710f362ad854d1ce90f0e7598f21049239a21c7c041071d0e5675e82491ced0e3e92b83da87073e8478a43778af221aa131c5ad244108066118e3683a70dcc5c741cf83fa07ec0fc8a70836b088c11086cd06c9061e0fd81f911b505e63a790e480571d4401541718bde0a220a2c0db08ca423c95840e9993a323a071cfb9222d03368968894813b1d0c28840198032280c071809d04c6061a04ec0e309ee03340da8019013a27d41e791e90bee1b1421e89ab016203544a0810906de43ca066c019019a23d4501875101d2277c0a292b081d300645018751123a033447a81ff028a429c386846101d1051600c8a03074a216c40092c71fb903a632b8a08819b006450180cd01c634ac0da875125ce216c40081d31fb9033600c80e3079a0f3c23092d113be118c0bc8a088057331c9734021840642da00cc0210032038c2a0852f0a7a14dc488802b019a27ac101874908c248fc42a878310ca11841e784f708fe11cc47289cd01b6041486d9346819b0f3c27b85f7086900ae13180e2804327a400cc0210032241a013c749122500660b080270042038c04e88dd124e00644bf88d513061d2445392ba8033008401380190056056c493868d02c207dc0b88983196a1d2445c88dd01c61b441e180e912ea074c0e780cd0b8203040a2814109de19342a5897f0d02481c95d41d386264b1c3aa91e482e3038c4c18461079a0f3c0b888d525a225d423181d282e311841bb40278042038c483820102e211844c1802711aa0dde23481d382f2262a013c461079a0f3c968802682e3038c27d8983019b05841e88749040617048c690b68043038c010817103a6246410080cd06ee24b2066c3cf08c205e421b891b019a11a4464437784121704337933c84030c4c1c792c683a700840718171005600641e8815b11f612b43378919242624543a4891310a6224c4db8cca82e313dc071402182c20ccc34680e3004206d43a582010d16074c0b88b1284170fec321417186664254449817105de1aa20e9c2010e960ccc1e883ab0d361fec3ff813f1126215c354866f095a137427d90431275008607183d90041073e1e8874904063f340b8866f212a12b442984dd265d05e61e785eb23a9008600c802b02b6038c69581cf02f2051c466893b028e008465a846108d21194498893e80430e940108147124603641cd8161066614141e881d3095a484c33789371996226442b81db097e4cba0e9c1470da223a20bccd2b039e0064015815b02c20ccc28283d102e242543ce8853113205e49978ccb09ba458a0bccd2b039e24ec1ca88ed11e23de40bc81810415073e0fb81ff1199038e0e78a070a8214bc34481cf141e0ddc0e984dd132e247c4f6850507060e94010896707360ccc4cd874904061444429884f212a20e407181712336051c4a284f1071608344fc916709864cfc50641d3932e247c1d28021005600641e884ad027e056c1c5820d22ce13c44fc8333133613f43ca81d302e113f64b38a0d0c021d1c281838307361ecc35e9177135d0e0e34689ec86ef073c4cb8a0f123e0ccc4cd85410a5e1a241e881b50e9608041bb84ad027e2e34699437784020ccc4cd84dd140e47ac9978853212a224c0b882ef12dd07661c188c083a7080c50341cf8c06074c33b81cf123a24644dd92751132215c447873f07360f341e78501253a23ec27889150d6e137c3d9850f0bf2181c230890e839f074c33b86030a8214bc34483cd07a21c440ec81b506ee1cfc33c81cf040613f427884f9095a04fc4a891ff09be14447ca8f8d10a6425444981730d5611d623a8f6689fb1cfc015801907a2056c49984ad24ea13748c841cf8e2224ec0e986030e2207640da83770e7e19dc1cd84f10c66180427e81cf134a27c442392748c6708341c5916713fd13f60ec81b503a6180c38883770cf21cfc33b85410a5e1a2427c83d1095a04fc4d286331f990dde4a0820d0716459c4d08a09140613c44fa820309be14441bb83711356063427e8afd019623d21bbc4f113ea137c288885110c61adc1e786eb0b92035452741d98e22074c33b85410a5e1a241bb81d90ce22502388c5410a5e1a240e9867706f64a7c50180190056066c0ad81470cf238f233bc3cf07a20c4c9638677123a3d8c50189410e86080c1bd84e5028e1444428902319ca))) (q (q (ReplayFast.packedGroup 6 0x43fa0c9c14507b205c41b389d3127205fc15989bd11221a6c0c9489181ea07e44f387ff217a058448b42b391860d24502898111220aca45dc213132a22ec8ab45058692141240cc147010636b20a2c17107160f640b88367028a23ac283d14f11b505160b881451032141c1c88a04903305c41c889c8828b03d406c83ad040e1d0c28389b10c0e26d48538145109e4be4125824f018227121d6c17106ce03d410e821f137a1d141d687ff0f0a213403b847d203912fe2f784be87b30f6449e817110320e2c4e0481993fa141e0b88367229d0f6607a88ef13fa27640b883670a0e282c1ec89c10ea2407c35990ff0ffe137405888250bee43dc8d5450782e20d9c27286b313820e044c387a5134d0ace0bf81f90a0e03d406c817106ce0e6c10981050f421df43bf90290fce207c811915f0be640e48d58b170356098403082b309c6052c3b0c7611032478a448c0b125dd0cae07a86070a0e24940fc899502e20d9c1cd839312da0d1c0cb87451fda25f43ff87f70ff21adc271913f0fea209481487b310c61ba42a891252242457c2bb864b07910c2e195830a837f22440df48e1845a421c2c1815491bb03cc01645e1a23a1782264c18103fa132235fc469040e42a22f3c1710552198435f87530bce1c12000c0010012054238dc123091d162635b84df0f66213c04e45858ace470c93044c58b0a162225ac4b50e36131224ac4950cc204f246ac32d25e246d200cc0191f75229600c88a4919f006467e45e38032178a204c0190811065600c819481db0064076418980320622466c0192245232600c933a8187006406146138032184a459c0191165230600c92bc917300646cd48af803246b2135c01904d5039e00c80e6914f006483545e180321782448c0191759179e00c85e690eb006485246bf80321afa422c0191f5900b600c802c8a8b00642a2422f89f245da0dbc6dd0a3102de261821d043e3f5c0b88029003e088400b822f016e39d47308e171cf2152c045815b01f2066c0db8df9012639a401e8c6307b502de261821d043e3f5c0b882230052007c00b8891108a21d41248eeb1eaa022c0ad82db0ab203e40cd81b7016e383a422c8910986087410f8fd702e2088c014801f002e3aec7568e231d7e153c16d808b02b603e40cd81b71bfe02de04980b6845f087410f80f5108a229c1178e57113e3aca453c21d108a130c11188b9114e39d47318e79115e39a245cc223043e3aec7568ebf1d6622be3d790992271229e4228249113e3c82422c13f0986088c10e88451ade092444bccab1cc5130e10e821f09863a3a448c21f04423b541248eaa8987087410f8fd70986007c00b808b1a560d1243ace17049238e2423c17109fa0e4449448458446087410f88311cbe0b6476048318446087410f82f11cb113ae0d284ea8d631ac421c482189ae315a375c1fd0dd50f4619b83d09037180448448158aa620523ecc3a50fb1203636192808147028c96647fb8eae3ffa3e9c209184d1ec610292fc8f3b000c685405d8a0601723c0c39924c51cde39f91348e230dcc94946eb8e86443a373c37b253d0f2610c83c886d30da459346cd94be2e52358c43f09ea107a074c0e91cae39941258db88d53407c815829a8d371d2c500468b933205fc495467789c221d2338c5911f9d195e4de88db08ca26c2301c65709ca180a32bc93509be24e2301c4e313dd14f635886b70d72370a0c9d01f075a23aa0b8c1930c0614f40b88c468c6708348b74603803e005c045435382c21d0c19d868d06a6462c37090a08a83020c48b43ab848e37420b8c21d044205c21c3c0b1075506d62cd863481eb03d40da8387188e0ff429ec21d043e3f5a29bc74d0bfe2e7c8ce450591ee1e9446844bf81aa4b0a1c3c21f044237a207ac1b5043e08846f481b501ea1abc25f8505070e23bc23289d88a0b087c10e8c47264512fe0da86af043a087c110801713fa0e1c406901c870f06d407a838706170c2c4754387836a03d4195c46908ce274a185c46311bd0ab627286b2852f43bc44b4179866e166c0bc40f581ea186c15641b5843a088414b81b502e105ce0a3808302e506d61c38965128e0cac1858921052e1d4c2f78367036a253c0fd92c31f9602c40678953119e0e9c3ff8785233a256a1c3c30b0da20e1a1d5c5c925850e1e4b28921036a251c1c9853d032e2562185c30b09ba0a5c06a85ef08fa10fa185c387129a14141b3839112ca251c35c84bf0ff2218c29b429786160a5c1d5933d124114be7c38e9305b63d7a1d5c9470756051c47e44fd844608841c4903a8757251c4aa81b5129e0dd40fd895f0e9e0cac1d587fb212a26fc47e4297861606d44a78965052e24841bc8947097e1ffc3fb87a90fce14f44ac8197129a0e4c81c852f027e0b7427e453d836a253c25f87f910c60de427186b70a6f41d44b0452f836a253c1bc81fb02fe06ac05892ec865706d44a7832b11f90a5e06a852f0ff2218c4b28947070e253435c81b5129e0db44af874f2586172414b86e68a5f259425f89468a0b0354976430b8616130e2a185310d1112fe0da894f230a23f21c3c22304420e1c460430b89860c2c490894712b612fc47e44fb81624b0a185c3910615130e0da894f044608841b3903b129a0da44a344bf836a253c19584bf108a1fec84a89bf12a90d261c6821d0442) (ReplayFast.packedGroup 6 0xcfc26e87350e4a142428584a9093a19ec09283fb0c8610d421f8c4d0ed1049619f86570952127433d813f0a1614543928401115a049474b8577009610942d88cb3068212f22d8c6570b62346a1a0c2fd22c20d043e085ae8aef346c61082550aed19ee09f850b0a2a19ec20081250862316233dc21f0e561cc42c1904b065619b4338c2fd068512f665384bd194249f41e94657867e0ff40358607008a033c045460789ba07c40f185090a16315c00981150115180e0208d648be730ac900454189ba31c46538cb3107a048c223c041088e054a227c10110910cfe2a0833f07fe330c64f8247186510ee284843b249a113c64445eb8ab20b6c8ed45438c9a193c2a18cb28bd3142469a924d1b25177634085231f6d15de26e8cbd194e314c092813f10fa12b42a1caf11941150619f8cc30a0a346a29fc023092d14f6140843e8a7328fc51b84df1471141e26e872b0e4a02842fb8704867f137439581ef0e4a1cc428385390ace08ac00a833f062202848d192608a731cc40f78531115a14e41888507067d14e626e925e8a0f141c298c56109ba1424285822b002601341fd8c568a0f137439581ef0e6214244568343062249348f480a1095914161248c9e8a03093c61944fd8496055227dc3fb087d139e104868d11a913269268d0e897b32b425e8cb28987058401044bf84060ccc2e0444f9b2a0bc4659443b8876324c63882db18f510ee64a8d3705b232f21ecc1a71aa50eb602c805b07c10e9e2d88c9e870f00945d7435f8c9a193c6b08af11a590d263a9905e865717742f485448617004c8024267808a2b120c9c64f0aa21b7c2d68681110a205c08c826682f704cc74e4145824612320a1c5570dba1d9481f40b38abe0aa2012cb0f09c62e8a001c025000626540a1801f043a087c00b89790212022c481873f0ce23f5a001c025000623440598145130d02ce0b8838d12da02cc2348980828b1d4c8784143804a2342014c7fd10ca1d04300846902f618d2012c025003e005c0458145032605c41118029043a005c1258247028639e4731834505ba385c1c5815a84c33b9c7a282db1cdd08166fc8e0305b6384a0cbcf2505b63b8a0c9c223043a087c102414584460874159414384460874094cf031cca0b6c76f4061816243fa012c0610006183c23c8024820b081c0824061988e130a012c1710a8614c482b81290d11000e2a1853100c209840018143028a195c0cb80610006064c232801f004a245c111821d002e022c04182b39b7245ec6e642059d5a395c16d8ebe832700940a18192832f0d243444193921a00a400b819302b624bc0a3821f1c46087470b801f0a7238b490c88051022210c1f78e2e8327066c0c941879db2398416d8ec68287000c1308061028605164ec846513f9050e25f8003074a0094030846102e20d9c0a185ef028a119480f87ff0f520ca496186410162164466889dd139e065c1c987530d8613cc37f866f2681051600185ef01ea081401280d902e20d9c19492c3074e02c43ff87850a82040a0a1c00300c224bc2328938804b000c030897308ca2602001c8d1004a0acc47b80f511be181c030800302e2050c1c088d68287051447188f3111e1a34742402584c223bc25f88cb056623dc46d874504c223bc0308461004a14fc0c384dd0bde050c0cb841f11ce06042738438830f232c0c388db056623dc13088ef00c21184012853f0bde050c0cb841f11ce234435b84e303020c2c058843a86171d140b88367044608748228715062619bc1af42b384c223bc0308461004a14fc3a988eb0bd613dc21a841f101a19bc46888f30692195c104832d0c821644666426186160182109c20701b21d343008827103e1f5c3c38879229506ae42b870c832705c4497838b136105ee300820701b21ffc3fb8785205245220a2c8e3118e23cc346833324e902ce07a80d90c0205c41b380b280c30514030414b9c7a389c16d8e16828b187c62380b682870e4c0b840b3a20a0e1c863406182e20f640a28061029602cc4d1838109fa0eb450240b381ea03640b88367040e064c0d5814306920e044b4899d135a181c2728fc7089e213c4289029103e408c8d5817b230617cc05980b5117a03d410980650ece1f347e2915e8287081c28080f501b205c41b3839b117e26c44cc8607032e13f44dc89c9065606042708fc70e8614f40a19152835705c41b380f50ea21acc80f90ff09ba139427087ff016220940d5899d135a46ac2f690f68357065c27e89f6832705c41b38929108e065c1c089431256180c3594143889e456c42784c91c3a16ac3d9867b0285052e0308145119623ac0c988d6828719d441884070296050c2bb886a8327065c47384e1030205c41b3838109fa236c47b88d10ea2438c8ad82e91c3901860a283d902e20d9c03088cb11d614142834061828a0f640b8836701ea0e6c10980d9032614041038061069217bc96180b1020a1df43bf87832052207c8118855056605fc45d8fc719a21dac0d589e1118a052c0a191ab2242457c03182610ec10ace1a4820712861d0c8534061828a0184936817080c3064c103850101ea03641a3814507b205c41b3839b042617b4159868b125622fc4d8896d258602c408287a121861df43bf82612052207c81185f3235606ac66880610296050c3b042b381ea05c41b3875109f6)) (q (ReplayFast.packedGroup 6 0x141416f805d1a261bf421d80b3068110ee1218cf0868346f40aa85011a350b7e39281e31f560d14040c08119ed090e12182dd0306349a121cc7904860b7c1a04315802244a2121c24305bf0b6c02e84891a25090e4568c9e8103017468982df0102090c2b090d90e721cd439581f10e4a30cc2558c7905c233ec21d88e1062910ee1258cc2874f15842ca42df8102090c2b0903705be020412190d9074e092c62543a78102090c2b0822b009a0054189873103de0b7c116830f05d20b441718c8118f6313c63f82c304e60a041a38c750eba324216fc08104860b7c17482e3210a158439a81f118e631fc2c1831584e608ac7e0801120310b7e04082430ac21cd40f88cd5210a160c649822b05c200446ac8caf2031090e04084a305d2090c0aa8d2684871cc4189872503de08b418781e3202e0c52040c081030701742528d128103020402e84a71a2502060408cbd05d231c2040c2e505ce324a02ec05d1366060a02ec05d1a36020412981828103020402e824302aa0b7c68d824d1a75090e02e83a709460b7c68d80811a76090c6b643a7994e0b7e16f804100ba2baa16fc05d1a360e9c64f88ad09460b7c21d824d0ace0e9c04090fb186d10ee02e8d1b0a9a020426e84ad15e209346a38d29077b0b7485c42df80ba128c456808109ba055425683bd05be30da1deccc31b9201ac1fe80cf0c0d0e9e02e8d1b04ae01741d384a31a36020412a8ca2874f04fc1d383bd15e2017468d8081087634ec694854d02420e3c84b81a5034e0b6462e8d3904fe328a21dc05d07b3095c68d43bd8102017495b84fd1a850e9e02e8d1b027e120c44392b6867f351c1d38c92804b009427284df1619017619f805d0683421464f433f830609441ff8c328383020c05e405d87fe33fc26e81c1095a0cfc10a8c7915e2120c04085090a160b7c60a8d471a52155c7ad864f10fa0b74090844721722014407880b028631741fd811910c235142158d410d02017469f844309ca2f9a16fcaf105be0ba41678d3685bf2bc428482df0236048424b8c351a6e19240b685571eb63594405819b10c248a454e42df86820b7c3c5880502a23d6c1d3c16d18950d0661a8d37065705b493942df82320cac32782df0f5d0cae625816d24e10b7e2ab8f5b24e6202c19391be838307041ff8215842a010401b8c24842b32040198c3a8383126c19f808109ba078c0f5850b05be34ec6408d6102460854653843b068207046a581a702a61e343b683fb07fe357c61d805b02da021454f84651535085616f80811a760ffc10a42df893602041d382df077a156c90b880f0f260ffc1ec832b0246333c4d98cf686570cac6a143bd893632cc63881230102328c1ff83d51852203c0b6922a85bf0e9c16f8c9f0abe020426e855b242e2024437847105ca0b6469482a90da21bec6a29215077a3372238c55f0102137463e82cd18f60aa436886fb1922485463a83bda4ce0fec21a42df81020ef423884bd18fa0b7c63f44bd85ca0bac69c4471994631c41708ca4877b126c2a0849b0102156c90b880f0f260ef41ff83d8877b02041de89b31a86480c69c43d998fa094461243bd999e053c09183d8874f10ec1a083a707a90d061fd8340874f203c3c9872503c602041de849b074e2db42838c7d0be634e221dc0810e4a078c1fd8341077a0e9c5b6850718fa34e416a8d28874f157c04084dd03de1cc4186830f0b06179c84f434189ba09fc29e433f87ea020469e8d5b068232a41d384a90936320c6ba804102460cfc21d880f0f2605440a682e1034a353413f8c6088770fd44018c82867f0fd40b6833e874f0fd41a08ca91ab6020469e84dd1afe155c1d384ad19062bc47ad82e91a5e201440581210c9e046443092730f5e0c9c33f43a78aae0fd424e8d750c9a0e9c21d83db0286202c6be886105024c043708d4c88770fd401b833e874f020469e82e31a9a09fc139828118c2338c6608d7c868302041fa8d3d04a20cfe1ff8c3c86570944621421584a230ea0c1c08119ed058e023815a824b0044120408da10a22b2040c33f045a1cd439285090a16195c19581550936157c1fd909f0682049404081631852329c65983c70066016c1ea8123100a20bc1a182fd1942086c942875b011a32b2040c125007e085419f822d065605542af909f0c3e0fec24d80810cde195c2858515062613fc1a182f705fa30ac1d38d5b183230ec6af8d611a5a0f1c02d865905b20adc08487db0d561e44419882d0ece22640a88153243a060c0b4816b09c2076c5c980db08e10e9e092833f06860bf431f889e824b0cac1a0833f045a05542af909f07f6126c09286570a16145439a87250a1232046128c8319120f1401b83d500b62014638821506860bf463d88d9025632143ad808d811a16ec3214341867e08b429881548657049426e84ad0cae0cfc1958341074e137439281e3068a3eac140827f08790e9e1d38d1a86831cd40f892671f820d0480c85090a1614cc29a853f083d0d06284850b00360074937841e8657049426e84ad15e2120c19f873503e21424285858307f60cac21b8c5724ce006c290432b8b06164410f84dd068210d48258283065610ec3248c9f1a4e31e41168cff0ab23d6c9798805101604644308cf10f5e1a0485c86d90bb10d0639a87250a12142c052841f0856190c62641258cae) (ReplayFast.packedGroup 6 0x48c3268fd90fc24c046d3814503ee44940b0879e8003341c00081110306010468d9073101221bc7f48d208003060c0208d1b20e6203c3bd8d0700020a0c62c8281012a311467d40018002346c2828c0f0222060c0208d1b20e6201c414880b10c220147dc88110a9a068404083e102aa110c65e83e70a86001c004806300be4bcc340840b088e166c3d3846a800304440c180411a3641cc4078793100a3ee440881a10102094c12483e108860f9c003800900c6017c000840b088e07dc0c0808d00ee13fc60990d68223060c04683ff1a3615341fb83fd1ae2307c03b808100ba344c27f84a7190e010408884a509320f6c6c58d89100a203c405864d02462044417879310c212343f08153001e4c04258818103ee05d43ca883f0ed6449402f844910cd07ae2428691096d078e03590e6837b41647f54183811a0ffc0468d1b037a060c1fe8d5e8307060c6b6854b034202341fb8d5b04860d7c02e8d1308863574933842719c235ac31485b50af506f668d81831ada023403b808100ba142c5c98b91037a1a8c55e820302c244cc99741bd810204220b5c5790a4d0446040805d1a26369c6c4849f15e2362c1bb8d3081fb14547eb408d99fe023464f8081113d038629685a2811b023402e84991a25023604681111a86060c04681111a8e193461b808100ba344c2538d3b18fa08542ab90031caa048c402880b212e20bc43081450d021cfc07083dd18ce093c1e740e180ba344c0408183011a04446a3864d1a76155c61b84a7042a395440588610d0231f4091880f0f26054c402882f0e361adc801873f03020514346909702d205ac40388291022305469e80fd1a36100491a842101c234fa07ecc1500ba13fc2c883fb0d5a350444c885703b6144407e844508d904460de83d9011a1cd40f7872503c61cc42b083fb02220a0c80b864316da427c1874111830601746898499094e07ac10581bd010207c40f18111239202046278c5f18de316c195420b8102321c6c58d892622357a0f5c05d1a26129c10a8499037a060c046808102da0cfc6408c890c9a0cec80141bd8306312c040805d1a26126425382151876310c61285570246193484b833b05bd023667f820b1a36128c04681bd009a46ec02e8d13093207ac1de8d1b0a9a128c0208725009a46ec13f83db10162184407879301620f140d0808100ba344c39a8153085e10a431e83411aae36146c9864d09820f2413a8cea8683202443783411b02354c6c485ab0dbe275a1a0c081101e1e4c0a9880b10c2201441781a10c9a1f1c3f083411a9e354460885ab0c5227ec29341eb80ba344c6258d9f1ece2024437842f0852362c7f48d86837b082c68d854d094601041e2808d0342020402e8d13094a12640de8c2118b631bc6368c651ece425c3268805101e05ac2da882f0f2631543f0815324ce060420641bd8416023468d81eb101e1e4c0de92670416346c04683c500ba344c252849903d6201421d83ad094601042038123176a336a21dc1a11896310c6248c2d083319342da41eb9ece0f5c62441bd8416128c68d808d00ba344c252849903d6101c091854d00820f140d080810a16054c0a881f7033a10646258c0b189230fc32683d70b5620dc40285270dae1b4c10b8977037a25c220cc04102460f141d68f67100a2ed420c827319d510660208123010205440a9819d03ee017468984a51a4e10367b3880b10c2201441788110a9a0204326930125e6051439f86d308720fc46818d071826038491a440780ba344c24c8d0e83d7010404081eb075a3d9c402880f0f261dec20381a302a6002c6224407905e3ee42a680410342020460b8d571a9e35646a99233012a16ac3268123106e3f643f08145024e4bcc0a8873f0da607dc0ce8217037b03841f0408d8416128c68d808d0102017468984ff0b92109c1408283042a31640de83c50a9a129424c81eb075a3d9c402880f1f7220bc3c98407182e353c6ac8d53012a193409188371fb21f840a2927325e61d6c39f86b703ee06748be81690d1a149410b88a911421ecc20683e10896076a203c0810346054c1dec1231a1d07ae61c8c4b188644348299138837b078c0f581bd0a16017468984271a3607c462c8d4b187635740d1842d0222357c0808a33049e110c28f43778aae0ef21a0c0811a96400c6ac420b8ac208ac00a820b183a0a0439a872507f60d0432185350b450d060f181ef0e4a1cc41a2838105920c4495a410f8c0a043a16fc0811876400c625420b83e2158411580110e6a1c948738fc104ee082c84f4243878a0f1c6ad40818102090c1fb8d02848702041218d1b0a020f82121c3f51a0502060408d1b07f611c42b0822b00260b7c13f82810e6a1c94284850b0c86313420c408188e20b7c140808103e2078c16f847104fe04541218591251d090e16f847104fe1424285804921f6022c295801b083102061a0854b01021424264843a81030204238808d07fa08543268c7902460684121805d1a2610841bb9139100a20bc38d848d0686341c2038cc305fa33c2203c811042e210c2038aec86ef0f1c04082df08e2023463c824300ba344c217842d084234b462f8d6b1aba00e404a85ab06ee332417e90bf052222c41398ce088e3017468984a7193e11c41a0c3411a4d11c61788c7886830b7c02e8d130dfa10ec0598d1b02aa))))) (q (q (q (q (ReplayFast.packedGroup 6 0x84e2348212906714ac4524831807a49e23bcc04f0ef10fe61fc8cf48bd71d1c2f5417d83fa05f2195c755065520b623390dc8d5f1abc0014145845a0512414c0371091209e3a3919684b316b412c48158e8e4342409c54d23dd1b963a386e4901b38a47798e6517823c0a242c8031cd2382424282289007227c22381211cc51fde79d907f222e3b623e0c5ef0f811f6e0b1813102e91d4617887511c7119ee7328e051de63bd477c8ec91dee024c33d47c79c0a3be47798ef51e02205477b47c187fe19023d7ce6b1cda395c73785b31cc11e9e7168e6905b23b8a385cef31cca38a43858ede8f433c9473482f11c591e7e21c841f0f2b13b421f47399dbe3c0c73282db0e711e3617682d71d051e2e90e924318d51e1e18692a3108918fe31f821f06111dfe145876704e11de65ff927e8ecf0a2c1a8828e830718e431d858303051ab619b83351565141e19b833515c9135e356833506762f6a240d2a3119907465608af515a6074457b447b977e141a09cc1390101099e067826687f3326c1258c2e84cf12042f7876707f211ec13392df21b2135c14547779d62093478847739eaa39e41248ebe8edb1cfc33c86a68ed31a1c43a41d383a62dca1b4c369178902ae055827089031204960476789021a4a33bd0930ced11ae09f846a8dd70dcc37547619c5a3c141778f2487570eac758475f80e640623a8c2491c450f8624c84a707c1112e22585448e8b1d14733435586aa07c23a2c89f1e091cee7d18ef1094638aa39cce65113e3bca39ac329066e0422398c6c301191c1639487048ba7154c99685d28e5708b411e81459936051231ec71f0e5218f2392cecb1e163ac478385b31e111c0e3a190c08b3b1534434859c80bf017c8cc44db93661c0c194833115bd136626c849909b51c56173870382121c0619d833715751bfe9928df8848b39bc75a82451df1065e0cb8e688deb377473982471d711b668198dd28d9b4d248694405a1a615c4202446f88de40fa359c3451df116ce2d986b28b9f154c36e85ce8d67026c221881309d1060e1d085450a82060c0b346ada63a2b6a34dcf111ba2093c75846999cce3c4412a8dd08d231d4c380468b9c560bc478a467b8b6621020e8c1d11599199e2a685491e4519960208e168c8b0c3431f87210e5e1912331c5552615195e1fd84368c8f07fc51c463f8a820c32244c3fb0a7d07be0d881ee86370834857431989120c6c199831886370c6c5594607834240522f9c7470d5917ae3a4873f180917a62ab855b176e3aa22f3c55f03621a222ecc50d09ca137c59c45c7a48647321b2c6c906c9170e39385c286370c6c55445c38b8e15022dcc4f7087d16de0d8905a821b08fc256410b821a042c04045b180de09022c5c4e524ed15ee14e83108af302340a28541048115de182808c8ad716e436485448a0f2ee42838bda8ab3080c50d41ef83de12b22a1c6cd0801150634b86950a8914fe253843e8a63170c04645258d0e1512290c3fd094e10da28fcac3173a32d45d5450b811a0d940c186988a132a4c54586e71479141e1938ada8a0b0ee41dd81e122c9140651d8a6915121bac54844ff887213f621f84d789da4992269c58b0ccd082e1168c9b03060c1c1058544889b116c2264445888a3e0a264c7551c7d131637a81b0898336ec2004115841e045225ec133005912c636e86e31e2911ae23588968957019c94444a385ca0ba473c449f85ca39ba247c53b058912260848b49154d121623687b8832b065426b44098812134a238c7210e5e190a236c0390f221de48b641998332020218fcbd1063e2ef2235c2f11a49114600285230b4a123c25d841e889f0f1c1e58f28889736f420f4449a3e62ed43b9444585e2392221dc183058d10363718518881708fc889924c880f00e43bb923687d30bac1768e3c827b04547d2813d01cd0f860b2813c87b348fc805907887930d4411f43bd88a21452039c07300de02021afc463144504ee09d866b24590ade01f8e551016218440281190242193c1af85eb21660ada1d6c037089d0e8e8d08165092d0d7e2ad856a86830b743d7433f90b2414c72a432b8d8a0e1438142df8156020214fce791eaa09546f14215853e4b220c4c08103120852133c4810bde437a000c00104cd0a8e00084c4837f00040df424380024d2a10ac0010c8d027e000809e841700042db41f380020e8a0f8c0011aa907be00086628363000495441a18002393a0c1c0010cc905d60008b5282ab00041514153800222720a2c001210d04460008fda811b000439d4081800207ca02fcd8d2609017600081b10c8d001600580050175003e08f819d02a50006000805d07d2344a000c08d07fe060c020805d1a26346c839880910de00042019267084e003c126824900be060c2a68111011a02040318d9f237a32ea040c08d198a46f464b400f800201746898427080604440c180411a3641cc404886f0a9a05540078d9f198a018e3148fe6801f017c0c180411a3641cc40588610d46003c326808080bf000402e8d13084e499c0c180411a3641cc404886f00be018c040c05d1a26000421381110306010468d9073100e1d7c2a681a10102167497986290c9e17a2031c1830a9a0174689859b0932339c7f38d9280bf000420181830082346c839880b10c2203c3c98805105e153404680770102) (ReplayFast.packedGroup 6 0x3bc22cbcec90b8a1e7a298d1f31d91125e26d880d118a1c2a24acef31cca3bd475788972431124e14585c51215122e3aa8730890b0e048f844158b7e14c20dfc38b0c6500ee1ff803a816f06cc0df403b868a00ec05b80eb81d6045205bc34507ee00ec05b8619073a011c0b1808b041a019c0ba845d0e4642d205bc61907ee00ec87e844106860d1407387c10a4202dc024924b21f646f4045852d00a6019c22e872f0e4640249288e4305920e042098497111206f42a78867102220141ea8760837b04242f5859b14ba2d445d58b9d15862c445d2839b01b2058495d40b78c320c2c00183f7007643f42208343068a0e7407380b7094a105421f85630a82061c330926123a6184c36287550119061e0c385630a421f6c3d3854d07b6201440885f70d1214d438988bb1cd6210c72b41878a4212142fb91d2816f148420a84131216109c256924d02961212044c5d30b5a398201dc34509160454072859709160d1408a80e51f86022404380f906860bdc0738493016e2274467811b026612a42538fd518ae469c8f8803b040a065c01e83db101e1dec8f9818680773f5456588031cd23824766803b0379124e073848b068a04540728089255e3e9405b889d0926129424d849518ae10fc2ea917e892716642768493095916662dd92650515122e1a1834501ce1f0403b8003061618640c7848b0b2f492c275d0fb0a561e7a0c7c39d094e058c62b820d031e06fa245c45914f60c4c29084eb094a126c62b843f234e17242b192610fb61e9c2cd859907b62014417848b0eaa175437d92ac891712ec8d3866f08b229ec34485eb0c92197c435888703ee051c6db848b1c6913ae2908fd5114a1e841ed8597078a20140a582fd04921bfc3b98e571c2e19e433982170a4e169420f84bb09da13ac739458b805a0b04188454f9c5e3cc41778f068a4321a4020803d1bed128e146904104e21c7c827836081cf0ffc073444384a639bc6e4824d1d690f8e2548f4481cf039c3e08437094a129c21c924b057a0f862518e1705ce38f215ec109159626cc2cd8ac2824f1f0422c833114f5039e0738f411c163c6c7998ef90a9a00f41ed8095101e1dec38a8f1b1c1600f47a0854d07b620147dc8f33012a0fdc79385710c3204f4024924b21f637240458f430a5a3ad402985ab26a6085c09384bb092e3cf209ed327068639bc991909d05fa38cc16c8ee681cf10e41f1870107ee492c073813c841f0bc4735413d883a09ec33d40e78a420d0c925870107c610dc09e84a5022a022405b80e7086e03947e18fa507ee3f543d087c707b620144088fb907c20bf415e88bf0b7a09ec461413d87ee022408a8437041e3f0c07292af093202dc09e80e705fa0af42d9827b0b790f8e21c83f70f82492c1f18eff1cca381477b8ef50cf63bcc2a790d30886201440888431d5e42749678e2908ae1164175827b1de111ae1778e7888b32dbc9a68a5508c6296a1f1c437117a0d0c92583f70e021f0427c84a509ee0f8c22c845721fa078439193071f560f0c13d88410f5e092444f43e39faa29ec46c88a50f42166c2cb87c707b621ac402881107c60bf43b988bf0cf2051c57d43e3919635e4235844307c62fa45f8858b15c523665b7859b269a3cdc796844314a9235e16b82ed1d011c061ff8700893f127c71947018e0210e2452c8a51ce923563ed8aca91a33c6c7378f45178238ca466c1f3179e055238ac0f901751c0626d834524961c0407c8ef31cca381477b87c7012a264c90c4701868a492c1fb870108ae43f49838e8e8e030d143e08437094a22f43808e6f1e8a1c5477c4701868a29ec380880c80771f1c01d468b8d16399a465ce6d1dca0b6c79d435f944a0d7c50e42f988b2115c87e81e103da0be23a8c7670591092612487511d7d231e71982f11e8923163b3926091871fdc5e087ae917f38bc71884e91c450c961928ab6917b186427c81629177092471182d91d59229671c82f11ea9052e235814a90b33d5478881931da90c8e4528f211eaa38e41918eea908f09b442344059e0238147798ef91dfe3bd42a9862908091f1e021885889fb3c047028ef31df23bfc3e3803d207e18a4404846f10de13f2456c3f707fa0ffc7808e051de63be477f87c71dea37ec01e903f0ae20124402880901162044437805307ce13f6031844109fa3b22452c24d1d5a3acc71183231d7d22863148394912322448f8489d81ce0452444cf551c723c447a98e0f11123d1a236c1a308d9225e7f8884291231b2c932488f8c320c2c04580ed0e5e4942070c53501c1133e2678f0a910f2bec4438af315de2b8a443ca3b0a020dcc534435395422d1459983531679221643588798b363c847758f55067e38e2435cb2d1476119459e48699c1200e47164859807a37e2267ce0b1c66068c42444cd899e133421b41bd812606f2401c89f07a639e473f8e62890b1214565403b80763822242c803113e153c7048e2d1e3e069424248039bf2385c7348e73034a200a424cf1b1dce3d1419f8e328b671ebc44f8f171e323acc78d85b31d99211e11c854490833cb475d8f411daa16cc79b4619802a42222c7c6190b1d1f0623e87c0907b16ac2e947db9c7239d416c8eea82eb1f6c0d9817480c71524031419385ae064a29bc4630a6d1c061988700867f010419f400f8072003a41bc5552429)) (q (ReplayFast.packedGroup 6 0x2154826870d04be0d8c4d981d081133bfc77c81bd08b1021e01d804501160d0c035832280d30ff426d8001068600ec022808b00d63bcc1918ef11dfe1534757806d1dea3be406a83151c523b0c4028809102221bc2748ef7085210ac77e8f010c521032029c2c9255607c2000c03b019e0e8401d804500060c2c30c808b108a01ac192800106121204390872f07760e040f8400187fa000487d852d0a8e14a401d8275237a492c022808b0c320c9404380d50f8201b418a806b00a60b2492480a30956210439280891d4e01a40deca7b0b3621ac1bd8139952230142328bf08113022408440a38852496a044c06b00da12ac39288d904a63c6a029c06b00ce0a9418a806d000649440ec87210e4e1cbc7d585e308ba077409c8089085212b424180a302ea014c15e8e3282eb38ac78a82dd1dc1028e08484590b36147a044c72509b206f402980699c660bbc7a2405394f622142cd837b06de2f22000c3fd064a021c01d804501160c2c30c80d5062a1f04044828900020edc051830105123a5c035806d00a60e8499083c3264601a45cb82bf06b60234107842925ca09240ba8689257e11041e9880510220d641758e6b10ce39d21acce3910ce38ba124c3c31596227c22c88a11ce6104c2ec8baa841f01ac99184ab086a11642528175914a0924076c46b1c2d01a699183c307420bdc93081f125920f4c14890fd100a11643de88a5049201a472b40a3864a00ec022808b0616035418a8089051200040ee806700da223c92880a30e4e11748f48361112209c47cb814b11a22364084400180760114045861906160e840008fab0e421c8c92880ed06b20b2429d80aa811301ac0368003086217dc13e842b0bea1794392820f0f5e150417582ed24a2474c71e4087864a00ec022808b00ce000c18588450c320e8413c83b107160e0413f8285000205d404387c107660ff40358067054a01b404482c91ac614d429d92f70c39022603593230786019c036925111aa1cbc1ca88a108ba116445d8088864b00ec022808b00d6000c18588450c320d1426d8cd90612120477f8ef305921c9c34b854d06463bc41928315003238a47618f01101221bc74791bd04ea3c0c76485ad1f6d0c9601d8045011601ac5f782751d1d0c8e13f8e8e82733d4c42c8eea826f04dc09c43178eee3bc215ec849034e3cfa129c3d3100a202c40488111f72218443787f704a61b7c2ee42539e863cbc75e84e91e71091621a845d0159083e035806d0b65078e7f38ec88333102c256418f958e2a5c6d58ab8830f0cec19241638716071209eca67146a2a0c3d28a7e824f0e3414741159c723d5416e8eea81f338bc1078f3081d70f847328e2905e23c0a073c59b104e48fa01dc3fd0075039618b8ad0816f38a478182dd1dbd01261758048810f0e741d88381033101a62b9823480cb20c4764404985b23b8201dc0690076039c7058f1b007a021c07c8fc3009210742428ed100ca3d0c2a987b480cb3be49258e6f048a094c0f18f40809302dc0438069022a03947e18fa501f200ec78d83c51c1600f40738493043a012487d83f7269e22742958f271d6a046c251806504e6112476840b7810e01a401d8f1b1c1600f49258e6f0ab60f6c993880f0ef600ec07380eb022a03942138f3f0b76492c7378fa501f236f405b8e33095212747a291a705b649fc77340b79c16069405e4087807602dc77c80870092420c2218f40816f1864185800300763c6c705803d00d2039c0938f430aa60f6c4028811105e0fdc79380b721f637248de852b1d6a3d144218441083e063c21f84bb099638cc7e98f3c816f00ec05b41278076492c05bc3ff027901a626d8068810f00ec1899327093e427412240698d6600ee1ff803b010e049c075861907ee43f415e80b7009243ec6e4808b1ec614b42b3806900ce058c22e8c69058e0c8a05bc03b010e049c07583f7057a43f4185844101ce124c1fb80030616186421380b70f820ea41f083cd23a6061a1e6c6fb26a902de1ce8163041a02dc83843a982120cec50a8ac108d22b0a15ed0fd01d611047798e051dfe3bd401e854d07b6201440888431d5e372484e8713236e4c1c294853308ba07840f690170c7e1d54154880c824f021c07383a9024e3f0c08a80e5057a13ac24942bd810e0ea4093811501ca00ec8f2871f01ce3e943e0924b084e208415e849d09360f821d4c0870076039c7798e051dfe00f42a683db101e1dec1d480f91f8610742428530875300ec7798eff0a9a381401e83db101221bc073830b07523c043148fe70b2d0ea69258598810f101407c803b079a136c202808700760fdc22090fd07524c1c24a4087880a03e401d8087079b492c26d8496810f136c20280f90076039c77983cd0f8e0f6c402880f105e1dec2988087092f0fdc27e4087a4ca12ec057822101f2125c0238087005a233c0998efb243a3b7a298c5311c09125e7148ef31dfe38142138efd034a204a202c03b07ee101422090fd0c32136c7798e051dfe3bd401e854d07b6201440788110ef6219c42180071d5e372484e87131c52125c29a865f188a3bc232fd057101910161fb803b09b63bcc7028eff007a15341ed880910de197c92590fb080a3c0445685670c52146433c8f028cbf00ec26d85999cca18643e084591d1e4274714870b101a0bac330875120ae) (ReplayFast.packedGroup 6 0xd4e3378201146a28e425f8a10852f17dc2f583130206063c1a19337095a120c14b82fd047e49347eb827724910a5e100871481cf17dc2fa93370b9204240738483095a19bc1548297172e1b2c1a9827703b10a5e389810f0d1a0a5a0faca5d09fa07d2073c51f04022a5c0738b0e841f0dec60341f5945a1c6452d418f885a1294200810311a209dc6d88eb51e82093c6ec413d8a12289a081c345094e04f40b885e50bea0d0c2a08461086e1004902849d095203f41f58103031e15ac94d418f82e2118420085f5086e481407e810307da12a424e85e506861504143813f0bee172418991f12282186c88f867104d619b438f8fab03ea141c3888108827b129c2fb8345027a2e5c87592050b92083c254818f06a718bc54e8387004a080c2ec835316a9083e24e91a6827b0d0c902828704be129c2f285f7068a0c4c107813d1c86083439180ab230209aa09ed205095204f4084818f9fae19c4283413d8952481409f85c90626063c7eb867109462a7409e84cb0705083e14386330952083c8f885bd032230c2107c315050e097c09f85f70b92083c0c78108841f163c200820f223e14d41f7458f82e217942fa85410846102624e83f1081208e42c7418f831e1d14317870d175d1c462f5810f0e622dec5878baf070e1c42398c4690e610d7e94e886b165211a48d4835e8e63295c8d48a14862f0c5c5a383711639132e265836f178d10162028c06831f063c8d487128e4f020c6c74725946a28440de8a3a8e3307f485347158e2a21e42cccb3d0b322a8238aca35142232d451c42a5854a020c550471397422ddc5cd86eb16151c3637086b28b331664599470b9b5a0b646e641c38f323d9a055c1c320ee02aa1d1c535249a0e8a380c037008236a2283c3830a0e398c16b8e788dff39a479082551ba509ae0ac826a8d6739e444f8f248d570b540248e628d4b012c95385af02620d7233dc261264d19ce0418aae8cd319a472082ef1ed119a616a82d71ca1197e70581a31c6518c696a80028c5f39cc7a682551bb9124e830917e88bf06a43708492852f1d1c2cd82970d4d0da6432934683a7074c38c87d906d108ee231846914d501be6dd823b0b0e01bc22f41d38fb2074c38c46058d561814851923e8c3b119c5e6461986be2b842338af28c0b039485380c109fa2ba22f9c60110b914962ab8524895717cc20984aa8be704e433c8a7a89572a7425585f30cf20c222f9c4e509c62ff45f98605150912ae28684ab0be6301c5468bf70c0b17ac7e745f388d24ba22f1c10909fa043a09ec5c322aa130c041813c8b8717ac3a1874d181112ae5a38b3723522d02077c0ef11b9083e107927f0955130684f84c08b77118c51944ab89563d722ccc08322e5165e3a3862f0be514c604988288a5f45843e1866917dd149604983ac8a0f0b4c1768de704aa3db226cc4d925f914162cd900e89fb166c413410f97562c444c48bb316fa261408744eb840e4532274c59b1919128e251852e89b3220c31842bd83460af2265cb4106e22c6a255c8d725b1128e3c68ea305a63daa124c86b1472119c595420f8492083a250cb1117660dcc5be449f88d22b02124c2491d420bbc70f43658a0e2f4419d8364892f1d2435244959c0e3c2c0808dd085bf48e428c40a7814e0b7a249cdfd113e3852236c46d0c85121643a864281ef007407b8136890336bc7be86e11eed115e78a8f130dba3c3a1a4c5ef1b6a115c65c8349050203a21a4c3490eae01141fd847125c1115e26d83488893376473782551e810f366fb81011c650d262f78db50692187c97a8ef31e0209cc6e782591d910d261fd8457079a0a342248ef104ce10fc21c80af069213e423543498ea60d24279846d9f92366222bc3fb08ad11ae97192eb1461115e30f83f51de6373c7578f011de23be477a8037207e2014404881110de13a428c8ef70dc610a477e44499b6a32e41c0875707f6190c305901703c23f245648449087247c4145908300261e7a224c27f25e9111601e9244888700f420ec5ad2489103606a9290881707e451140e5840e07f4508404581ca0112202c4e317f90dae342852486cb141c56c436186ca09e41b0426b82ae09aa0e8c36b03a10ff60a2875e864711cc21c43199f460c641918f1487ef02340d0861c87c318140be40f388ba03cc87343cf9cde37641288ef8879b2dc477c43c3834215121dfc5831a3d0ede0b3907c875300dc04243a1810607fc03c439584a239da1bece990a290d6e873801d18ed0d662718a8486a718048d2432585a2398a191c2e71ccd0c667d18ef081cb26cc19880e4862f0dbc1bd8bca8617184c22b4309967e28f42348b42857b11b43f8837c854b0d4c51d81ff1541094e97e83af2262300a0e8c1d117860dcc5f0424985da3d62107c4451d2107c67c4889f1d3d04e609c81f1151a119c5f641f188c611a453e41d186d62c920dec59b079d061e30d92d682070fac25040a38d8647a2045c0411af50226233846914f62f8c57087471f9d021e1af84691b2100061ff800080db18a47a7406b8c5238ea034c2eb24f500ee39785c280030004067803a80cf14a41df4045830e0422000c3fd00760114000834300d21f046588f630116019c035806d016201dc04383b9077614140fa81dd0e3e1c8c22e83170112285c567831901b2040c3be87832052))) (q (q (ReplayFast.packedGroup 6 0x419c80190502017a044c5ed011100662fb801884a739bc78582eb1c65011676f8ef105aa38a200cc01900020ce42f782530ac60b8200cc253067209dc1418563206e00641b184db09260d3a00cc2530ac608ac00891bd067217bc001806720320064330830900890d3e1b48ef0808b3684022931a867317bc04442538bde094a18fc17f069d07a619c831e80bb07a402e415d81aa05721b0c6c906c10d5638f8354873b0e7424543ef870a3a9a1f6c6af10650fae00092d4874b088c25e439f873e142a15bc2dd056d08ce16e82328417140c2c441dd8446082a02ec1dd00b90d563948354874717ec2fe852686a70d4c59f8b4709be2cea165c73b0b5e0b2a19cc339164106f61f681bc86c70eec75283b886bf0394853424990d60924234886b0b7609220acc15902ae00b21a9c40509ca138460042538bea0224129920500020b82129c001011217d42fb85c904a60eec1dc90710e3e1c8c0ee81e105c209dc7e08363054a04241c38353136637ca129c0010112136c406828304ee0a9c04484db101a0a0c230842d266e094a1a9cac3142a2b042748aa6854f3bcc7028ec91b9e3c0c2928ef884a72a64152820102120a9c129420f841e3afa072c20301c9094e08484ad09060d4c5c48ac11736094c41d919a86a700ac55d8cb517090c2e16b8e62861314d434a816685c7000402f42e180be427c07442c382b6008c3c342a99d12227c7b742a585520a9215ecef11e060b5c76f42a9855238f41708f1485530b8c1748e2a854f2c1c19c8a96854b3bc478182ef1c5104de09b82c2852f0bc46dc423b849e388a037cfa70e1201ba107ce2305e2395a102cdcb1c02040476841f5802a48b429a9230837b03bc22e4199873e0b0a0b8c23b14e50226000808882df083411741638d4a074a087c3b30eb1039e6f182d71b9902ae73c8ebf048e378a044c08901aa022414281710bee039c21980c701a610ac6d08fe120960d0c42291a10b5e0662044d2d500060d142fb80e70aba16442e483130112421413b8281263236847f0904b01c2420c1538581002a0fec1a1815d01561254087816324920e8c25684dd084e0c2c0b7835314f505be0b7865f055105be2f5816f0cbe06f20b7c2070a1e181406084fd0cf22fe20b1c2c909960c5c14b8668821f412c2c080e11fc2368400183a50aba16442e48109021e0d1c92483a3095a109c18584591c160af4719410f8bd60b240878713040a133a0aec4f902c502ae1f7810914ba295c1f58a408113039c1a2839d0bee0d0c9998fe1015607d4825857f01c236842c885c906260fec107836707020ecc0d082a50d9e13b42668657095a104c09f927f0622057433d8a7b027202243cb835f02de2bca107c495054a40741a98309097e083a1a9c5eb052e0d4c1bd8af71f9e2fda1a9c3531f9e2cc2152d3270db2227c6dc81011bf10a5e2348297054908167e7849e83eb039c8258581068a17dc0708fe11b4216442e4831307f607d41c08b97040a0fbe09e85eb07de12cc5468a23247a29fa1f7ca35147628ac1f5c68d0c02165a102d01d000615745308459145a1d14185845f084e1bd20fac0e7068a17dc1ce8fe106260fec070904b1b424ccc2c885c9070e04f41f5836704f60ecc0d086cf09da133432b86f5095a104c09f927f03ea12ac10286d91db23f542988de287d70fac2598a8d099619e427843eb947e28bc33c837109e102ae1c580ab050d0e1e52d8a61145a1bac52840ab9c86083427c87231cf60aac0554369a54a074a17cd1f105f108ee11d8a7082e73c2c7a282ed1cdd040e7eb82fd029503f62008fa71fad039e96a80e701fa0a0413d846108023f5c2c685431b7503f607382810892039c1408fd7068a039c1c6834307160e04142828106ce0c4c1168423085a11cc31885f50bca15042e480fd020607d409e8af5167e300c6038beb02e61d041b4879a83eb172408185eb037a07d40fc83870cf21e5c0b98af315c2166c2ff862c870f301457b8bed010601e20fac5eb0a0229e4546859b0bfe4ae20deca9f14722cf41d08b2a8207170c081813d040e429c4299095037a05cc56a41bd840e2cbc8fd8b428207040c6b4885310a213f484a889310c61cdc57d81731689040e2e18501020613f4376923f142103f631885c90212043c2f1862f0bd607d42cd87d11ad20e1c5878b4f081243d2073d2d501ce0a0c218840102e20d0c07e80c701a621142f285f50a8210ac218845b07d60fb4260858b0031040e5498a3f152213f438c40e781ce040c2fb831307de118420083dd086e06f42518109097e301c57a837b028e38aa25fc46918121b9c57c44a388c210041ee8437037a07e4251829710322bdc579837b0b363c4214bc469253a2bec0a382968947128c5cd87271581128e2348b9d1586020c6c141bd837a04f408441bd8bd6128c2598a7f151206f451144b3a53a2a0c2598a288947295c52e81bd142910de18485eb0e4a0d4c0ff843708d21c9c598443783fe1c9c59943ef89f24cda1a9ca9f08d22a8214bc46923522fe20c7cb0f145a11a458840e7820617dc1a28313031e4cdc0738297027a0804154cb3515462d1c59f816125310a5e18983450206063c07385f70bea4cdc2e485eb052e0aa41a983ef092609dc10085990b361f6a1f7c5eb07de08042cc43ef89fa166c6b484cb1e21) (ReplayFast.packedGroup 6 0x15442ee4363867a148c218435b8aae0484327922286b310b472a435580320a0c25f433d8aa21a0485d83d686230404018876f0ef602140038ff2859b4cb490a416b878e05aa14dc601053506d63a381b4837b373c7798ef508ea3bfa02bc0930aa60eb41e285ad033e0674018926b248a21fc4148741100a03ec40b82650c0218d444081db023a015c5da40738e6601ca00fc01f037901760f3805c83331cbc0cc42c3870a32da0d9c1b308150b060fe82c0857f1cb41aa424583ce0912143c35b20f9082e3a1820a837b00440de422186ce1aaa077c221108d03460f080d101dd06fe27a80d5037d09f6147827d050d0af612781dd1d56110c759427d84fa12fa0eccc410749003e08f920f001d053601c83db101e1e4c0a6863683af00e462281a3029b002c0a641b9a28a3f9a071c44101c506561668eee82cf07b418685b082c7439c1a4415b8bb22fea09ac4e506b1035e22b848f0915026e30a85088043106c13a828304fe165429680210f86026c0dc815b0e0e031419e8b6d09020af46808b80818b0d0c838409b8b2a14b401087c30a8e14a4842841b04ea0a0c13f9067062a04d4120809b1e223c4c78a8ecb1e0a3c3475883d30ae6162204dc00101ad00868428001083609d4141827f0006058c010809b249e031406bc5770809031613f8021210a000434d409b84ea09fc02580c5216a2114390871f06222fbc3bc402181aa09fc0b182750b2a14a40b3867103b20c4c295841b0ad60a0c001804b016204fc8338c41062a04d480c933914be035c7d581e11f821ca404d84a7032a107c21a846109420b0c18b84cb0bd6075c0ea8021154a0dbc56b409b84ea09fc0b185950a52059c33883152032035c7d581e11f821ca452f828308364ce48338135188214ac84280010ad6000c025809a81af09d413f81630b2a14a40b38671062a406452f828308364ce48338135188214ac84280010ad6000c025871f01ae026e2268195057e0d8c20f850d06a62a742cd8f611db637b47c28f8106d2026c01b807d0ec51136214842f08990d8e0ca82bf06a6009433c8f1481af09d413f81630b2a14a40b38671062a40643918fc101ae1c7c39e8a5f0506106c99c9067026a31040ec83130a5615ac001804b0162129c0ca8363083e10d423084a18942009415f44a1862e132c1b8837b0cf203942e08b1886c74ce41618003032a075a161c10909422e6456383a114c1075e09c831709960d7c42a878301ca04e415f81050bb2132453e41679ec60eec1b1924f0e42059a0b1c41b04ea0a0c13f804b068a136c0b180d5249e0b0a0b1c1d701aa058c7784589879620122bbc2ff049e064a2b5c2831b6a012c84143f9a3da00041fc44ab8b5a12aa240c4811eea3dc436e8f728ac70fac00c45599d7a3aac6ff88311d6514be7718e2d05ba3c920c6c0d50d61056e0c6852f06b904c6098815a8a87155c34045418b5a3fbc7f34531852240620ccc72106020662292d1471119147e1a391c6817f024c3e4877510de41a405f837324290fa63ab834481db1a2c1f480ec8a2f1ae41b9909a8a1f10f423992648a17154c3148e448a131b04895450788e610fa281d2a1247d14063e983ae83af1c840eb44fd80320a3a278c391132113a699a869080cb3c0470280651de513568ec91452429131629685290a2d0f0e3a9855f0dde176c31c84c507851066314920c838f071c8d38bb087970f2c20c40a984ce02a2267c59b265113360b08083067642aa264c74d08c6435440a44c18002044a25fc0011cb90fde20a83f68193032440d44bd8e461c12259c38d099112c60468301048512ae37185d685730b7415c44a384ce006224fceeb1b9a095473144939c2e38e412a8dac80e701cc2694491a282186c2bb448f8dc212c47ab448b9e9e1b7c7a8445f85ba3b1a22ec5510a923d5211dce39047636b20c9ced51eaa3bac0c98f52887716b421844378bd23a6a10fc21f00ea00b2202c4051bc110ce3db84331f2215447c744338a92152c7c944318aa2482a216c5570ec9109e3b3848f0efd108e5eb8b2483671f4c0d9440b8fa6108c0ff8a70877f3c8c7ab8eed067e38ea17fcead1d7a3afc0c98eaa858307dc20542bf9e1e3d447a78ee903263b4a054c0a9093a11f40018019068a0d0c3fd84d510ee1904620860b0c1a1684842890b0a8a22e416092a6815b232431e40a9885a11f400c83450eae3f2499a847123da0234054843f086a02946cc40a988fa00643208343068a1d5c99a847123da023400185a111820bfc17e8875057e0ffc3fd8fc9085a182c1fa861f01520e9c21491f50b661ebc1078227048e109a054c3bf08721e7c1d880ad01520202216c00308fa006432085a1068a1d5c99a847123da023443a8491135110ae1278f54884f37846eb92471ba5108e3e981b315b5102607287ee880b372c6e88de3032637321b4c3691efd0efe27f828c86d33e447b28edd03263e3a1a7c2d31c4d0a5e6d682971bc505c66fb8e1305ba380a0a4c171029211a430e41b3840e1562024ce2b0092399a0ccc1990875056e0d9815a8643374c0808e0884f72c245878465145907ce34b81f284ef093c75b41dd9b46093c6ff418386422b6200cc2770006006413d8339030615741ff828105c1060e1fd83ff0aba177c2cf863b0c720d241df818303ba43240f6864484ef)) (q (ReplayFast.packedGroup 6 0x38b2024c04904420d3c70b4339868a017a184c14b05fa03aa17fc6110612161c1a442fb85fa1caa15ec1671f820a520a9c55f02a61512096c79d08e604b2151c1a90c6d0a661fa80f307fe0d22149c591000909de33c8f7a849b08e48d042438aaa090a0bfc17f0695090e2a88e8c84771b148f440a787f2029a11ac3f9078508c61fc83f684570fe425841ef87f2124209bc3f9026d07761fc83fc83af0fe420a41c187f207ba0d8c3f90bcd06861fc85b682170fe4085418987f206220c9c3f90545058e1fc8242813f0fe404f415387f206c20a6c3f919d905061fc81a082230fe4088408d87f20232040c3f90101046e1fc8578820f0fe413380031ff6054c1b540f7a10600440b140cb89ca07f47e39025162d014e1fc8053004603da05fc2d505ae38f205cc1f71c41018e98691c080130bec0e9400580020012003c2ef0dbe0d8a002cfd7000e418c00280091c1e0a0c13f8275009a3d4c34d8ed5237616b41ac81930dbe032c218823a801300147eb800906aa3d4a004c0090d36001c0028ebb00b23f5c83180370aa60f5c402880f101620243de87930ef6218443780bf00c608ec0279037083614b41ac86df06d23edc28c82d70a36148c2d38eeb0cfa1f0c099874705ee08d405c81011a0902e63bd8c8b0179018e0eb81a3038100260028ebb000e3f5c83182811ea60f5c404886f101e1dec40288170aa6016410b8d151a3200dc1e282731daa40f43ae85ad04ca107490a8bb5068e1ae414982310e82046c7de85270ca619241648eea800b001c7eb9063049e15347b38805101e202c40488170ef6218443780090476481420d8ebd06b2018c0ee80b90d3609cc0838eab0ab20af40028cc1207a1d7413292150c4e03fc3d1899e81731b7c7db85190a46166c33e40639fae002411d841b000e4814127827f04ea032c17f869a8013001c7eb90631ece2024437824f029a0d640048dff050609fc13a8ebd0d363aac36f82ef0b5a1a0c2cd85d0801305341ac80071fae418c7b3880f0ef61dbc402824f04561a6c1408ebd0012020c1bb8ead020e048c03183c9047e30347554009820e00dc0058009017205041d4422b9ece203c3bd854d006e0bbc0d184470c06002c946414d800e3f5c8318f67101e1dec402854d049e159c2ca81dd09363adc09181070d36068c0e0838e820f00dc1e282731d562ed403d91f2811706940a6406384ee3d1a003cddf1b8a093498d800706723782003cddf1fae37140458de3237601340ee802f083608ec6e9854d07ae20144078809102e1dec43780070d3609cc6e588310eba107413291f3242a018c0fc81a50d72419406c8fd0800f374c1eb880f0ef61e4c40287bd101246ec01780150a9a15cc0d180bf03ae311405e81ff000e002c0478d9d05aa373433092d305ee08d411585a705321f543c281070a161b4482d422b8a9a111420c912f02ed022e7eb8ddf1ba619bc1ae823b0116005402681dd073237841eb822b1012148c324864f0c9a21bc6e68ddb05920d1c3ae8dcb07923edc34d439986aa3f5a115cddf1fae19bc1ae823b011601340ee8dc51ba60f142b983d7100a202c40485b510c221bc6e583b71fad022e7eb8dd3045615946f083991b4609d413f8dcb01161a6a1cccfd71b8a377c11585651bc2374c1e2857307ae2014405880910c221bc1cc85b51b960ede139869b05de0da21cccfd7045615946f08dd307ae20144058861101221bc1cc8ddb0a46193c7db8dcd0d3608fc13983470eba372a1aecfd71bbe374c1ac92051bc20d740ee83d7100a202c404886110de0e6424e8dda8733377c2a58dc50ae63f5c32683cb1b9609cc34d86df0cfa166c28c435da40a09d413f80cb08090d666f1842b1d7d07ee262822a81e7183c87e80f2835f130400c41ad89c61adc0c081fb0ffe1fe43d487f510c606b40d7911b098e41d40918406869b012c21f433d873617ca17dc26906ba079c29241e981b204120c1c1e903062b9213ec27d09f90a562c183b6846705b492e41db9c2204047a1419985de06620cec5950519032e01080cb249d062e0c58f2283331b8458a418ba10600542b081db238a062c0cc926101660b0c1a2418b874e38440ce82731eae155c0c591f71dad067678983a7033a062c7ab855705de367400586371c21076e0ed908300260e9c1fd82330b723682119c3e91f92190c305879e83b7062c84283be833b421471d418ba10a38ec0c5819d06ce3d5c25283a7103a06947a7418b874e076c139818a83b7076c1d38f231c223b5c2ab8093075a0fec7a141dba1b237820cec3a70317062c78941998332198405992d324c21bdc378808d1166181a0c5c1a31c21057e2ab922480ab1544327803306b23d6c97986d70da6201402a880681bf01041e2864f02420cf41eb92731b3a1b5c3698805101607dc0ce811910c20d0415c91c102be062c34787eb0fda1fa43f181db10be0bec04785a70465025e020835880ab0cfc1bb81f702320ae40bf83410c9e048410d8041078a037c1a685ad0a4e01541e3856d0f01015602a80970eb5037e347839902be048410d8041078a1fac3f687e90fc6224c0ed885f1836431406f856d0c42169c14a8608876b05fc8d783b5105622a45da805503b5102e7a281011c250f4e314931f22b10f1e66f889b21890e96287843e870b11cc87e43698dbe) (ReplayFast.packedGroup 6 0x3a081c10300bd05ce15b81a4818b0e2c062414f8a9a10620a0c8cd03b904ee531818308f504d627b85e080df01bc8a0412988fa1d4c27486430d0a1da2091ce430e463d8c078811b84d60572089c315002e0762059c3a70c81005e05984a7002d011e7808dcf1de63bdc2d59220802f012c2b184fb0246011c200847d008e013c24e804b0ac60a2c254827d002e004c00883a5087a469c089838d0671044e14591f10b8a15a413e839300be043c1d88fd70686085414e811b09a2044a091c04b035e012c1a6843d07e60ef4002411f825206541928e78823b07b42bd411385560c0c04040b3802e004c0088158813f15840a085a2812f193c01e83c505ba21f409080971eb60cfc0d28377100a067c39f816902320ed415c408985b236b202ac309041d00667158e4705ca0b3c73e400d868e08fa003c0071c66127404f400780023764006816d1df20154019809f0112033c2b081230b2a0d0c1a28f451e362014705811305ee046400c83411e863b9c0039035047d022602a8f1b0112227c73740899cde04fc05988c680ab3d040008055089100360008dd9006604d43c7800d1cde04fc04488c702a20484773809f0002407409d83ce8113126c04f400d813e126c0008dd900663d1409f8173101e1dbc4028fb9102201547a0856120ba087404f83f51e4e016c042800d074e1264044400d813e3d1478d83771dce19ac0008dd907ea3c9c02d8557078a04d43c788610066120c6848ef905d208cc125814f001a002c08f811d1d6a07e42c185450b4a06242a190030f5a1cfc34e8575213e0a640cc83e501b60ea488886b7081d066624184b707be20d442790a715c1062602d851d0c96473c1f384b701b620e41b141739caa3c6a09ac80b00023764019812387aa3c6a04fc09f1e8a033c0008449013e3d1425482531c65027e04f8f3d0c9a19bc00081351c66048c2244135800211242538f3f000219bc09a826102e605ec08982f882af131484f4135800237647378f1b006a050c80e8f4309463f8204fc66f000201547a08123210a38ca044cf3f1c66027c04440cf8ace165418040559e36376401b8591078a34242008f67026a2014407880b101204643c9886110de033c71981570cde062426e81991dce2124090864f05ba06941bb82b906b6025c02a869f02d207dc1da41998b2206620c4c591080204d478d8dd91ece202443780cf1c66055c0c48199a00e00120c4cf3f1c663c6c773864f05ba0b1404b41579e3615347a284a502ae3c2c13f82e70111055e79f8301050609d47a184ab1da1033e1f181350b22013c24e8f3d1e3637647b3880b10c220144178401043a153432684a71e7e0b1434080cf0b5e310483383151dce04bc90e928505ae12ec7998f0b1c9611540c483b10689033e78d8dd9026a1644027849d1e7a19342a68f67101621842538f3f058a1a0406781571dce07ec002415782ae0b5c7858e9d252104d609a8ef881130c047a2813f1e7e14f478581c5033202243834301a37a044c25282f9803210fa173c13f013e129479f425382464c9c059ce6f027e094c16c8ee7004602ca091cf3d1e8a048c73782f1264d048e09183ff1bb23c6c02083c50ac20fd42ca8f271c163d6c02d8805101e2ed43c98ed1221a09cc78542c58dc21b7478582811e85033e00c80cf0981075e73b82db1dd906be0eb81ae810f021c30c42a98726074c15442ad80ae20c211ac0430e0100fe020803f1b81027e04f8e0a80db01b47a6419585ce0652118d0fd05f108ae03d8bb48447171c635421186f20ab20f9c7d706a9075e23f801883ab024c2ad83ac8397467c31f41c785da0c2a0d2c64f05ba4bca0c9cf570d463d4a0c1c46503050596189831b09b504ce0999240828b00046ef413584ae376208bc3c10abe1d4c11a8484821700d46d940c38a7204d454384e11519026e23480538e92020c19d918703aa43a201dcfdf106d008e01180530cc2072c111803b0136030c085409b80a6008c01d827f04ce026c04683010d2e000480a805e81371be437e80230de61bec0298687000219841118613114e026c08b8401068a064c80941178e5e099c11884348137000408b872f04ce0c3c0a2901a807700ec37e86fb087d014e1c491de807711fc011c6fb0dfa00ec21e866103961be4379850700a6477c16381c706a2008c229841f0a660e7a029c03b0dfa10fc23e8507087a19840e586f909e2126c04d85d507120b24011841f071a08441f68052813f0694719409b8df21bcc1118145060e075a01dc3890cc20b241e3842504f20b140b2801d0df21bcc111809f01360f2418786870075026e1e38661084a0b1437c86f30446026c0f9836a813f0f1c2788661059211cc1c682c502ca00740e586f90de6088c11588af0422027a1e4c14520310f1e33082c900461bf485882c504fe1be4379843508da0f1c046822b060e1a5c80a8e8e878f198416486fd086a42c401182230b7e366430b836a878736c400243bf868a0b8a19eceed1cee0b6471d412d825a0cf21dbc12d237101560968054876b04b41da4057825a015a06fc12d01bd0ea60969048873304b47de438f825a450a1b4c12d23650d8e096877086bb04b43b54359825a1e221aac12d0e390d3e096885c869704b43d9408d8df21bcc04641d783ae0daa110c2210cca39a2110c043007e)))) (q (q (q (ReplayFast.packedGroup 6 0x9d40f1424985323bcc6e785ef1e02154c43f880f0f76002473282f924f507e6563808307c906e62d6925482ef06e481e416985523d9c7a9400f82d2051c007835c820b041426e83e3083e2c1c0fc83eb04922e2c23380db17121d3428988550f0605dc55d441588060822082c415171e107c5838b89085613845c3824908320fac1f180db020a2e2a215c24917162e243a683eb0ac60f8c23380db084f0634201843d016211da20acb89083e2c1c1f5856307c609245c584e5031a100c21e84150869107e27c83e304922e2c1f58b890412100c2b1910087d709245c583e307d611a45c443eb838e2e0a124cb8907d6092220ac41508fa2e2a20acb8901620f8c2398b83233a1e0c55d885508290fae1f1846508d20faa20cc56302122e2405884ef171610640018b8288331d341f1846901b610f4201859b014910561f18469247e04221f5cb8b02c62e0a1bcc66f03b90d6633983a88573157c15c415f8082057a195c5630819049e2b181268553158c791418b8ac6062a0f3c5ef08e106b62f787fa81bf0de40d640398aa2037a007c039001d000e239800281a3079c068424988fa001a09bc28b026e0922082c46922160412150c4f7065501ae0358e3883f70854454416388f207ea09bc1370542058a11ec0d5022508d61cd80d906b104d600385ef047a1fec09a41fb8bde07ec349410b8662166c0da87170ed901ae0358006807f08d4085803e84fb0fac154425387d609f2088c3eb022106961f5825282770fac0d2413587d604ea001c0030269030e1f580c281a3000c068402187d60082207c3eb0a0106ce1f581b288130fac204427b87d609ea0acc00302b105261f5814886bf0fac1af418f87d6063a09ec3eb02790e1e1f58386810f0fac04340e587d603921b5c00306d5101e1f5846a82730fac09c43fd87d611621fcc00308950fde1f58a6487db0fac46943e987d628921f3c3eb14a10f961f58a6087c70fac52943df87d6295a1e7c3eb14b50f2e1f58a14805b000c01643c987d629a21e3c3eb14310f0e001854487830fac52243bd87d628aa1dac3eb14810ebe1f58a4c87530fac523439f87d6290a1cec3eb14510e661f58a8087270fac544437787d629ca1b1c3eb14b90d861f58a1286b70fac525435587d628b21a8c3eb14450d361f58a1e86830fac513433f87d628c219ec3eb14750ce61f58a10866f0fac51c433587d62a3a199c3eb14910cb61f58a1a864f0fac536432587d629c2191c3eb14e90c6e1f58a3e861f0fac546430b87d62a0a184c3eb14ed0c1e1f58a5886030fac51042ff87d629ba001c3eb00050ade15b883685cf0b9c77942f982a60c62173ce6904a2374a172c5610b45099e13a83c280871084003403b80861b7401d4107878a1f3a056c4f708fa17bc1338003015a0a642cf8471020d0b6619a8df285ab3af475f86dd1d710b167a98f550dba3d32160c6510caa0d2a15ec1e9000900ee01d903e85532ebc5cc846514c10a6623e869281ef436407b42958bfa22c213eca6114b6137c52c426f80120012124c427051609bc904424589e22c920afc2d502bd08861eb887f1b49070e0e180bc83db3ed48ca899e839f155411441b18d3a1a843518398833b002405440df85ba037a0c6c82d1046400205bc0b705d20b447134167833a0a220a9c0eb02f6047a094c7490d4e428c2894117900a16b40b5411194f611641248087028e0ccc71440b381b602962ff9021116d00fe01f8e1a80130fd41fd80a507fe0fac2af866f0b22002425290150afa31342bf8563086a10fc0578275003202cc11882c301e70d1417040199b4200262b1859f07f602941ff83eb0006044429d86610cb603cc1a482ff0532059c14a81530ff61d4c25284db095210d421f80af04ea09e4455818d0552002400c40f3894a0fd41fd811701e6044433080a5086a10fc13c81b11121045e088853b0cc20fd41fd80a507fe129421a843f022e104c118860f048a0d8208bc27902522242088c59f07f602942af902d094a10d2059c4f1083e0e740038a7b0492052419b81cf199902961fd849b095212941ff81170a761974330865b01c2187c0888435087e02cc0fd80a5083e12ec15e834305ee088413e81ed0f4e0cf420e8e2505b23b1a0f6c89f03d90af629a834905fe0af208bc5630abe045c34442bd88e20af208bc4a5087e0e9c2af8117202a15f42bf808d0511045e1f58003022d04a61a48de904f204a215cc2c1057214b4162927f0ac21ce2162c2c10ac22032160c2c1071a136a160c55d26710ae62ae838926710ade7fc8228853b036483d427d9cee398420e8e6884c3385c12a8e3884a70b0407286468467119c64c421d845a0a4a10bc74b065a411210ac7a90fea33448369124841f4c0c6ef42098bfe1d3489d41fb85320fa47e441b1815204a6094861107d206c2094c5ed04ce000c09441f5871a0d120f6cf1d0f163b8a0f4c1fb002207d205cc3270171077619b859b02f20ebc38b86c681eb0a4407a88af01190766276870e838f11cc00341c595822a5c2728ac6835f0bbc71340bf817e05d20d2c209040e29d20cfc4170645066601b80431b7105062e78523028501ce0398140832b071c7d0418988d207a20c1c7470a0905ae10b816a8217010c085401f8ac2427a00ec01d003d0176025805c812308642a0400f8122) (ReplayFast.packedGroup 6 0x388c1eb8059100a203c405880910221dbc3bd886110de01ec71282731c563f947db86df0a36148c2d58e31012e021405e81f70402010c315908b003643646d683130b2247f417291cf0b02153a04bcdf70b2200e408080fb079a0fcc2a7867d10861d1c052407b87ae2024437880f0ef6201440b855119824cac83491d9242a03fc8704041a1b2164401c80770a5e02dc13f8273078a155c0c5852102e20f5c402880f1012205c3bd886f008236b47138e2504b2086c3278cc1265641a48ec9215207a0e8c07f81ec80830b746e68cef055a3b1a01cc0971e4a01ec7aa854d1c7a010400280a900ee3bbc13f8281059e0484709801f1e060f5c40288170072378c139801f1c260f5c40283c51db208ac99540a980f6001404b8f551e4a07a41528f0304fe0a0412b8e13003e378c1eb934f100a09cc1488817262d025e03d8001053d01ee03d80eb02960ffc055808b8036055a03dc07b003e062c14082a480f7158486c85951c26378c2c88f251a4638f41eb82ad101e3b643bd82731e2a068c1fd9159000d01ce2b1801e807307a49a782730522099476c8cd700723b1a027c01b00660e340068001068a0b8415c82e2806b00cc01a838d001a00241df403580660a1400f838d04f21b44006800109b60d146e78e651d92090c01a82b6809b003414440338002006c2b1800d26721a1c079856309ee12f499c86850d0e00341448cb1208e47a4161834303c21b048fa80ef05550036006827f0506013427b91bb0e0d003635d8073001a09fc01082a5074e0af2006c6bb00660a0c00f82750042003471e86df009d003635d807300660a0c00f827504fe003403d8ed91e4a154c020841d207e201440488171f7221bc06a842f0852001c79d911708c6119c8eb833680f7006c141827f04ea1aec0398033001a007c36f807b1d9a16b421784291f6e001c78c886d01c604e203dc283003e1aec03980330dbe09fc13a800d086216b42d58134801b007c00685230b5a3b3476c8ed30082050a006c021095a035c00f800d24223c92006c01f0aa210c478f81a70bae21cc3f9800d06fd00ce13f8033074e3c42019c283003e09fc13a8ecb0b5a008471580011ba200cc782814f000e10bc00f80d724d501ce35d827f004201cc03bc175017e06bc77740738d7609fc13a8283000210141d381f901ae099c2178400809f38b471285530599012e02580210ac614fa025c5630012007c253805d009e09e40bd804b1b7239e47348e731cc21b74131404f80360fd42538563000e007c02e80090e0e035c09c8441009e36e47348e6b006e488481f805b0a361ad202ec563087d012e01d804a809f0354089803b044a12a4025c11f00961aca01dc00100ba158c00f803b009d01762b1804b0002158c25486631bc600d411487b920ba21fc792403b81aa4a9c0978315094e017411e849d095215541128227032e486c1ed8805105e01cc13c807705b600ec7634077803612a47a5829f01563bbc1a284d321ce3134070921d07660ec41c0838d09761b3c0aa4073844a06541c182d31ddd013e244804f00960b6c112805f000a19c424f404f844a12a4244829e8097129c24e8001113e007c2a88dd31e3e3c7401a86dd0c9a1a0444587bb039d007e00f80011bc1007e03b801f0836022c776807b003e01dc027804b1eae064c3278f01093a3d240958169012e201481b8345023220bc1a187e105ee12ec65f82bb05ae0d1c7898131071a0ecc1d8905100e5022e03b808b1e0207a404bc04b0009022e03d804b003e12a40c9407b80963d4c0568077003e022c03b804b1ea63c8c7b3880b10c2203c3bd8805105e199c00f80211c2200c41278ebd03d23bb4327849d1e92487433f867d05ae3c4c13984a71dae3d3c27191d880ef012c03b931480970fec00f807b004239dc0258f23006e0f5440787bb001203547ab927b0b5e075a03dcf23000e384403d8f01031639dc0ea80a91dad01ee03d83948117106c7ab407ba10a007e00d80011bc2007c03d8f5300123d5c7918e3b031639dc1238ebd02e6055c776407b8002164400f8de104aa39dc03d82bd1dd901ee0008f231c76378403d8f5704aa39dc68e809702be384413f8f1280f7199c0008f231c763b0c40280f70b220f1400f8de100664c54149808300f61aec0f48e1103b63bb4045821b02423d3c3ad809508423ce207bc00125f63c8c00f8e3b052607a477680f71c221aec13f8f5702be3c4a07bc0011bc2199c7918e3b1d86203c3bd80f701263b5c13981c303463c4a04bc15f012d03de71d80011bc200cc05d401f803600046f08f0101ee095c1258f53003e3af207bcf011cee00041288de0815b095c78040a99e4600240c58f571cee10445e0889f048e3c4c71d81d702663af200dc47d0d2600240548163000211f44c7860b035a02b42f780f71216006c87380e882c70d142f7847d015a10e40b184db0f2a499421f8001094a0a9a0e5c01b046e09c20cec2b324fe0a5a0b2c3e5079e0d546d583e6815b0004056415386da0f9a056c0ad033a0a6209ac4291d9d02b61a4829903c605942d081630b0602b430f800907f60fd400381e7026a09243ab901707760e040d681df04fe054c143810904f609f40e5833b089e240455c83e1158109261fb84d708ca0d920f1c5ef1e023bcc2a98dcf0c3e21fc404886f0492)) (q (ReplayFast.packedGroup 6 0x1b6099801d000e01b41e78ac102660e84084406d88e62e4a01bc0011b9d007608480cf08c2158c0eb81d9060e0f3c00e803709c201b201bc56308c200748ea840309ee1b4406783df0d1a075c0ec8307079e1d1c01b8629013a214c4278893107e125c7d4866f07ce4ce41508367211a041204ec02700db13c40c740378d1a075c22085631f1600040368df502c2080c01b851107aa214c402880b1072224c4088861097207ac91a8543092d007606783df0d1a11842b181d703b20c1c1e783e504a61adc068809d01ca17e4300801d076a0e1422d83dd0806105c25a848701ea063c33b817c81eb066c27c8159088e394a072c4610ac6075c0ec825307ca0c1c1e780e509f2365c105820300d903961f286b7079e063c1c381fd04161c0c1cd80e5080d027606784610ac6075c0ec830707ca1adc12983df0d1a0f3c3a38623013a1b7c195908d031e0414840821507ce04b4072cb970769034606784610ac6075c0ec830707ca1adc12983df0d1a0f3c3a380d101ca188c36f908d065604140c781fd2102082c1f383811a910396230856303ae0764067825307ca0f7c3468307079e3e2c6b3800109f2129c03680e51be23934105816d0c4a1022068c09d1f1612947c9409d8e8e18a43118497071e22640e688570139033e2348b9b250e01b205bc0c7033d0136026828c80c702dc5f08323026a2f6c23480cf164a3f1c3a6813b00c645345ad4063816e2f84191813517b611a40678b251f8e2144431884f0fce13943a6829109da03445e181d116ae36ac28b86b9019605fc13285cd00c61ba2068c0b717c22f6c0678b2509ca0c8c09a911522262f44201818c819f13d40678bd108263ec40c8872901a211cc7df40cf89ea158c8808135064610545ed40b7848a041409a8bdb0e9a0c8c2348adf028e2f4c26d84c2811f166c13b4081816e00e203fce71250a39b203ed03f003d01d6010843e80e30f5c1ed80371b45012e1ff83fb009501b656083cb08d2050a035c4690e9a13ac6b940498a9201fc26a400f801e374c2b1801f000e01ac3148549001e012400284011b760034704832102ee055c766827304d23c140c5836f06e20f4a035cf21001f158c00f8553078a01241128313000e001411681e900ea40fc407877b00e218a41078f9d1a2a096c10d87bf001a383c81e831122b20eb476a807d03ee023c139800f1f3e01ac0d484a700d901c6024807500e2158c00f8007207e2024437880f0ef6154c00692450a32146c04080cf1eaa378c2ce840b0622456436692cb02ad0206006856324d2384a03ac03d006e00346d140718cde012400281e9045a001c2b1801f044a0c4c81f8805101e2024417877b10de01d40388ddf04b6045477587c5093a00843fa8f471c1e48748f09159224a146203ac563003e40fc404886f0092055c0068519083a1b7c1028273092901c62b1801f207e20244378069a48a146428d86790b3901262b1801f000e10040348db91cd239d40cc903f0c522014404824f105e21bc72b810101fa401c024866f0296129c0db8e728093401c24f807509a616345e78dbb1cf212a470b8049094a126c07a85151ce23e5c1a2810f030e01c432c871b076207040f784bb01020f0c1ab90508203100403480070ac6007c7348db91cea18a41278e57033240fc402811901fa401c17b849f18d639c428a837d088211bc0808df9085239cc0a0849b1cf101a601d803f00d2158c00f8e9704521ee482e903f0dfd01a6034803b0802001412a90070e1501a601d803f0ac6007c7908e39207e203c3dd80691e22227c3ed88a5004719840118689098a001200dc01b05c9044600d8110821f006c087415b8036056a0f0c01b05c1052600d8148831f006c0c740878036021a0edc01b0b85075e00d83fc81c3006c07041d5803617aa0e7c01b18a106e600d8c4c835f006c98c41ad803644c20cbc01b213d065600d83e88327006c588418b80360f220bdc01b16a105d600d8ab082e7006c571416b80362cf20b4c01b15e5059e00d839882c7006c1c9415f80360dda0abc01b06c5055600d833c829f006c591414380362b0a09cc01b173904d600d8bdc8267006c5d5413180362f62097c01b154104ae00d8bd4823f006c5b340ff80360cd207dc01b066503de00d8b6081e7006c58040ef80362b72071c01b166502fe00d8b44817b006c5a140ad80362bea054c01b17bd029600d8bf8813f006c602409780362fc2049c01b16d1021600d8c0880f7006c5d24073812606e202cc2f10071010e6f186dd1bb9010679886dd1e5500be2b19338802b164486c8041055e0054152827f04e601cc29080390b9200bc1cb804305d2015e7168dad1bee01ec71240439b9e38a47798e051d92015c032402f9fea0ba47168df70eba389200ac01b008215842b19083002a00bc0b382bf01c2027c16483b307121d62017c039005e0bbc8418015002601040f4818b074e158c12f82731e0a3ac47ad88051022010c06b80590ba620f42d28f0907ea153c421844108421e7a02cc0390cea062c2a885cb02d60fd42a74043803600e47ad880910de202c43088050f7a204486c82ef1ba233e42a884310a32146c29185a90b4e19f43a380e105ca0b1c2c082f70a9e41bc4218e5b22be1a340f9402f8072062c2a89083005e01040f483a7055e43647168dad1bee) (ReplayFast.packedGroup 6 0x740a484610ac6076419582ff067e138401983090093013c2dc4035864a135c56d802f81060d1401b402b81fe058c0b38cb522ea1702012c15b01862a741a983a101364a1c5f14003832a00ac196874f005e009419c8003060206041a0801d07ee0dd410b92b30162037c1ce84f70ac60d445fa90e2805700ac017c0030602009419c84e106a100ae015823b073a0d44012819500562e5c1b086010736158c0018301067200bc2308341003a00ce35b837b03f641d2017c00306021adc01281950e9a0ce46b9884f06960d04346834c80570d441e3801d004a0ce4015839d06e6000c18086bd0ac600a42308215115241d41a0402b804a0ce41c684f7003a0dbc78740038006158c024808680070d440ca8003073a009419c8fc710a621544498865003a042c1a040298f4a0072001c3510d8613cc972832d00060fdc01540038006021a012c025005206fc180402989e20e741a881950e9a158c35b84df005222a427c91010656100c23081c880530d44278839d09be1adc00e834109f200941068679032a41941b89177078d009600e834109e20e741a8832d09ce0d3200ec02500a60074084806d005204141ec83ca8053009401484f106aa00bc03680530e9a00742b18cb1071a028c1898032805300940298563003e0f9400e806d021200d41aa80611f8e00a41da40618522014c01283e50b9a00bc1f6801d00da0d540fe84e51f8e084403d884f10a204143f3902310c62e5c1f381652072040432988b08067013418383cb04be13846b98853109e42543f3883f04760f9c35e825d063e06140d180b90986088a017c02f00a600740368735005500be0848025006a0d5403680530e9a0074082806b07ca028c1838d7310aa21940308105004a01ac1f28563071a0134136904703be32c45cb80330686049c05a802e80d704240368025006a0d54029801d1f8e032c42a83e710ca2e5c030c183076900d601a8109004a014c00e806d0ac60f2c0308105224e0d9c278804d07ca09a40a94061824600d6084802500a6007403683b5079648fc014c85510ca060a012c02900da014c2b184f709e201bc030802909ee00d4029801d00da158c0128b4b169a2bfc239850709c200340f8402580a60074012810500da01ac08440618052158c27b806d00a60184037c9d10162105421e40618052000c029801d004a041401a806d0212081c0308b4a80d7081c030c60102f100a601a8025020a01b4029801d0ac600a48818b5500d601845d484ed009203445cc406180a601b401281050052440c2708ba909ba00d45aa821303361d3400e856300922e648d58403222610f40e98060809311cc0ec402980da081c029801d0ac6007c04e80290092039437189b3158d012606c80530c020094082806d040e0074064821d0d5100a60298025020a1ec43fe88650ffe1e1400e806d0e9a17c40148189109a404440d8049158d0096062838d004a01ba062c09d00a601b42b1804d04be41340d587d4804b009404e86d101890096029809d0c0201b43a6801d004a1f544408895043a18d2062c053003a01b42b1838b037e0424026825f209a1f5442b9001247e472a04ec03500a601b407a8aa6804b014c00e806d10ae1e1441290011f8e062426e802501620272037c06d00a6042404d8ac6806b042401a806f00a601b407e838d09ba031407840fd806a01bc26e80c500a601b407e8cb1023103f62b1806f006a1374062805300da03f425e811981ea0712087c3f9087903f62b1806f009a09b401a84dd01fa1c1c259834304720daa07ec109006a137403780c500da014c078c09b038903167218f6307161c8c078826b266d02762b1843d0806104c04e406f80da081c01a810500a6042403780c5003a0f6454b83d109c22af489b8abe818b014c00e806d09ba1d342b1839106f21c1a037c10900a6041401a806d040e1d3400e859b0e6a077426c80c10dba2e8201ac05300da400442d8801018a04245cb803500de01b4029900110aa219442888632046213c1488207003a026c0da87170bf2460456389051572040408d8a96806b01b4029900110b6200401a8cb1018b041439a87b0806b00d4037806d00a6400442d88010ac60c4c3d88105172e0e34093804d208e09b40ef9339016b0dac2c2824c805f0e34017406f80de01b402980f5156d01be03680532002216c400806f063a0412037c0b500de0d0c658406f80da014c800885510ca0074037810f173101be0298b97170201b4800884f107e01bc2018fa908262ea205ac0c5172e01b40299001109e20fc42a80b5160a03f4584806f0806104c7d48b0c81fb219400e810e816b2e5c036805320022154432884f107e0a4400e80b501fa2dd4087c815021103f60378403082644945bc40b5a00221444319023109e1f9c103874d0d722c5c8ae899f1b5640e41b988b520ca02d40908265056a1f343e5879110c2054433f80fd0fc904063f3874d162e1ae481c915d06d20dcc6d586e520ca193c14a40fda002214c44990950e9a415412790c481eb026c08440e5a6a21d348a6407b8b2617f492c405380da04243a4805303ae11840ab82070ac60764195807b032604e40c0891310a6216c41c814302ae058425c823507ba43f40bd405380da04240ab80530285034606d874d084d033e26e90f8813b0d540c9882d1611))) (q (q (ReplayFast.packedGroup 6 0xac40104023843e1004212802300a500860008021001d00b62b1801d00620a3c145812707020ec4024814b000212940338f9700a20d0c0028303060a072c29880a700c600b40a683a480930a3c1d983b10702012409b4057801a0c4c01c82a50a420ba4168827300ad00c626d8030808b00340008d151e2209cc03540318ac6007c02286d1068a00dc000804b1dfe00342a48e0500623bcc110926b101616b44258ec904e63bc427b83a51dfa12ec7f140458ac600741a2800b0096003403780a100da0112037c04b001a0a94036c27300ca147c7fa406b9e42383c71c8ddf055a3b52003c0b5000d008e011807e80c70474003406194be001a02fc26d000d01760118e6880b3008c70b40538046398a025c0231cc9010e0118e60806b07fc01a404182d2166c57a4023801600740218009004600041128041093e09540444043804608940a5402f865200ba020c023044a052c00487da807b036406e80ba804700041128023003a00f425480090d320bac249403d807a008c021808b00820072021c01d00460004112869905da0a7a020c001044a010417680aa808300041d5403d8046089400e80410631008e005803d00860024011404985fa0012021c03d0083000411280e900be157c0cb403d8002089401e801d052e0164130808b204d00f601e822501d6227a01ec001044a0b9a01ac0cd053900560049085002a0072014c001001d009e5cb8007804e00740038029008200f4025803502de010a01ac03506b100f600385630eaa403465883ef0d8a0bec1374035807a014c272805d00062acc2348679006901060038041009613c41c68cb10086013c27b80490401010600385630082010c06a838b009a47c4527404180a60174020835880bb020c1ad92cb06b1014e07d808302e9012e1d780831569010e1de8083152901060018b57155500a619783311565009e003802700820e341c0838b000200740148043028a166c04980f3259605d2021c01d001203840ce9085002900a608f835b16062d645b584690051010602080270002010c6e8801d009636b40a381a3034e05d436d80028097007408984a901cd010e07983bd152a026c5814041800e158c026819b01aa00046d181bb1ba618dc06a8da3041a02546eb822f23e100f610382030005009e01e8027075207fc557403d800e0e3400e80f716ca2d8c2cd86790002377c0048de2804f001c07b83a90ac6013400f8b630b3601e45ae8001028a374400481b9016e378c13886df05422d92003c041000e2d8c1d48aaf250e2d7a003c02f00821d3c2b186ad081e1ffc42b803d07a2001c2308469081a0e7c1de81d9004e0f02003c041005e0f441ec800708e62ab201ec02f00022acc01e835a808303ec017800102ea00f61a282d88077005407540338afe023400c4025852247c2010c4730049002e253800b006600ec0108563003e000420d91b104ae010a010c0330042129c02e849d007600cc01080010016158c00f8041006e374c6d1803d07ae49ac405852310c23a1c2548de28083158c00f83f10076002c0208ef51e2e3d9c910880b0a46218474384a91e6101062b1801f001600cc000802100760fc433380410c42189c025805319e638147798efb008e06f47b39221080612bc402880f0b5216b4408882f0ef60d3c7649235104a02bc220882d08a1014e12b800a80831464438905d00e23bcc12b8dd2807700cc000800b094e012c24e800f07e2014c22784a90ac6007c22e801d0002035c02180410ae200ec13980610dba19d40488ed280c33c9412c8ed8807712a42b1801f08ba0074010813f0b9600ec7a88f1f1c1a19d4083821b000a3ba4262903680a7018401984a70002012c00784610ac6007c1898021001604fc0298063087a01ac201806d061e2fdc57b81ff0f5620b2036c2090006130c185406b815a027c26180a480c70754313808480a70004025800f08e601842b1801f0016014c313809680a70184000804b001e1184189813f08e6014a030c4a70091014e5738bed09862f92024c4a90ac607d4383403b8ac6007c31086270b96158c06b83670002007c021801d0cce0c4c11286dd0daa3c947098d231e960bd412787dd05aa0d2c16081e90ade041c10d8eee80670004019804b00bd00ce00584a70ac612a401d801f1cf238640008db91cd2066491082df0a46166c845400b8002012c0058e750076017a005c03308c2012c6ef84a71e9a345409f82250042383c790803100920c4c2b184a9093a007c21982c51eaa00747a3903f24d60b7c3268805101616a42d3882f10c2334c3a383b70c6a1a3443d91cd091a1f7c00582a305e501262b1804b1dfe00cc790802108c2007c2a9807110162024430886f094e012c7a68d15093a12a47a38f551146193466981b70b52169c0d84033894e158c03a804b001e017a017c02f0066158c029859b035a0124030806300062b6429b8ce9019e02ca031c02f00a60124030859b036600cc19d809b01820c9a030c32515b60e845e64053836600bc019856317b60c8c56f808300a6071c5e840538646018c06d82330d7e1df426e8423103e20b42019100809300cc0e340358b36494c38b8128805f04d40af81cf005e03ba019c461029200d409a8053029e0074098856303b204ac2708033009202a2029c461065500d601a84690646) (ReplayFast.packedGroup 4 0x841c08515001e100400384210219008600182e30ac6015c00f400f8062000c658801d006e38a40078083028e04f4011808f0635003e1718273001a158c77f8ff500ca011c3d28040800f0204001c03102ba008400685630062000c1c6804d000e4ce48f486c50de2009421e40078ac600c4001838d208e077c0268021004e017c1a180072671000e010800d003a158c0018313068600a400282fd003e1184116802b0866003c08a402b80ce46ec0088530801f1484297817100720f6c40788090ef621bc01e80690c020a6c313859b0faa04f442b803506be0102001c01d005a12943378031004e008400680010626003c230802b0402000c0118049062e132c2cd8502809337447888e071e0a020c0e1400380062a7c55184cf025d00ae016849b0ac60084000800f07e2113c230801f003a159c3448649094a0034189803106ce09cc1d9804500c2068433385f9087a100c02481a5009e020c09e859b0055013e6ea8da322f2372a024c0030082076c89d8ae50b3605ca016c5630866008400e8343000a0bf40068563003e148403b852f02e200e41ed8273100a205c132845f1c49008e05f80e302aa02f4266816a804300b42b18e97003a00c4000804f000a1bfc01f83db100a20bc1a182fd02060c0c252849b0c5e034c063802302ba)) (q (ReplayFast.packedGroup 3 0xc00a800b003a000c00480ed00060d141c083fb07ea001413c8003007e00740048563068610dc00f80590072017407c807d0086015421d8675022d00162b1828b046213fa001c00b0062000c7b18001000a000c0188cb1000e00341dc83bb00ce077c39082e301420c3409291ba801b000c0188cb10ac60e04171800d04e6159c8dd80670d123e5c0088013048214c432d82e30ace1614030830d094a07940874007803a000c152801d000600c42b183670702001c6e3801f01d600e4040804508ba015c0068273047e00dc7148e051dea3b2477d8521089e016c2b8821900e5001e00e803100060b8c13980610222) (ReplayFast.packedGroup 2 0x50002000c0038cb10031001e005800e800300040018009210a002400e8007000600140068017000a158c04c82ca8013000c004800f8006001401d801c801b157c0f04007801a000c8428006801b00740018005000e00ec00181af0066006a003c01d000a00bc02540058002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28755 : (runProg 6 (evenMask 217) (s28755,get4 s28755 0) p28755).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1.H2 := by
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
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
  have Z729 := (m.upC 14 0 [15, 30] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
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
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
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
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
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
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3365 := (m.bitC 4 2 (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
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
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3918 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z3919 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z3927 := (m.poolC true [28] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3958 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3971 := (m.poolC true [61] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4389 := (m.poolC true [25, 38] [16] 0 0 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4397 := (m.poolC true [25, 42] [16] 0 0 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4409 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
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
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4637 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4709 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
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
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [30, 46] 0 1 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5898 := (m.poolC false [23] [30, 46] 0 1 (by decide))
  have Z5906 := (m.poolC false [27] [30, 46] 0 1 (by decide))
  have Z5910 := (m.poolC false [29] [30, 46] 0 1 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5926 := (m.poolC false [39] [30, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6177 := (m.poolC false [17, 23] [30] 0 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6293 := (m.poolC false [20, 23] [30] 0 0 (by decide))
  have Z6295 := (m.poolC false [20, 23] [46] 0 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6307 := (m.poolC false [20, 29] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6349 := (m.poolC false [23, 24] [30] 0 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6353 := (m.poolC false [23, 27] [30] 0 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6357 := (m.poolC false [23, 29] [30] 0 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6389 := (m.poolC false [23, 51] [30] 0 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6393 := (m.poolC false [23, 53] [30] 0 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6397 := (m.poolC false [23, 57] [30] 0 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6493 := (m.poolC false [29, 33] [30] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6561 := (m.poolC false [33, 53] [30] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6693 := (m.poolC false [45, 53] [30] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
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
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [23, 24, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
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
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h20 h24 h86 h88 h90 h100 h102 h106 h108
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u84 := (R u20 Z970 20)
  have u22 := (R u86 Z1076 86)
  have u98 := (R u106 (R u102 (R u100 Z1749 100) 102) 106)
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u107 := (R u108 (R u106 (R u100 Z2270 100) 106) 108)
  have u112 := (R u108 (R u106 (R u100 Z2279 100) 106) 108)
  have u124 := (R u108 (R u106 (R u100 Z2282 100) 106) 108)
  have u76 := (R u108 (R u106 (R u100 Z2283 100) 106) 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s28755 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3619,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u15 Z764 15),(R (R Z4714 u112 112) u124 124),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u100 (R Z1867 u98 98) 100),(R Z5868 u124 124),(R u100 (R Z1867 u98 98) 100),(R u100 (R Z1867 u98 98) 100)⟩,⟨(R u63 Z2815 63),(R (R Z6932 u24 24) u88 88),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u20 Z155 20),Z3831,(R u20 Z155 20),(R u20 Z155 20)⟩,⟨(R u86 Z1120 86),(R Z4891 u107 107),(R u86 Z1120 86),(R u86 Z1120 86)⟩,⟨(R u102 Z2072 102),(R Z6132 u98 98),(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨(R Z2990 u42 42),Z7220,(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨Z366,(R (R Z4065 u76 76) u90 90),Z366,Z366⟩,⟨Z1371,Z5099,Z1371,Z1371⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z6367 u24 24) u88 88),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3225,(R (R Z7510 u24 24) u88 88),Z3225,Z3225⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4406 u90 90) u112 112),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u86 Z1528 86),(R Z5531 u90 90),(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨(R u113 Z2623 113),Z6608,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3394,Z7709,Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3683,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4746 u76 76),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u102 Z1952 102),Z5956,(R u102 Z1952 102),(R u102 Z1952 102)⟩,⟨Z2860,Z7050,Z2860,Z2860⟩⟩,⟨⟨(R u65 Z225 65),Z3873,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1171,(R Z4918 u76 76),Z1171,Z1171⟩,⟨(R u106 Z2169 106),Z6184,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨Z3084,Z7277,Z3084,Z3084⟩⟩,⟨⟨(R u1 Z414 1),Z4130,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1401,(R Z5144 u112 112),Z1401,Z1401⟩,⟨(R u49 Z2517 49),(R (R Z6396 u24 24) u88 88),(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨(R u127 Z3249 127),(R (R (R Z7528 u24 24) u88 88) u98 98),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z686,(R Z4492 u107 107),Z686,Z686⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5576 u90 90) u107 107),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u100 Z2685 100),Z6715,(R u100 Z2685 100),(R u100 Z2685 100)⟩,Z3445⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3735,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z967 u84 84),(R Z4799 u90 90),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1977,Z6007,Z1977,Z1977⟩,⟨(R Z2908 u88 88),Z7100,(R Z2908 u88 88),(R Z2908 u88 88)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),(R Z3958 u112 112),(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨Z1277,(R (R (R Z4975 u76 76) u90 90) u112 112),Z1277,Z1277⟩,⟨Z2303,(R (R Z6238 u24 24) u88 88),Z2303,Z2303⟩,⟨(R u127 Z3152 127),Z7331,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z460,(R Z4184 u124 124),Z460,Z460⟩,⟨(R (R (R Z1443 u76 76) u90 90) u124 124),(R Z5189 u112 112),(R (R (R Z1443 u76 76) u90 90) u124 124),(R (R (R Z1443 u76 76) u90 90) u124 124)⟩,⟨(R u113 Z2537 113),Z6468,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u63 Z3266 63),(R (R Z7549 u24 24) u88 88),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z720,Z4542,Z720,Z720⟩,⟨(R Z1657 u88 88),(R Z5650 u124 124),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u113 Z2739 113),(R Z6754 u98 98),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3510⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3774,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1037,(R Z4825 u90 90),Z1037,Z1037⟩,⟨Z2030,Z6068,Z2030,Z2030⟩,⟨(R u113 Z2947 113),(R (R Z7188 u24 24) u88 88),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u15 Z318 15),Z4020,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1300,(R (R Z5032 u76 76) u112 112),Z1300,Z1300⟩,⟨Z2352,(R Z6312 u98 98),Z2352,Z2352⟩,⟨Z3196,(R (R Z7490 u24 24) u88 88),Z3196,Z3196⟩⟩,⟨⟨(R u15 Z519 15),(R Z4362 u124 124),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1496,(R Z5503 u112 112),Z1496,Z1496⟩,⟨(R u113 Z2571 113),(R Z6548 u98 98),(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3321,Z7585,Z3321,Z3321⟩⟩,⟨⟨(R u79 Z744 79),Z4646,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1783,(R Z5752 u124 124),Z1783,Z1783⟩,⟨(R u102 Z2787 102),(R (R Z6804 u24 24) u88 88),(R u102 Z2787 102),(R u102 Z2787 102)⟩,Z3572⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3635,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u15 Z768 15),(R Z4724 u124 124),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R Z1892 u38 38),(R Z5872 u124 124),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨Z2829,(R (R (R Z6949 u24 24) u88 88) u98 98),Z2829,Z2829⟩⟩,⟨⟨(R u100 Z180 100),Z3848,(R u100 Z180 100),(R u100 Z180 100)⟩,⟨(R (R u86 Z1124 86) u88 88),(R Z4898 u112 112),(R (R u86 Z1124 86) u88 88),(R (R u86 Z1124 86) u88 88)⟩,⟨Z2102,Z6148,Z2102,Z2102⟩,⟨(R (R Z3013 u90 90) u124 124),Z7227,(R (R Z3013 u90 90) u124 124),(R (R Z3013 u90 90) u124 124)⟩⟩,⟨⟨(R Z379 u24 24),(R Z4076 u76 76),(R Z379 u24 24),(R Z379 u24 24)⟩,⟨Z1388,(R Z5107 u90 90),Z1388,Z1388⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z6373 u24 24) u88 88),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3229,(R (R Z7514 u24 24) u88 88),Z3229,Z3229⟩⟩,⟨⟨(R u79 Z645 79),(R Z4411 u90 90),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u86 Z1535 86),(R (R Z5538 u90 90) u112 112),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u113 Z2634 113),Z6632,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3408,(R Z7750 u98 98),Z3408,Z3408⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3690,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z889 u22 22),(R Z4750 u76 76),(R Z889 u22 22),(R Z889 u22 22)⟩,⟨(R u102 Z1959 102),Z5964,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨Z2871,(R (R Z7083 u24 24) u88 88),Z2871,Z2871⟩⟩,⟨⟨(R u65 Z233 65),Z3878,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1179 u88 88),(R Z4953 u76 76),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u108 (R u106 Z2178 106) 108),Z6200,(R u108 (R u106 Z2178 106) 108),(R u108 (R u106 Z2178 106) 108)⟩,⟨(R Z3094 u44 44),Z7292,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u1 Z424 1),Z4142,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u20 Z1405 20),(R Z5166 u107 107),(R u20 Z1405 20),(R u20 Z1405 20)⟩,⟨(R u113 Z2525 113),Z6404,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3254 127),(R (R Z7533 u24 24) u88 88),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z691,Z4504,Z691,Z691⟩,⟨(R Z1628 u24 24),(R Z5580 u90 90),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u49 Z2705 49),Z6731,(R u49 Z2705 49),(R u49 Z2705 49)⟩,Z3456⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3745,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u20 Z974 20),Z4810,(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z1990,Z6024,Z1990,Z1990⟩,⟨Z2912,Z7121,Z2912,Z2912⟩⟩,⟨⟨(R u102 Z286 102),(R Z3976 u76 76),(R u102 Z286 102),(R u102 Z286 102)⟩,⟨(R Z1286 u90 90),(R Z4980 u76 76),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2319,(R Z6256 u98 98),Z2319,Z2319⟩,⟨(R u127 Z3163 127),(R (R Z7399 u24 24) u88 88),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z473,(R Z4316 u90 90),Z473,Z473⟩,⟨Z1452,(R Z5418 u90 90),Z1452,Z1452⟩,⟨(R u49 Z2542 49),(R Z6493 u98 98),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u63 Z3270 63),(R (R Z7555 u24 24) u88 88),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u15 Z726 15),Z4550,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5706,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2753,Z6768,Z2753,Z2753⟩,Z3521⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3799,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u86 Z1051 86),Z4846,(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2050,Z6091,Z2050,Z2050⟩,⟨(R u113 Z2956 113),(R (R (R Z7205 u24 24) u88 88) u98 98),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u79 Z334 79),Z4032,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1304,(R (R Z5044 u76 76) u107 107),Z1304,Z1304⟩,⟨(R (R Z2370 u38 38) u42 42),Z6336,(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨Z3200,(R (R Z7497 u24 24) u88 88),Z3200,Z3200⟩⟩,⟨⟨Z567,(R Z4374 u90 90),Z567,Z567⟩,⟨Z1501,Z5507,Z1501,Z1501⟩,⟨(R Z2593 u98 98),(R Z6563 u98 98),(R Z2593 u98 98),(R Z2593 u98 98)⟩,⟨Z3326,Z7617,Z3326,Z3326⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z4680 u107 107) u112 112),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1789 u36 36),(R Z5832 u112 112),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u102 Z2791 102),Z6818,(R u102 Z2791 102),(R u102 Z2791 102)⟩,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3642,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z810 u76 76) u112 112),(R Z4733 u76 76),(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨Z1897,Z5890,Z1897,Z1897⟩,⟨(R u127 Z2841 127),(R (R Z6957 u24 24) u88 88),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u1 Z199 1),Z3859,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1129,Z4902,Z1129,Z1129⟩,⟨(R u106 Z2115 106),Z6164,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u63 Z3030 63),Z7241,(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨Z401,(R (R Z4098 u76 76) u107 107),Z401,Z401⟩,⟨Z1393,(R Z5112 u90 90),Z1393,Z1393⟩,⟨(R Z2477 u44 44),(R (R Z6387 u24 24) u88 88),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u63 Z3237 63),(R (R Z7519 u24 24) u88 88),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4415 u90 90) u124 124),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u86 Z1546 86),(R (R Z5560 u90 90) u107 107),(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨Z2647,Z6667,Z2647,Z2647⟩,⟨Z3418,(R Z7767 u98 98),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3703,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u20 Z924 20),Z4757,(R u20 Z924 20),(R u20 Z924 20)⟩,⟨(R u102 Z1966 102),(R (R Z5975 u24 24) u88 88),(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨(R Z2882 u24 24),(R (R Z7087 u24 24) u88 88),(R Z2882 u24 24),(R Z2882 u24 24)⟩⟩,⟨⟨Z247,Z3882,Z247,Z247⟩,⟨Z1236,(R Z4963 u76 76),Z1236,Z1236⟩,⟨Z2204,Z6211,Z2204,Z2204⟩,⟨Z3124,(R (R Z7309 u24 24) u88 88),Z3124,Z3124⟩⟩,⟨⟨(R u65 Z437 65),Z4160,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u20 Z1409 20),(R (R Z5179 u107 107) u112 112),(R u20 Z1409 20),(R u20 Z1409 20)⟩,⟨(R u113 Z2529 113),Z6424,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3258 127),(R (R Z7538 u24 24) u88 88),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z702,Z4522,Z702,Z702⟩,⟨Z1644,(R (R Z5584 u90 90) u124 124),Z1644,Z1644⟩,⟨(R u49 Z2717 49),Z6737,(R u49 Z2717 49),(R u49 Z2717 49)⟩,Z3464⟩⟩,⟨⟨⟨(R Z87 u98 98),Z3759,(R Z87 u98 98),(R Z87 u98 98)⟩,⟨(R u20 Z984 20),(R Z4814 u90 90),(R u20 Z984 20),(R u20 Z984 20)⟩,⟨Z2004,Z6035,Z2004,Z2004⟩,⟨(R u49 Z2926 49),Z7157,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u102 Z291 102),(R Z3994 u90 90),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1292,(R (R Z4989 u76 76) u124 124),Z1292,Z1292⟩,⟨Z2341,Z6280,Z2341,Z2341⟩,⟨Z3177,(R (R Z7404 u24 24) u88 88),Z3177,Z3177⟩⟩,⟨⟨(R Z483 u42 42),Z4328,(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1478,(R Z5428 u90 90),Z1478,Z1478⟩,⟨(R u49 Z2546 49),Z6508,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u63 Z3274 63),(R (R Z7563 u24 24) u88 88),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u15 Z731 15),Z4632,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5730 u124 124),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2775 u22 22),(R (R Z6795 u24 24) u88 88),(R Z2775 u22 22),(R Z2775 u22 22)⟩,Z3536⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3816,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1075,(R Z4855 u112 112),Z1075,Z1075⟩,⟨(R (R Z2056 u36 36) u38 38),Z6104,(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,⟨Z2966,(R (R Z7209 u24 24) u88 88),Z2966,Z2966⟩⟩,⟨⟨(R u79 Z343 79),Z4040,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1308,(R Z5050 u76 76),Z1308,Z1308⟩,⟨(R u106 Z2381 106),(R (R Z6352 u24 24) u88 88),(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨Z3209,(R (R Z7501 u24 24) u88 88),Z3209,Z3209⟩⟩,⟨⟨(R Z588 u44 44),(R Z4389 u90 90),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1507,(R (R Z5519 u90 90) u124 124),Z1507,Z1507⟩,⟨(R u49 Z2597 49),Z6576,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3365,Z7639,Z3365,Z3365⟩⟩,⟨⟨(R u79 Z755 79),(R Z4696 u112 112),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u108 (R u100 Z1849 100) 108),Z5836,(R u108 (R u100 Z1849 100) 108),(R u108 (R u100 Z1849 100) 108)⟩,⟨(R u102 Z2796 102),(R Z6846 u98 98),(R u102 Z2796 102),(R u102 Z2796 102)⟩,Z3603⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3665,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4739 u76 76),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u102 Z1905 102),(R Z5914 u98 98),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u127 Z2850 127),Z7042,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u1 Z212 1),Z3863,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R Z1153 u24 24),(R Z4910 u76 76),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u108 (R u106 Z2163 106) 108),(R (R Z6177 u24 24) u88 88),(R u108 (R u106 Z2163 106) 108),(R u108 (R u106 Z2163 106) 108)⟩,⟨(R (R Z3068 u107 107) u124 124),(R Z7255 u98 98),(R (R Z3068 u107 107) u124 124),(R (R Z3068 u107 107) u124 124)⟩⟩,⟨⟨(R Z405 u88 88),(R (R Z4108 u76 76) u112 112),(R Z405 u88 88),(R Z405 u88 88)⟩,⟨Z1397,(R Z5132 u107 107),Z1397,Z1397⟩,⟨(R u49 Z2510 49),(R (R Z6391 u24 24) u88 88),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3242 63),(R (R (R Z7523 u24 24) u88 88) u98 98),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z669,Z4470,Z669,Z669⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5565 u90 90),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u20 Z2662 20),Z6696,(R u20 Z2662 20),(R u20 Z2662 20)⟩,Z3434⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3719,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z961,(R Z4764 u112 112),Z961,Z961⟩,⟨(R u102 (R Z1973 u98 98) 102),Z5988,(R u102 (R Z1973 u98 98) 102),(R u102 (R Z1973 u98 98) 102)⟩,⟨Z2886,(R (R Z7092 u24 24) u88 88),Z2886,Z2886⟩⟩,⟨⟨(R Z269 u38 38),(R Z3918 u90 90),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1260,(R (R Z4967 u76 76) u90 90),Z1260,Z1260⟩,⟨(R Z2214 u44 44),Z6227,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u63 Z3128 63),(R (R Z7316 u24 24) u88 88),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4174 u112 112),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1413,Z5184,Z1413,Z1413⟩,⟨(R u113 Z2533 113),Z6452,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3262 127),(R (R Z7544 u24 24) u88 88),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨Z715,Z4534,Z715,Z715⟩,⟨(R Z1653 u88 88),(R Z5604 u112 112),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u113 Z2731 113),(R (R Z6750 u24 24) u88 88),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3495⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3763,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R u20 Z991 20) u24 24),(R Z4821 u90 90),(R (R u20 Z991 20) u24 24),(R (R u20 Z991 20) u24 24)⟩,⟨Z2025,(R (R Z6048 u24 24) u88 88),Z2025,Z2025⟩,⟨(R u49 Z2932 49),Z7175,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u15 Z308 15),Z4004,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1296,(R Z5004 u76 76),Z1296,Z1296⟩,⟨Z2345,(R (R Z6295 u24 24) u88 88),Z2345,Z2345⟩,⟨Z3189,(R (R Z7410 u24 24) u88 88),Z3189,Z3189⟩⟩,⟨⟨(R u106 Z503 106),Z4350,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1490,(R Z5452 u124 124),Z1490,Z1490⟩,⟨(R u49 Z2550 49),Z6532,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R (R Z3316 u112 112) u124 124),Z7567,(R (R Z3316 u112 112) u124 124),(R (R Z3316 u112 112) u124 124)⟩⟩,⟨⟨(R u15 Z739 15),Z4638,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R (R Z1736 u36 36) u42 42),(R Z5747 u112 112),(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨(R (R Z2779 u22 22) u38 38),(R (R Z6799 u24 24) u88 88),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,Z3553⟩⟩,⟨⟨⟨Z146,Z3826,Z146,Z146⟩,⟨(R u86 Z1110 86),(R Z4879 u112 112),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨(R u100 Z2062 100),(R (R Z6116 u24 24) u88 88),(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨Z2978,(R (R Z7214 u24 24) u88 88),Z2978,Z2978⟩⟩,⟨⟨Z353,Z4048,Z353,Z353⟩,⟨Z1364,(R (R Z5054 u76 76) u124 124),Z1364,Z1364⟩,⟨(R u106 (R u102 Z2392 102) 106),(R (R Z6357 u24 24) u88 88),(R u106 (R u102 Z2392 102) 106),(R u106 (R u102 Z2392 102) 106)⟩,⟨Z3216,(R (R Z7505 u24 24) u88 88),Z3216,Z3216⟩⟩,⟨⟨Z618,(R (R Z4398 u90 90) u107 107),Z618,Z618⟩,⟨Z1516,(R Z5527 u90 90),Z1516,Z1516⟩,⟨(R u49 Z2610 49),Z6588,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3378,Z7684,Z3378,Z3378⟩⟩,⟨⟨(R u15 Z760 15),Z4708,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u100 Z1854 100),(R Z5861 u107 107),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨Z2806,(R (R Z6903 u24 24) u88 88),Z2806,Z2806⟩,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3620,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u15 Z765 15),(R (R Z4716 u112 112) u124 124),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1871,(R (R Z5869 u112 112) u124 124),Z1871,Z1871⟩,⟨(R u63 Z2820 63),(R (R Z6946 u24 24) u88 88),(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u20 Z158 20),Z3832,(R u20 Z158 20),(R u20 Z158 20)⟩,⟨(R u86 Z1121 86),(R Z4893 u107 107),(R u86 Z1121 86),(R u86 Z1121 86)⟩,⟨Z2083,Z6136,Z2083,Z2083⟩,⟨(R Z2991 u42 42),Z7223,(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨(R Z374 u24 24),(R (R Z4066 u76 76) u90 90),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1375,(R Z5100 u124 124),Z1375,Z1375⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z6368 u24 24) u88 88),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3226,(R (R Z7511 u24 24) u88 88),Z3226,Z3226⟩⟩,⟨⟨(R u15 Z633 15),(R (R Z4408 u90 90) u112 112),(R u15 Z633 15),(R u15 Z633 15)⟩,⟨Z1529,(R Z5534 u90 90),Z1529,Z1529⟩,⟨(R u113 Z2624 113),Z6619,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3395,Z7717,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3684,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R Z4747 u76 76) u112 112),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u102 Z1953 102),Z5959,(R u102 Z1953 102),(R u102 Z1953 102)⟩,⟨Z2862,(R (R Z7054 u24 24) u88 88),Z2862,Z2862⟩⟩,⟨⟨(R u65 Z226 65),Z3874,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1174,(R (R Z4919 u76 76) u124 124),Z1174,Z1174⟩,⟨(R u106 Z2172 106),Z6188,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨Z3086,Z7289,Z3086,Z3086⟩⟩,⟨⟨(R u1 Z415 1),Z4132,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u20 Z1402 20),Z5145,(R u20 Z1402 20),(R u20 Z1402 20)⟩,⟨(R u49 Z2518 49),(R (R Z6397 u24 24) u88 88),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3250 127),(R (R (R Z7529 u24 24) u88 88) u98 98),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z688,(R Z4498 u112 112),Z688,Z688⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5577 u90 90) u112 112),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R (R Z2695 u84 84) u124 124),(R (R Z6717 u24 24) u88 88),(R (R Z2695 u84 84) u124 124),(R (R Z2695 u84 84) u124 124)⟩,Z3451⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3737,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z969,Z4805,Z969,Z969⟩,⟨Z1978,Z6008,Z1978,Z1978⟩,⟨(R Z2909 u88 88),Z7104,(R Z2909 u88 88),(R Z2909 u88 88)⟩⟩,⟨⟨(R u102 Z277 102),(R Z3959 u112 112),(R u102 Z277 102),(R u102 Z277 102)⟩,⟨(R Z1282 u90 90),(R (R Z4976 u76 76) u90 90),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2314,(R (R Z6240 u24 24) u88 88),Z2314,Z2314⟩,⟨(R u127 Z3153 127),Z7332,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z465,Z4186,Z465,Z465⟩,⟨(R (R (R (R Z1444 u76 76) u84 84) u90 90) u124 124),(R Z5190 u124 124),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u124 124),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u124 124)⟩,⟨(R u113 Z2538 113),Z6472,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u63 Z3267 63),(R (R Z7550 u24 24) u88 88),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z721,Z4544,Z721,Z721⟩,⟨Z1659,(R Z5661 u124 124),Z1659,Z1659⟩,⟨(R u113 Z2743 113),Z6763,(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3512⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3787,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z1045 u22 22),Z4827,(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z2038,Z6079,Z2038,Z2038⟩,⟨(R u113 Z2952 113),(R (R Z7202 u24 24) u88 88),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4026 u107 107),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1301,(R Z5033 u76 76),Z1301,Z1301⟩,⟨Z2358,Z6316,Z2358,Z2358⟩,⟨Z3197,(R (R (R Z7491 u24 24) u88 88) u98 98),Z3197,Z3197⟩⟩,⟨⟨(R u15 Z525 15),(R Z4364 u124 124),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1497,(R (R Z5504 u112 112) u124 124),Z1497,Z1497⟩,⟨(R u113 Z2572 113),(R Z6556 u98 98),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3323,Z7587,Z3323,Z3323⟩⟩,⟨⟨(R u79 Z746 79),Z4648,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z1786 u36 36),(R (R Z5824 u107 107) u112 112),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u86 Z2788 86),(R (R Z6805 u24 24) u88 88),(R u86 Z2788 86),(R u86 Z2788 86)⟩,Z3575⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3637,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u79 Z786 79),Z4726,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R Z1893 u38 38),Z5874,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u127 Z2834 127),(R (R Z6952 u24 24) u88 88),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),Z3849,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R (R u86 Z1125 86) u88 88),(R (R Z4899 u112 112) u124 124),(R (R u86 Z1125 86) u88 88),(R (R u86 Z1125 86) u88 88)⟩,⟨(R Z2104 u42 42),Z6156,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u63 Z3019 63),Z7234,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨Z383,(R Z4080 u76 76),Z383,Z383⟩,⟨Z1389,(R (R Z5109 u90 90) u107 107),Z1389,Z1389⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z6375 u24 24) u88 88),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3233 63),(R (R Z7515 u24 24) u88 88),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4412 u90 90),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u86 Z1540 86),(R Z5539 u90 90),(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨(R u113 Z2635 113),Z6652,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3412,(R Z7764 u98 98),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3691,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z914 u84 84) u90 90),Z4753,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u102 Z1960 102),Z5968,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨Z2873,(R (R Z7084 u24 24) u88 88),Z2873,Z2873⟩⟩,⟨⟨(R u65 Z237 65),Z3879,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1180 u88 88),(R Z4954 u76 76),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u106 Z2181 106),Z6203,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R Z3095 u44 44),(R (R Z7293 u24 24) u88 88),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u1 Z426 1),Z4146,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1406,(R Z5168 u112 112),Z1406,Z1406⟩,⟨(R u113 Z2526 113),Z6408,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3255 127),(R (R Z7535 u24 24) u88 88),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z692,(R Z4508 u124 124),Z692,Z692⟩,⟨Z1629,(R (R Z5581 u90 90) u112 112),Z1629,Z1629⟩,⟨(R u49 Z2706 49),Z6732,(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3458⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3746,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u20 Z978 20),(R Z4811 u124 124),(R u20 Z978 20),(R u20 Z978 20)⟩,⟨Z1996,Z6028,Z1996,Z1996⟩,⟨(R u49 Z2914 49),Z7127,(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u86 Z287 86),Z3978,(R u86 Z287 86),(R u86 Z287 86)⟩,⟨Z1289,(R Z4983 u76 76),Z1289,Z1289⟩,⟨Z2326,Z6260,Z2326,Z2326⟩,⟨(R u127 Z3164 127),(R (R Z7400 u24 24) u88 88),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z476,Z4318,Z476,Z476⟩,⟨Z1470,(R Z5423 u90 90),Z1470,Z1470⟩,⟨(R u49 Z2543 49),(R Z6496 u98 98),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u63 Z3271 63),(R (R Z7556 u24 24) u88 88),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u15 Z727 15),Z4552,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5707 u124 124),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2755,(R (R Z6779 u24 24) u88 88),Z2755,Z2755⟩,Z3522⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3808,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u86 Z1052 86),Z4851,(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨(R (R Z2051 u36 36) u38 38),Z6095,(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨(R u113 Z2958 113),(R (R Z7206 u24 24) u88 88),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4034 u112 112),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1305,(R (R Z5047 u76 76) u112 112),Z1305,Z1305⟩,⟨(R (R Z2373 u38 38) u42 42),Z6344,(R (R Z2373 u38 38) u42 42),(R (R Z2373 u38 38) u42 42)⟩,⟨Z3201,(R (R Z7498 u24 24) u88 88),Z3201,Z3201⟩⟩,⟨⟨Z576,(R Z4376 u90 90),Z576,Z576⟩,⟨Z1503,(R Z5508 u124 124),Z1503,Z1503⟩,⟨Z2594,(R Z6564 u98 98),Z2594,Z2594⟩,⟨Z3327,Z7629,Z3327,Z3327⟩⟩,⟨⟨(R u79 Z750 79),(R Z4684 u107 107),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u100 Z1797 100),(R (R Z5833 u112 112) u124 124),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u102 Z2793 102),(R Z6829 u98 98),(R u102 Z2793 102),(R u102 Z2793 102)⟩,Z3593⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3644,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z811,(R Z4736 u76 76),Z811,Z811⟩,⟨(R u102 Z1899 102),(R (R Z5898 u24 24) u88 88),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u127 Z2846 127),(R (R Z6958 u24 24) u88 88),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u1 Z200 1),Z3860,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1142,(R Z4903 u124 124),Z1142,Z1142⟩,⟨(R u106 Z2116 106),Z6168,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u63 Z3036 63),Z7244,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R Z402 u88 88),(R (R Z4100 u76 76) u107 107),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1394,(R (R Z5113 u90 90) u124 124),Z1394,Z1394⟩,⟨Z2478,(R (R Z6388 u24 24) u88 88),Z2478,Z2478⟩,⟨(R u63 Z3238 63),(R (R Z7520 u24 24) u88 88),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4416 u90 90) u124 124),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z1549 u90 90),(R (R Z5562 u90 90) u112 112),(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨Z2652,Z6668,Z2652,Z2652⟩,⟨Z3420,(R Z7768 u98 98),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3704,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z937,Z4760,Z937,Z937⟩,⟨(R u102 Z1970 102),(R (R Z5976 u24 24) u88 88),(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R Z2883 u24 24),(R (R Z7088 u24 24) u88 88),(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨Z249,Z3883,Z249,Z249⟩,⟨Z1241,(R (R Z4964 u76 76) u124 124),Z1241,Z1241⟩,⟨Z2209,Z6212,Z2209,Z2209⟩,⟨(R u63 Z3125 63),(R (R (R Z7310 u24 24) u88 88) u98 98),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4168 u107 107),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1410,(R Z5180 u107 107),Z1410,Z1410⟩,⟨(R u113 Z2530 113),Z6428,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3259 127),(R (R Z7539 u24 24) u88 88),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z703,Z4524,Z703,Z703⟩,⟨Z1645,(R Z5585 u90 90),Z1645,Z1645⟩,⟨(R u49 Z2719 49),(R Z6738 u98 98),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3465⟩⟩,⟨⟨⟨Z88,Z3760,Z88,Z88⟩,⟨(R u20 Z985 20),(R Z4815 u90 90),(R u20 Z985 20),(R u20 Z985 20)⟩,⟨Z2006,Z6036,Z2006,Z2006⟩,⟨(R u49 Z2927 49),Z7168,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u102 (R u86 Z292 86) 102),(R Z3995 u90 90),(R u102 (R u86 Z292 86) 102),(R u102 (R u86 Z292 86) 102)⟩,⟨Z1293,(R (R Z4998 u76 76) u112 112),Z1293,Z1293⟩,⟨Z2342,Z6288,Z2342,Z2342⟩,⟨Z3182,(R (R Z7407 u24 24) u88 88),Z3182,Z3182⟩⟩,⟨⟨(R Z484 u42 42),Z4338,(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1479,(R (R Z5429 u90 90) u124 124),Z1479,Z1479⟩,⟨(R u49 Z2547 49),Z6512,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u127 Z3292 127),(R (R Z7564 u24 24) u88 88),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u15 Z734 15),(R Z4634 u112 112),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R Z5741 u107 107) u124 124),(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R (R Z1733 u36 36) u38 38) u42 42)⟩,⟨(R (R Z2776 u22 22) u38 38),(R (R (R Z6796 u24 24) u88 88) u98 98),(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,Z3539⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3817,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u86 Z1107 86),Z4856,(R u86 Z1107 86),(R u86 Z1107 86)⟩,⟨(R u102 (R u100 Z2057 100) 102),Z6108,(R u102 (R u100 Z2057 100) 102),(R u102 (R u100 Z2057 100) 102)⟩,⟨Z2969,(R (R Z7211 u24 24) u88 88),Z2969,Z2969⟩⟩,⟨⟨(R u79 Z344 79),(R Z4042 u124 124),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1309,(R (R Z5051 u76 76) u112 112),Z1309,Z1309⟩,⟨(R u102 Z2382 102),(R (R Z6353 u24 24) u88 88),(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨Z3210,(R (R (R Z7502 u24 24) u88 88) u98 98),Z3210,Z3210⟩⟩,⟨⟨(R Z589 u44 44),(R Z4390 u90 90),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1510,(R Z5521 u90 90),Z1510,Z1510⟩,⟨(R u49 Z2598 49),Z6579,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3372,Z7641,Z3372,Z3372⟩⟩,⟨⟨(R u79 Z757 79),Z4700,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u100 Z1850 100),(R (R Z5853 u107 107) u112 112),(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨(R u86 Z2797 86),(R Z6847 u98 98),(R u86 Z2797 86),(R u86 Z2797 86)⟩,Z3604⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3666,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4740 u76 76),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u102 Z1906 102),Z5918,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u127 Z2852 127),(R Z7043 u98 98),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u1 Z213 1),Z3864,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z1154 u24 24),(R Z4913 u76 76),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u108 (R u106 Z2165 106) 108),(R (R Z6178 u24 24) u88 88),(R u108 (R u106 Z2165 106) 108),(R u108 (R u106 Z2165 106) 108)⟩,⟨Z3073,(R Z7256 u98 98),Z3073,Z3073⟩⟩,⟨⟨Z406,(R Z4112 u76 76),Z406,Z406⟩,⟨Z1398,(R Z5134 u112 112),Z1398,Z1398⟩,⟨(R u49 Z2514 49),(R (R Z6392 u24 24) u88 88),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3244 63),(R (R (R Z7524 u24 24) u88 88) u98 98),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z671,Z4472,Z671,Z671⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R (R Z5573 u90 90) u107 107) u112 112),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u20 Z2665 20),Z6700,(R u20 Z2665 20),(R u20 Z2665 20)⟩,Z3436⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3722,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z964 u84 84),Z4765,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u102 Z1974 102),(R Z5992 u98 98),(R u102 Z1974 102),(R u102 Z1974 102)⟩,⟨Z2896,(R (R Z7093 u24 24) u88 88),Z2896,Z2896⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),(R Z3919 u90 90),(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨Z1261,(R (R Z4968 u76 76) u90 90),Z1261,Z1261⟩,⟨Z2295,Z6228,Z2295,Z2295⟩,⟨(R u63 Z3138 63),(R (R Z7317 u24 24) u88 88),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4176 u112 112),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u20 Z1414 20),(R Z5185 u124 124),(R u20 Z1414 20),(R u20 Z1414 20)⟩,⟨(R u113 Z2534 113),(R Z6456 u98 98),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3263 127),(R (R Z7545 u24 24) u88 88),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z716,Z4536,Z716,Z716⟩,⟨(R Z1654 u88 88),(R Z5606 u124 124),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2732 113),Z6751,(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3496⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3764,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R u20 Z992 20) u24 24),(R (R Z4822 u90 90) u112 112),(R (R u20 Z992 20) u24 24),(R (R u20 Z992 20) u24 24)⟩,⟨Z2027,Z6052,Z2027,Z2027⟩,⟨(R u113 Z2940 113),Z7176,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u15 Z309 15),Z4006,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1297,(R (R Z5008 u76 76) u112 112),Z1297,Z1297⟩,⟨Z2347,(R (R Z6296 u24 24) u88 88),Z2347,Z2347⟩,⟨Z3191,Z7441,Z3191,Z3191⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R Z4354 u112 112),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨Z1491,(R Z5462 u124 124),Z1491,Z1491⟩,⟨(R u49 Z2551 49),(R Z6536 u98 98),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3317,Z7577,Z3317,Z3317⟩⟩,⟨⟨(R u15 Z741 15),Z4640,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R (R Z1737 u38 38) u42 42),(R (R Z5748 u112 112) u124 124),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨Z2781,(R (R Z6800 u24 24) u88 88),Z2781,Z2781⟩,Z3560⟩⟩,⟨⟨⟨(R u20 Z147 20),Z3828,(R u20 Z147 20),(R u20 Z147 20)⟩,⟨(R u86 Z1111 86),(R Z4881 u124 124),(R u86 Z1111 86),(R u86 Z1111 86)⟩,⟨Z2066,Z6120,Z2066,Z2066⟩,⟨Z2983,Z7215,Z2983,Z2983⟩⟩,⟨⟨Z354,(R Z4052 u76 76),Z354,Z354⟩,⟨Z1366,(R Z5055 u76 76),Z1366,Z1366⟩,⟨(R u106 Z2393 106),(R (R Z6360 u24 24) u88 88),(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨Z3221,(R (R Z7506 u24 24) u88 88),Z3221,Z3221⟩⟩,⟨⟨(R u15 Z619 15),(R (R Z4400 u90 90) u107 107),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1519,(R (R Z5528 u90 90) u112 112),Z1519,Z1519⟩,⟨Z2619,Z6595,Z2619,Z2619⟩,⟨Z3380,Z7686,Z3380,Z3380⟩⟩,⟨⟨(R u15 Z761 15),(R Z4709 u112 112),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u108 (R u100 Z1861 100) 108),(R Z5863 u112 112),(R u108 (R u100 Z1861 100) 108),(R u108 (R u100 Z1861 100) 108)⟩,⟨(R u63 Z2808 63),Z6905,(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3632,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u15 Z766 15),(R Z4718 u112 112),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1885,(R Z5870 u112 112),Z1885,Z1885⟩,⟨(R u63 Z2824 63),(R (R Z6947 u24 24) u88 88),(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R Z163 u36 36),Z3842,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u86 Z1122 86),(R Z4894 u112 112),(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨Z2095,Z6140,Z2095,Z2095⟩,⟨(R u106 Z2997 106),Z7224,(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R Z377 u24 24),(R (R Z4067 u76 76) u90 90),(R Z377 u24 24),(R Z377 u24 24)⟩,⟨Z1376,(R Z5103 u90 90),Z1376,Z1376⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z6371 u24 24) u88 88),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3227,(R (R (R Z7512 u24 24) u88 88) u98 98),Z3227,Z3227⟩⟩,⟨⟨(R u15 Z634 15),(R Z4409 u90 90),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1530,(R (R Z5536 u90 90) u107 107),Z1530,Z1530⟩,⟨(R u113 Z2632 113),Z6624,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3397,Z7720,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3686,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z864,(R Z4748 u76 76),Z864,Z864⟩,⟨(R u102 Z1954 102),Z5960,(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨Z2865,(R (R Z7068 u24 24) u88 88),Z2865,Z2865⟩⟩,⟨⟨(R u65 Z227 65),Z3875,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1176 u88 88),(R Z4920 u76 76),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u108 (R u106 Z2174 106) 108),Z6192,(R u108 (R u106 Z2174 106) 108),(R u108 (R u106 Z2174 106) 108)⟩,⟨(R Z3092 u44 44),Z7290,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u1 Z421 1),(R Z4134 u90 90),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u20 Z1403 20),(R Z5146 u124 124),(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨(R u49 Z2520 49),(R (R Z6399 u24 24) u88 88),(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨(R u127 Z3251 127),(R (R (R Z7530 u24 24) u88 88) u98 98),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z689,(R Z4500 u112 112),Z689,Z689⟩,⟨Z1606,(R Z5578 u90 90),Z1606,Z1606⟩,⟨Z2700,Z6719,Z2700,Z2700⟩,Z3452⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3739,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u20 Z972 20),Z4808,(R u20 Z972 20),(R u20 Z972 20)⟩,⟨Z1984,Z6019,Z1984,Z1984⟩,⟨(R Z2910 u88 88),Z7106,(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨(R u86 Z281 86),Z3971,(R u86 Z281 86),(R u86 Z281 86)⟩,⟨(R Z1283 u90 90),(R (R (R Z4977 u76 76) u90 90) u124 124),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2316,Z6244,Z2316,Z2316⟩,⟨(R u127 Z3154 127),Z7352,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z470,Z4188,Z470,Z470⟩,⟨(R (R (R (R Z1446 u76 76) u84 84) u90 90) u124 124),Z5191,(R (R (R (R Z1446 u76 76) u84 84) u90 90) u124 124),(R (R (R (R Z1446 u76 76) u84 84) u90 90) u124 124)⟩,⟨(R u113 Z2540 113),Z6488,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u63 Z3268 63),(R (R Z7551 u24 24) u88 88),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z722,(R Z4546 u124 124),Z722,Z722⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5662,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2745 113),(R (R Z6765 u24 24) u88 88),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3514⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3791,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1046 u22 22),(R Z4836 u124 124),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2039,Z6080,Z2039,Z2039⟩,⟨(R u113 Z2953 113),(R (R Z7203 u24 24) u88 88),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4028 u107 107),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1302,(R (R Z5034 u76 76) u124 124),Z1302,Z1302⟩,⟨Z2364,Z6320,Z2364,Z2364⟩,⟨Z3198,(R (R Z7493 u24 24) u88 88),Z3198,Z3198⟩⟩,⟨⟨(R u79 Z550 79),Z4366,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1499,(R Z5505 u112 112),Z1499,Z1499⟩,⟨(R u113 Z2574 113),(R Z6559 u98 98),(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3324,(R Z7594 u98 98),Z3324,Z3324⟩⟩,⟨⟨(R u79 Z747 79),(R Z4676 u107 107),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1787 u36 36),(R Z5827 u107 107),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u102 (R u86 Z2789 86) 102),Z6807,(R u102 (R u86 Z2789 86) 102),(R u102 (R u86 Z2789 86) 102)⟩,Z3578⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3639,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u79 Z787 79),Z4728,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R Z1894 u38 38),Z5882,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u127 Z2837 127),(R (R Z6955 u24 24) u88 88),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z194,Z3854,Z194,Z194⟩,⟨(R (R u86 Z1126 86) u88 88),(R Z4900 u112 112),(R (R u86 Z1126 86) u88 88),(R (R u86 Z1126 86) u88 88)⟩,⟨(R Z2107 u42 42),Z6159,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u63 Z3024 63),Z7237,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z394,(R Z4090 u76 76),Z394,Z394⟩,⟨Z1390,(R Z5110 u90 90),Z1390,Z1390⟩,⟨Z2470,(R (R Z6376 u24 24) u88 88),Z2470,Z2470⟩,⟨(R u63 Z3234 63),(R (R Z7516 u24 24) u88 88),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4413 u90 90) u124 124),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u86 Z1541 86),(R (R Z5540 u90 90) u124 124),(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨(R u113 Z2636 113),Z6660,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3413,(R Z7765 u98 98),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3694,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z917,(R Z4754 u90 90),Z917,Z917⟩,⟨(R u102 Z1964 102),Z5972,(R u102 Z1964 102),(R u102 Z1964 102)⟩,⟨Z2880,(R (R (R Z7085 u24 24) u88 88) u98 98),Z2880,Z2880⟩⟩,⟨⟨(R u65 Z238 65),Z3880,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1181,(R Z4958 u76 76),Z1181,Z1181⟩,⟨(R u106 (R Z2187 u98 98) 106),Z6204,(R u106 (R Z2187 u98 98) 106),(R u106 (R Z2187 u98 98) 106)⟩,⟨(R Z3096 u44 44),(R (R Z7307 u24 24) u88 88),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨Z429,Z4148,Z429,Z429⟩,⟨Z1407,Z5169,Z1407,Z1407⟩,⟨(R u113 Z2527 113),(R Z6412 u98 98),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3256 127),(R (R Z7536 u24 24) u88 88),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z694,Z4510,Z694,Z694⟩,⟨(R Z1630 u24 24),(R (R (R Z5582 u90 90) u112 112) u124 124),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2707 49),(R (R Z6734 u24 24) u88 88),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3460⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3756,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u20 Z979 20),Z4812,(R u20 Z979 20),(R u20 Z979 20)⟩,⟨Z2001,Z6031,Z2001,Z2001⟩,⟨(R u49 Z2920 49),(R Z7135 u98 98),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u102 Z288 102),Z3980,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨Z1290,(R (R Z4987 u76 76) u112 112),Z1290,Z1290⟩,⟨Z2327,Z6264,Z2327,Z2327⟩,⟨(R u127 Z3166 127),(R (R (R Z7401 u24 24) u88 88) u98 98),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R Z481 u42 42),Z4322,(R Z481 u42 42),(R Z481 u42 42)⟩,⟨Z1471,(R Z5426 u90 90),Z1471,Z1471⟩,⟨(R u49 Z2544 49),Z6500,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u63 Z3272 63),(R (R Z7561 u24 24) u88 88),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u15 Z729 15),(R Z4628 u107 107),(R u15 Z729 15),(R u15 Z729 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5728 u112 112),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2764,(R (R Z6793 u24 24) u88 88),Z2764,Z2764⟩,Z3524⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3810,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u86 Z1053 86),(R Z4853 u107 107),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨(R (R Z2052 u36 36) u38 38),Z6096,(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨Z2961,(R (R Z7207 u24 24) u88 88),Z2961,Z2961⟩⟩,⟨⟨(R u79 Z340 79),(R Z4036 u112 112),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1306,(R Z5048 u76 76),Z1306,Z1306⟩,⟨(R u106 (R u102 Z2379 102) 106),Z6348,(R u106 (R u102 Z2379 102) 106),(R u106 (R u102 Z2379 102) 106)⟩,⟨Z3203,(R (R Z7499 u24 24) u88 88),Z3203,Z3203⟩⟩,⟨⟨Z579,(R Z4378 u90 90),Z579,Z579⟩,⟨Z1504,(R Z5510 u90 90),Z1504,Z1504⟩,⟨(R u49 Z2595 49),(R Z6568 u98 98),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3352,Z7631,Z3352,Z3352⟩⟩,⟨⟨(R u79 Z751 79),(R Z4692 u107 107),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u100 Z1798 100),(R Z5834 u112 112),(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u86 Z2794 86),Z6836,(R u86 Z2794 86),(R u86 Z2794 86)⟩,Z3595⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3661,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u49 (R u1 Z821 1) 49),(R (R Z4737 u76 76) u90 90),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u102 Z1900 102),Z5906,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u127 Z2847 127),(R Z7000 u98 98),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u1 Z201 1),Z3861,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1148,(R Z4906 u76 76),Z1148,Z1148⟩,⟨(R u106 Z2119 106),Z6172,(R u106 Z2119 106),(R u106 Z2119 106)⟩,⟨(R u127 Z3057 127),Z7247,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R Z403 u88 88),(R Z4104 u76 76),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1395,(R Z5114 u90 90),Z1395,Z1395⟩,⟨(R Z2479 u44 44),(R (R Z6389 u24 24) u88 88),(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨(R u63 Z3239 63),(R (R Z7521 u24 24) u88 88),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4418 u90 90),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5563 u90 90),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u20 Z2654 20),Z6672,(R u20 Z2654 20),(R u20 Z2654 20)⟩,⟨Z3432,Z7793,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3716,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z943,(R Z4762 u107 107),Z943,Z943⟩,⟨(R u102 (R Z1971 u98 98) 102),Z5980,(R u102 (R Z1971 u98 98) 102),(R u102 (R Z1971 u98 98) 102)⟩,⟨(R Z2884 u24 24),(R (R Z7089 u24 24) u88 88),(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨Z258,Z3885,Z258,Z258⟩,⟨Z1248,(R Z4965 u76 76),Z1248,Z1248⟩,⟨(R Z2210 u44 44),Z6220,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u63 Z3126 63),(R (R Z7313 u24 24) u88 88),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u65 Z441 65),Z4170,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u20 Z1411 20),(R (R Z5181 u107 107) u124 124),(R u20 Z1411 20),(R u20 Z1411 20)⟩,⟨(R u113 Z2531 113),Z6444,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3260 127),(R (R Z7542 u24 24) u88 88),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z704,(R Z4530 u107 107),Z704,Z704⟩,⟨Z1648,(R (R Z5586 u90 90) u124 124),Z1648,Z1648⟩,⟨Z2724,Z6746,Z2724,Z2724⟩,Z3467⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3761,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u20 Z986 20),(R Z4818 u90 90),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨Z2016,Z6044,Z2016,Z2016⟩,⟨(R u49 Z2929 49),Z7171,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u102 (R u86 Z293 86) 102),(R Z3996 u90 90),(R u102 (R u86 Z293 86) 102),(R u102 (R u86 Z293 86) 102)⟩,⟨Z1294,(R (R Z5000 u76 76) u124 124),Z1294,Z1294⟩,⟨Z2343,Z6292,Z2343,Z2343⟩,⟨Z3185,(R (R Z7408 u24 24) u88 88),Z3185,Z3185⟩⟩,⟨⟨(R Z485 u42 42),(R Z4346 u107 107),(R Z485 u42 42),(R Z485 u42 42)⟩,⟨Z1480,(R Z5430 u90 90),Z1480,Z1480⟩,⟨(R u49 Z2548 49),Z6520,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u127 Z3294 127),(R (R Z7565 u24 24) u88 88),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u15 Z735 15),(R Z4636 u112 112),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R (R (R Z1734 u36 36) u38 38) u42 42),Z5744,(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R (R Z1734 u36 36) u38 38) u42 42)⟩,⟨(R (R Z2777 u22 22) u38 38),(R (R Z6797 u24 24) u88 88),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,Z3542⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3820,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u86 Z1108 86),(R Z4857 u124 124),(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨(R u102 Z2059 102),Z6112,(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨Z2972,(R (R Z7212 u24 24) u88 88),Z2972,Z2972⟩⟩,⟨⟨(R u79 Z346 79),(R Z4044 u124 124),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1314,(R (R (R Z5052 u76 76) u112 112) u124 124),Z1314,Z1314⟩,⟨(R u102 Z2383 102),(R (R Z6354 u24 24) u88 88),(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨Z3214,(R (R Z7503 u24 24) u88 88),Z3214,Z3214⟩⟩,⟨⟨(R Z590 u44 44),(R Z4392 u90 90),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1512,(R Z5524 u90 90),Z1512,Z1512⟩,⟨(R u49 Z2606 49),Z6580,(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3375,Z7642,Z3375,Z3375⟩⟩,⟨⟨Z758,(R Z4704 u124 124),Z758,Z758⟩,⟨(R u108 (R u100 Z1852 100) 108),(R (R (R Z5858 u107 107) u112 112) u124 124),(R u108 (R u100 Z1852 100) 108),(R u108 (R u100 Z1852 100) 108)⟩,⟨(R u102 (R u86 Z2798 86) 102),Z6879,(R u102 (R u86 Z2798 86) 102),(R u102 (R u86 Z2798 86) 102)⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3668,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u113 (R u65 Z847 65) 113),(R Z4743 u76 76),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1911,Z5922,Z1911,Z1911⟩,⟨Z2855,Z7044,Z2855,Z2855⟩⟩,⟨⟨Z218,Z3866,Z218,Z218⟩,⟨Z1167,(R Z4916 u76 76),Z1167,Z1167⟩,⟨(R u108 (R u106 Z2166 106) 108),(R (R Z6179 u24 24) u88 88),(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,⟨Z3075,Z7264,Z3075,Z3075⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4116 u76 76) u124 124),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u20 Z1399 20),(R Z5136 u124 124),(R u20 Z1399 20),(R u20 Z1399 20)⟩,⟨(R u49 Z2515 49),(R (R Z6393 u24 24) u88 88),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3247 63),(R (R (R Z7525 u24 24) u88 88) u98 98),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z676,Z4482,Z676,Z676⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5574 u90 90) u107 107),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R Z2668 u36 36),Z6703,(R Z2668 u36 36),(R Z2668 u36 36)⟩,Z3437⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3724,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z965 u84 84),(R Z4766 u124 124),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R u102 (R Z1975 u98 98) 102),Z5996,(R u102 (R Z1975 u98 98) 102),(R u102 (R Z1975 u98 98) 102)⟩,⟨Z2906,(R (R Z7094 u24 24) u88 88),Z2906,Z2906⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z3927,(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨Z1273,(R (R Z4971 u76 76) u90 90),Z1273,Z1273⟩,⟨Z2300,Z6232,Z2300,Z2300⟩,⟨(R u63 Z3140 63),(R (R Z7318 u24 24) u88 88),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z455,Z4178,Z455,Z455⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R Z5187 u112 112),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R u113 Z2535 113),Z6460,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3264,(R (R Z7546 u24 24) u88 88),Z3264,Z3264⟩⟩,⟨⟨Z718,(R Z4538 u112 112),Z718,Z718⟩,⟨Z1655,(R Z5630 u124 124),Z1655,Z1655⟩,⟨(R u113 Z2733 113),Z6752,(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3498⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3765,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R (R u20 Z996 20) u24 24),(R Z4823 u90 90),(R (R u20 Z996 20) u24 24),(R (R u20 Z996 20) u24 24)⟩,⟨Z2028,Z6056,Z2028,Z2028⟩,⟨(R u113 Z2943 113),Z7177,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u15 Z314 15),Z4008,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1298,(R Z5009 u76 76),Z1298,Z1298⟩,⟨Z2348,Z6304,Z2348,Z2348⟩,⟨Z3194,(R Z7450 u98 98),Z3194,Z3194⟩⟩,⟨⟨Z512,(R Z4356 u112 112),Z512,Z512⟩,⟨Z1494,(R Z5484 u112 112),Z1494,Z1494⟩,⟨(R u113 Z2568 113),(R Z6540 u98 98),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3318,Z7581,Z3318,Z3318⟩⟩,⟨⟨(R u79 Z742 79),(R Z4642 u124 124),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1765,(R Z5750 u124 124),Z1765,Z1765⟩,⟨(R u102 Z2782 102),(R (R Z6802 u24 24) u88 88),(R u102 Z2782 102),(R u102 Z2782 102)⟩,Z3563⟩⟩,⟨⟨⟨(R u20 Z149 20),Z3829,(R u20 Z149 20),(R u20 Z149 20)⟩,⟨(R u86 Z1112 86),Z4882,(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨(R u102 (R u100 Z2068 100) 102),Z6124,(R u102 (R u100 Z2068 100) 102),(R u102 (R u100 Z2068 100) 102)⟩,⟨(R Z2986 u42 42),Z7216,(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨Z360,(R Z4062 u76 76),Z360,Z360⟩,⟨Z1369,(R (R Z5056 u76 76) u124 124),Z1369,Z1369⟩,⟨(R u102 Z2394 102),(R (R (R Z6363 u24 24) u88 88) u98 98),(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨Z3222,(R (R Z7508 u24 24) u88 88),Z3222,Z3222⟩⟩,⟨⟨(R u15 Z620 15),(R Z4402 u90 90),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R Z1521 u22 22),(R Z5529 u90 90),(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨(R u113 Z2621 113),Z6596,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3392,Z7687,Z3392,Z3392⟩⟩,⟨⟨(R u15 Z762 15),(R Z4710 u112 112),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u108 (R u100 Z1862 100) 108),(R (R Z5864 u112 112) u124 124),(R u108 (R u100 Z1862 100) 108),(R u108 (R u100 Z1862 100) 108)⟩,⟨(R u63 Z2811 63),Z6916,(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3633,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u15 Z767 15),(R Z4720 u112 112),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1886,(R (R Z5871 u112 112) u124 124),Z1886,Z1886⟩,⟨(R u63 Z2826 63),(R (R Z6948 u24 24) u88 88),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u100 Z174 100),Z3847,(R u100 Z174 100),(R u100 Z174 100)⟩,⟨(R (R u86 Z1123 86) u88 88),Z4897,(R (R u86 Z1123 86) u88 88),(R (R u86 Z1123 86) u88 88)⟩,⟨Z2096,Z6144,Z2096,Z2096⟩,⟨(R u106 Z3008 106),Z7226,(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R Z378 u24 24),(R (R Z4068 u76 76) u90 90),(R Z378 u24 24),(R Z378 u24 24)⟩,⟨Z1382,(R Z5104 u90 90),Z1382,Z1382⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z6372 u24 24) u88 88),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3228,(R (R Z7513 u24 24) u88 88),Z3228,Z3228⟩⟩,⟨⟨Z643,(R Z4410 u90 90),Z643,Z643⟩,⟨(R u86 Z1534 86),(R Z5537 u90 90),(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u113 Z2633 113),Z6628,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3399,Z7729,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3688,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u20 Z878 20),(R (R Z4749 u76 76) u124 124),(R u20 Z878 20),(R u20 Z878 20)⟩,⟨(R u102 Z1958 102),Z5963,(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨Z2870,(R (R Z7082 u24 24) u88 88),Z2870,Z2870⟩⟩,⟨⟨(R u65 Z232 65),Z3876,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1177 u88 88),(R (R Z4952 u76 76) u90 90),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u108 (R u106 Z2175 106) 108),(R Z6196 u98 98),(R u108 (R u106 Z2175 106) 108),(R u108 (R u106 Z2175 106) 108)⟩,⟨Z3093,Z7291,Z3093,Z3093⟩⟩,⟨⟨(R u1 Z423 1),(R Z4136 u90 90),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1404,Z5147,Z1404,Z1404⟩,⟨(R u49 Z2524 49),(R (R Z6400 u24 24) u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3253 127),(R (R Z7532 u24 24) u88 88),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z690,Z4502,Z690,Z690⟩,⟨(R Z1627 u24 24),(R (R Z5579 u90 90) u124 124),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u49 Z2701 49),Z6729,(R u49 Z2701 49),(R u49 Z2701 49)⟩,Z3455⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3741,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u20 Z973 20),(R Z4809 u112 112),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1989,Z6023,Z1989,Z1989⟩,⟨(R Z2911 u88 88),Z7107,(R Z2911 u88 88),(R Z2911 u88 88)⟩⟩,⟨⟨(R u102 (R u86 Z283 86) 102),(R Z3974 u76 76),(R u102 (R u86 Z283 86) 102),(R u102 (R u86 Z283 86) 102)⟩,⟨(R Z1285 u90 90),(R (R Z4978 u76 76) u90 90),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2318,Z6248,Z2318,Z2318⟩,⟨(R u127 Z3162 127),(R (R Z7398 u24 24) u88 88),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z471,(R Z4314 u90 90),Z471,Z471⟩,⟨Z1447,(R Z5192 u124 124),Z1447,Z1447⟩,⟨Z2541,Z6492,Z2541,Z2541⟩,⟨(R u63 Z3269 63),(R (R Z7554 u24 24) u88 88),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z723,(R Z4548 u124 124),Z723,Z723⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5704 u112 112),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2750,Z6767,Z2750,Z2750⟩,Z3517⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3794,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1048 u22 22),(R Z4843 u107 107),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2040,Z6088,Z2040,Z2040⟩,⟨(R u113 Z2955 113),(R (R Z7204 u24 24) u88 88),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u79 Z331 79),Z4030,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1303,(R Z5035 u76 76),Z1303,Z1303⟩,⟨(R (R Z2369 u38 38) u42 42),Z6328,(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨Z3199,(R (R Z7494 u24 24) u88 88),Z3199,Z3199⟩⟩,⟨⟨(R u79 Z555 79),Z4368,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1500,(R Z5506 u124 124),Z1500,Z1500⟩,⟨(R u113 Z2576 113),(R Z6561 u98 98),(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3325,Z7604,Z3325,Z3325⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4678 u107 107) u112 112),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1788 u36 36),(R Z5828 u112 112),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2790,Z6817,Z2790,Z2790⟩,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3641,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u79 Z792 79),(R Z4732 u124 124),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R Z1896 u38 38),Z5886,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u127 Z2840 127),(R (R Z6956 u24 24) u88 88),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u1 Z195 1),Z3858,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R (R u86 Z1128 86) u88 88),(R Z4901 u124 124),(R (R u86 Z1128 86) u88 88),(R (R u86 Z1128 86) u88 88)⟩,⟨(R Z2108 u42 42),Z6163,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u63 Z3025 63),(R Z7238 u98 98),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R Z400 u88 88),(R Z4092 u76 76),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1392,(R (R Z5111 u90 90) u112 112),Z1392,Z1392⟩,⟨(R Z2475 u44 44),(R (R Z6380 u24 24) u88 88),(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨(R u63 Z3235 63),(R (R Z7518 u24 24) u88 88),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4414 u90 90) u124 124),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1542,(R Z5541 u90 90),Z1542,Z1542⟩,⟨Z2645,Z6663,Z2645,Z2645⟩,⟨Z3417,(R Z7766 u98 98),Z3417,Z3417⟩⟩⟩,⟨⟨⟨Z35,Z3697,Z35,Z35⟩,⟨(R u20 Z922 20),Z4756,(R u20 Z922 20),(R u20 Z922 20)⟩,⟨(R u102 Z1965 102),(R (R Z5974 u24 24) u88 88),(R u102 Z1965 102),(R u102 Z1965 102)⟩,⟨(R Z2881 u24 24),(R (R Z7086 u24 24) u88 88),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u65 Z239 65),Z3881,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1235,(R (R Z4962 u76 76) u112 112),Z1235,Z1235⟩,⟨Z2203,Z6208,Z2203,Z2203⟩,⟨(R Z3097 u44 44),(R (R Z7308 u24 24) u88 88),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u65 Z434 65),Z4158,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u20 Z1408 20),(R Z5170 u124 124),(R u20 Z1408 20),(R u20 Z1408 20)⟩,⟨(R u113 Z2528 113),Z6416,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3257 127),(R (R Z7537 u24 24) u88 88),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z695,Z4512,Z695,Z695⟩,⟨(R Z1631 u24 24),(R (R Z5583 u90 90) u112 112),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 Z2712 49),Z6735,(R u49 Z2712 49),(R u49 Z2712 49)⟩,Z3463⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3758,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u20 Z980 20),(R Z4813 u90 90),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z2002,Z6032,Z2002,Z2002⟩,⟨(R u49 Z2921 49),Z7144,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u102 (R u86 Z289 86) 102),Z3990,(R u102 (R u86 Z289 86) 102),(R u102 (R u86 Z289 86) 102)⟩,⟨Z1291,(R Z4988 u76 76),Z1291,Z1291⟩,⟨Z2338,Z6272,Z2338,Z2338⟩,⟨Z3175,(R (R Z7403 u24 24) u88 88),Z3175,Z3175⟩⟩,⟨⟨(R Z482 u42 42),Z4326,(R Z482 u42 42),(R Z482 u42 42)⟩,⟨Z1473,(R (R Z5427 u90 90) u112 112),Z1473,Z1473⟩,⟨(R u49 Z2545 49),Z6504,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u63 Z3273 63),(R (R Z7562 u24 24) u88 88),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u15 Z730 15),Z4630,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5729,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2774 u38 38),(R (R Z6794 u24 24) u88 88),(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3525⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3813,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u86 Z1057 86),Z4854,(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R (R Z2053 u36 36) u38 38),Z6100,(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨Z2965,(R (R Z7208 u24 24) u88 88),Z2965,Z2965⟩⟩,⟨⟨(R u79 Z341 79),Z4038,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1307,(R (R Z5049 u76 76) u124 124),Z1307,Z1307⟩,⟨(R u106 Z2380 106),(R (R Z6349 u24 24) u88 88),(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨Z3208,(R (R Z7500 u24 24) u88 88),Z3208,Z3208⟩⟩,⟨⟨Z586,(R Z4380 u90 90),Z586,Z586⟩,⟨Z1506,(R Z5518 u90 90),Z1506,Z1506⟩,⟨(R u49 Z2596 49),Z6572,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3359,(R Z7633 u98 98),Z3359,Z3359⟩⟩,⟨⟨(R u79 Z753 79),(R Z4694 u112 112),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z1817 u107 107),(R Z5835 u124 124),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u102 (R u86 Z2795 86) 102),Z6838,(R u102 (R u86 Z2795 86) 102),(R u102 (R u86 Z2795 86) 102)⟩,Z3596⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3663,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4738 u76 76),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u102 Z1901 102),Z5910,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u127 Z2849 127),(R (R Z7039 u24 24) u88 88),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u1 Z206 1),Z3862,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R Z1150 u24 24),(R (R Z4907 u76 76) u90 90),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R Z2135 u107 107),Z6176,(R Z2135 u107 107),(R Z2135 u107 107)⟩,⟨(R u127 Z3062 127),(R Z7254 u98 98),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R Z404 u88 88),(R (R Z4106 u76 76) u112 112),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨(R u20 Z1396 20),Z5127,(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨(R u49 Z2509 49),(R (R Z6390 u24 24) u88 88),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3241 63),(R (R (R Z7522 u24 24) u88 88) u98 98),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4420 u90 90),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5564 u90 90) u124 124),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u20 Z2656 20),Z6693,(R u20 Z2656 20),(R u20 Z2656 20)⟩,⟨Z3433,Z7852,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3718,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z960,Z4763,Z960,Z960⟩,⟨(R u102 (R Z1972 u98 98) 102),Z5984,(R u102 (R Z1972 u98 98) 102),(R u102 (R Z1972 u98 98) 102)⟩,⟨(R Z2885 u24 24),(R (R Z7091 u24 24) u88 88),(R Z2885 u24 24),(R Z2885 u24 24)⟩⟩,⟨⟨(R Z268 u22 22),Z3886,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1259,(R (R Z4966 u76 76) u90 90),Z1259,Z1259⟩,⟨(R Z2212 u44 44),Z6223,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u63 Z3127 63),(R (R Z7314 u24 24) u88 88),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u65 Z446 65),Z4172,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u20 Z1412 20),(R Z5182 u107 107),(R u20 Z1412 20),(R u20 Z1412 20)⟩,⟨(R u113 Z2532 113),Z6448,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3261 127),(R (R Z7543 u24 24) u88 88),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z714,(R Z4532 u107 107),Z714,Z714⟩,⟨Z1651,Z5600,Z1651,Z1651⟩,⟨(R u113 Z2727 113),Z6747,(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3491⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3762,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u20 Z990 20),(R (R Z4820 u90 90) u107 107),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z2024,(R (R Z6047 u24 24) u88 88),Z2024,Z2024⟩,⟨(R u49 Z2930 49),(R (R Z7174 u24 24) u88 88),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z300,Z4002,Z300,Z300⟩,⟨Z1295,(R Z5001 u76 76),Z1295,Z1295⟩,⟨Z2344,(R (R Z6293 u24 24) u88 88),Z2344,Z2344⟩,⟨Z3188,(R (R Z7409 u24 24) u88 88),Z3188,Z3188⟩⟩,⟨⟨(R u106 Z492 106),(R Z4348 u107 107),(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1483,(R Z5441 u124 124),Z1483,Z1483⟩,⟨(R u49 Z2549 49),Z6528,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u127 Z3299 127),(R (R Z7566 u24 24) u88 88),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u15 Z737 15),Z4637,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z5745 u124 124),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R (R Z2778 u22 22) u38 38),(R (R Z6798 u24 24) u88 88),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,Z3543⟩⟩,⟨⟨⟨Z141,Z3823,Z141,Z141⟩,⟨(R u86 Z1109 86),Z4858,(R u86 Z1109 86),(R u86 Z1109 86)⟩,⟨(R u102 Z2060 102),(R (R Z6115 u24 24) u88 88),(R u102 Z2060 102),(R u102 Z2060 102)⟩,⟨Z2976,(R (R Z7213 u24 24) u88 88),Z2976,Z2976⟩⟩,⟨⟨Z349,Z4046,Z349,Z349⟩,⟨Z1341,(R (R Z5053 u76 76) u112 112),Z1341,Z1341⟩,⟨(R u106 (R u102 Z2391 102) 106),(R (R Z6356 u24 24) u88 88),(R u106 (R u102 Z2391 102) 106),(R u106 (R u102 Z2391 102) 106)⟩,⟨Z3215,(R (R Z7504 u24 24) u88 88),Z3215,Z3215⟩⟩,⟨⟨(R Z591 u44 44),(R (R Z4397 u90 90) u107 107),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1513,(R (R Z5526 u90 90) u107 107),Z1513,Z1513⟩,⟨(R u49 Z2608 49),Z6587,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3376,Z7683,Z3376,Z3376⟩⟩,⟨⟨(R u15 Z759 15),Z4706,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u108 (R u100 Z1853 100) 108),(R (R Z5859 u107 107) u112 112),(R u108 (R u100 Z1853 100) 108),(R u108 (R u100 Z1853 100) 108)⟩,⟨(R u102 (R u86 Z2799 86) 102),(R (R Z6887 u24 24) u88 88),(R u102 (R u86 Z2799 86) 102),(R u102 (R u86 Z2799 86) 102)⟩,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3680,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R Z4745 u76 76) u107 107),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1923,Z5926,Z1923,Z1923⟩,⟨Z2859,Z7046,Z2859,Z2859⟩⟩,⟨⟨(R u65 Z221 65),Z3868,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1168,(R (R Z4917 u76 76) u112 112),Z1168,Z1168⟩,⟨(R u106 Z2168 106),(R (R Z6180 u24 24) u88 88),(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨Z3082,Z7274,Z3082,Z3082⟩⟩,⟨⟨(R u1 Z411 1),(R Z4120 u76 76),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1400,Z5137,Z1400,Z1400⟩,⟨(R u49 Z2516 49),(R (R Z6395 u24 24) u88 88),(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨(R u127 Z3248 127),(R (R (R Z7527 u24 24) u88 88) u98 98),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z682,Z4484,Z682,Z682⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R (R Z5575 u90 90) u107 107) u124 124),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u100 Z2679 100),Z6712,(R u100 Z2679 100),(R u100 Z2679 100)⟩,Z3439⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3733,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z966 u84 84),Z4767,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u102 (R Z1976 u98 98) 102),Z6000,(R u102 (R Z1976 u98 98) 102),(R u102 (R Z1976 u98 98) 102)⟩,⟨(R Z2907 u88 88),Z7098,(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z3931,(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨Z1274,(R (R Z4974 u76 76) u90 90),Z1274,Z1274⟩,⟨Z2302,Z6236,Z2302,Z2302⟩,⟨(R u127 Z3151 127),(R (R Z7319 u24 24) u88 88),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z459,Z4180,Z459,Z459⟩,⟨(R (R (R Z1442 u84 84) u90 90) u124 124),(R (R Z5188 u112 112) u124 124),(R (R (R Z1442 u84 84) u90 90) u124 124),(R (R (R Z1442 u84 84) u90 90) u124 124)⟩,⟨(R u113 Z2536 113),Z6464,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u63 Z3265 63),(R (R Z7548 u24 24) u88 88),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z719,(R Z4540 u112 112),Z719,Z719⟩,⟨(R Z1656 u88 88),(R (R Z5648 u112 112) u124 124),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u113 Z2738 113),Z6753,(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3508⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3773,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1023,(R (R Z4824 u90 90) u124 124),Z1023,Z1023⟩,⟨Z2029,(R Z6064 u98 98),Z2029,Z2029⟩,⟨(R u113 Z2946 113),Z7187,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u15 Z315 15),Z4018,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1299,(R (R Z5010 u76 76) u124 124),Z1299,Z1299⟩,⟨Z2351,Z6307,Z2351,Z2351⟩,⟨Z3195,(R (R Z7489 u24 24) u88 88),Z3195,Z3195⟩⟩,⟨⟨(R u15 Z518 15),Z4358,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1495,(R (R Z5495 u107 107) u112 112),Z1495,Z1495⟩,⟨(R u113 Z2569 113),(R Z6544 u98 98),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3320,Z7584,Z3320,Z3320⟩⟩,⟨⟨(R u79 Z743 79),(R Z4644 u124 124),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1782,Z5751,Z1782,Z1782⟩,⟨(R u86 Z2783 86),(R (R Z6803 u24 24) u88 88),(R u86 Z2783 86),(R u86 Z2783 86)⟩,Z3566⟩⟩,⟨⟨⟨Z152,Z3830,Z152,Z152⟩,⟨(R u86 Z1119 86),(R (R Z4890 u107 107) u112 112),(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨(R u102 (R u100 Z2069 100) 102),Z6128,(R u102 (R u100 Z2069 100) 102),(R u102 (R u100 Z2069 100) 102)⟩,⟨(R Z2989 u42 42),Z7218,(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨Z364,(R Z4064 u76 76),Z364,Z364⟩,⟨Z1370,(R Z5088 u90 90),Z1370,Z1370⟩,⟨Z2401,(R (R (R Z6364 u24 24) u88 88) u98 98),Z2401,Z2401⟩,⟨Z3224,(R (R Z7509 u24 24) u88 88),Z3224,Z3224⟩⟩,⟨⟨(R u15 Z621 15),(R Z4404 u90 90),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1525 u22 22),(R (R Z5530 u90 90) u124 124),(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨(R u113 Z2622 113),Z6600,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3393,(R Z7694 u98 98),Z3393,Z3393⟩⟩,⟨⟨(R u15 Z763 15),(R Z4712 u112 112),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u108 (R u100 Z1864 100) 108),Z5867,(R u108 (R u100 Z1864 100) 108),(R u108 (R u100 Z1864 100) 108)⟩,⟨(R u63 Z2814 63),(R (R Z6918 u24 24) u88 88),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3618⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28755 ok28755)
