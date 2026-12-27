import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1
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
private def s33817 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 119859854393368) (lf 1044956066809085964) (lf 57349)) (node (lf 1035927981531660455) (lf 116556554731544) (lf 972886384317087812) (lf 1035927981531660455)) (node (lf 1728595) (lf 963872581281824826) (lf 1728595) (lf 1728595)) (node (lf 9445854497302006923448) (lf 1044940128856637490) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 13624270987) (lf 927848738507571264) (lf 1098997066267262996) (lf 13624270987)) (node (lf 133603213631667) (lf 927827292662120476) (lf 133603213631667) (lf 133603213631667)) (node (lf 119311441748167) (lf 107764958093380) (lf 119311441748167) (lf 119311441748167)) (node (lf 3318163) (lf 118760544133190) (lf 3318163) (lf 3318163))) (node (node (lf 83418980732527781374738436) (lf 756683910557270032) (lf 101159096746032) (lf 83418980732527781374738436)) (node (lf 94905178124558541550665754) (lf 92367299018792) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 942187) (lf 111057050353676) (lf 942187) (lf 942187)) (node (lf 3359035) (lf 666607514460258312) (lf 3359035) (lf 3359035))) (node (node (lf 87971467575444) (lf 783712100156669976) (lf 9002902918560800620594) (lf 87971467575444)) (node (lf 1035945575395639430) (lf 102262903357492) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7718199347) (lf 990896932522786854) (lf 7718199347) (lf 7718199347)) (node (lf 3228003) (lf 8560181037701221892104) (lf 3228003) (lf 3228003)))) (node (node (node (lf 872488965) (lf 878297596123529256) (lf 882786895388868628) (lf 872488965)) (node (lf 89464347826477860678582280) (lf 7822176177757792567324) (lf 9003056050843736145988) (lf 89464347826477860678582280)) (node (lf 8929206034056162730178) (lf 981890278326222912) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 114852675792889672658288700) (lf 118760075100216) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 9731956871) (lf 117660831187030) (lf 936839987327369254) (lf 9731956871)) (node (lf 64325255864341) (lf 1116978477548830748) (lf 64325255864341) (lf 64325255864341)) (node (lf 51133398278219) (lf 105012487749640) (lf 51133398278219) (lf 51133398278219)) (node (lf 3293461) (lf 1044946177043005514) (lf 3293461) (lf 3293461))) (node (node (lf 12282159251) (lf 954842291477315600) (lf 120952453562416) (lf 12282159251)) (node (lf 11658630518499585720348) (lf 7896026214343152943150) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 15638257831) (lf 860278798225293332) (lf 15638257831) (lf 15638257831)) (node (lf 3260741) (lf 7231871349203642138632) (lf 3260741) (lf 3260741))) (node (node (lf 86441664369572614215221262) (lf 954855485616750616) (lf 8117450199120411656248) (lf 86441664369572614215221262)) (node (lf 12175328519692063694914) (lf 116554675683380) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 66528305913909) (lf 122609103093802) (lf 66528305913909) (lf 66528305913909)) (node (lf 3252619) (lf 81367081844748) (lf 3252619) (lf 3252619)))) (node (node (node (lf 2617434119) (lf 1116999921649516590) (lf 7748461254658811691028) (lf 2617434119)) (node (lf 10994736881380117200906) (lf 837755296490618908) (lf 8117513262709334491216) (lf 10994736881380117200906)) (node (lf 12544308438262509764628) (lf 9150566958536455831630) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 2105567) (lf 14497079356) (lf 2105567) (lf 2105567))) (node (node (lf 44533509398537) (lf 837748699420622864) (lf 1098976173398310954) (lf 44533509398537)) (node (lf 35737953558581) (lf 954855485616848936) (lf 35737953558581) (lf 35737953558581)) (node (lf 51133398294557) (lf 122610043125768) (lf 51133398294557) (lf 51133398294557)) (node (lf 3522847) (lf 122610043732050) (lf 3522847) (lf 3522847))) (node (node (lf 3959660571) (lf 837748703044780048) (lf 118760812396592) (lf 3959660571)) (node (lf 96718788228421268288176160) (lf 927837187193028654) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 16644907238) (lf 936830092729516052) (lf 16644907238) (lf 16644907238)) (node (lf 3440975) (lf 945830694041813000) (lf 3440975) (lf 3440975))) (node (node (lf 1318945) (lf 105557411659800) (lf 1044953873154637880) (lf 1318945)) (node (lf 1712325) (lf 136347764326452) (lf 1712325) (lf 1712325)) (node (lf 7986667575) (lf 107758515421232) (lf 7986667575) (lf 7986667575)) (node (lf 3473791) (lf 127550328487948) (lf 3473791) (lf 3473791)))) (node (node (node (lf 1677860873) (lf 927848737836482614) (lf 972885281584218132) (lf 1677860873)) (node (lf 62125695688721) (lf 7822257242551085383708) (lf 62125695688721) (lf 62125695688721)) (node (lf 134704738771093) (lf 116556554960980) (lf 134704738771093) (lf 134704738771093)) (node (lf 8658067553) (lf 1004418178778546244) (lf 8658067553) (lf 8658067553))) (node (node (lf 5570453523) (lf 7822122127965194256400) (lf 936859778536783914) (lf 5570453523)) (node (lf 35737953443865) (lf 7822284270745919422504) (lf 35737953443865) (lf 35737953443865)) (node (lf 778331) (lf 6375735308) (lf 778331) (lf 778331)) (node (lf 3211569) (lf 1098999263142862940) (lf 3211569) (lf 3211569))) (node (node (lf 15944730714125) (lf 954842292282884112) (lf 1044956066809086000) (lf 15944730714125)) (node (lf 1613893) (lf 1116988373421981742) (lf 1613893) (lf 1613893)) (node (lf 62129856913457) (lf 860285396503117862) (lf 62129856913457) (lf 62129856913457)) (node (lf 3539291) (lf 909801896486076424) (lf 3539291) (lf 3539291))) (node (node (lf 352291) (lf 1116994970222805016) (lf 936859778536783932) (lf 352291)) (node (lf 8781650092566125297806) (lf 981884782647132214) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 136905775554793) (lf 134153237332016) (lf 136905775554793) (lf 136905775554793)) (node (lf 963877532305375248) (lf 14496006156) (lf 963877532305375248) (lf 963877532305375248))))) (node (node (node (node (lf 77978150488493595035746308) (lf 13087146008) (lf 6789149498030877360148) (lf 77978150488493595035746308)) (node (lf 1384489) (lf 1117012562409111576) (lf 7748569367438147846212) (lf 1384489)) (node (lf 102158438020456222141603906) (lf 102262903799866) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 8389615675) (lf 105015708975160) (lf 8389615675) (lf 8389615675))) (node (node (lf 9887580933094851559428) (lf 107215269396544) (lf 909818389160345638) (lf 9887580933094851559428)) (node (lf 133053390700723) (lf 954848889352650780) (lf 133053390700723) (lf 133053390700723)) (node (lf 118211661586583) (lf 74773166129160) (lf 118211661586583) (lf 118211661586583)) (node (lf 3195149) (lf 1044943978019749958) (lf 3195149) (lf 3195149))) (node (node (lf 117108525670533) (lf 7084333429808762830864) (lf 936849882931986480) (lf 117108525670533)) (node (lf 1126004372998078618) (lf 819750793317351470) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1990851) (lf 115455096930316) (lf 1990851) (lf 1990851)) (node (lf 3309885) (lf 666607515668217864) (lf 3309885) (lf 3309885))) (node (node (lf 120956816408724) (lf 864776894657298456) (lf 882806686598266936) (lf 120956816408724)) (node (lf 4765294601) (lf 981890277923356724) (lf 4765294601) (lf 4765294601)) (node (lf 16443662515) (lf 1099000915765919782) (lf 16443662515) (lf 16443662515)) (node (lf 3506539) (lf 7748569334452799012872) (lf 3506539) (lf 3506539)))) (node (node (node (lf 4630618117) (lf 963877533915988008) (lf 990873288056373268) (lf 4630618117)) (node (lf 15637749927) (lf 756690507627036700) (lf 8560226107782356140102) (lf 15637749927)) (node (lf 8929206034056095482002) (lf 1116998268757999680) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 1056879) (lf 1044940129259290680) (lf 1056879) (lf 1056879))) (node (node (lf 13892706443) (lf 119859854671962) (lf 8560172046994641551398) (lf 13892706443)) (node (lf 31339772796967) (lf 6715398561528040243240) (lf 31339772796967) (lf 31339772796967)) (node (lf 138003542139091) (lf 1004410478170505224) (lf 138003542139091) (lf 138003542139091)) (node (lf 3473689) (lf 1099000918181838922) (lf 3473689) (lf 3473689))) (node (node (lf 14429905047) (lf 1116971880478572560) (lf 936856480001851440) (lf 14429905047)) (node (lf 516155) (lf 819750798014988334) (lf 516155) (lf 516155)) (node (lf 16577781927) (lf 860288693830090772) (lf 16577781927) (lf 16577781927)) (node (lf 3211591) (lf 882780298319052808) (lf 3211591) (lf 3211591))) (node (node (lf 1564833) (lf 1116985074618007576) (lf 972886383511781432) (lf 1564833)) (node (lf 99740291233317385788735498) (lf 117654187327540) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 112434528969722038816768052) (lf 14496292906) (lf 112434528969722038816768052) (lf 112434528969722038816768052)) (node (lf 3506553) (lf 936830091722391564) (lf 3506553) (lf 3506553)))) (node (node (node (lf 11208302727) (lf 107215269134388) (lf 9002839851673342902292) (lf 11208302727)) (node (lf 26941189316623) (lf 85768349843484) (lf 1044953874765250640) (lf 26941189316623)) (node (lf 119311307530389) (lf 1117005965339525198) (lf 119311307530389) (lf 119311307530389)) (node (lf 2056415) (lf 127556167467068) (lf 2056415) (lf 2056415))) (node (node (lf 114908697059465) (lf 963849490866044944) (lf 936849882931986474) (lf 114908697059465)) (node (lf 35737953558569) (lf 92367298658344) (lf 35737953558569) (lf 35737953558569)) (node (lf 68725987057693) (lf 1044909887320743944) (lf 68725987057693) (lf 68725987057693)) (node (lf 3260711) (lf 1098993765584724050) (lf 3260711) (lf 3260711))) (node (node (lf 6107389979) (lf 7896071233846752313360) (lf 945870276460675120) (lf 6107389979)) (node (lf 140750441922744) (lf 954858786031042606) (lf 140750441922744) (lf 140750441922744)) (node (lf 8255266891) (lf 118760074805268) (lf 8255266891) (lf 8255266891)) (node (lf 3227987) (lf 1098953083654111240) (lf 3227987) (lf 3227987))) (node (node (lf 6509830173) (lf 119852807651352) (lf 909834881834975292) (lf 6509830173)) (node (lf 1695823) (lf 7822284278442500816950) (lf 1695823) (lf 1695823)) (node (lf 16712130743) (lf 122609103093808) (lf 16712130743) (lf 16712130743)) (node (lf 107214597963811) (lf 114354578391052) (lf 107214597963811) (lf 107214597963811)))) (node (node (node (lf 92918464454791) (lf 107214598307894) (lf 8117459186528457113620) (lf 92918464454791)) (node (lf 62126769446929) (lf 9150422815860589019164) (lf 62126769446929) (lf 62126769446929)) (node (lf 134704470204565) (lf 117656066457686) (lf 134704470204565) (lf 134704470204565)) (node (lf 8658034753) (lf 1004423676336767044) (lf 8658034753) (lf 8658034753))) (node (node (lf 14161191059) (lf 702640714223419408) (lf 1098989367538040874) (lf 14161191059)) (node (lf 94300641436780481776877608) (lf 864783495753891880) (lf 94300641436780481776877608) (lf 94300641436780481776877608)) (node (lf 1827031) (lf 105015708942348) (lf 1827031) (lf 1827031)) (node (lf 3227955) (lf 666607512983797768) (lf 3227955) (lf 3227955))) (node (node (lf 33537319477261) (lf 963849491537641488) (lf 7674674294856513683506) (lf 33537319477261)) (node (lf 1630279) (lf 954863182198259764) (lf 1630279) (lf 1630279)) (node (lf 13577380161132323209264) (lf 105014501015590) (lf 13577380161132323209264) (lf 13577380161132323209264)) (node (lf 3293533) (lf 990866690986704904) (lf 3293533) (lf 3293533))) (node (node (lf 1368103) (lf 963875879145439256) (lf 118761215098940) (lf 1368103)) (node (lf 6510223439) (lf 1116992771199991862) (lf 6510223439) (lf 6510223439)) (node (lf 141303956283609) (lf 105015306321970) (lf 141303956283609) (lf 141303956283609)) (node (lf 1116999919636250640) (lf 936856480001851404) (lf 1116999919636250640) (lf 1116999919636250640))))) (node (node (node (node (lf 1597573) (lf 878301993364799516) (lf 828743699055067156) (lf 1597573)) (node (lf 31338833174537) (lf 8322285592) (lf 972892981386952772) (lf 31338833174537)) (node (lf 102158438020456222074355730) (lf 9150512907644345892928) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16846119099) (lf 1004410481391730744) (lf 16846119099) (lf 16846119099))) (node (node (lf 1206980094371930116) (lf 963883583041880142) (lf 1044926379994775590) (lf 1206980094371930116)) (node (lf 33538930286643) (lf 963856088607408156) (lf 33538930286643) (lf 33538930286643)) (node (lf 9076798002144061472918) (lf 860278797419986952) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3375377) (lf 1099000917913403462) (lf 3375377) (lf 3375377))) (node (node (lf 116558232961156) (lf 783705506442493968) (lf 1044936275599491120) (lf 116558232961156)) (node (lf 68723839311931) (lf 981880382318608430) (lf 68723839311931) (lf 68723839311931)) (node (lf 7852564549) (lf 14967046156) (lf 7852564549) (lf 7852564549)) (node (lf 3408193) (lf 7674512142180183867400) (lf 3408193) (lf 3408193))) (node (node (lf 270351) (lf 85769423388696) (lf 118759604322360) (lf 270351)) (node (lf 7047094341) (lf 105561438289972) (lf 7047094341) (lf 7047094341)) (node (lf 16846315699) (lf 105015306240042) (lf 16846315699) (lf 16846315699)) (node (lf 3457393) (lf 9002947931467330224136) (lf 3457393) (lf 3457393)))) (node (node (node (lf 13221568645) (lf 95662008336430) (lf 801722101559345172) (lf 13221568645)) (node (lf 12416524425) (lf 7084333436405832597532) (lf 1044953874094161990) (lf 12416524425)) (node (lf 51132995624981) (lf 1116998269026631744) (lf 51132995624981) (lf 51132995624981)) (node (lf 1007711) (lf 107758515421244) (lf 1007711) (lf 1007711))) (node (node (lf 1187857) (lf 136352529055856) (lf 9003001991155533185062) (lf 1187857)) (node (lf 93696104730989123407757334) (lf 7822203205952626606120) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9224371956933029675162) (lf 909801897895477256) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3391773) (lf 122610043715664) (lf 3391773) (lf 3391773))) (node (node (lf 84626873552489231146975240) (lf 7896026197850478526480) (lf 1044942872669356080) (lf 84626873552489231146975240)) (node (lf 1564859) (lf 837765196524503086) (lf 1564859) (lf 1564859)) (node (lf 7584161895) (lf 122605479100436) (lf 7584161895) (lf 7584161895)) (node (lf 3539273) (lf 990866690986557448) (lf 3539273) (lf 3539273))) (node (node (lf 1564827) (lf 864786790262095896) (lf 7748569360841078079544) (lf 1564827)) (node (lf 981897982089117834) (lf 119853210615860) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 136355885498580) (lf 127550328922154) (lf 136355885498580) (lf 136355885498580)) (node (lf 3375485) (lf 1098959680723648524) (lf 3375485) (lf 3375485)))) (node (node (node (lf 13355901063) (lf 117660831105076) (lf 936830091722719252) (lf 13355901063)) (node (lf 130854635823270) (lf 6863008536317934354460) (lf 9003056057440805912656) (lf 130854635823270)) (node (lf 134704470319301) (lf 981901273442500692) (lf 134704470319301) (lf 134704470319301)) (node (lf 2023615) (lf 891820491177246788) (lf 2023615) (lf 2023615))) (node (node (lf 114358941237384) (lf 79173158895632) (lf 111055640952874) (lf 114358941237384)) (node (lf 66524279136297) (lf 819747498674798632) (lf 66524279136297) (lf 66524279136297)) (node (lf 12839492372788973043740) (lf 81370235961356) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 3195179) (lf 122610312216668) (lf 3195179) (lf 3195179))) (node (node (lf 14698127515) (lf 9150449830861283524624) (lf 1098992666072973360) (lf 14698127515)) (node (lf 565315) (lf 963865986091106350) (lf 565315) (lf 565315)) (node (lf 7584211023) (lf 1004423673115541524) (lf 7584211023) (lf 7584211023)) (node (lf 3391829) (lf 828737102253850632) (lf 3391829) (lf 3391829))) (node (node (lf 4362346513) (lf 8321925144) (lf 990899676335603772) (lf 4362346513)) (node (lf 114912858300615) (lf 864791192335286326) (lf 114912858300615) (lf 114912858300615)) (node (lf 16577781943) (lf 122609640030256) (lf 16577781943) (lf 16577781943)) (node (lf 878294295977984016) (lf 1098976173398310924) (lf 878294295977984016) (lf 878294295977984016)))) (node (node (node (lf 92368171745412) (lf 878307492936286266) (lf 972891878654083092) (lf 92368171745412)) (node (lf 1466419) (lf 7896071240443822080028) (lf 1466419) (lf 1466419)) (node (lf 9002984002601856041108) (lf 119855089844314) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 17249018049) (lf 1098986074036666436) (lf 17249018049) (lf 17249018049))) (node (node (lf 14161240211) (lf 756683905725431824) (lf 1098992666072973354) (lf 14161240211)) (node (lf 136901614297257) (lf 954855486422417448) (lf 136901614297257) (lf 136901614297257)) (node (lf 12987084341976450695200) (lf 14965768204) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3375413) (lf 74770817318920) (lf 3375413) (lf 3375413))) (node (node (lf 51131384569869) (lf 981863891926204432) (lf 909824986230259762) (lf 51131384569869)) (node (lf 98531217821735768159698950) (lf 100063074762804) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 13577380161131920359472) (lf 1004410480183771174) (lf 13577380161131920359472) (lf 13577380161131920359472)) (node (lf 3408225) (lf 7674728314962298044424) (lf 3408225) (lf 3408225))) (node (node (lf 88859811120682653817520134) (lf 105561438289944) (lf 118761349333052) (lf 88859811120682653817520134)) (node (lf 53331750412305) (lf 8043645209526441345082) (lf 53331750412305) (lf 53331750412305)) (node (lf 141303956185305) (lf 1004410480989077554) (lf 141303956185305) (lf 141303956185305)) (node (lf 107214061027352) (lf 118760543928332) (lf 107214061027352) (lf 107214061027352))))) (node (node (node (node (lf 1204363) (lf 107212853477404) (lf 1098959680723828756) (lf 1204363)) (node (lf 57728186064937) (lf 6420223628153316507676) (lf 1044953873959944260) (lf 57728186064937)) (node (lf 133605361361107) (lf 954868682440998976) (lf 133605361361107) (lf 133605361361107)) (node (lf 70926889558109) (lf 1004413779926663224) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 5301723147) (lf 963886881576763476) (lf 972878685722312742) (lf 5301723147)) (node (lf 64325524299827) (lf 981870488995971100) (lf 64325524299827) (lf 64325524299827)) (node (lf 136354006221012) (lf 105012487651336) (lf 136354006221012) (lf 136354006221012)) (node (lf 3490065) (lf 118760812568650) (lf 3490065) (lf 3490065))) (node (node (lf 1677910035) (lf 819734300642934800) (lf 111055640952880) (lf 1677910035)) (node (lf 35738221977629) (lf 95665833541678) (lf 35738221977629) (lf 35738221977629)) (node (lf 6912794663) (lf 127550328922124) (lf 6912794663) (lf 6912794663)) (node (lf 3522881) (lf 9002677715489687502856) (lf 3522881) (lf 3522881))) (node (node (lf 778267) (lf 819747494782369816) (lf 7305793459875714990136) (lf 778267)) (node (lf 1477224662940811272) (lf 1117005965339246644) (lf 1477224662940811272) (lf 1477224662940811272)) (node (lf 68727597867123) (lf 107764957872170) (lf 68727597867123) (lf 68727597867123)) (node (lf 3178869) (lf 1098997065461956616) (lf 3178869) (lf 3178869)))) (node (node (node (lf 1105927) (lf 878307492130979886) (lf 7231952420594004721684) (lf 1105927)) (node (lf 1044936279962468488) (lf 783712104586002460) (lf 972891882277961802) (lf 1044936279962468488)) (node (lf 64327672045637) (lf 954876378217087054) (lf 64327672045637) (lf 64327672045637)) (node (lf 115457138689183988937637950) (lf 122609103093820) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 44533509398543) (lf 756683904919994384) (lf 120952453464106) (lf 44533509398543)) (node (lf 9076653869361651925142) (lf 9150368779262130241576) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 53332555817045) (lf 1004417075240370184) (lf 53332555817045) (lf 53332555817045)) (node (lf 3359007) (lf 1044949469739343952) (lf 3359007) (lf 3359007))) (node (node (lf 10330428900450345598984) (lf 819734305340571664) (lf 990900775847247920) (lf 10330428900450345598984)) (node (lf 35738222010417) (lf 864786792409727022) (lf 35738222010417) (lf 35738222010417)) (node (lf 7584161833) (lf 891794096455729172) (lf 7584161833) (lf 7584161833)) (node (lf 3260747) (lf 74770817613832) (lf 3260747) (lf 3260747))) (node (node (lf 1826967) (lf 1116988373152940056) (lf 9002947957855609290808) (lf 1826967)) (node (lf 14832722117) (lf 136347495694388) (lf 14832722117) (lf 14832722117)) (node (lf 16645005524) (lf 105015708942384) (lf 16645005524) (lf 16645005524)) (node (lf 3539325) (lf 111055640805388) (lf 3539325) (lf 3539325)))) (node (node (node (lf 13745036271623) (lf 136352529055796) (lf 1098959680723976212) (lf 13745036271623)) (node (lf 26941189333009) (lf 819740900531290140) (lf 1098999269853921372) (lf 26941189333009)) (node (lf 134705007239381) (lf 116555749523540) (lf 134705007239381) (lf 134705007239381)) (node (lf 9445859000902036996286) (lf 1004413780731969604) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1204243) (lf 6715317483540607893520) (lf 909834881834975274) (lf 1204243)) (node (lf 66524816023605) (lf 837761896110571560) (lf 66524816023605) (lf 66524816023605)) (node (lf 14832803997) (lf 12818137100) (lf 14832803997) (lf 14832803997)) (node (lf 3359023) (lf 134154915053663) (lf 3359023) (lf 3359023))) (node (node (lf 14698111115) (lf 927820694518611984) (lf 1098993765584617520) (lf 14698111115)) (node (lf 1614019) (lf 1116988373153349678) (lf 1614019) (lf 1614019)) (node (lf 16040911055) (lf 1098959680724262932) (lf 16040911055) (lf 16040911055)) (node (lf 3539287) (lf 972878683709046792) (lf 3539287) (lf 3539287))) (node (node (lf 12953329821) (lf 100063074762776) (lf 118760543928380) (lf 12953329821)) (node (lf 113813078204559) (lf 954863184077553718) (lf 113813078204559) (lf 113813078204559)) (node (lf 13872528070710259515448) (lf 120952655151152) (lf 13872528070710259515448) (lf 13872528070710259515448)) (node (lf 878304191582781456) (lf 990893079265738764) (lf 878304191582781456) (lf 878304191582781456)))) (node (node (node (lf 2885787659) (lf 107214866743354) (lf 972892978165727252) (lf 2885787659)) (node (lf 92487031319406406334308386) (lf 9150449837458353291292) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 65426781003847) (lf 136347764326496) (lf 65426781003847) (lf 65426781003847)) (node (lf 3219847) (lf 936857586962661446) (lf 3219847) (lf 3219847))) (node (node (lf 29139004497941) (lf 7822176171160722800656) (lf 936846584397054000) (lf 29139004497941)) (node (lf 136351858475176) (lf 981877084186689576) (lf 136351858475176) (lf 136351858475176)) (node (lf 876645) (lf 108864469516300) (lf 876645) (lf 876645)) (node (lf 3522871) (lf 118756382703624) (lf 3522871) (lf 3522871))) (node (node (lf 85837127663780156267462668) (lf 1116971880479064080) (lf 1098976173398392882) (lf 85837127663780156267462668)) (node (lf 127008023044231) (lf 954865381221548084) (lf 127008023044231) (lf 127008023044231)) (node (lf 7852679219) (lf 936839988334166054) (lf 7852679219) (lf 7852679219)) (node (lf 3514795) (lf 9002893888271801679880) (lf 3514795) (lf 3514795))) (node (node (lf 100616656707719) (lf 981901273039798296) (lf 134154915053628) (lf 100616656707719)) (node (lf 7583965201) (lf 864793391358541882) (lf 7583965201) (lf 7583965201)) (node (lf 9445854497302812360920) (lf 1004418177570586674) (lf 9445854497302812360920) (lf 9445854497302812360920)) (node (lf 107215269134360) (lf 1044949469739221004) (lf 107215269134360) (lf 107215269134360)))))) (node (node (node (node (node (lf 90117) (lf 13087014936) (lf 1098999263142838284) (lf 90117)) (node (lf 1035923583082487942) (lf 117654187327512) (lf 8117459212916736180292) (lf 1035923583082487942)) (node (lf 50033618231379) (lf 9150566947541339553850) (lf 50033618231379) (lf 50033618231379)) (node (lf 9445854496202495295672) (lf 1044932977064927282) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 111061010333835) (lf 954870336271843392) (lf 8560280123490093989908) (lf 111061010333835)) (node (lf 133602945163411) (lf 927827293467426844) (lf 133602945163411) (lf 133602945163411)) (node (lf 135804250415303) (lf 120959097626716) (lf 135804250415303) (lf 135804250415303)) (node (lf 3326211) (lf 122610043633734) (lf 3326211) (lf 3326211))) (node (node (lf 83418980840614172431630340) (lf 783705503489703952) (lf 882806686598234160) (lf 83418980840614172431630340)) (node (lf 94905178124558541550600218) (lf 1116985074618597416) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 106994141370981130044981282) (lf 114362027737100) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3440955) (lf 666607514862911496) (lf 3440955) (lf 3440955))) (node (node (lf 990879889489084564) (lf 85765396856856) (lf 9002947954557074407474) (lf 990879889489084564)) (node (lf 8486466157489704943750) (lf 927847081589604404) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16577896691) (lf 1004423674323501094) (lf 16577896691) (lf 16577896691)) (node (lf 3309923) (lf 9002902895471056437256) (lf 3309923) (lf 3309923)))) (node (node (node (lf 1409359877) (lf 107213658423336) (lf 891794094777827348) (lf 1409359877)) (node (lf 10920940896786848227336) (lf 756690505747988508) (lf 972888583474593862) (lf 10920940896786848227336)) (node (lf 8043744303020015894674) (lf 981890279399964736) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 14020102025499227422780) (lf 118759604609080) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 11745239183) (lf 117660831318102) (lf 118758396362790) (lf 11745239183)) (node (lf 64325524299797) (lf 85770229383196) (lf 64325524299797) (lf 64325524299797)) (node (lf 67626206978131) (lf 122604673794056) (lf 67626206978131) (lf 67626206978131)) (node (lf 3326229) (lf 1044946171204460618) (lf 3326229) (lf 3326229))) (node (node (lf 14429642899) (lf 963849490866274320) (lf 127550328635440) (lf 14429642899)) (node (lf 11658900736126696718364) (lf 819750796135940142) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 16040911047) (lf 1004393986301149204) (lf 16040911047) (lf 16040911047)) (node (lf 3293509) (lf 972868788104249352) (lf 3293509) (lf 3293509))) (node (node (lf 1319067) (lf 963862685005709336) (lf 8560172056890246201400) (lf 1319067)) (node (lf 12175256455500754599946) (lf 116555749425204) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 68727329169461) (lf 114362027737130) (lf 68727329169461) (lf 68727329169461)) (node (lf 3375481) (lf 828743699054886924) (lf 3375481) (lf 3375481)))) (node (node (node (lf 4765048839) (lf 107214061666350) (lf 972878684514353172) (lf 4765048839)) (node (lf 1433647) (lf 864776894657495068) (lf 8560235120479169036368) (lf 1433647)) (node (lf 121510599237843) (lf 113257214640206) (lf 121510599237843) (lf 121510599237843)) (node (lf 2105535) (lf 14967046204) (lf 2105535) (lf 2105535))) (node (node (lf 82209907356971112272592904) (lf 864770297587499024) (lf 101159096746026) (lf 82209907356971112272592904)) (node (lf 31339772813353) (lf 92365419610152) (lf 31339772813353) (lf 31339772813353)) (node (lf 68725718605853) (lf 990866691188293640) (lf 68725718605853) (lf 68725718605853)) (node (lf 3162407) (lf 990907373118521426) (lf 3162407) (lf 3162407))) (node (node (lf 6107144219) (lf 9150422809263519252496) (lf 990902974870536240) (lf 6107144219)) (node (lf 96718788228421268019740704) (lf 927837188266770478) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 136355080093864) (lf 1004417076045676564) (lf 136355080093864) (lf 136355080093864)) (node (lf 3457359) (lf 118756382998536) (lf 3457359) (lf 3457359))) (node (node (lf 2214830105) (lf 113254932578328) (lf 9003002001051137835064) (lf 2214830105)) (node (lf 1810641) (lf 7822257256844736544822) (lf 1810641) (lf 1810641)) (node (lf 16712130803) (lf 122608700391472) (lf 16712130803) (lf 16712130803)) (node (lf 3506559) (lf 101158828245004) (lf 3506559) (lf 3506559)))) (node (node (node (lf 2751602697) (lf 954870335600754742) (lf 8117450179329202356244) (lf 2751602697)) (node (lf 35737416572945) (lf 8043618171436002656284) (lf 35737416572945) (lf 35737416572945)) (node (lf 134705007206597) (lf 1117009264142909524) (lf 134705007206597) (lf 134705007206597)) (node (lf 8658067521) (lf 118760409915460) (lf 8658067521) (lf 8658067521))) (node (node (lf 10134659219) (lf 7895909104260166680592) (lf 945866977925742634) (lf 10134659219)) (node (lf 66524816023593) (lf 864783493874843688) (lf 66524816023593) (lf 66524816023593)) (node (lf 778327) (lf 14965669900) (lf 778327) (lf 778327)) (node (lf 3244337) (lf 1099000919389798492) (lf 3244337) (lf 3244337))) (node (node (lf 51129237069845) (lf 954842293356625936) (lf 1098999263142838320) (lf 51129237069845)) (node (lf 11953940565910645915652) (lf 837769590141796404) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 70926084153393) (lf 1004400584578973734) (lf 70926084153393) (lf 70926084153393)) (node (lf 3178845) (lf 936823494652952584) (lf 3178845) (lf 3178845))) (node (node (lf 417827) (lf 102262903357464) (lf 990902974870536252) (lf 417827)) (node (lf 8781650092566125265038) (lf 100063075106870) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 136905775554777) (lf 134155384815664) (lf 136905775554777) (lf 136905775554777)) (node (lf 981891930814890000) (lf 120952453562380) (lf 981891930814890000) (lf 981891930814890000))))) (node (node (node (node (lf 1106053) (lf 136352529055768) (lf 747678906030800916) (lf 1106053)) (node (lf 31339370061863) (lf 119855089664024) (lf 972891881875308612) (lf 31339370061863)) (node (lf 102157552558725185994768402) (lf 1116994970491748410) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 8255135803) (lf 122607895019576) (lf 8255135803) (lf 8255135803))) (node (node (lf 1206973497100812292) (lf 107215269527616) (lf 828753594659766310) (lf 1206973497100812292)) (node (lf 133053122240658) (lf 954848890426392604) (lf 133053122240658) (lf 133053122240658)) (node (lf 9076798002144061571270) (lf 122604673400840) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3244301) (lf 1044943972181205062) (lf 3244301) (lf 3244301))) (node (node (lf 85771907383428) (lf 7822203192758487072784) (lf 945857082320945200) (lf 85771907383428)) (node (lf 137451705688218) (lf 837765192095268910) (lf 137451705688218) (lf 137451705688218)) (node (lf 16242229442) (lf 122609640030220) (lf 16242229442) (lf 16242229442)) (node (lf 3326269) (lf 7231790284410349322248) (lf 3326269) (lf 3326269))) (node (node (lf 120957017759892) (lf 954848888546885656) (lf 891813885987225656) (lf 120957017759892)) (node (lf 7047094343) (lf 105559559241780) (lf 7047094343) (lf 7047094343)) (node (lf 16577880275) (lf 12818186282) (lf 16577880275) (lf 16577880275)) (node (lf 3285391) (lf 972891877848776712) (lf 3285391) (lf 3285391)))) (node (node (node (lf 4630683653) (lf 107213658783784) (lf 1044916484390125588) (lf 4630683653)) (node (lf 101716168335497) (lf 783712100559470620) (lf 9002947965552190685254) (lf 101716168335497)) (node (lf 1744981) (lf 105561438552128) (lf 1744981) (lf 1744981)) (node (lf 1056863) (lf 1044936275599810616) (lf 1056863) (lf 1056863))) (node (node (lf 11745222791) (lf 13087146080) (lf 972886382303821862) (lf 11745222791)) (node (lf 65424767508531) (lf 6862972514117985091624) (lf 65424767508531) (lf 65424767508531)) (node (lf 138003407855819) (lf 891817738707189768) (lf 138003407855819) (lf 138003407855819)) (node (lf 3490073) (lf 945870277333106768) (lf 3490073) (lf 3490073))) (node (node (lf 963870385950048390) (lf 79173159125008) (lf 945863679390810160) (lf 963870385950048390)) (node (lf 516151) (lf 7084387489496965791790) (lf 516151) (lf 516151)) (node (lf 15503777959) (lf 1004403881905946644) (lf 15503777959) (lf 15503777959)) (node (lf 3424585) (lf 909801896485928968) (lf 3424585) (lf 3424585))) (node (node (lf 1826977) (lf 92367298560024) (lf 8560181064089500958776) (lf 1826977)) (node (lf 14698537163) (lf 117655261069364) (lf 14698537163) (lf 14698537163)) (node (lf 112434676543674628493180980) (lf 14967046186) (lf 112434676543674628493180980) (lf 112434676543674628493180980)) (node (lf 3539321) (lf 118757188075532) (lf 3539321) (lf 3539321)))) (node (node (node (lf 13355786375) (lf 113254932578339) (lf 882786895388966932) (lf 13355786375)) (node (lf 91277957943850287122169870) (lf 85769423585308) (lf 1098997070293794896) (lf 91277957943850287122169870)) (node (lf 121510330785989) (lf 113258020077646) (lf 121510330785989) (lf 121510330785989)) (node (lf 2056383) (lf 127558314950716) (lf 2056383) (lf 2056383))) (node (node (lf 114909770817673) (lf 79171279847440) (lf 118759604289578) (lf 114909770817673)) (node (lf 35737953558553) (lf 7084369471799921393704) (lf 35737953558553) (lf 35737953558553)) (node (lf 68725718556701) (lf 1044957718224109576) (lf 68725718556701) (lf 68725718556701)) (node (lf 3309863) (lf 1099000918718709842) (lf 3309863) (lf 3309863))) (node (node (lf 10537361555) (lf 8043645186436697161744) (lf 118761215098928) (lf 10537361555)) (node (lf 140750441922720) (lf 9150539919346505515054) (lf 140750441922720) (lf 140750441922720)) (node (lf 7181262891) (lf 118757188689940) (lf 7181262891) (lf 7181262891)) (node (lf 3277139) (lf 801715504489578504) (lf 3277139) (lf 3277139))) (node (node (lf 2214797329) (lf 6442876952) (lf 936856480001851452) (lf 2214797329)) (node (lf 44535523139655) (lf 864791190456238134) (lf 44535523139655) (lf 44535523139655)) (node (lf 16577880279) (lf 114362027737136) (lf 16577880279) (lf 16577880279)) (node (lf 107215269134371) (lf 14495907852) (lf 107215269134371) (lf 107215269134371)))) (node (node (node (lf 92918464454789) (lf 107214598438966) (lf 8560181044298291658772) (lf 92918464454789)) (node (lf 11215908654132681310224) (lf 837755300919853084) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 9003002018649834406084) (lf 119854284406874) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 8657969249) (lf 1044942878508122180) (lf 8657969249) (lf 8657969249))) (node (node (lf 12013723795) (lf 9150287701274697891856) (lf 118761215098922) (lf 12013723795)) (node (lf 94300641405253634983526424) (lf 927833889731887144) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 1827023) (lf 101161445556236) (lf 1827023) (lf 1827023)) (node (lf 3277107) (lf 74769609359368) (lf 3277107) (lf 3277107))) (node (node (lf 33537050976269) (lf 963849492611383312) (lf 9002839868166017318962) (lf 33537050976269)) (node (lf 5839118407) (lf 963870381587218484) (lf 5839118407) (lf 5839118407)) (node (lf 13577312605488242360368) (lf 122606687060006) (lf 13577312605488242360368) (lf 13577312605488242360368)) (node (lf 3342685) (lf 1044909887320457224) (lf 3342685) (lf 3342685))) (node (node (lf 30239724216359) (lf 105559559241752) (lf 990906273405468732) (lf 30239724216359)) (node (lf 7583965263) (lf 100063880544310) (lf 7583965263) (lf 7583965263)) (node (lf 136905641238745) (lf 122607492366386) (lf 136905641238745) (lf 136905641238745)) (node (lf 107212048400400) (lf 118760409694220) (lf 107212048400400) (lf 107212048400400))))) (node (node (node (node (lf 1138823) (lf 878307490923020316) (lf 81367887331348) (lf 1138823)) (node (lf 57728185999399) (lf 136347495825432) (lf 8117513256112264724548) (lf 57728185999399)) (node (lf 120410953392339) (lf 954868680561950784) (lf 120410953392339) (lf 120410953392339)) (node (lf 138004951417018) (lf 891817741928415288) (lf 138004951417018) (lf 138004951417018))) (node (node (lf 1171471) (lf 113262784675918) (lf 8117369124431514189862) (lf 1171471)) (node (lf 31339638579221) (lf 981870487116922908) (lf 31339638579221) (lf 31339638579221)) (node (lf 9076798001593970114710) (lf 1004393985495842824) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3408145) (lf 936859779543466058) (lf 3408145) (lf 3408145))) (node (node (lf 954848892909928580) (lf 783705507516235792) (lf 1098979471933243440) (lf 954848892909928580)) (node (lf 33539064504349) (lf 95663954493486) (lf 33539064504349) (lf 33539064504349)) (node (lf 1892455) (lf 120952655151116) (lf 1892455) (lf 1892455)) (node (lf 3440961) (lf 7748299118475156291592) (lf 3440961) (lf 3440961))) (node (node (lf 778273) (lf 85770228695064) (lf 990893079265771576) (lf 778273)) (node (lf 5436383241) (lf 954876376337989684) (lf 5436383241) (lf 5436383241)) (node (lf 16309182643) (lf 105015708942378) (lf 16309182643) (lf 16309182643)) (node (lf 3482023) (lf 972892977360420872) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1220741) (lf 107214061076526) (lf 7674647256766074994708) (lf 1220741)) (node (lf 15637881001) (lf 7600842270470639566876) (lf 1098997069622706246) (lf 15637881001)) (node (lf 64327135158341) (lf 7896161339924160348238) (lf 64327135158341) (lf 64327135158341)) (node (lf 974959) (lf 122608700391484) (lf 974959) (lf 974959))) (node (node (lf 9346855575561) (lf 13087244400) (lf 101158828245034) (lf 9346855575561)) (node (lf 101717107957927) (lf 7895990182247599030312) (lf 101717107957927) (lf 101717107957927)) (node (lf 9224371956933029609626) (lf 1004413776705437704) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3440925) (lf 990906273606893648) (lf 3440925) (lf 3440925))) (node (node (lf 10330320810210796666888) (lf 819734303461523472) (lf 1098986069003108400) (lf 10330320810210796666888)) (node (lf 1564855) (lf 7822284274044454305838) (lf 1564855) (lf 1564855)) (node (lf 8121032805) (lf 882810540257738772) (lf 8121032805) (lf 8121032805)) (node (lf 3162443) (lf 1044909887320309768) (lf 3162443) (lf 3162443))) (node (node (lf 1826971) (lf 954858784151683096) (lf 972891881070002232) (lf 1826971)) (node (lf 14027415749) (lf 119854284357684) (lf 14027415749) (lf 14027415749)) (node (lf 16645005554) (lf 127558314950698) (lf 16645005554) (lf 16645005554)) (node (lf 3391869) (lf 936839987327189004) (lf 3391869) (lf 3391869)))) (node (node (node (lf 13356032135) (lf 119859854393396) (lf 118757188403220) (lf 13356032135)) (node (lf 130854635823246) (lf 7084369465202851627036) (lf 1044953874899468370) (lf 130854635823246)) (node (lf 117112149942421) (lf 981901274516242516) (lf 117112149942421) (lf 117112149942421)) (node (lf 1958111) (lf 891820484734795844) (lf 1958111) (lf 1958111))) (node (node (lf 114359947894926) (lf 6198808649475800924176) (lf 114354578489386) (lf 114359947894926)) (node (lf 66524279136281) (lf 9150404808059149271080) (lf 66524279136281) (lf 66524279136281)) (node (lf 14832853205) (lf 122605478772748) (lf 14832853205) (lf 14832853205)) (node (lf 3244331) (lf 127557845188703) (lf 3244331) (lf 3244331))) (node (node (lf 12550627475) (lf 864770301614358544) (lf 118761349333040) (lf 12550627475)) (node (lf 581699) (lf 981880382721572910) (lf 581699) (lf 581699)) (node (lf 7584210991) (lf 1044916484390510612) (lf 7584210991) (lf 7584210991)) (node (lf 3359063) (lf 7231952413996934955016) (lf 3359063) (lf 3359063))) (node (node (lf 6509830161) (lf 864791188308672536) (lf 1044942872669356092) (lf 6509830161)) (node (lf 131405666967751) (lf 927841585239539766) (lf 131405666967751) (lf 131405666967751)) (node (lf 16577650871) (lf 14497079344) (lf 16577650871) (lf 16577650871)) (node (lf 878297594512916496) (lf 101159096745996) (lf 878297594512916496) (lf 878297594512916496)))) (node (node (node (lf 92368641532038) (lf 927848738104918074) (lf 8117504222524730900500) (lf 92368641532038)) (node (lf 32439284441139) (lf 8043645193033766928412) (lf 32439284441139) (lf 32439284441139)) (node (lf 9003002017000365523092) (lf 1117012562677792858) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 17249009856) (lf 1098986069003329604) (lf 17249009856) (lf 17249009856))) (node (node (lf 14161436819) (lf 6715371526736136437776) (lf 120960775323690) (lf 14161436819)) (node (lf 136902151184553) (lf 954855487496159272) (lf 136902151184553) (lf 136902151184553)) (node (lf 106390194929471084095471648) (lf 107764957872140) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3359031) (lf 882780298318807048) (lf 3359031) (lf 3359031))) (node (node (lf 85835946946058649289785356) (lf 79172354179088) (lf 936846584397135922) (lf 85835946946058649289785356)) (node (lf 127008023109831) (lf 1116992771199516724) (lf 127008023109831) (lf 127008023109831)) (node (lf 1990771) (lf 1004411579695415334) (lf 1990771) (lf 1990771)) (node (lf 3440993) (lf 972885280778911752) (lf 3440993) (lf 3440993))) (node (node (lf 100617059377319) (lf 113256140750872) (lf 1044950569250865212) (lf 100617059377319)) (node (lf 62127843434513) (lf 864793389479493690) (lf 62127843434513) (lf 62127843434513)) (node (lf 141303956185273) (lf 1004411580500721714) (lf 141303956185273) (lf 141303956185273)) (node (lf 13086654488) (lf 1044943972181000204) (lf 13086654488) (lf 13086654488))))) (node (node (node (node (lf 1597587) (lf 107212853608476) (lf 801722100888240148) (lf 1597587)) (node (lf 57727649128457) (lf 756690502795198492) (lf 1098997069488488516) (lf 57727649128457)) (node (lf 120410819158163) (lf 963875879816708160) (lf 120410819158163) (lf 120410819158163)) (node (lf 68727329235005) (lf 936849883938816056) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 5301723143) (lf 116554675683363) (lf 8560118003799113007142) (lf 5301723143)) (node (lf 64324987412501) (lf 85769423945756) (lf 64324987412501) (lf 64324987412501)) (node (lf 16644776150) (lf 74773166424072) (lf 16644776150) (lf 16644776150)) (node (lf 3522833) (lf 122610043666506) (lf 3522833) (lf 3522833))) (node (node (lf 3691192343) (lf 837748699420852240) (lf 114354578489392) (lf 3691192343)) (node (lf 68723839311925) (lf 6863008546213539004462) (lf 68723839311925) (lf 68723839311925)) (node (lf 16040927463) (lf 127558314950668) (lf 16040927463) (lf 16040927463)) (node (lf 3547567) (lf 747672308155727880) (lf 3547567) (lf 3547567))) (node (node (lf 188431) (lf 837761893560287256) (lf 7674728341350577111096) (lf 188431)) (node (lf 1477237857751449608) (lf 113258019799092) (lf 1477237857751449608) (lf 1477237857751449608)) (node (lf 68727597867093) (lf 122608700391466) (lf 68727597867093) (lf 68727597867093)) (node (lf 3277173) (lf 8560280116893024223240) (lf 3277173) (lf 3277173)))) (node (node (node (lf 2617319431) (lf 963877534318641198) (lf 7305739396888977145876) (lf 2617319431)) (node (lf 32438747488267) (lf 9150368772665060474908) (lf 9002947967751213940810) (lf 32438747488267)) (node (lf 51132995510293) (lf 963883576398102606) (lf 51132995510293) (lf 51132995510293)) (node (lf 2105595) (lf 114355585286204) (lf 2105595) (lf 2105595))) (node (node (lf 26939175837705) (lf 783705503086870544) (lf 127550328537130) (lf 26939175837705)) (node (lf 9076653869361651826838) (lf 783718702461075496) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 68725987057755) (lf 945830694914506760) (lf 68725987057755) (lf 68725987057755)) (node (lf 3408159) (lf 1044957723055947856) (lf 3408159) (lf 3408159))) (node (node (lf 10330428900450345582600) (lf 7084387473004291375120) (lf 1044943972181000240) (lf 10330428900450345582600)) (node (lf 35737953509409) (lf 864786793483468846) (lf 35737953509409) (lf 35737953509409)) (node (lf 8121032745) (lf 1004411578487455764) (lf 8121032745) (lf 8121032745)) (node (lf 3293515) (lf 882780298319101960) (lf 3293515) (lf 3293515))) (node (node (lf 1564815) (lf 95665833492504) (lf 972892980581646392) (lf 1564815)) (node (lf 1663173) (lf 8322285620) (lf 1663173) (lf 1663173)) (node (lf 2023543) (lf 12818284592) (lf 2023543) (lf 2023543)) (node (lf 3359103) (lf 114354578341900) (lf 3359103) (lf 3359103)))) (node (node (node (lf 1677795335) (lf 13087244340) (lf 7305793440084505690132) (lf 1677795335)) (node (lf 62125695688745) (lf 819740901605031964) (lf 1099005866923688040) (lf 62125695688745)) (node (lf 121510599237781) (lf 1117009263874277460) (lf 121510599237781) (lf 121510599237781)) (node (lf 2105473) (lf 936856481008582724) (lf 2105473) (lf 2105473))) (node (node (lf 3422724115) (lf 6862891436130552741904) (lf 936856480001851434) (lf 3422724115)) (node (lf 31339638497305) (lf 837761897184313384) (lf 31339638497305) (lf 31339638497305)) (node (lf 121510666338460) (lf 6375686156) (lf 121510666338460) (lf 121510666338460)) (node (lf 3440943) (lf 134155385634932) (lf 3440943) (lf 3440943))) (node (node (lf 14698373275) (lf 927820695592353808) (lf 120960775323696) (lf 14698373275)) (node (lf 1630403) (lf 95665833902126) (lf 1630403) (lf 1630403)) (node (lf 16040911023) (lf 1099000914557960212) (lf 16040911023) (lf 16040911023)) (node (lf 3359067) (lf 8560117987306438590472) (lf 3359067) (lf 3359067))) (node (node (lf 12953329809) (lf 1116992771199516696) (lf 990900775847247932) (lf 12953329809)) (node (lf 131405532684431) (lf 963870383332311094) (lf 131405532684431) (lf 131405532684431)) (node (lf 13872496543863466164280) (lf 127556167467056) (lf 13872496543863466164280) (lf 13872496543863466164280)) (node (lf 878307490117713936) (lf 1044936275599491084) (lf 878307490117713936) (lf 878307490117713936)))) (node (node (node (lf 5033271307) (lf 107214866874426) (lf 8117513229723985657876) (lf 5033271307)) (node (lf 92487031301390908245950482) (lf 864776898684125212) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 12618104422856248672326) (lf 136347764326512) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3260675) (lf 936857580520210502) (lf 3260675) (lf 3260675))) (node (node (lf 46731190542357) (lf 756683908678221840) (lf 118759201587248) (lf 46731190542357)) (node (lf 136352328261800) (lf 981877085260431400) (lf 136352328261800) (lf 136352328261800)) (node (lf 942181) (lf 108858027065356) (lf 942181) (lf 942181)) (node (lf 3178809) (lf 990866690986311688) (lf 3178809) (lf 3178809))) (node (node (lf 85837127663781805736230924) (lf 79173159616528) (lf 7674728338052042227762) (lf 85837127663781805736230924)) (node (lf 1035945575865442498) (lf 102261024309300) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 7986896979) (lf 1004417077253636134) (lf 7986896979) (lf 7986896979)) (node (lf 3539297) (lf 7674737322161552801800) (lf 3539297) (lf 3539297))) (node (node (lf 127005875314855) (lf 116554675683352) (lf 1044956066809086012) (lf 127005875314855)) (node (lf 62128917192721) (lf 927843784262795322) (lf 62128917192721) (lf 62128917192721)) (node (lf 9445854497302812360888) (lf 118760075051058) (lf 9445854497302812360888) (lf 9445854497302812360888)) (node (lf 113262784528408) (lf 1098992666072973324) (lf 113262784528408) (lf 113262784528408)))))) (node (node (node (node (node (lf 90119) (lf 7516479512) (lf 1099005860212703244) (lf 90119)) (node (lf 1035927981128999046) (lf 1117010363385823256) (lf 8560181070686570725444) (lf 1035927981128999046)) (node (lf 63228026216531) (lf 102262098362426) (lf 63228026216531) (lf 63228026216531)) (node (lf 2056315) (lf 1044957721042681906) (lf 2056315) (lf 2056315))) (node (node (lf 15944059559941) (lf 963877535526600768) (lf 9003001981259928535060) (lf 15944059559941)) (node (lf 133603213598867) (lf 7896161312436369653788) (lf 133603213598867) (lf 133603213598867)) (node (lf 119311441649815) (lf 127558314950719) (lf 119311441649815) (lf 119311441649815)) (node (lf 3293449) (lf 990900776048754758) (lf 3293449) (lf 3293449))) (node (node (lf 83418980840616371454885892) (lf 6715398548333900709904) (lf 891813885987192880) (lf 83418980840616371454885892)) (node (lf 104466155454618) (lf 92367299149864) (lf 104466155454618) (lf 104466155454618)) (node (lf 1990887) (lf 114355585286156) (lf 1990887) (lf 1990887)) (node (lf 3506491) (lf 6567707497755597504520) (lf 3506491) (lf 3506491))) (node (node (lf 990879889489084564) (lf 819740897712504856) (lf 1098997068280528946) (lf 990879889489084564)) (node (lf 5436399685) (lf 954868679756480564) (lf 5436399685) (lf 5436399685)) (node (lf 16846332147) (lf 1044957720237375526) (lf 16846332147) (lf 16846332147)) (node (lf 3342691) (lf 7674755336560062316552) (lf 3342691) (lf 3342691)))) (node (node (node (lf 4630585349) (lf 878307491728326696) (lf 936830091722620948) (lf 4630585349)) (node (lf 12416524455) (lf 756690506821730332) (lf 972891882009526342) (lf 12416524455)) (node (lf 8929188018558074372242) (lf 981890280205271104) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 14020102025498824769596) (lf 122610043519032) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 13892722831) (lf 119859854442586) (lf 1044926379994873894) (lf 13892722831)) (node (lf 11363716799950966136882) (lf 1116978477817331740) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 104576584825608357357961242) (lf 882810539452432392) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3375385) (lf 1044957722653294666) (lf 3375385) (lf 3375385))) (node (node (lf 12282159239) (lf 79171280076816) (lf 134148203708464) (lf 12282159239)) (node (lf 1564735) (lf 819750797209681966) (lf 1564735) (lf 1564735)) (node (lf 16040911015) (lf 105013292957716) (lf 16040911015) (lf 16040911015)) (node (lf 3342661) (lf 8560036922513145774088) (lf 3342661) (lf 3342661))) (node (node (lf 1319063) (lf 92365419511832) (lf 9002893914660080746552) (lf 1319063)) (node (lf 12175328513094792527882) (lf 1117009263874179124) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 112434676557187077582389332) (lf 114355585286186) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (node (lf 3424633) (lf 81367887151116) (lf 3424633) (lf 3424633)))) (node (node (node (lf 9597689991) (lf 107214597963828) (lf 8117396136133673811988) (lf 9597689991)) (node (lf 26941189349415) (lf 954848888547082268) (lf 9002956978249003581520) (lf 26941189349415)) (node (lf 119311307530437) (lf 1117005965339394126) (lf 119311307530437) (lf 119311307530437)) (node (lf 2056439) (lf 120959097602108) (lf 2056439) (lf 2056439))) (node (node (lf 82209907429036952849072136) (lf 927820693310210064) (lf 882806686598234154) (lf 82209907429036952849072136)) (node (lf 31339772813337) (lf 92366493351976) (lf 31339772813337) (lf 31339772813337)) (node (lf 68725987057749) (lf 1004423672310235144) (lf 68725987057749) (lf 68725987057749)) (node (lf 3211559) (lf 1044950569250971730) (lf 3211559) (lf 3211559))) (node (node (lf 6107127827) (lf 837748703850086416) (lf 1044946171204288560) (lf 6107127827)) (node (lf 141300197695649) (lf 7896161322331974303790) (lf 141300197695649) (lf 141300197695649)) (node (lf 15638249640) (lf 945837291984273428) (lf 15638249640) (lf 15638249640)) (node (lf 3490127) (lf 990866690986606600) (lf 3490127) (lf 3490127))) (node (node (lf 2214830097) (lf 116553870114840) (lf 9003056044246666379320) (lf 2214830097)) (node (lf 1810629) (lf 837769593765707830) (lf 1810629) (lf 1810629)) (node (lf 16712130791) (lf 108864469516336) (lf 16712130791) (lf 16712130791)) (node (lf 3539327) (lf 4026925068) (lf 3539327) (lf 3539327)))) (node (node (node (lf 2751668233) (lf 963877534855512118) (lf 8560172037099036901396) (lf 2751668233)) (node (lf 62126769446953) (lf 837755299040804892) (lf 62126769446953) (lf 62126769446953)) (node (lf 121510330671253) (lf 981902372954128470) (lf 121510330671253) (lf 121510330671253)) (node (lf 8658034801) (lf 122610043617348) (lf 8658034801) (lf 8658034801))) (node (node (lf 10403094675) (lf 8043483056850111528976) (lf 118760812396586) (lf 10403094675)) (node (lf 66524816023577) (lf 864783494948585512) (lf 66524816023577) (lf 66524816023577)) (node (lf 778319) (lf 97862910623756) (lf 778319) (lf 778319)) (node (lf 3162419) (lf 1099005860212703327) (lf 3162419) (lf 3162419))) (node (node (lf 33537051025421) (lf 9150539902853831098384) (lf 1099005860212703280) (lf 33537051025421)) (node (lf 14295801989) (lf 864791188308672564) (lf 14295801989) (lf 14295801989)) (node (lf 62129454063665) (lf 860288695038050342) (lf 62129454063665) (lf 62129454063665)) (node (lf 3244381) (lf 945830694041911304) (lf 3244381) (lf 3244381))) (node (node (lf 1384581) (lf 927847081589604376) (lf 1044946171204288572) (lf 1384581)) (node (lf 8781650092016033906830) (lf 1116992771199860790) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 136905775456473) (lf 860288695843356722) (lf 136905775456473) (lf 136905775456473)) (node (lf 107212048171024) (lf 127550328635404) (lf 107212048171024) (lf 107212048171024))))) (node (node (node (node (lf 1138821) (lf 13087244312) (lf 972868788909555732) (lf 1138821)) (node (lf 26940786663433) (lf 7516979224) (lf 8560226106682844512324) (lf 26940786663433)) (node (lf 102158438002440724053245970) (lf 927847082797678656) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16846315739) (lf 882810542673657912) (lf 16846315739) (lf 16846315739))) (node (node (lf 1206980094371930122) (lf 1116999922857476160) (lf 936839987327270950) (lf 1206980094371930122)) (node (lf 133053390676114) (lf 954848891231698972) (lf 133053390676114) (lf 133053390676114)) (node (lf 8191327264458147414166) (lf 666607518017028104) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3293453) (lf 1044957722384859206) (lf 3293453) (lf 3293453))) (node (node (lf 954848892909928580) (lf 7895990169053459496976) (lf 118759604289584) (lf 954848892909928580)) (node (lf 35738222026805) (lf 864786790262145070) (lf 35738222026805) (lf 35738222026805)) (node (lf 7852597349) (lf 14497079308) (lf 7852597349) (lf 7852597349)) (node (lf 3350935) (lf 7305577260705321746440) (lf 3350935) (lf 3350935))) (node (node (lf 270363) (lf 981870486713761816) (lf 936849882932019256) (lf 270363)) (node (lf 5436399625) (lf 105560632983604) (lf 5436399625) (lf 5436399625)) (node (lf 16577880243) (lf 6375735338) (lf 16577880243) (lf 16577880243)) (node (lf 3375473) (lf 8117504215927661133832) (lf 3375473) (lf 3375473)))) (node (node (node (lf 10000343173) (lf 107213658914856) (lf 1098959680723877908) (lf 10000343173)) (node (lf 128105521160359) (lf 6715398554930970476572) (lf 972892981521170502) (lf 128105521160359)) (node (lf 51132995625029) (lf 1116998268758130752) (lf 51132995625029) (lf 51132995625029)) (node (lf 1007735) (lf 1099000916973879352) (lf 1007735) (lf 1007735))) (node (node (lf 13892706439) (lf 136352529055840) (lf 972891879862042662) (lf 13892706439)) (node (lf 93694038668630720082395158) (lf 7084333443002902364200) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 9224371956933029675210) (lf 1004411577682149384) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3522841) (lf 1004418179583852624) (lf 3522841) (lf 3522841))) (node (node (lf 31338296188949) (lf 7084369458605781860368) (lf 118760409694256) (lf 31338296188949)) (node (lf 516143) (lf 837765194645454894) (lf 516143) (lf 516143)) (node (lf 9076870068535266164902) (lf 105013293056020) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3457353) (lf 936823494652805128) (lf 3457353) (lf 3457353))) (node (node (lf 1269911) (lf 95661001654296) (lf 7674755362948341383224) (lf 1269911)) (node (lf 13893197963) (lf 1117010363385823284) (lf 13893197963) (lf 13893197963)) (node (lf 112434676557187076642734132) (lf 120952655151146) (lf 112434676557187076642734132) (lf 112434676557187076642734132)) (node (lf 3187075) (lf 990873288056143884) (lf 3187075) (lf 3187075)))) (node (node (node (lf 11208351879) (lf 113262784528436) (lf 891794094777925652) (lf 11208351879)) (node (lf 91277957943850287122137102) (lf 1116978477548339228) (lf 8560280156475442823248) (lf 91277957943850287122137102)) (node (lf 134705007206611) (lf 963886874932985940) (lf 134705007206611) (lf 134705007206611)) (node (lf 2023663) (lf 134148203995196) (lf 2023663) (lf 2023663))) (node (node (lf 87970662170760) (lf 79172353589264) (lf 1044936275599491114) (lf 87970662170760)) (node (lf 66524816023607) (lf 7822239234749645635624) (lf 66524816023607) (lf 66524816023607)) (node (lf 12839492374438441861204) (lf 1098953083654496264) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 3424553) (lf 120960776134748) (lf 3424553) (lf 3424553))) (node (node (lf 10537361547) (lf 864770299735310352) (lf 990906273405468720) (lf 10537361547)) (node (lf 1153027620231119008) (lf 954858786836348974) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 13355992209000575352874) (lf 122610043224084) (lf 13355992209000575352874) (lf 13355992209000575352874)) (node (lf 3293523) (lf 972875385174114312) (lf 3293523) (lf 3293523))) (node (node (lf 4362346521) (lf 7516618776) (lf 945863679390810172) (lf 4362346521)) (node (lf 100949364644900102929465358) (lf 864791191529979958) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16577880247) (lf 114355585286192) (lf 16577880247) (lf 16577880247)) (node (lf 107212047581200) (lf 120952453464076) (lf 107212047581200) (lf 107212047581200)))) (node (node (node (lf 756683911430455428) (lf 1116999922186387510) (lf 9002902902068126203924) (lf 756683911430455428)) (node (lf 11216124826914795094032) (lf 7600923335263932383260) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 8117540287063797563540) (lf 1117012562409160794) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 8657969217) (lf 1044942872669577284) (lf 8657969217) (lf 8657969217))) (node (node (lf 14161207443) (lf 702640715028725776) (lf 990906273405468714) (lf 14161207443)) (node (lf 106115288719529) (lf 7896161319033439420456) (lf 106115288719529) (lf 106115288719529)) (node (lf 12987084341976450695248) (lf 122607894986764) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 3309875) (lf 74770012012552) (lf 3309875) (lf 3309875))) (node (node (lf 51129237020685) (lf 981863890047156240) (lf 882803388063383602) (lf 51129237020685)) (node (lf 5839052807) (lf 981884780365135924) (lf 5839052807) (lf 5839052807)) (node (lf 13577380161132323012656) (lf 882810541465698342) (lf 13577380161132323012656) (lf 13577380161132323012656)) (node (lf 3318163) (lf 1098953083654209544) (lf 3318163) (lf 3318163))) (node (node (lf 88859811120685952419553314) (lf 105560632983576) (lf 1044949469739221052) (lf 88859811120685952419553314)) (node (lf 5436465169) (lf 1116992771468492854) (lf 5436465169) (lf 5436465169)) (node (lf 136905641238713) (lf 882810542271004722) (lf 136905641238713) (lf 136905641238713)) (node (lf 107212852920344) (lf 990899676335603724) (lf 107212852920344) (lf 107212852920344))))) (node (node (node (node (lf 1204359) (lf 963877533110681628) (lf 909808493555695636) (lf 1204359)) (node (lf 57727112241161) (lf 8322416664) (lf 9002956971651933814852) (lf 57727112241161)) (node (lf 133605092925651) (lf 954868681635692608) (lf 133605092925651) (lf 133605092925651)) (node (lf 68727732084829) (lf 891813887665029176) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 3154255887) (lf 113262784806990) (lf 9002812839971183280166) (lf 3154255887)) (node (lf 64325255864371) (lf 981870488190664732) (lf 64325255864371) (lf 64325255864371)) (node (lf 136903762043093) (lf 105012487602184) (lf 136903762043093) (lf 136903762043093)) (node (lf 3440913) (lf 945866978798223434) (lf 3440913) (lf 3440913))) (node (node (lf 116558702747780) (lf 9150368766067990708240) (lf 107756703416368) (lf 116558702747780)) (node (lf 68723570860085) (lf 95665028235310) (lf 68723570860085) (lf 68723570860085)) (node (lf 7047274567) (lf 122610311200780) (lf 7047274567) (lf 7047274567)) (node (lf 3473729) (lf 8117233999950018412552) (lf 3473729) (lf 3473729))) (node (node (lf 221207) (lf 783718697226534936) (lf 1044936275599523896) (lf 221207)) (node (lf 7046995977) (lf 113256140750900) (lf 7046995977) (lf 7046995977)) (node (lf 9224480056519836713138) (lf 12818284586) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 3506545) (lf 990910674404868104) (lf 3506545) (lf 3506545)))) (node (node (node (lf 13221666949) (lf 878301994572759086) (lf 972875385979420692) (lf 13221666949)) (node (lf 15637749897) (lf 7822203199355556839452) (lf 8560280150977884684358) (lf 15637749897)) (node (lf 46734814781461) (lf 8043735292514105196622) (lf 46734814781461) (lf 46734814781461)) (node (lf 974943) (lf 122608834625596) (lf 974943) (lf 974943))) (node (node (lf 26939175854093) (lf 136352529088632) (lf 111055640854570) (lf 26939175854093)) (node (lf 7010591510958326464662) (lf 783718700582027304) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9224371956382669815962) (lf 936853734980976648) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3490077) (lf 1004423677142073424) (lf 3490077) (lf 3490077))) (node (node (lf 10330428900450345598996) (lf 819734304535265296) (lf 936857579513495600) (lf 10330428900450345598996)) (node (lf 1564847) (lf 7896071250339426730030) (lf 1564847) (lf 1564847)) (node (lf 8121098345) (lf 882786897200971796) (lf 8121098345) (lf 8121098345)) (node (lf 3195211) (lf 801715503818473480) (lf 3195211) (lf 3195211))) (node (node (lf 1237135) (lf 95663954444312) (lf 8117504242315940200504) (lf 1237135)) (node (lf 14832771275) (lf 1117012562409111604) (lf 14832771275) (lf 14832771275)) (node (lf 136355885498580) (lf 134155384815658) (lf 136355885498580) (lf 136355885498580)) (node (lf 3416479) (lf 118758396182540) (lf 3416479) (lf 3416479)))) (node (node (node (lf 7305658333200028598407) (lf 13087014964) (lf 990873288056471572) (lf 7305658333200028598407)) (node (lf 1071961176664227982) (lf 7822239228152575868956) (lf 1098997070428012626) (lf 1071961176664227982)) (node (lf 134704470319253) (lf 9150566961834990714964) (lf 134704470319253) (lf 134704470319253)) (node (lf 1958079) (lf 1004411581708681284) (lf 1958079) (lf 1958079))) (node (node (lf 936836693155233928) (lf 6420169578360718196752) (lf 14496006186) (lf 936836693155233928)) (node (lf 35737953542185) (lf 7084387486198430908456) (lf 35737953542185) (lf 35737953542185)) (node (lf 121510733455517) (lf 105014500835340) (lf 121510733455517) (lf 121510733455517)) (node (lf 3309867) (lf 127558315868264) (lf 3309867) (lf 3309867))) (node (node (lf 14698111123) (lf 7822347307946563190800) (lf 990907372917112880) (lf 14698111123)) (node (lf 614467) (lf 981880383795314734) (lf 614467) (lf 614467)) (node (lf 7449960527) (lf 1044957719029415956) (lf 7449960527) (lf 7449960527)) (node (lf 3424599) (lf 7305739390291907379208) (lf 3424599) (lf 3424599))) (node (node (lf 6510092321) (lf 954863182198259736) (lf 1098986069003108412) (lf 6510092321)) (node (lf 114912858267791) (lf 927841586313281590) (lf 114912858267791) (lf 114912858267791)) (node (lf 2039929) (lf 14496292912) (lf 2039929) (lf 2039929)) (node (lf 107212047810576) (lf 936849882931986444) (lf 107212047810576) (lf 107212047810576)))) (node (node (node (lf 92368641532036) (lf 954870335869190202) (lf 8560226080294565445652) (lf 92368641532036)) (node (lf 32439150206995) (lf 864776896805077020) (lf 32439150206995) (lf 32439150206995)) (node (lf 9003002018649834291348) (lf 136347495825504) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3162371) (lf 1099000917779185732) (lf 3162371) (lf 3162371))) (node (node (lf 7748434236364146507923) (lf 6862945479326081286160) (lf 828760191729549360) (lf 7748434236364146507923)) (node (lf 105565532897448) (lf 9150539916047970631720) (lf 105565532897448) (lf 105565532897448)) (node (lf 12987084341976450596896) (lf 107758515421196) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 3424567) (lf 891787497707765768) (lf 3424567) (lf 3424567))) (node (node (lf 85837127537679366701088780) (lf 1116971880478933008) (lf 118759201669170) (lf 85837127537679366701088780)) (node (lf 118211393151111) (lf 100063880069172) (lf 118211393151111) (lf 118211393151111)) (node (lf 8255348851) (lf 909832139229970470) (lf 8255348851) (lf 8255348851)) (node (lf 3473761) (lf 8117450172732132589576) (lf 3473761) (lf 3473761))) (node (node (lf 96218610196615) (lf 113257214492696) (lf 120960775323708) (lf 96218610196615)) (node (lf 7584096337) (lf 864793390553235514) (lf 7584096337) (lf 7584096337)) (node (lf 141303956054201) (lf 1004413779524010034) (lf 141303956054201) (lf 141303956054201)) (node (lf 107214597963800) (lf 118761215098892) (lf 107214597963800) (lf 107214597963800))))) (node (node (node (node (lf 873778601320824964) (lf 1116999920441557020) (lf 828743699055116308) (lf 873778601320824964)) (node (lf 57728185999369) (lf 6862945485923151052828) (lf 8560280149878373056580) (lf 57728185999369)) (node (lf 133605361377491) (lf 963875880890449984) (lf 133605361377491) (lf 133605361377491)) (node (lf 14020102025499227619420) (lf 1004417078461595704) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 5301985295) (lf 116561319559252) (lf 882796790993616934) (lf 5301985295)) (node (lf 33538930286613) (lf 1116978477548699676) (lf 33538930286613) (lf 33538930286613)) (node (lf 16644776148) (lf 1004400582565707784) (lf 16644776148) (lf 16644776148)) (node (lf 3178773) (lf 990902975072010314) (lf 3178773) (lf 3178773))) (node (node (lf 5838675991) (lf 864770297587728400) (lf 115454224334896) (lf 5838675991)) (node (lf 68723839311901) (lf 7084369475098456277038) (lf 68723839311901) (lf 68723839311901)) (node (lf 16577798375) (lf 134148203995148) (lf 16577798375) (lf 16577798375)) (node (lf 3178821) (lf 6789149491433807593480) (lf 3178821) (lf 3178821))) (node (node (lf 778263) (lf 864783491727163416) (lf 7748515317645549535288) (lf 778263)) (node (lf 1663051) (lf 963886874261880884) (lf 1663051) (lf 1663051)) (node (lf 68727597867061) (lf 108864469516330) (lf 68727597867061) (lf 68727597867061)) (node (lf 3309941) (lf 9003001974662858768392) (lf 3309941) (lf 3309941)))) (node (node (node (lf 4764803079) (lf 107214061436974) (lf 7453313349478921994260) (lf 4764803079)) (node (lf 10994520702000933650442) (lf 783712105391308828) (lf 1044953874362597450) (lf 10994520702000933650442)) (node (lf 64327672045589) (lf 963883577471844430) (lf 64327672045589) (lf 64327672045589)) (node (lf 2105591) (lf 122609505796156) (lf 2105591) (lf 2105591))) (node (node (lf 44531361882121) (lf 79168327057424) (lf 134148203610154) (lf 44531361882121)) (node (lf 9076653868811560468630) (lf 819747494782468136) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332555816989) (lf 1004418174752014344) (lf 53332555816989) (lf 53332555816989)) (node (lf 3440927) (lf 1098992666073096272) (lf 3440927) (lf 3440927))) (node (node (lf 1269787) (lf 7822257235954015617040) (lf 1098987168514752560) (lf 1269787)) (node (lf 70922862534705) (lf 9150449847353957941294) (lf 70922862534705) (lf 70922862534705)) (node (lf 108807751488355205487820840) (lf 909808494965243924) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3342667) (lf 891787497708060680) (lf 3342667) (lf 3342667))) (node (node (lf 1826959) (lf 100059182432280) (lf 9002956965054864048184) (lf 1826959)) (node (lf 1810635) (lf 136347495825460) (lf 1810635) (lf 1810635)) (node (lf 8121147479) (lf 14965768240) (lf 8121147479) (lf 8121147479)) (node (lf 3383707) (lf 14495858700) (lf 3383707) (lf 3383707)))) (node (node (node (lf 13745036271621) (lf 878304194132918326) (lf 7674728321559367811092) (lf 13745036271621)) (node (lf 35737416622097) (lf 819740902410338332) (lf 35737416622097) (lf 35737416622097)) (node (lf 134704738771141) (lf 116556554829908) (lf 134704738771141) (lf 134704738771141)) (node (lf 8658067577) (lf 1004417079266902084) (lf 8658067577) (lf 8658067577))) (node (node (lf 5570207763) (lf 7084252365015470014480) (lf 1044942872669356074) (lf 5570207763)) (node (lf 66524279119913) (lf 9150422822457658785832) (lf 66524279119913) (lf 66524279119913)) (node (lf 1826911) (lf 14965620748) (lf 1826911) (lf 1826911)) (node (lf 3506479) (lf 1044956066809110620) (lf 3506479) (lf 3506479))) (node (node (lf 8043618171440365453450) (lf 9150512881256066826256) (lf 127557845188656) (lf 8043618171440365453450)) (node (lf 1663171) (lf 1116988373153480750) (lf 1663171) (lf 1663171)) (node (lf 16040714415) (lf 105014500868134) (lf 16040714415) (lf 16040714415)) (node (lf 3391835) (lf 882780298319200264) (lf 3391835) (lf 3391835))) (node (node (lf 105563922071696) (lf 864793387331960856) (lf 1044943972181000252) (lf 105563922071696)) (node (lf 8781650092566125297862) (lf 9150548930943806783542) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 13872528070710259417144) (lf 127550328922160) (lf 13872528070710259417144) (lf 13872528070710259417144)) (node (lf 927848735286345744) (lf 107756703416332) (lf 927848735286345744) (lf 927848735286345744)))) (node (node (node (lf 2885804043) (lf 1116999922454822970) (lf 9002956945263654748180) (lf 2885804043)) (node (lf 92487031319405306755432466) (lf 8043708243428550230044) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 12618104422856248672278) (lf 12818571312) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3285391) (lf 1004417079401119814) (lf 3285391) (lf 3285391))) (node (node (lf 46732801155093) (lf 756683909751963664) (lf 1044932977064558640) (lf 46732801155093)) (node (lf 1531963) (lf 92366493712424) (lf 1531963) (lf 1531963)) (node (lf 876647) (lf 122608834625548) (lf 876647) (lf 876647)) (node (lf 3211577) (lf 1044909887320064008) (lf 3211577) (lf 3211577))) (node (node (lf 121506572230805) (lf 1116971880747565072) (lf 9002893911361545863218) (lf 121506572230805)) (node (lf 963883583311200390) (lf 102262098051124) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 7986896947) (lf 1004418176765280294) (lf 7986896947) (lf 7986896947)) (node (lf 3162467) (lf 972886380290555912) (lf 3162467) (lf 3162467))) (node (node (lf 127005875364007) (lf 116555749425176) (lf 1099005860212703292) (lf 127005875364007)) (node (lf 14027448465) (lf 954865382027067450) (lf 14027448465) (lf 14027448465)) (node (lf 9445854497302812229816) (lf 118759201955890) (lf 9445854497302812229816) (lf 9445854497302812229816)) (node (lf 116561319460888) (lf 120960775323660) (lf 116561319460888) (lf 116561319460888)))))) (node (node (node (node (node (lf 155659) (lf 7516741656) (lf 747678905225494548) (lf 155659)) (node (lf 1035927981531652230) (lf 119853210615832) (lf 9002902928456405270596) (lf 1035927981531652230)) (node (lf 50033618214931) (lf 102262903668794) (lf 50033618214931) (lf 50033618214931)) (node (lf 8389615707) (lf 1099000916571226162) (lf 8389615707) (lf 8389615707))) (node (node (lf 9887580933094851559428) (lf 981891934036115520) (lf 9003056024455457079316) (lf 9887580933094851559428)) (node (lf 102266796662930) (lf 8043735265026314502172) (lf 102266796662930) (lf 102266796662930)) (node (lf 135804116164807) (lf 105012487356424) (lf 135804116164807) (lf 135804116164807)) (node (lf 3178765) (lf 1004423676470984774) (lf 3178765) (lf 3178765))) (node (node (lf 117108525670547) (lf 6862972500923845558288) (lf 909828284765110320) (lf 117108525670547)) (node (lf 137451705688242) (lf 1116985074887098408) (lf 137451705688242) (lf 137451705688242)) (node (lf 1892547) (lf 122609505796108) (lf 1892547) (lf 1892547)) (node (lf 3522875) (lf 6789068426640514777096) (lf 3522875) (lf 3522875))) (node (node (lf 120957017759898) (lf 837755296490422296) (lf 9003056040948131495986) (lf 120957017759898)) (node (lf 7047012421) (lf 963875879145439284) (lf 7047012421) (lf 7047012421)) (node (lf 16443662547) (lf 1098983323579875366) (lf 16443662547) (lf 16443662547)) (node (lf 3178857) (lf 972888579313844232) (lf 3178857) (lf 3178857)))) (node (node (node (lf 1409392645) (lf 927848736896958504) (lf 118757188304916) (lf 1409392645)) (node (lf 11342766217) (lf 9150341751067296202780) (lf 8117504250012521594950) (lf 11342766217)) (node (lf 8929206032956583854226) (lf 105560633245760) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 1056887) (lf 990893079467360312) (lf 1056887) (lf 1056887))) (node (node (lf 11745222795) (lf 1117012567442522202) (lf 7674728331454972461094) (lf 11745222795)) (node (lf 1499191) (lf 783718697629237288) (lf 1499191) (lf 1499191)) (node (lf 104576584825608357357895706) (lf 882780300131205128) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3424537) (lf 1098989367538212938) (lf 3424537) (lf 3424537))) (node (node (lf 14429642887) (lf 79172353818640) (lf 891820483057057840) (lf 14429642887)) (node (lf 532543) (lf 9150404811357684154414) (lf 532543) (lf 532543)) (node (lf 16577781959) (lf 1004400583371014164) (lf 16577781959) (lf 16577781959)) (node (lf 3162439) (lf 74770817564680) (lf 3162439) (lf 3162439))) (node (node (lf 1319055) (lf 92366493253656) (lf 7674737348549831868472) (lf 1319055)) (node (lf 12175328519691862294538) (lf 116556554731572) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 112434676557187077582258228) (lf 14497079338) (lf 112434676557187077582258228) (lf 112434676557187077582258228)) (node (lf 3449251) (lf 882786895388639244) (lf 3449251) (lf 3449251)))) (node (node (node (lf 10134560903) (lf 107214866432052) (lf 8560117993903508357140) (lf 10134560903)) (node (lf 61026184060971) (lf 981870486713958428) (lf 990910679236706384) (lf 61026184060971)) (node (lf 134704738771155) (lf 113258019946574) (lf 134704738771155) (lf 134704738771155)) (node (lf 2056431) (lf 120952655151164) (lf 2056431) (lf 2056431))) (node (node (lf 82209907429036952849055752) (lf 954842291477086224) (lf 909828284765110314) (lf 82209907429036952849055752)) (node (lf 66524279136309) (lf 1116985074618105896) (lf 66524279136309) (lf 66524279136309)) (node (lf 53332555767837) (lf 1044940126038065160) (lf 53332555767837) (lf 53332555767837)) (node (lf 3227943) (lf 1044957723190165586) (lf 3227943) (lf 3227943))) (node (node (lf 6107127819) (lf 7822284257551779889168) (lf 1098989367538040880) (lf 6107127819)) (node (lf 106115624272032) (lf 954858784957300782) (lf 106115624272032) (lf 106115624272032)) (node (lf 16644907176) (lf 1004418175557320724) (lf 16644907176) (lf 16644907176)) (node (lf 3162451) (lf 1044909887320358920) (lf 3162451) (lf 3162451))) (node (node (lf 4362346525) (lf 117653515960344) (lf 891820483057057852) (lf 4362346525)) (node (lf 120960239354052) (lf 837769594571014198) (lf 120960239354052) (lf 120960239354052)) (node (lf 16712130775) (lf 111057050353712) (lf 16712130775) (lf 16712130775)) (node (lf 13086654499) (lf 107756703318028) (lf 13086654499) (lf 13086654499)))) (node (node (node (lf 79790579942186610048679940) (lf 981891933365026870) (lf 9002893894868871446548) (lf 79790579942186610048679940)) (node (lf 62125695639569) (lf 837755300114546716) (lf 62125695639569) (lf 62125695639569)) (node (lf 134705007206549) (lf 117655261151318) (lf 134705007206549) (lf 134705007206549)) (node (lf 8658034785) (lf 990899676537126980) (lf 8658034785) (lf 8658034785))) (node (node (lf 12013707411) (lf 702640713149677584) (lf 1044946171204288554) (lf 12013707411)) (node (lf 66524279021593) (lf 9150449844055423057960) (lf 66524279021593) (lf 66524279021593)) (node (lf 1827035) (lf 122607492284428) (lf 1827035) (lf 1827035)) (node (lf 3195187) (lf 1099005867393450088) (lf 3195187) (lf 3195187))) (node (node (lf 51131384569883) (lf 954842294161932304) (lf 828760191998033970) (lf 51131384569883)) (node (lf 116561454579844) (lf 927841584031383604) (lf 116561454579844) (lf 116561454579844)) (node (lf 13577380161132323209296) (lf 1004403883113906214) (lf 13577380161132323209296) (lf 13577380161132323209296)) (node (lf 3277149) (lf 118756383096840) (lf 3277149) (lf 3277149))) (node (node (lf 1376388) (lf 954868679756480536) (lf 945870276460675132) (lf 1376388)) (node (lf 1712209) (lf 100063880413238) (lf 1712209) (lf 1712209)) (node (lf 141303956283625) (lf 1004403883919212594) (lf 141303956283625) (lf 141303956283625)) (node (lf 107212048302096) (lf 891820483057057804) (lf 107212048302096) (lf 107212048302096))))) (node (node (node (node (lf 1204357) (lf 107212853116956) (lf 9002758786880050085908) (lf 1204357)) (node (lf 57727649128487) (lf 136347495694360) (lf 9002947964452679057476) (lf 57727649128487)) (node (lf 102158438020455122562727954) (lf 927847083871420480) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16846315707) (lf 882806688410271800) (lf 16846315707) (lf 16846315707))) (node (node (lf 1206980094170578948) (lf 107215269625920) (lf 118758396264486) (lf 1206980094170578948)) (node (lf 1089973376620322962) (lf 8043744272225569259548) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 9076798002144061571222) (lf 1004384089891045384) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3326221) (lf 1098987168514957382) (lf 3326221) (lf 3326221))) (node (node (lf 116558702747794) (lf 8043564121643404345360) (lf 990893079265738800) (lf 116558702747794)) (node (lf 35738222026781) (lf 954858784151732270) (lf 35738222026781) (lf 35738222026781)) (node (lf 7047258181) (lf 14496292876) (lf 7047258181) (lf 7047258181)) (node (lf 3375425) (lf 7453151213295266594824) (lf 3375425) (lf 3375425))) (node (node (lf 270359) (lf 85768349646872) (lf 945857082320977976) (lf 270359)) (node (lf 7047012361) (lf 1116998268757737524) (lf 7047012361) (lf 7047012361)) (node (lf 16846315731) (lf 14965669930) (lf 16846315731) (lf 16846315731)) (node (lf 3441009) (lf 8560226073697495678984) (lf 3441009) (lf 3441009)))) (node (node (node (lf 1122437) (lf 95661001654307) (lf 6789203541226405904404) (lf 1122437)) (node (lf 128104447402121) (lf 6862972507520915324956) (lf 990910678565617734) (lf 128104447402121)) (node (lf 64327672045651) (lf 105561438683200) (lf 64327672045651) (lf 64327672045651)) (node (lf 1007727) (lf 107764957872188) (lf 1007727) (lf 1007727))) (node (node (lf 13892968591) (lf 13087244384) (lf 990910676418134054) (lf 13892968591)) (node (lf 93696104730989123407855638) (lf 7600842277067709333544) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8191345281055680184474) (lf 909832137216704520) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3375389) (lf 118761215221840) (lf 3375389) (lf 3375389))) (node (node (lf 31337759285257) (lf 7822239221555506102288) (lf 990899676335603760) (lf 31337759285257)) (node (lf 1581247) (lf 837765195719196718) (lf 1581247) (lf 1581247)) (node (lf 1908841) (lf 81370236289044) (lf 1908841) (lf 1908841)) (node (lf 3490121) (lf 118756382949384) (lf 3490121) (lf 3490121))) (node (node (lf 1269903) (lf 819750793317302296) (lf 972888582535069752) (lf 1269903)) (node (lf 14698504331) (lf 117656066375732) (lf 14698504331) (lf 14698504331)) (node (lf 136905641320661) (lf 127556167467050) (lf 136905641320661) (lf 136905641320661)) (node (lf 3219847) (lf 1044916484389896204) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13355835527) (lf 116561319460916) (lf 909808493555843092) (lf 13355835527)) (node (lf 104465350049934) (lf 85770228891676) (lf 9003002014245277368400) (lf 104465350049934)) (node (lf 121510330785941) (lf 963886876006727764) (lf 121510330785941) (lf 121510330785941)) (node (lf 2023647) (lf 134155384815676) (lf 2023647) (lf 2023647))) (node (node (lf 936836693155233928) (lf 1116971880478343184) (lf 107756703416362) (lf 936836693155233928)) (node (lf 31339772715033) (lf 819747497601056808) (lf 31339772715033) (lf 31339772715033)) (node (lf 12839366271999406669852) (lf 1099000913752653832) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 3162411) (lf 120960775348316) (lf 3162411) (lf 3162411))) (node (node (lf 12550643867) (lf 864770300809052176) (lf 1044949469739221040) (lf 12550643867)) (node (lf 1597507) (lf 963865985285799982) (lf 1597507) (lf 1597507)) (node (lf 1957999) (lf 990873288258060308) (lf 1957999) (lf 1957999)) (node (lf 3342675) (lf 9002812823478508863496) (lf 3342675) (lf 3342675))) (node (node (lf 6509830169) (lf 136347495333912) (lf 118760409694268) (lf 6509830169)) (node (lf 100949364644900102929432590) (lf 9150449851752004452406) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16577781975) (lf 122609505796144) (lf 16577781975) (lf 16577781975)) (node (lf 878287698908119056) (lf 127550328537100) (lf 878287698908119056) (lf 878287698908119056)))) (node (node (node (lf 79174032212100) (lf 107214598537270) (lf 7748569341049868779540) (lf 79174032212100)) (node (lf 11216124835161333628944) (lf 7822284264148849655836) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 9003002018649834406036) (lf 119855089713242) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 8657838145) (lf 1044957722250641476) (lf 8657838145) (lf 8657838145))) (node (node (lf 12013756563) (lf 6420223621556246741008) (lf 1044949469739221034) (lf 12013756563)) (node (lf 136902151184567) (lf 8043735271623384268840) (lf 136902151184567) (lf 136902151184567)) (node (lf 12986944728738600452128) (lf 6375833612) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3326259) (lf 828737101985054728) (lf 3326259) (lf 3326259))) (node (node (lf 51131384569877) (lf 981863891120898064) (lf 891810587452342322) (lf 51131384569877)) (node (lf 47834057990151) (lf 100062001020980) (lf 47834057990151) (lf 47834057990151)) (node (lf 111225898279995991730552880) (lf 882796792805621798) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (node (lf 3375457) (lf 7305793433487435923464) (lf 3375457) (lf 3375457))) (node (node (lf 88859811084653856798556166) (lf 1116998268757737496) (lf 1098992666072973372) (lf 88859811084653856798556166)) (node (lf 62128917192783) (lf 7822284280641524072506) (lf 62128917192783) (lf 62128917192783)) (node (lf 136905641107641) (lf 882803389875388466) (lf 136905641107641) (lf 136905641107641)) (node (lf 107213658325016) (lf 1044942872669356044) (lf 107213658325016) (lf 107213658325016))))) (node (node (node (node (lf 1597575) (lf 981870486713819164) (lf 118757188255764) (lf 1597575)) (node (lf 31339370061833) (lf 136347764326424) (lf 990910678431400004) (lf 31339370061833)) (node (lf 118211795902611) (lf 9150539929242110165056) (lf 118211795902611) (lf 118211795902611)) (node (lf 68727732084797) (lf 1004411580903374904) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 5301739535) (lf 113262784905294) (lf 828753594928267302) (lf 5301739535)) (node (lf 33538661834773) (lf 9150566931048665137180) (lf 33538661834773) (lf 33538661834773)) (node (lf 14564376788) (lf 122604673646600) (lf 14564376788) (lf 14564376788)) (node (lf 3457297) (lf 1004418179181199434) (lf 3457297) (lf 3457297))) (node (node (lf 1237015) (lf 783705508321542160) (lf 108856349261872) (lf 1237015)) (node (lf 68723570860061) (lf 1116988373152989230) (lf 68723570860061) (lf 68723570860061)) (node (lf 7047274535) (lf 127556167467020) (lf 7047274535) (lf 7047274535)) (node (lf 3506497) (lf 8559955857719852957704) (lf 3506497) (lf 3506497))) (node (node (lf 221199) (lf 92362466721816) (lf 1098979471933276216) (lf 221199)) (node (lf 7047094281) (lf 113257214492724) (lf 7047094281) (lf 7047094281)) (node (lf 2007157) (lf 14965768234) (lf 2007157) (lf 2007157)) (node (lf 3539313) (lf 1044953869933412360) (lf 3539313) (lf 3539313)))) (node (node (node (lf 1613957) (lf 878304193596047406) (lf 828743699323617300) (lf 1613957)) (node (lf 128105521160329) (lf 783712103512260636) (lf 9003056051943247773766) (lf 128105521160329)) (node (lf 64327135158293) (lf 954876377143345230) (lf 64327135158293) (lf 64327135158293)) (node (lf 909407) (lf 111057050353724) (lf 909407) (lf 909407))) (node (node (lf 26939175854089) (lf 702640708586242064) (lf 14495907882) (lf 26939175854089)) (node (lf 9076653869361651925158) (lf 783718701655769128) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1810525) (lf 936823495659749384) (lf 1810525) (lf 1810525)) (node (lf 3522845) (lf 1044949475577888848) (lf 3522845) (lf 3522845))) (node (node (lf 10330428896601853558792) (lf 9150404794865009737744) (lf 118760543928368) (lf 10330428896601853558792)) (node (lf 1581121) (lf 8043645202929371578414) (lf 1581121) (lf 1581121)) (node (lf 66528037642281) (lf 1004410478975811604) (lf 66528037642281) (lf 66528037642281)) (node (lf 3244363) (lf 828737101985349640) (lf 3244363) (lf 3244363))) (node (node (lf 1564823) (lf 95665028186136) (lf 8560226100085774745656) (lf 1564823)) (node (lf 1712331) (lf 7516979252) (lf 1712331) (lf 1712331)) (node (lf 16443654356) (lf 105015306240048) (lf 16443654356) (lf 16443654356)) (node (lf 3506557) (lf 107756703268876) (lf 3506557) (lf 3506557)))) (node (node (node (lf 1122313) (lf 13087146036) (lf 1044916484390223892) (lf 1122313)) (node (lf 35737416622121) (lf 8043600157037493141532) (lf 9003002015344788996178) (lf 35737416622121)) (node (lf 121510599237829) (lf 981901275321548884) (lf 121510599237829) (lf 121510599237829)) (node (lf 1827007) (lf 909834883244310596) (lf 1827007) (lf 1827007))) (node (node (lf 114359947894920) (lf 702640710196887568) (lf 127550328635434) (lf 114359947894920)) (node (lf 35737953542169) (lf 7822257249148155150376) (lf 35737953542169) (lf 35737953542169)) (node (lf 14832853149) (lf 122606686879756) (lf 14832853149) (lf 14832853149)) (node (lf 3326251) (lf 134154915668084) (lf 3326251) (lf 3326251))) (node (node (lf 12550627467) (lf 8043708236831480463376) (lf 1044950569250865200) (lf 12550627467)) (node (lf 680003) (lf 95665028595758) (lf 680003) (lf 680003)) (node (lf 7449731119) (lf 1098959680724000788) (lf 7449731119) (lf 7449731119)) (node (lf 3473751) (lf 7674674271766769500168) (lf 3473751) (lf 3473751))) (node (node (lf 10805813393) (lf 100062001020952) (lf 936857579513495612) (lf 10805813393)) (node (lf 131405532717255) (lf 954863183003811894) (lf 131405532717255) (lf 131405532717255)) (node (lf 66528306077753) (lf 14967046192) (lf 66528306077753) (lf 66528306077753)) (node (lf 878301992559493136) (lf 118759604289548) (lf 878301992559493136) (lf 878301992559493136)))) (node (node (node (lf 1138699) (lf 981891933633462330) (lf 9002947938064399990804) (lf 1138699)) (node (lf 63225878454323) (lf 864776897878818844) (lf 63225878454323) (lf 63225878454323)) (node (lf 1761367) (lf 8322416736) (lf 1761367) (lf 1761367)) (node (lf 3187075) (lf 1004413780866187334) (lf 3187075) (lf 3187075))) (node (node (lf 1220629) (lf 7084306408210998558736) (lf 97860561813552) (lf 1220629)) (node (lf 136352328261814) (lf 954855488301465640) (lf 136352328261814) (lf 136352328261814)) (node (lf 843877) (lf 122608700391436) (lf 843877) (lf 843877)) (node (lf 3506487) (lf 936823494652559368) (lf 3506487) (lf 3506487))) (node (node (lf 85837127663781805736280084) (lf 79173159485456) (lf 990889780730888242) (lf 85837127663781805736280084)) (node (lf 127007486173319) (lf 864793387331960884) (lf 127007486173319) (lf 127007486173319)) (node (lf 7852679251) (lf 1004413778718703654) (lf 7852679251) (lf 7852679251)) (node (lf 3490145) (lf 8560172030501967134728) (lf 3490145) (lf 3490145))) (node (node (lf 127005338443943) (lf 113258019799064) (lf 127557845188668) (lf 127005338443943)) (node (lf 6510223377) (lf 9150449853951027707962) (lf 6510223377) (lf 6510223377)) (node (lf 136904835801273) (lf 936846585403932722) (lf 136904835801273) (lf 136904835801273)) (node (lf 107214866432024) (lf 990906273405468684) (lf 107214866432024) (lf 107214866432024))))) (node (node (node (node (lf 1089541) (lf 107212853706780) (lf 81367887380500) (lf 1089541)) (node (lf 10920940896786378440712) (lf 7084306414808068325404) (lf 9003002007648207601732) (lf 10920940896786378440712)) (node (lf 133605092909203) (lf 9150548936441364922432) (lf 133605092909203) (lf 133605092909203)) (node (lf 14020102025499227619388) (lf 1004418177973239864) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 9731956875) (lf 981902379597906006) (lf 891803990382575654) (lf 9731956875)) (node (lf 64325524332597) (lf 85770229252124) (lf 64325524332597) (lf 64325524332597)) (node (lf 1794139) (lf 1004403881100640264) (lf 1794139) (lf 1794139)) (node (lf 3277077) (lf 1004423676739420234) (lf 3277077) (lf 3277077))) (node (node (lf 5838921751) (lf 927820693310439440) (lf 14496006192) (lf 5838921751)) (node (lf 68723570810909) (lf 7822239238048180518958) (lf 68723570810909) (lf 68723570810909)) (node (lf 15638257863) (lf 134155384815628) (lf 15638257863) (lf 15638257863)) (node (lf 3227973) (lf 747672308961034248) (lf 3227973) (lf 3227973))) (node (node (lf 778255) (lf 927833887449874456) (lf 972885284000137272) (lf 778255)) (node (lf 58829979639883) (lf 981901273039798324) (lf 58829979639883) (lf 58829979639883)) (node (lf 66528306044981) (lf 111063492804650) (lf 66528306044981) (lf 66528306044981)) (node (lf 3342709) (lf 9003056017858387312648) (lf 3342709) (lf 3342709)))) (node (node (node (lf 2617368583) (lf 107214061568046) (lf 7674674278363839266836) (lf 2617368583)) (node (lf 10994736874783047434250) (lf 819740897712701468) (lf 972892982192259152) (lf 10994736874783047434250)) (node (lf 64327135043605) (lf 981897974907617358) (lf 64327135043605) (lf 64327135043605)) (node (lf 2105583) (lf 122609640030268) (lf 2105583) (lf 2105583))) (node (node (lf 44533509398541) (lf 819734300642705424) (lf 909824986230177834) (lf 44533509398541)) (node (lf 1515577) (lf 864783491727261736) (lf 1515577) (lf 1515577)) (node (lf 68725718605909) (lf 118756383383560) (lf 68725718605909) (lf 68725718605909)) (node (lf 3490079) (lf 118761349439570) (lf 3490079) (lf 3490079))) (node (node (lf 1946378251) (lf 837748701971038224) (lf 936859778536783920) (lf 1946378251)) (node (lf 96718788228421268288241696) (lf 864786794288775214) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 136904835915945) (lf 1004413777510744084) (lf 136904835915945) (lf 136904835915945)) (node (lf 3359055) (lf 936823494652854280) (lf 3359055) (lf 3359055))) (node (node (lf 8191210140627507527822) (lf 102258474123288) (lf 990910677626093624) (lf 8191210140627507527822)) (node (lf 14832771269) (lf 8322416692) (lf 14832771269) (lf 14832771269)) (node (lf 8121147447) (lf 107764957872176) (lf 8121147447) (lf 8121147447)) (node (lf 3441023) (lf 120952453414924) (lf 3441023) (lf 3441023)))) (node (node (node (lf 22541666230281) (lf 878307492667850806) (lf 7748515297854340235284) (lf 22541666230281)) (node (lf 62126769446959) (lf 7084387479601361141788) (lf 62126769446959) (lf 62126769446959)) (node (lf 119311307415701) (lf 1117009263874408532) (lf 119311307415701) (lf 119311307415701)) (node (lf 8658067569) (lf 945863680263340100) (lf 8658067569) (lf 8658067569))) (node (node (lf 5570256915) (lf 7600761199080276983824) (lf 909835981346619434) (lf 5570256915)) (node (lf 66524279119897) (lf 7600923341861002149928) (lf 66524279119897) (lf 66524279119897)) (node (lf 794719) (lf 12818186252) (lf 794719) (lf 794719)) (node (lf 3178801) (lf 1044957723861254236) (lf 3178801) (lf 3178801))) (node (node (lf 1286173) (lf 8043735258429244735504) (lf 134154915053616) (lf 1286173)) (node (lf 1728707) (lf 95665834033198) (lf 1728707) (lf 1728707)) (node (lf 131407076245678) (lf 105014500917286) (lf 131407076245678) (lf 131407076245678)) (node (lf 3440987) (lf 891787497708158984) (lf 3440987) (lf 3440987))) (node (node (lf 319523) (lf 954865381221548056) (lf 1098987168514752572) (lf 319523)) (node (lf 8191291231262545068174) (lf 981884780768084022) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 13872528070710125199416) (lf 127558314950704) (lf 13872528070710125199416) (lf 13872528070710125199416)) (node (lf 954870333050617872) (lf 114354578489356) (lf 954870333050617872) (lf 954870333050617872)))) (node (node (node (lf 5033517067) (lf 107214866972730) (lf 990910675210174484) (lf 5033517067)) (node (lf 102816619585683) (lf 927827291588378652) (lf 102816619585683) (lf 102816619585683)) (node (lf 12618104422856248573974) (lf 105015709261880) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 3293443) (lf 1004418178912763974) (lf 3293443) (lf 3293443))) (node (node (lf 46732801187861) (lf 9150341744470226436112) (lf 1098976173398310960) (lf 46732801187861)) (node (lf 33539064487979) (lf 1116985074618466344) (lf 33539064487979) (lf 33539064487979)) (node (lf 942183) (lf 111063492804620) (lf 942183) (lf 942183)) (node (lf 3277113) (lf 6124985639985762959368) (lf 3277113) (lf 3277113))) (node (node (lf 121506840682645) (lf 756690501989793816) (lf 972886383109128242) (lf 121506840682645)) (node (lf 1035941177349128326) (lf 1116994970222805044) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 8255332403) (lf 122610043371558) (lf 8255332403) (lf 8255332403)) (node (lf 3195235) (lf 8117459179931387346952) (lf 3195235) (lf 3195235))) (node (node (lf 819750800968704134) (lf 1117009263874179096) (lf 7674737355146901635140) (lf 819750800968704134)) (node (lf 14027440272) (lf 954865383906115642) (lf 14027440272) (lf 14027440272)) (node (lf 9187586568371679461560) (lf 122610043469874) (lf 9187586568371679461560) (lf 9187586568371679461560)) (node (lf 117660831105048) (lf 127557845188620) (lf 117660831105048) (lf 117660831105048)))))))
set_option maxRecDepth 524288 in
private def p33817 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x19ec00446758cea0022358c1c909be13cc3b887b50d6205040bb87b30c1218843b787bd0e020a6c180c32906010c0e1948302894b1384252447b89c611ea23ec4e308f911fe271847e879f13941e743a386aa0e8a1d3c355074d0e861aa83a0881f0d5c207536589be13c2276c4df09d913be26f84eea69307549a4436786b20d9a036c22700d94cde1af9336a5e7074c97952cd8cde4b32120c54b04814d8e0ed92f6a5d3164c97452b586a24ad2965c3292595094619a825087cb13ac1f244ad89ce12b21d8c35d07610f7e27583de87bb13ac1ee43e389d60f8a15bc333056d0aee19982ba857b0ccc15e442186be10829b0c331060d0c16198830488530d7c214442386be108a1c0c35b0701124e2748492892313a4248448f89d2123a15ac33305690ae619982b887070d6c1c1437f86b60dfa1bdc35b06f50df61ad837c884f0d7c213448b89d2122a246c4e909190d261978348868f0cbc1a344b589ce12d2258c4e7096112be27384ae8967139c259534f86b64d3a997c35f265d4abe27492aea57b0ccc95e5335805a4cd4085535f8f3216a29aec13526b71dcc353c7a70d4d1aee35d81a0a6b314142d946cd8f4e1b3237ac7a70de94d5e0a78180a6ab002c0f3535383b20d2a9a8c6a10f394d3e029852b07054d3605580a700394d2e283801704054d2626f866f09e14846814912102d63f3283cd079086e10cc8305079a0f210fc908442586be10929a3c14102ed484e21b9212a68b07243bd81770d6f1c6c35b53438292182c20184a489eb137c27a436780620d9a806d00d214605ac7da53418ee61e963d387a4a67f137c0e484c709e14cf660a8c1d0806308a99dd33b267a05bc0b88ee8a67b3c540b58efa8a8714842a1533b9e123bc40b68f68a4af421490f843524ad10962c98424a67305340c0442581e61092184c331061101b6017804900d91b5e38686d6a66f03a42135335802a01b2999c4e909314cc60248204a65f139c27484208a5314a4292865884f7078c13d532d84c22cf2995c35f01d21092994c35f08491a163b68684a64f00b4038532586b6147c1bf474b8a42080236cc74b0db14c8e04a824c86170cc41855321829e061a98fc65d0b3a188298ec1d701a5095619a8254a6370cbc0ec8346847b078403c823ca633094498bc55b0a154c5698a9219071e480298ac395071248c2989c6cf0d0d3bbe7778f37017a3f0a777c0bf01823bba988cbcf26224c4c5b282e516e54c4e16582d3171d4c465e789cf137a0b344e0530f8066042a986c6450c761802985c65f0c411cee1aa854b0e760902984c3310b0a1624183424183c201fc12053078b72161c23647238eda1c8a982c03703cd1a863b686a0a60711642dc530186a205b495a860325ff1c94351c70d0d4549f6295927ca5fb0fec33592fb8aa64be63ba87930f2215b297bc0a301a54bd6331833ea5e7137c33583fb09e54bc60ed834aa5df0d6c27584e907051b9603f823e81af1eb437240d181ae069c06852ed8066079a484c25b04ca2422975c0a5019d4ba60798428855f0cac15752e7804a00847f452cd864e4b32972c35b009e02bc1c152e3803a048414182b8a5c313a4940801d029606fa96fc7bd0db14b760d481bb019d05d626f84f302ea4b6e3b892d98f6a1ac21a6c32f0ce20bbc1a652d7865e0d3296ac1db01ad4b4e2a9825b0add0f8627580af07c14b4605180d0a59f1c5c3bbc7790eed4b360ea8342a597182c0a48300a593164c079828aa58f028c0c5c1db019906260c481a30315180e14d843f01b604122ffc6030c7a17fa962c7530f7a1a92961c395233d4b06017806ea57f0e1c8cf467d8cfa1e6c2d552bd8ba604a415c52bb87224702399c7330f5a1c7295ccf590176443295bc013001a01ba95ac511005610fc1b152b38b22184414652b1886e037408252af8ba604a424752ad8392068427886b90f7a1dba955c3570aee0374207469f8f161a7a954c7330f5a1a1a953c5e10bce1962952c11d0b7a4a8e09c92a18bba4a7e35587790f514a762308074822b069c0d282550c9a0aea087c32b023616fc15885dd0de61ef43d14075822a003c087407380ea002c039529b8a824a662f285f10cb14a5e949810aa52b142c2af85850cb14a4e07280e3037d4a4637287ad0f310f862ae83e084a70cd4129528f89d615741f2528d89d60f823a5c7bd0f191c9e3d687328cef19dc39346cf8f5a1b3a394c67d0e951bae33e86ea8cf319e4394528b8e6e1e843a4473b874a1a0634086d48d8b1ebc362424f866a093a340c6810e754a2622f92868d871eb4361528786b20d9a374c6e90da71e84369528581d2112408952838eea1a5e3c98696a503048c093801c82430494090801c86970cbc1a5527f812a0974062527d80a608121a0c327068149ee073828aa4f301a4035801c979f49e45e782df058e274a5e7d279179e0b144f7527985b20b0416b89daa4ef039c93ac589051549ce0d281ad030d49c628685d70b4945a6938927322d20a648dc5273853e0a448c15271a2e6463414a91eea4df069c0d78186a4db0e1c1ca8f7ca4d714141408206a4d3190c31d814f0611499e3e9888b0fb6098441c47d38fa620fc12e87e6a4cb039c00e85090519498e12f890784d2241a930c2d705b2202a3e9c25f04d21f4a92fc25f04d2245292ec1d5067d) (ReplayFast.packedGroup 6 0x124c98c849ca78704f40a193d2a737076c1a5863f0c7a0d1c15f939b158e096c29c8b1701464b1c12a805703d2087a9cdc1db046203340da84910926110c24e536d818e0ff45cc8bbd2736024c04e8b172786293433593f9018e075c066866b26360d2c5e0863f24ba0954279822b0eea2b1c3c8936ca7872ef49cd8093018e0ff45cc809d162e4f0c5c783c328154f0e063866b03b60d1c1a58bc10c7e4e9412a87750f224db41128ac6a7372ef4a04940d0cd64f0c5c78343018e075c42c83c324de061c066814b029a49e49cd8ac6a787031c0eb83fd17321544335931b057e2f0492e84f30ee61dbc3ba86a70e7e1e441e7856f26da0e3c56382ed2786273aa07c11b0271503633593b6a81350245de540b9782132418e9120a813031c52683fd173215443358bc125f24e92a03c151030d50163c6856ca80713d49f6d35b02754f369fb81a72805031e5dc93ed1252031c5de82690cd6099c5c78ac7279a4c6aa01c14f060a4fdc0c080e700664d32a00c22925d94ffe2e586588b1b163432c424b8aae092a9fac1d926414fb65dc8bbd0cd624a49c593ed018e4fd49fccb8f27f22f029fed3b706854fee31f8254a7f30f0c93793f716fe0c449c053f7829e4f929fac92927164fb406381d9069618fc9f9c3c324de094a9f8c029011d4fb69f68b16a7df012c03753ed977a2ee49f5c66b25f613d29f4cbc103b219ac92e92fb25e5497625b84bb24ba061a9f3c5830b694f8618e866306811cae3b9872b07354e9e18b93a6a74b132433084f2818f2ee45de8929149a4e943358ac704ce07144e7805f00e6031c79c817102d63d0c7a289091e054f7e31d863f061606bc12952d38eea1e4434b876f25be099c04a855325a61e8410a80c4a74b2ee449493df171e2f040e2831d09924e945de53df97824f7c0d381a3038a132433084f327c22ef29e1d3c302714f861e193e1062e2dfc97e93e5162d4bf613092fca7c313248908261162e4f845bf93e584a64f8e323830aa7c3132430493c4860705043048302a7bf0d2c1a3865b27994f7611880d0a7b7198c1a093d98c464f5e3cd87108e5b1cb43ba53d58eaa11fa9e9c4b317694f4603080c4a72305449c853cfa7762c5a9bad3750ad94f364e782bf05da2dcc08d93cb83a601849e4c4f526b604e29e3c10903054f1633592f525e54f0e08d8b728d2b1a9c34a40c780c2031c9e0d28309e94efe96f8690a7034edc9c053bb81464eea9dec33f26e604e29ddd31103e6093a9dcc12105754ede38b93b58eee13d29d9c09d079d4ec61fd84f4a75f184425a53ad86d64eae2e093a9823e11fa9d3c6090992198497a53a587f609a49bf53a3812e0f3c1c7856ea743183c0a9828506111aee96c86ba8d6f1adc3dc539f8292129a9cec0a326394e6e17089cea7334bd427953978a42080a9cac11d02714e4e0e189cea7230eac259538f87ea2ee29c6c3ad01054e2e0e589cea7130eac314c15b0c2212ca2b8c0fb02ed15ae2b886290ad54e1e3368340a6db0f9c1fe936ca70b1a6438b53838146094a9c0c66f06814dfe3378341259e13ca9bec55106d60f3a9bdc7190f2d4de602186750e394dde01781e6a6eb4da427a53738d561c5a9b8c36b07354dbe0a18607080612929b6cb990a7215442b7536b89e64da63bb87948d371a6c06253678e7e1a429afc0c50d3615ba9a1c02f00e14c8e3a3935ea63310042098bb50c0e1292980d36525eb188c971c79b0ee14ab694180c48d831b5c360527f8f021dba92ec1511769242622d80748f8b076496b47c3808a011c0df47c183421e1234dc69b0f2d1efe33087bd89924d923ddc0f30b260a32089c00b002a044a3dac33325c51ece26f92ac8f5f0cd498c4175839205d23d6d079243513c633384f0821f0b4c08747a789c24d0a39dc07f0e751e861969322860f0cd4183479384ce24223bcc32725e91db601593008dcb152c372411583520452301c02b0c050d0e193834284970cb4125423f83c208fa1d4c35507511d160e8927e89e7137c27942b186560ac20f8c1df03e107b60ef81ec83df077c0f7424d865a09321d2c35507490ab619582ac84fb078c13e427983c609e238dc32724b90cfe193833e86c70d441b1440d86ae10321b8c35306e110261ab840888230d5c208440b86ae102a253c4e1094d0f3627283cc8d7b1c6c35e47198e361c62383c71b0e0d1be638d86f88d5b1c6c356469b8e361a6a0d0c77903411ad63bc86b48e5f1de43a246998ef21a62386c7790e5d1aae3bc86aa80131c34004470b8e1a1c2a347c70d0d1d1bbe38686ee8cff1db433f47698eda1da2346c76d0d191d363b6874c8f231e4c3c847438f261d0a396c7930e591d563d387548e571e9c395479b8f6a1eca3aec7b50eb91d463da87508f031ef43c046838f7a1a0a3adc7bd0eb51d4e3de87528e7f1ef439f47018f7a1c02379c7bd0de51e2e3c5879a8ecf1e2c3b346ff8f161bfa3b2c7a10ec91cde3d087368dc71e84371468b8f421a2a37ec7af0df91b863d786e08efb1eb43be46758f5a19d23a3c7ad0e8d18e63e086388f131f1431c47858f8618e23c1c7bf0c711e063dd86388a9b1e242a645038f02140a3bfc77f0a051df63be85028d831e1428146bf8f06140a0d0c6bf03411af636081a08d731af40d046838d720682004c683001119fe33f80088cf7)) (q (ReplayFast.packedGroup 6 0x602a3cc311023e170413982c1055e1de4387c6f30e1d51de282837f28eb107c249458d8b221632a39c6090c4551c69a68252a8df069c946546d835a12d2a0cc1d3012e506427a546b83ae061aa34c15b0c2212c2a06c6612819519e0e7806107ee500aa32c09f014200729c2d3850685518e0a08609060151862e882bca8bf198425d84f2a8bb19bca2d4161838a1dbc3ba86830d2e0584061545b83a60fdc27a545983b6515e179945288fb04742de847c8e071bd43815455a2760e248984625a5c61892a29c67125ad51463b987750f4a1e442ee86330acd513e2238492a89b130c2608c5c98930fd4624544b87ea0fa4540544598ee2844a228be681e30b4c0785449827a12ca158c2d3023616fc15854478a6a2bf2a22c535021d3eae0b781711f55510e0948492a88312ec4c9543f8c0e4e62a1ec1cf027150e62de85d881e3046ca1c40ed81e203b40df543b8826122aa1cc6672793073c9e45437839a0c6c33182d7067d50d6198814f037d50ce030940ea86313649e3814b003950be1f58c4498930fa4624495d92ba31d44bc83f1189125764ae83fb07e631124aec97507de2572a16c55d015e0f8a9c6c0a927194f7e08f93dea8570eb41e354058b1216d213bc781280909d613b82750cf61ca420753c183a64f0406246b38826123a05ac141065207143598173016a02ec35c86a702611ace35986af0d4e1a0c05b8130a83b50740aa8286a85300ec0f853e98aba4fa2a13c06102715076964941d0511509607c81c302ed508e3038622a84309842b6541f8d561bda9b1d36302ed50762c884b0a83700b40375419879a505e3a187748297052c0838182a59709cc9655415898a073ca0652fb84c24bea3c4c11f0f11504e0738286a82304a4248540da6ca502e97186208f13138c19485c104e60abc37c8788a81310a423953998cc24e628bbc27322ed4fe69a68254a7ab4f54209864509614fb61af835d095d4fa60578254a7c304e40cd80c4a7bf170415753d5882612bc24783af25012e3e08d83f7171d4f4e016806f279f0054085539387564e4a9e6c5a301fe42129e1d3d50e814d9e9b380c4a72718ec31f938f89664e2e0d7928c980718243038c02a6ff0bb496b863d0c7e2f029b1c6b50e094cfe35b86208d63132435852f7835e12ca5dec1f304a2093c3268bbca4bb0ed425a4bc183e609545dec1b505752ee6295805307012ed63478724844714e41114b8f858a4f2a58bc0a526392b1e01687c3003929369719364818f031c5de49298d4e1c4c1a140c7a71e031a42cc1c901f64fb499f40c7818e21645268ac7171e24a40eb92f7162e097c5de4bad88d24a1a5bfc1d526fd2dce073811090b324a452681d7018e216498e80d1035e027c0508181005a0074083849d22952b1e526892903ae031c98e81af030203444e780f724de12dc02b92f1068e2ee432d82bf039e4fb42794a4d978229345638b7f035e068c06380d312512b1e9c98929177a2dcc5c78ac7063a1de45dc87170eee4e925b9cbb9274a4d6c5b94ac7971e099412f93cf158d2dce49480c701a2076c9b18347162e2ef415f825b158e0bb44e78b7302362eb25bfca4d272629345bf93a517712dfe3bd871927c22e3c49480c725e2446c31d831716fd2e963aa87729733053c185475d8eba1dc2494cb99171e24a45d28bb524b92dfe1858b7ea4bb2ee4063911b171e216492e8b17279a2dfc1888bc0a4bb4e2c9f58bbc974b2e645c78929174a2ed61348bbc974b29345cc8b8f018e4f0c88d4b9992522e640ec8bbd26360afc5dc938b27a6099c1308ac7162e0bb49dd8b73139e2dfc195811b1782137c92e92f30ee61dbc353875b27be031c7fb8bc10c12135c26c8bb5174a16e40a484a51ff610dc09a53df816a02ec3418131027a03dc0c053d383b22ef45dc93e9162e4eec5bf8bc124ba4bcc3b7875b018e45345e0860909ae13645da8ba50b720524252915108660f148944b9997322ef298cc23325d92e664948a4d26322e629ddd3df0696068c0d393e4a6db191c1295319a6da2c5c1338ac727762dfc9e99318a7774f7c9dd81a706954f4e18b8bc0a7774f7c1a48225049d4c661338ac726da2c5c0638fdf01763d8c98c8231034e0d1a5ccca4d26da2c5c5dc80c7223619ac5268fc902e24bcc3ba879127362e642a8856ca73715740578252a6db2ee40638261223619ac7e492fb02e24bca99cc7530ede13d298cc227049d4b860a5814d24f12eb602b8138843f052c0a6801c818f2ee406381cf139d031e0638bbd177219ac42c936d263229340eb821f171e099412f8ac7162e0cd405180cd00ae01a403589cf277613d43b986a7027204ec08e80f7175a4ce4970421f818e4c6452681d7177219ac5e0925d09e61dcc3b786cd0e7e031c0eb834b0c7e4c6c15f83fd17324e6c049809d019a2c5c02b825503d208ac5638539043d4e6e06381d7069618f41fe8b990aa24df41e78bad06d24e6c0c492730922124c224849ca633031c5dc866b26322e3c132825f158e2c5c9dd84f50ef61c6438d93c3863a2f0298cc0c707fa2e640ed834b0c7e4c64049809d04a62c5a98cc0c717722f049d287730ede1cfc36683fd173215449be83cf079a2eb41b4839d17722f0426481db069618fc31d863d27364f0c98c9383162d4c663ad8bb909be0cb434181170922) (ReplayFast.packedGroup 6 0x103c06e80d92a02102408e87210ece54a4a9786192a1954c63418d1b012e0222a86cd552a0213a42759531099e057c1c4950d021554c60e781350d4e1dcc1c984f4aa5f1e2c28884e929d21692977c04b25dd548621f84332a423552a96c451265d54ae27484eb29cd19f633e8720aa1b54347465529853e392aa93c45329e1549622283669d133a24392551d89ce2a3462b84bd18b954662c4828c9bbf02fc6ef5513877639bc1db8ebb070a544aa80d5191daa541422d8d5508b23b9c2218ec701ba115c737802b08564ad439286a302065474a80831f1c95548e2748496aa4353c476355018856116c22b844308b235547378ec71dce00ac95a80dd2a01547e1df8e6e8137116476a40998132026c33a551daa320f0c75d81bd035613ac4fb8a1107e2034c468551b88c23b52a8ccedf09ce2634a8bc1ab0366061aa8ac4e909ce53aaa89ce8d2a2313a427384eb06fa004c1d8550f857a0bdaa86c00b06f94d469a885aa931b2634a868a070992282aa86c4bd09862842a85c49b1da9542696b8bceaa0f17ec24d424b813a092a60dd2d71835541627484971da9540e06683feaa034bfc08054ff8cd60fec97994fda6d215baa7dc18f09e953e661d83eb18cd30f61f48c3ca7af0754337860709760c6ca3f93d70c4153de76a8cc1072e0e5475883c11cc95396a728d1aa9eb012403854f3848a07baa78c4e909ce53b2a77c0e7261d4cbe2c3932ea9db03a421154eb86be4ba2a74c5d50935335e67e934f19ad539e025837ca9cb13a4275838719fa0e541be804b1915538e54694e189762a1aa6fc61102b60c2aa6ec31d062e2772a6dc57f0c1209f2a6cd34126c9534e26f84c50b3613c4a20d3410bb126364c69441131d52fe02181eea96f140420754b381ba05b42508d81081e1d1c343474d8e9a1bb2a55c2a302d64ac2a40c15109694b7624e85c7092d3ade28b94289d431d3c744c6a3020539e62e994429ca3055c1824dc58dc61b1a6d1c3170b5536763d585d89ad303842c0840e9a2f17bc2da47ab8e321eaa681c1050d3f1a7c390836280fb35a43ce400983be01f401f800899ff12842074cf989fe09ea66fc02b020932be1058cae99b332841ca8e48998f0cc419994aa996b0cc41999412995f091419c826a99570b3417289ae992b10cc2d44c878bae16a23a5c43506c50e9e03d84a1074d0e961c38dc4803f0e9400f94810e96321c012802119e5321e6528029190d1d2e00f94810e9652c41e083bb25ba32546638cab190d32563a5801f2962008465743a5a97e0e943a5801f296219540dd81a92902362c0668d991b5e32546ce8cd901760f041dd83e31b4652cc6cf43a5a97e1d2c00f94b1290232d47358e89198e345c1e083bb296e01e475b8ea129760f2c2a586870e4e0e9265ac01f290206ec0d480cd296232d41e083bb19be32ac1c783971cf1337e643838f19f132d6728801e995f337c68180c119fd32ae0dd865507c632ac64c8cb5195e159405f83cb12b552fe00f94810e96007ca5894d3297d535e0458261047d535613082691361534e3a5801f29620e541c48e888e97007c199833504521d2aa68c45d250d533e2f58540a99b152c36082409ca352c47289481071e3292a40c2272901532e08e943929934a7c09a46d984c2508436c87a0a98f09a41308b32a98b1e2c2d4548da91a2af2a61c5d7018d53062c380e908aa4ca2a5fccc7070e32aaa5ec00b002a0442a5dc079011552e62a583a4a76b089497646f7a76a1bdaa5bc0bb017a372aa5ac8bf059a230a67fc65507ce06ec1f18d1719f233fc66f94b3879615944ad54b186660cd4a56c52b00a6081aa47c481290f012c1c0528980fe152c1d34d8780f6023a6b6c481092d35a639183629acb2c7416989b09ac3161c2d84d5f86620ccc6aec0f30b260a3a690c0352511335661682d31799324601b9286975b040c9a885a8803f0cc419994871aba007c6af8d6919aa00840148027192235b46908231282635946b08295175a361a6b4d48f1aba521c66a80211ad2324419c82311ac9523ea478335065e2c3448e82611719523e1988333065e52b4a098d612962523c5bb54b1a90e06ec0d480cd046235a419c8d649abb3574a5654af971a097458a54ad99aa348419881a903620cbc6b4818102d6528c198833305460a5c6c38d61295716241444d75861e2e026aecd751b0e0ccc19894131ac2521c0dd81a9066a0cbc6ae8d691abe0a6417f8b7716160ce412e8d65123608c40664d8180f2023a6baccd51aba01e46b48d75011e057c0b88d8108ce01d26bac3330662504c6b081a903620cbc34386cf1ad235746af8cd505fe090411e8d75077a36040c381711482297c12f94a986362a8aa53c0190221529601a8baca947290c5208311149d5286240932aa93f1204a4ec51f0701526e2c080e10819526622a949781d20442a4ac9c909762742a49c45d06cd523e6b482ff1ab9522601a9286a90f523c1998335065e52245b28abd290e2c22a47c333065e0bd4a4754918af216a2a47d489065e52346b253378b0e4cdaa46d48d05920b3c4e0548d932e0b2c55f548b86660cbc17a5489a90a3584199832f25da348414982f51ac9521e12b8d5ea90b0cc419982872907003c0f3548186660cd402481fea843154ca10547f86361de2a3ec3290c121e02a3dc1a7035e))) (q (q (ReplayFast.packedGroup 6 0x548a207c40701320024251950d14fa0d442878029081e2a1c74b8ea9085a15dc1b1871d190a1df40f08da0990b13a427585170a2a35dc9a78e76950f00242878c85072a2a1a642c029085a0e9c3998362950f0024a868a86881f101c04c84a314fa0024a86840f072a2a1e65e952b070e39fa207c4070132128c53e8009081e346c04c840f080e128c53e80092a560e1c73b450187e2025c9e0440f8a02026420384a314fa10b401480090a1e0d8c38e87470942103c06c81ab036632140168a86990b026420384a314fa00242a58395192d29f653e8e5898c713a427585170a2a31566b8934f1ca929f673a950d1cc210bc00486410c9e226c2fd8a7d1caa0e3c4aa8ca8950f061c0854a7daa1a398403d84e909d64d3c1bd837d1ae2141401c804b03be32a4010867b1be249ec17892ec8cf70d5453e80e10cf5128e732864f013219042fc840700123b6c25185d71c4a2554a7b45a589d213ac6bf934f1d05153627484eb1b124d3c74844a39db600a428784e708720d8c390878b094611ac62a8c5b0976318a251c4390a1e13a427380e9085215cc2d2861b1c85101e04c840700123b8c2a684a31cd2143421583630e4a1a3c74f807b09d60f1c1ff80b10115298e0259326913713a424d4555aa563a1a2a6c0291cd2128e22f8ed0813713a427585170a2a360c9a78e868133026c0048a6329120264203d5231da1026604c8407085a548c7324407a65e101627484971d81026604c807b265e10142508e610a1e00a41b187250d1e023c0b88e3e880b139c0d581b3190a061c5434099a65e3a5c74f8e590a1e00a421683630e3a1d1c1e380991ad237d41b7c5890b6d02661f38e9f265e3a5c21680290a1e0d8c38e835709d213ac2518ccb189a30dc44d8405080e02646a88e770a2a0dbc3be86750aaa01e41e6872f0a99354627484eb06fa012c68dc3951965332e74f81ab036612ec25e8187151932162738c8518af31442648c56990b139c547c4c7099631ba531d5231a99026e004842b0136354469f807b14c6114469b850f00520d8c392868f011e05c46984a639aa206ac0d981831a8e12843248641035606cc2738d3106160d2c0b88a6314e60c345234a7d894235a204dc4611da20024215846908aa11846d58e9b0c9206cc2a5809b1cc212841d387390e5235a46f8830b102d026e2a5850f00520d8c38e86cf0e4e0e9c04d88171bf238fc17f8240902f16243afc0e70519026e32481b306150026a828009013629f46aa875f1cde346c01495050856002476f8ed5088e3b1c40b836309f6544c75294b31b65205e53e8edf1aaa1c9434788171b6529f6a82951b001125561189376902f346c3af8e6f005205b46c047618f4a1e0a3afd5050012117476a40df8aee4d449584009801239bc06f8ed52a563a3468d84e9035606cc27384eb092e115c222845f1dbe3b1c6aa818302da0eec7528707894229f41b58a8e8c07139c27583cb094229f206fc0091cde037c7528ed52a46332c3af8edf1a3606f40d581b309d6117c6aa818302da0ecc75d80cf017a0c0e46f83e911cd037e68d8ccb0042002473780df1dce54040d581b309ce0d5403d83030c063b7c76a9523088a117c7638d55030615dc25080dd02da205c207805b0cf71ca433d46038012547a181c3031996346c0048e6f01be06f40d58ebb019e02f43838603078a3b7a3afc4571da9180e25b84a10c063b1a383c4e707d225b2301cedf1a3606ac0d995271aaa060c0b688e1088a3b52181cccb1a36002473780df037a06ac27384eb06063aec06780bd12ae255476a844508ae3b1c2508ede860700241e08e6e81bf10aca8240099dce00242159520801300240148d1a81130d2c17d40099dce14441b187210f1600242bb808901be16a41518e4a82c74d042ee40898112037e2ea84e92a15022677380090aee037c28883630e421e2c392868f0b4a058c6aa8edf0112057c4848ed481130f0c1de8d1b1d763a9403d8ddf0111058e27384eb0942130c75283b11a3601dc047400981be3b9c28883630e421e2c38e80d70e4a540464284e909ba139c763835f25d238140048d552a1a3b52004c5790d4614441a8829b0c06036c2d585a90386050ca6d827d04f6130c252831702361d7c3b086f50e0e1af415880090605037e773851106c61c843c587250d461c7406b83512a02321427484e701be3b1c1af92e91c0a078c2bc94e91dbe3b54a868d550536180c06d85a90386058c13d9529099216aaa94c4e909ba139c2758c65187e047c23e80990eaa1ae2a86c44929e153a677387250d4653a42218ed4a9d313a4273835f25d23814a7884db1aaa057c30140df9dce14441b187210f161c743a385770812103c06e8d5501be3b7ca9494e90b4a1754a8655298c82193c15f85fb2a1b3b5422d9332a9d33b7c6aa8ee72a02190432784e7186a31445d8845b0b3a17e46364c35823a073c3308619a6ba4d9206fcee70a220d8c38e87470aee103c06e80df000e5404204811d0e421e2c392868f190a190426e864f09ce13ac30c8c51186a3b540e793330baa17ec2d282bf099204d4a9886a48c333b9c28883630e4210042bb871d0e8e103c06e84b71aaa03643b3836108d61864016810b02be134430d8e4a8c3314441b185770e421e2c274861929d216a230ccccb0a220d8c38e87470aee) (ReplayFast.packedGroup 6 0x2940df4e6f839a04d2725d4430252111c2484e3d897a4d923ffc7ff0a1538163b287489bf307540e68a0e9beb37d46fc8b8501f2279a6fcc0ff01f627026fac989148603f45374ddf8396073c4ba46998aa2025c38b87150d321cbc3c893a301893726323928c9b7b025c1f98551079d36ce1fe8dab814a368e0ed80d29b07075c9754d7f839205da6bdc1d307e2517a6bbc2cd0596283a665c66728711c1e2bc827a89ef199c0e7933908f9026606f81ab036614bc66584f72a5a3444760809901ee0f140c1852f01323b440b684e909ce13ac64b83b30e0e3a6a6b9c5870851358e13380c49aab16242d94ccb999613de27b854d01be318c1c78ca899ff538c5444ccb88ba548a4e7d4390ea61e8a2a6c0df139e1532649c4a1296e0e9a4e7c3c101be0e2c6bd454d870e35c227fc23100e113de1c380de894710ac64840df81be143c62a8037250e037c286854d0a1e36f462a40df9996324c2978405004613a42758da3085636ac6e4854d0b4a115c22284f7094604bc6aa8d63269e360c27f82a301bd128e6d18dab0b4a111427b845706b237242a68d7f0856332c649852f080a008c320864f260a128c1128d550bf6175c15089ce8947128c6b98d831b66544434e8d770e8e33fa6e4cdab1b4636f622e85a49b67128c080816f09fd36ae6658c93072a31526d1c4e9092e16926c7c5ef1135315627484eb18a9128e06e80db1b1e13dc2c984a289ff13a427584fe999754ac6654da187d22eda6c7c4e909ce036406e842909ed35fe27484e70aee15e427b92e9094535f615094c29acf10dc2d4409b8a26145c28a809b19264bbc28b85150136324c665cd7318c7089c9bb44a389d213ac251409b8a2a145c2d2809b072a318a04dc5150a2e13a46658d550136153422e84968137026c29782a10809332e2898d670a2a145c6b1409b8a2e145404d8ccb18c6144c6b38d6399ae35ca06fc16f0c36037a66bc2252609332e28a85170136144c27484eb072a0dec6498d730d3f08c401794f489ff38d49a78d6a894737cc9a78d628137332c28b85151aaa13a46c795150136324c251802309ee037427f44f789d213ac6be934f1cfd128e297840481371904274864f0a5e541c6c78d7f0946524c63195150a2a54ac73f8da119ae037428a952b09d2125c22c809b09ee04140b78e3489ef13dc34f4da1885610d41b38c6299af145c28a852f080a009c66b4d8f8a2e145428981b90c9e0ae46bf84a31b1e35cc6d080231b4632b26d0c5170a2a363c6b981b90c9e0ae42898da11b47089c9984da19afe128c28a85171aaa363c6f980db09d2324c27fc497025e145428b84f709fe10ac1ca810318c61a8422e879d190e15326c7c5131acd324e27484eb195a4d3c6494d7f89d235fc23084969aff14bc32084e90c9e541a6b3c4e909d60dea6aac4e909d6385c9a78d6699af13a42758cd69aa308ac9984d1583c209143724d0ba9ca33da673c3871cc91016202809929ca0f1467b4ce38a2e091415481ec99bb04d4669d373067d101e2038aa2880b026420294e519ee0f0468344058132334c1f380090ca619240de864109d206ac0d984e70616539467b95271a2a33746788d0b19c6094c069834b0aca354440b846919ce101499e82ff04ba2cba6a8ccf109d6347c30d8c7707d2312a04cc09907760edc0048d51150e39726a8c3bb076e0ef40048a87035606cc7348e33030e05c46a880bf1b85354600481bd0356370c069856511d1348e0b8808e9a3711349974ccb8a2e14542d24c41811e057c9874a7d8b423182281c2092609101e63884bd18ed09e6073810a81330264203827900520f14281845b1cc9140e53e83c51cc200241e18dc3037a06ac72e80d30aca02fc202c4e909ce332a1aac465250d09e604c8407078a002413c850d14fa19240de81b3080a39647308dc318c60d542bb80331c66020c1858d9b03c2152ca66850305fe1b4c6f886e501ce4994143824503ce07e46b8440594fa00242868d1b001214343298649037a19040d581b30696094c1858d23080a0d8c62087250d1e0f0c04580bf1c79101653e842b08661012620c0090a1a29f41b187250e421a3c3c5808b188202fc2bb83c31d59348e03d80791b413106045808f1882348c18e8bf504c22caa691cc410b560c645fc4d1b9b92374403d857708660d8c6de871d0e4a1c84367868f0f16023c6c7824118830c4c6d14bb586c62ed404742798132101c004827918820f141e18d1b072e3972620c3c51a3632a213ccd23078a39d49768467081e310471985b7044e08c46cd8df10d0e15cc6b88e1105220bfc15480d704f1348e0048d1b87862a1a0f7c517007608540f74ccb92c625bc201896a9883139c23384db02be023c6c0807b1b412a1e1ca8387072239f4a958cb894fb113ca78440f8b12119c2db44078132101c2078d37070e0022207c3bf00120e2c6a144078132002469d952b191e101c1ca8d36880f0efc2034099801202642078d3714fa34eca958395191d29f61c38d36894713a427585170a2a348c9a78d3a881f00241e084079a860e2c69d952b072e323a04cc099080e103c53e8a870946549c320864f0bf2139c2758ec1094231b462083e907823ac2543c40f150e0024a7b952b1d060f0464bc38b1d61321676d85d71c492a1e2ea845f266529f674d84a388be)) (q (ReplayFast.packedGroup 6 0xabea0f82aeabc3492490583872449577e25a95dd835a124aaedc0fd14412ca65ad8b611632552459455d981fa03ec51555d7813a4f0e08f93c2abab166c2ce89c48c43188435bc6b702ed574e2d180c6949b2934a3955d18f4a1e6c7fc553b85ca54ea7fcc59d1ff14f0e1b585c12785573e18d952eab9b046cae5c6612791572618e9560ab8f46dc8d38387233557162228492ab87073ca5b859b0c5a5052ae0c4c9098a12ec46e894724ca252aadfd4c90bb14d3e07c934eab7b199c27a50efa1de0e5486d55bb82520af2adcc0f9063e4e9426487730ee21a9c96c8133032a35fa9a7c31f269d56de333859d0c4b13249d2831f0c4956d61fa878eab6756d4ad98a4aab6b03e407d8ba2ab6703f454555b182361a9c3d2813904360232ad7c1cf09ea1dc496c80f926ba500c0ca80bb02e54d169a284f2ab5b28fc07d8b689ff3187c31685d88f1f14d43c74ef79dee3fe41ca8fe8ab57012c1ef55a98c7e193417985faa62b0fd498a47618c0e1d82ad3c11b0cca03c4a1e85652b4b1aac3d4808cab470fd43ab559987ea56629e1d3c3079d568617282cb17d1567e08d957aab3b075c73b558f823a563c962d2c502714dc6264831d2a5d1c361f586650a6a159c3869370ab370fbc3abc1cf2af91d0e09184268323046c1b585c108fe1d5c3ac87430d5a4df40c88138ab33073c98a4e9f8032053474f559782364f22ac7c11d2b1d565608d92eeab2714d40ea957cab23199cac5558f86d656362de847eab17073c37b55898cd613d2ac3c66b09d94c5629a957c8def1bdc158526da62a49b2087c535021d56161fe80d0ab070fa4a99558187d63032abfc5bf05a61772abec66b2a3613d2abdc66f2791334e0e680f90632334c09b55798cd60fd49e455778cde4ef2abac49d0826126aab9c51906e155c60ad8153084d55be333956d82724a7c2ec556b80f213f411f528382520aea087c665021d1c3638687948187074c27a9283018552fe28c94be831b071c18e877882f703e4098417982f206340bd55698c0e1e0a09dc5df0f521aac09bc13b031e04daab3c19502ed04fe09f867ea69f13249d292db02f51ac633086b0a5cb4d3c972824ea9cb554c02994e4aacb2e5c49383f1176d558e0a99278aac319a49de555faabe558445e82c7117d558616982df1231557e49b80c7058a233aaaecb0305be2b12aadd55b018e2dc416989ccaab7556c16f82c713b1556e5f482c514253c76aad8f5b041e3c72aadc21b041a426aaaccae515a20b0456253bd839a4ef2aabc11d279155560238492aaa7014c1015551981e0fa461352a18b7e4a84a19470f8cd207343874f999f32496c1ca921aa8831674a2084f494fb167453e526d9f2e49b47b9554f9f063e7c1c38f78aa9b01442428380aa9724d4aa4c1cf0b7e046c33384f50ee6551e35386f50f4a4bbc09a829b0bb1551632e859d0bb11f062df811b0f814ede0e683e9276d550e3339541839e13d26e2cdc504d554fe15e82f4a9af1a3ca6b470f85621c3c19f472d8e5a13d23c7c6650f1d54f63339526aa7707349db55398392549aa9bc0f926bb4d7427a553586d611faa99c1d5276d54c60da80ccaa5f4d24967871aa76f19bc9db871aaa53076c96b552782c613d2345c1f30575000e001868b0d8d02462f7849c811b16fc2ee40038122000c046532580964c92a91c39323d954869a084f48f1f16fc2b385dd0f4a1e3aa8fc0a3049d546e3ba87910acd544ea88951305b20b5c5095513818e0b944e65511985a2e3416f89ecaa1b0e448c6550b8b3a0b648cb55058a6a031aa80c1a3035e0332a7bc1d7030153c6025837ea9d303bc14554e58aba3b52a71c3d31da9001e0828007011d536e0eb80cca9a7036c38354cda41e0e547c8469987f21a6233dc1e30cf54c5e98b8252a807073ca0147b58a121ed2643c50d190d338e1078ce2a98701e4691474b80561d2aa5bc65d29a550fe25d943ea8330fc4a0c46d98aa61b62a0ac661282950ce0e59432a79b132c9e653cb87ee4f2a358c3150d6152ae28d850a9c7b072471e54a1804e52aaa3bc02906c5513625e944ca78f13649e3537d87d64df29b7c4c126dd13c626f84f09d8f04947634e4b8ba6392a6c1c3fd1b053ade10a8eb6a8eb172ca3a5463862e518aa21c44929414e960e493a4a723135c9c846e583c21b9238dc66f0e35504607b8404a66f115499b4d858a9a36129d1c1a3035e034a9a8c3ad01520f7a99ec02d02214cbe2e99410a64f146c28e8658a4cb135493252ef8b7e0aba974c4f3282e0f3a932c41324530544258495792ae0fdc1f68c3e92af25b41f48956a40b00c40374f818a0e1502771c60d1dc53dee028837c9edf3dbc1c9838d24013dbe7be83851ee53b9e0d681a503053b8e0a8841d09ae12c276fc015024651da4adc95b1dbe0fb41fc8c429dbf256c4ac83eb12e5256e1fb83f507d2256a76ac52306fd3b4602781be9d8f07e415d4ea99d523ab675680bd01823f2a756cef9017e3d0a754d14b1d4b3e2c05d8ff49d3f04440c14e979d523a5c752838f1d3d3a5e7548e971ee20e2c7bb4ea99d523ab275dc23100e53aa67528ea91d3d3ab674b8f6e9d533a941cb91fe9d3f3a7c9064ea587260e541c492289d3f0e5c1c692049d2f3a5c7c783871ef53a5e1c883851f013a3611a93769cfb16341464e7789d6) (q (ReplayFast.packedGroup 6 0x581409d8ee724fe075cacc87412d2e14d42ce91c50b66584cb18527f818e49fca7d4ee78276543cb52863f2a52153c3268ee72cd64c4209dc63f2d4a54a42a7813b2cc20b7ca8295a30e815986a87863f2d4a54a409d966f00ae031cb3094fb03860fd4adc8c30ad4b08c4a8755998a9e5662b51c1172c3e0f9c9e4527f8cd6073c0eb805707ea500c27a80f70ef61c64b51888d25c2060209dd50f00ae18fc2a7927f25e204ecb4cd0f3262949fe97894fb2d3249faacfca9b176e31dc3788be297d353ec6168c492b3e2fa2773d61f07ce4c44094966f03ae015c773866505be1d045868b87039e505cb098b829dcf3b9c063567b8c9a59aa773d4fb0cd6073c27a87730d4e045c09980f701fa3b9c26c967aad47097ca1b8b60aac7055cab156a18cda0cfab4fd66d13da0c644c8566b846259aab41c2b904560af209dc6650e825a5c29a859d027603e4861566b844e0aea93fc66b07ea500a396d695184e2cecb418bf5185e307426f84f5065a18242de927e87371cb41cd562f8cd20cfaac2ca7517e60c5c615550f8c7e4bc4ac296052a625404323864d093659ac18596310abe58bc29284930f76543aac2c0d12c0a54c4a80864706165614b18962f078249b2b4ec25f168d5a6e5b280f914a55a66063967301f25982b4bcc2b04be2d6a3a0c74117155a2e5e68beb14b64dc45f15225ad1628f49125677814a0f7a533ca672ced5a563338669184d59fe0508054aa235444b37d66f2cfd5a4e66a96732b43276416689ec99ab568466a5691882e123ab47c2df2c315a26b44968f072e0e2c7be568f9f2e0e3491850f383aa07240e78988a15f43cc12290aead1b0c7c618568b94962e3418e8bbea44b30bc18f8a76a41747dc8e783951ecd3dbe7b78f8b24160e2491256899f1649241c79224a187430c53a56879f16482c1ca9248ad0b04bc8385683984e073c4f656818a460deaa98c1a52a6159fe06382d72ce759cc509550faa1e08e2b3ec9d304be26bab3dcc1704be2d2ab3cc29722d559de6178a77062e2fd2b3ad197206e0a6c8b35661acc229e2b39c9ef04be26e2b36d66d138159c64e08989063e27c2b37c2e505b259b64e6825f1359579e32695e6ac5f193476a8053002a08e4146962eacd32834b3489eaacd7034432680a507a603340d295e78926579c1af9600984b29ec25e8c24acd3097c4da56679d8e1ed22efd5ed0bbd5996b329261018e0b943f956659092223416f87f894d70c3418c831b14d558860d29620acc727ac0e18a74ac5f58bc17b5651aca2309ab30ca3b04be2a82861d0c31535597e5df831d1495430e12f8a36a12f425c12290c2acbb0dac5b3550b8636542ab2dc31906362a92b2cc6cf1a29595e515831d16314f366098c2b17164f3453a565386320c345174a6794ce292c1878b7c94cf0c641868a66a953141c2af4a3da952097c18c831b147952a618c94a8a46b195432386530c7e594a90ed23507124872a7dcc751852097c5ac4741976e097c58943cf8b7a0dac1e787410e7e1d543b794fb2a695956027837eaca714a41035651971a30bcb0c8a76966f12ec59b564f88da11d42c385b297bb046c5ee564d85be2afab25c3951df1592626984acac1303ec26586612c11587e0d2961e8de303e40e1865d0b3a58b2152c6f10549507e2ce8667283d590646d88d90c1216fcb205647897a050c3d9564585a62c22b21c11b0b7e073c2ce9549018255bab20d5470f0557e608e85bd05be57e2b1fc0f901fa2952a64c1c3299158f607d8ac0abcf579c249563b94b655245255547823616fcaa35639896e11ca30cc6610c31505e1f4836b282e13d2b1bc51b0a89505ea0b93b2a78702741f493c2ac6b071c18c833eac67074c1f884f4ab9f1314ae756318a0a157aab3c0f90632070cab3833eac5f089415e55678e261c5c35386b52acd58b608d85bf2b7d58ae1ca85daac530924b13c1410d05589615c82b7024a080ab11c66101f21324b045621836a0352a64c0f92991052e26c80d101a64e8c0a58183005a5192b0fc1b501a5579eaf384909b3b0b94a1b859d1b3902d618980b4ac3b1054247561b81f2519a310c4cb0c41586632e81c92c0d585e1bf8e788c33073c07e84c50c314d6e9ad9364ac2b075cb09c0a507fa034ab08c419075612b2a5bc1cf296d56960e7811b0cca552407c85652b4a04d2b07c1cf0b7e199426493650ee61e9429a85dcac1b19ac1fa9536ac1713640c45341a682176ab03c31f2c0d58260e193650ee61dc435392d92acf559c09a560789921674a0fd41f26c94d8ea31831702824d8ab02c51b0a8157f6335859b098a57f4316861cac070bb4a9456018ab2142aaffc4970bf957f632e859b0bb113be26380fb09de57ee9ad8132abef04a4afb8e7899bb0b5c0e68cdcabf303f42d095beabef164c15e55378236073c1629536abd314d4af455f585ae031aaf9c1f305e24a0a66ec0f906323372af8c1f305e208e2af7c48f0916049c1bf55ed86be0d6c24555eb80ae08e29bfc35f0b26142a08ac2ed26fe07cc08a537d8e5e4df2af4c2cd011956c60e795bd2b621dcaaf3c415093957962c984708bbf4a0424845db8bbe189c2ed55e38b3a199caf1418f8b7e023413995270f46063c37992eeaa73199ca9c55e389da507e3b987710f4a1e6c2ec862d263d1d0e24887430915) (ReplayFast.packedGroup 6 0x2c545be832b02360254b1346f78aea04fc09d94b5295e5524b2183fb1c7915d609d863f17d2425c6ef8349057e28ea09fc13b2abe04fc95f813f0276557c4da86f729f63ab4aaf854f0aea0fbc92f46f78c7e04ecaaf813f136a0d2c0e0854f0dee4c5446646f78c7e0d2c0d181c10c8e3074aa5830b0dee5524ad288d88def56f43b7832d0cce137c48c88d71236046cb1486f6936b199c7c590f3296a532460e85bf02365524aa387131f7a1594752413f827649fa09cd4a9136902e61f883fb017203043338139027e2a8cb218a5aa65b4cb44c895b714294cb613089812b6e26ea92fcc1d065a580a51dc13b212e031c93f932d147602fc05d932d24be2a84adc8c7aaa97552c49354fbabbe22f2a5ad4fb29695836189831514f5581e18f8c06ab4f0c4418e88daab2b167432e81d105b251fc3d59438ab1709845a3544980c204da7dad4c718e331c460a4e3daae609745af4c7184ba2d221e6c0f907992cfe59f8946981346cc92585d724912cfe4b18b2984be242a539cb91058e2f42516c4bb14e5216659f8b0d062a2caa418c1d509e920be0a7830884933ed44a9413f83a6199c07c81370d4e1dcc71e9365096e074c333960701f2137c1248beb18e2046c9c480b5181104e626f8b1516e25594525832d0236216409c964717461a945d9868309a60eaca2440b7aa92074c3338a2d2c0e2ca2046c1d32b7a1dcc3d286f50ede199c26f8261106220bc5158b090656046cad3958b2b2a02349ae80b700b201740f780db0d0604fc3655603839e199c26f95a511be236447685bf2a8e59043b9878326ca181c25b938911c956960e786672c0e569449c55df8c7e4d4c46b8919124e583c4955583862a2fd2a7dd58304d253ea51dc1cf018e28ec63d8aa10cc2586a5b0c9ad04c2273251dc26107f628ec9a78b60aa4f199c2de9526ab93097c46a40f381e6109aadac36b234d0f3e04e83e90cce0f3aad6d5ad2b6a254416f88c2ab6b0b5c16c88ceab5b031c48e82e51179567e907922b07123e42ac1d5831799566653b959384c228c2ab9cc2f04c22cfaa6ac0432ae552d649694d5126924de49b94b505ca0b4c496493792a2233c1658936ab07098458e556f8cc24ba2ab0c59d0b42259aa87d50f06360c7446b550f91da0c6449554a9a9520984acf54a9946e52a4589525f84c22d6451d925f164d54163348665129d53ee12e8b24a9ab097c48254c9a992240a02ac37500a952bea57826904c22c32a64c92704be2472a54cb230de22d6a996cb5904c231d2061c66700c20fdc9e5819b01854afe4bb88cb124a24cc37888e6a4ff425c4bc88eb12ea24dcb0680c6a4bf19aca9b4fb5922e097c4bd4ea584be199446e891d2992177260ec91311aa2414ad2890292932d3c486c949121925ae752896a969f2d3c130825d18393a9692f82691f692d3e59a8269169d25ae75289729293252412f896aa4bf309c12e8b5697d32fa492f8c2d04ba2d7292fd25f26592fa65f48978a12f284c4dc8261119d3e2e7c594d51186097c45d4fbd929e249cb1a88e89f6b098459c4f8b93da233412e89b6936b26d4506826111953b9e269842908e13ab61fa83f711993a96488825f12992fa692f8950900f03a42354805900a02ec79782451e4520167da82451f791df6b1f95ac8e1b4b5c0d282ba8d733e2cb4291b28c2f3ab475245758aea25e230ac24511a915d6474897b126a1bc44934549830e116c0c045338c8e1934aef43cd84e64d8a0b3d1a9257e470209dd50f00d2015c31f854f02760f340eb935302ce14cc76a94a925c259b4b34854913ea27b4a889583063628522a4d6732cd2199c3a085352b26159c4f287950e1a1ddc4f484ed1cf24cbc25b849d0892060a0b3c3cd027614cc773863f26a659cc2a7966902ce137c33389b713b227d44f6832d0b7e0fa40ea958309ea1dcc3b787a50f02176430b8a148a6758541e6c13b0c7e153c1e696032cd259cc87993152a2227b435c8990879b04ec05882090a9e18542af85131dce2fa44c88a13100e26dc40289d9141a27d419685bf09be199c0e4809d07d2549c27a85330ee61dbc3d2873f0f0217641e685750a921df436f86b904dd3b9e31f82bf2a524c425f4c13b0c7e153c97881668e830fd41f589f28c2b543c0349235027618fc30a8991136e28343a095292d265a7c84b47419426199c0e482bf139a581c50a46b9a6e2285230ac13b0c7e153c30a95292cd25a64b3946158276153c15f8db302cf59a4b3995b52cf904eea8780570c7e04ec0b393532a22185435c96952cf604a4b518c670e82309c2de8d9d18ed1ae602b864d18ea30b433796a32cd51856a87813b0c7e059c9a9951100ae19543238b990c2a5a5435c8741184e2f8c602811b061a558235cc1d700ae19540e796a30d7252a49708181030e03dc25b935b026d1ae60eb80a51cee4c7497083e710ae5524435461583ae015c63a88b1185a2fa4970866f2d4639da0b3c63f25e2059a124cc4b2c322e5a0b3d50f0276544477380570a9e193491281672ca2558408b966a82cf5a54b45811b02ce309c54d95c918ed059e08d85bf0656137c0e7943d2ade1a9435386f30f021dcc15893650c2a30bc5518b5f2ac209240b386b89dcf18fc978813b2a1e2a8463a8057185a19bca888cd3018d29362648a4c8277543c31f96a52a52))))) (q (q (q (ReplayFast.packedGroup 6 0x4e129afc1d1012e19b42a883f326bd5abe2de85dcad5b171c24a85f8a70b4e1406256ab84d250baac6c11d2b195aa63389528a84f072ca135373a6e650ba9d8c66b03a64ec2966c2e525991226244805107015a9e2e38490ad4b0b5c66956939e8645741ca912c9f6b5a4c55b88fd04ba2b9259fcfb5167d5a8e1bd96812d3f149c32c5699a64e1502b4bd15f053243eab4ad287078d53261c49132a95f52bca645693ad2609a412f88eead272ab413088f6ad172ee412a855d2d015a16424826910ad59f657388ff04d22c0aab2c5351589247eab283f907d6247ab3dc1d12b0535ce23a8d7308d959ce18a831b17dd59be18a831b1275531e33294c6acdb47348f983951ec95906b2083dcacd344a48a6843b2049598e2828540acc33cf4b28c51f0a81590e2829654a04340848979163087e40a2b20c381009e4a32b1fd12f072a3d121d2cdbf074a376ab1dc2650aa20fac2b75631844a0beab14c1d527f9026604c8008ac4f147c2a2561d9432289412f8a1eac37146ca6755c182da05c480f558586b6570256aca1f15d20c5c56a4e3d9c7a5612b09c66b0cc230bab07ca751856130c6104b3998d631dc2618a9a904b2ce441255c7a2c244e41c3912eaa0b571ca8291a3070a46aab01c5cb2c3957f63329694abe71724af955f78ba657da9d9c55727653b7e2e58edea507174c94155538a56554aa3ac12328e909d61ab8274a7ab4fb49ea55fba222577e8818387220955560259554a9cb1494a7255c58096011cae1c49309355706291850aab6f073cafd422184421b3438955afa3ee0e448e755a7870a0e448ee55a5835a12c238fc7650e3d4086ad2902d08724082ad2c43d087644caaccc25704ca2d2297cc66b25f2561a9b5c0a3019908062928200a44b4894a174b399672095c1328b568d83152c36086e48adb19ac9b5856c904b20945715595934e267412f8994aa435484a17551b8cd6546c279508b9e6e444410a908aa6f7148c1e9855ea44b4dec9125583aa424e1a77ec43906c53bd677a83871df956061ca8389246d54869bd93d6a97301fca5c51bd95622b8412f8af2a33b40e482484332081449e893843f086a46f2893d1a5086e46722d5c5770b553cf679e9129224e3cea79ed521224e0e1479e5521aa423cfa893c38d0726449aab9d137225a0e247a1554baa96452aaa8c25b13612ce6613825b1671209657e825f1569208641088251116096c41c482584ca095c41f4821905a208412f8824a8ab39e424d50dda1ba43be79f914f072a44a286ed0dd07220e5c79d50dd9e8e0e4c8984f339e663d1c79e83871e753ccea2a838f072a449a796d19b1eae0e548db4f29a1ba3ca479983911e594376877839721b9548ea918f6b1eba0e447b15523aa460e5c1ca91caaa47548c8e9554b9e860e4c896459387ae157a079c59301e554861c49134a9d3440c88283891e6d4e06a74938122620e1489d54e9a25244d41c3914e9d4b3a94a745511893a571424d5505ab8e0e441c59198a9f70b4cb1654e9a1e6598aa63c5350add35de32685232bde5a02624cd7718920b944eb507ba0f610cc83154a9a26e45741c3912c9aff050c25e8d7ea88355441fa9580a87322043fc888b2b362222a17c66d06854f5e336856ca7030e2c1c89126a6eb561c996d3690ad54bbe5f182cb14193fce1c48ff2a1bb0e4c86e52bf8cd64dd293fc1d524bf19bc9c052258cda15a284bc3ab07bd3ef69bd93869d5b116c24e447b8b7a11ea752d0f3039a071c4c74e3d9c7a0c4418e8a649c7b301c1878a9e9bbf127420b849a8d6f18240a086b70c4531c60748594989335dc5f24c23989250bc63a4c1d983a0c4418e8a68983b2a941878c0a981f0c2ca749360978b199ca204b618cce54846654b558dee254a5a7c3891fd528f65948a3d063e566259bd2ef032a0c02594ce3d04d255ca51dc59d0f5650da4dac49311091eae3d585da921b3f5405d8f568e5b254c18f891c8173073c05c45758f7639e209dc04303e102e69a780bb2b71023609d863f011a4d4c7c580b903962fa44b5890d1c7a52bca888575136a570ca0f84bb18e238f4323854f1476308c93293910e5a0fc46074a3b84ba56545aa9265169d26d618d95828aeb15d4046490d8cce072c31f93530c8e09a413083fb2ae656f43b987710f4a1e6ca5782df0b3a5514afe94390c5a531c5a7861d24ca2cda05cc13b0c7e02349a995ad17d225ac31f9353049253247c5864701721674a82894f1b3a4f5cae785bd12de258c932890c8173191c31f935329923e2c0e782490b3a54142ba89b5062a1824a0695c3096e12ec05c818901ee532c48692652b82097c48745758c8e2e62046c63f011a15d417683488aeb04ec7c58a3b17d252bc5948e3d244a2d842ba959896c309742ba8a3896533e2c5f494af04d255cc59495988ae3132c2b847bd8cba1ef251dc13b1f162fa412494c9147623a49128574947728ec594c31f0aeb15d44b54a3bab9223724dad26312751bdead388dd062e24ea2bac2df2c4504fe26487b282730b4c37840b99652251a05bc02d01ca0432046c63f011a0afc1a49310811b15d409f813b027215d409f808d16c20fdc996408d827e074c2ba813b0c8e1bdc05c863f0696068c333864706160234aa480b704c258ec5e283132b5d02360e995bd0ede137c0468b711496) (ReplayFast.packedGroup 6 0x188c1d48a6309be4bac1fc80b712ed4bae60284df18ed351627184df18d130163118a6309c6137c2d18ba909564e2c1f38af90a660d6c641862315f2298c1f383a909564d8c25b938b0f6214cc1ad84830c8e520460284b507f2592405bc15502b2068c1ad842b25d6015c1b39279016e589c7364c058c8e064c26f8c05153658046a28a0cac93191c0c984df11ce24fcb0088cb1a8b165407d8d44a7170f9c53184ab0c462be42d1835f2716120420e93afac020f729c5c4e309be2ea2993d677264d4d8e2d184e309be4a8c97b848117514bde1ee83df0c8e4bda951c4ad095e191c9c54ddd8a3e124a57cc4e509be298cb6686228f63056c9d7462389ca137c3118c4709c6137c9b1862309be317424a83e709562be43d88af92aea127425586472c912be625583a909ca138426e84e309be0f9c6328c3f18a20f8424a8a0718da4a8cb738af9251a18fc3238655011a5a646ee462394c6138426f96d10c46314424a96e5adca31b2b73c4df09c2139461f96e3814a5b6eb6d896c8c475b4453184e509be188c61b84952dc63112311c3e709565b4431187b187ba0d6c641462389565b44323862308265922311c6470c9a12acb6886310c56137c44e9601083a12b4a4084b50b2a12dc544815b04e22ff4a3183170e021ec431156e1883a5802b68c4e309be4d8e62684e309be0f9c25584e51876106494680a5264f25a41fc8c668833138c26f84e51876138463288a10c8e580420c96489a8b09c49b14c8387ba4a342408373035e320425a45338a660f72640c60d0a1512ae27284e309be5b441d58c3b2dc25ba4b6883ab077a298c27284dd09be311424a85f1186e320464184ab1d8610cc21b8e671a42353a255c35d0955320627284df2da20eacb748c45092a30dcb7085f106ba298c26e8439085e10f46a28c811cbe12ae255841d264d5b86b6883ab077a0ea453196e1075210ac20996e71d895b8627284df2dc230dab74d6d109be13941d58a63188e137c1d584e52dc716745ca56d187525b8cb6896d9093a10acb738ec509021114745ce8b070a39b2b73c3a914c6102439483bb0e4239b468c851128ed5b8e27284e109be30fcb6883e72dc55b962ce8bb0a547019495156e398d658142a083f90a3e25b405283e2ada30ef4b6c83a914c6138426f849518a25b84b6896dd98425b4e26f84e109ca30fc1f38c6b07f225b405294590a8a58dcb6956d194c60ea41de96d9092a138426f8c512dc217dc2728c3f075a281c1ae96dd12da0294b688e2705ae2ec2b68ca6307ce10e4217843d1a8a397c69a848101d20f8cb688e529a8b0d9c6908c8d1a8a0e342408d38adc33b7421c843d2dbf39b4a448d52adbb137c27096db87f231aab6cc4e109c6137c63256d789ca138c26f83ab18754a8e17392a2adab58142a096d38a3e0f8ab68c4e109be58dc63583f9071a25b493c8ca6816f10fc2198d45016e32eab67c2df17614a8e31a8193033a18ac9514cc987263322b66cc470b462e52993d3270a155b2e28e96c98b96142a9f7c457192132c601893ee8f0f00d422992868a7b1ccc03f43a98f0e0ea45318cb1072210ac1cb8ca7071614f47294cb187ce0ea465883c70f0e298c1c88cf51cae333439c87290812397c2218d6d1ab30e2c7294cb18722298c1d48787196233d41c58e531ab24ca61cb8ca69ab30ef473384e109be356472f84090e921d94772c4cf02e238c26acc4e109c6137c24094e707563192658c3bd0722399c21e842f1a6a397c1c583971ca6329ca218505291d1e1e1d483911cc50ea653184e109be0f141dd83a91a1e3b3c74c8ccd0e721ca43b38397197e0d9c21584cf081205b475f84531a950ea61d4842b06ce298c658843d072e1e1a658c39719850ea653183a906ce32c41cb8c8899630d9c6ac8ccd072e32c26acc3670e721d9c1cb8cc306ce138426f84cf02da1e1ea448c8c8753138426f845f088a0ea43a484091a123b0c74a8d45199a05b439c8767099d0ea639b83a91a0201fc66d43a98eca1cdc27084df199a3a74b638d3c80ff1394270807f0a960ea229ec04b0a1a37042b284ff1c1e175c10c8ee52d9214f43c380d70e8e5b2c72f948f09021414295842526564ca46b78def1a6a036414d8d58ad9713842718577086e104469a80d926795b26017804b0a2e35bc11380709dcb012c27f8e0f1dca397c2bb84090e8e1e64643829f1c613b9627184df1db3120462644ff805e13fa764c2a1190d3a3e1bd94f1197e120465d4ccd89ca13846664d5985521c1a204c4e109c615dc2044ccd80f60e8a531ca631ce60e4c1c88385199a3b94747804b046a4d0a531ca631ab23b6401b84e109be4a1c215844508ae34747708ec91c0b05b42058e05099d5b1e0b684ce8817138427180dd08155b161d196c38e4e1d8a531d6c32d8a33341c883851dca3a3c11a8a62ad8b0e4cb61ce731a423b62b60c58104f55afe17f824504792e96ac48ba508fd5af633584f28d83078436056b780a65adab5dc5c70bf55ae67f58ff1070e3ffab5bc52b06fd5ad62e78490ad67163414455d38b36574a2c5c58f0b161962b58c5850b0619622a1c22d0a8558463069610a81715e407087070e9a1032712c661098a168c304940b09d938867128e21037d4ff633681d507ea4ff2a19c5c50b86142a494c1d1059624a4a19538583a2)) (q (ReplayFast.packedGroup 6 0x31441eb8d9d114a142a6cec5af2d622ec46378c6d140e0cbc6ce8c209b0713841ed84df1c46314450180b70b2e18d40c9819d0c560f9c7258bdf1b0616bc2c38bb118da107c50382c708ba3324ab64d839406388c27083db09be314445280b707ce58041f181b50a16173ca2796b4980b388c27083db09be314405b85970c6a064c0ce862b180a16bc5d88c6d140e0b7cadf956d01f2015c0308a931b0625b2602ce2309be1384452960109be388c27083e71809388e50180b707ce0eac95192f706be161c1b9958519024e3a501ca0307b6137c2718c4d114213846328e232c22142a711c4e109be138c63283ab09c2137c2718c65016e0f9c95192f7088e114428f841897530bbc3e24a0389c6137c1ed8c4d09c2134c63244878b0a161c91443db87b6138c26f8a0309c6137c1ed80b7090e2a442708c65085616dc2c29390890f138c26f8ba909c6137c2cb86310332064c3158c69063e36c21edc4e109be0f6cb71848699930e4c1c68e5299773b4c6648e6c87b70f6c1f383ab07ba121c0dd84dd016e5ac463fc37306b6142a1edc487036a02dc326855907b6124c1af85870a15121e63f83e71c46121c63f8ec5090202dc1f38cbb07ae4c0c9514cbb98fe121c76283d7016e17ac65d9584a12f4bbc6134ed387224ca2762c3e7212d3a8e169956c9b63132c99f857098ff0f9c63f8db11d174a34ac283de9c0715641b983e29ab33a2c1c88d589b6331fc1f38db11da60f8a6f7ce2b0722383a6d8c5591d1d31fe24380b709c2137426f85891b6237542f785eb17624af45038bdf058a31fc71596b107160f5c70a4dd5885612726d8c48707ce4a3405b961b197536a605b85870b1215cc6d44cbb816e161c2c485731b520e441cb8cbb1b6237ba65dc5870856524c94383c5197600d46618431191936c627084e31cae397c67a80e108224a2c6664da989c2138c7518e031d8a038420887490e6e01fc6d84487816e138427183e71baa121c2b985890b0e107c1eb8e991d7e37f407084110e921cdc03f8da89bab02dc26e83e7251a0f8c6ea8ed386e63a3e1ae850a9bab5ac42c38583036e123a243c64d2bda580220cce6307223b4a1d4c50506e6121a1d1c155003902de1d180b709ca138c26f84191876224c1d48d458b9e107620e850a8cab3a041c68cbe875302dc26f84e508320ea425584e318760e8c1f3943b09220d9c0d281b5019e343c65f80bd12b1107620e8dd48753137c272841909c630ec05b83a90caa35146eac5cb2bdd0ea605b83a90a3e3b4a6a2c4df09ca1064449850a8cab0dfc00583a3016e100420992871d1e0e4c7314487ac020f8c0da96b50a15106632a83a3083210741af83e7090e0eac9d744ab9cc60e14740448787460eac20c86550746104c64884ab07ce0f8420c83730caa121c05b8e63072632fc6a2928d034e029426f85410a8a3754a2b896a9a8b18fcb1b9605046e17f220cc3a3016e0eac6a284190956147ca438a6288330e8c1d58d45016e0ea41f38ed30a3e10626a2c4e309be0f9c99344198702002c027928708324a3232ac3a307561952531ce63072632fa32ac4e309be4a841d18a6307ce351432a84b5035e4a3420c8c4d0b462ea232ac3e707464a8c27184df254222841d48a630c8e32041ee851f0caa134c6264dc9835a06d46e484b4a5430e8c05b83e7083e4a84326864707ae51b424752a187ce0e8c95081b51c454a861f380b7083e0e8c24786450c46388e1d5928c8c4706bc1ec84b4883f123424581b50c9a0f8a1d1ca63016e107c27084df18de188c1d196e496a7581476943b985a64a821d1c4df09c2138c632841f016e0f9c2e3848f140e0e8c07b846f08e20ee45a98c9b80ae0184b10896c96a7138426f84e318ca139461f841f016e171c2458373091e06d41f3928d07c218fc5a996ad0bfa31acb698545184208dc12f8c9a8747138426f841f016e138c63285c7140e123c09385d508564abc5ef84e5187e22941d48a631da63afc6a5857708121d243a387370f320e8c7318511072616a465f82c5005a01c411b8e22874713942708365250201dc1d683a31d31188e27084df18a23afc21984371cc652246a5433fa7b20cfa255c0b707523b4a20fc4e509c2137c61f96e309ca138426f8c3f07ce188c94684e318ca12ac1b9835f016e0ea41d6850b083e3b4c26f84e107ce31ac2a283f912da49e4068462389c2137c2728c3f016e0ea42ae8c6b16a63b4cb0296d31842097c6ea44ab89be13842728c3f09c631941af80b707520f9c25583e30c9a31ac1fc896d1da63a049a89637071a177c0358cbe8957137c27084e318ca02dc0da96b52d92124205bc4e509c2138c26f83e7095602dc6328c3f0c461204b3b96da8c470f9c25584e509c2137c05b8c3f0c463016b71928c8cab10ac7628433086e5b7a311c4df016e13841f384ab09c631942728c3f15f20dd424288a50caa31ac1fc896d180a39dc3118a93043e00bc6c1462389c2137c05b862308560ea4531819d0c56057c5d880ff0b4231b4503807519ba5b746a94c0589c2067431584df03ae076c5498c21140e33745d84af987ba0f7c32681b5092502de57c84ab09c6137c60280b706be4bacb708c68a5d7138c26f83e707ba120463440b7980a2be425583e71a8a14cc1ad8c830956191c25a948107ce2be46028d450a66) (q (ReplayFast.packedGroup 6 0x34340c0816b1483528c535960d14bd0d5652081ef006a0d541988333282637ec6918ed705323b3430d8b8105fe369a691ca41294a07ba598c07b1a4529065988d491a1a0d840d481b11c820604520816b1bf6331c6af8ed708e241e41518a44948339046d382ff166235246868331035206c4720818114812cc66d3801f06620cd41978cb51c8237ec17f8dd3048a2c2c595831b1661380e21c94769bdf09cc8b34301a6724eb2156c4e927fd065613987730ede1bd43808301032a0ab40f48250975b1ac4063441b8aee03745d6415582aa106c2574dbda52604426d4d0b321ea0bfc8804a1399aa284a0c7c66b07ea063a3a8c32b02361af2220d36508821d443b849df83a209a404b93671b79129e279875d094d08ae4fe89fb0456262c6d488c7038a0fec3358def2d7a4bec4d989c52776277c115898b1b52231c1fd86b1140137be1158ded931613245004dc9842208542ee4da9940208ac4c58da9063e27126d4cda91b7f19c49784da993fe36a40ed822b13160d1c15f89fb0392507c4e24da98456262c26489fa845708ac4ff8d9d8ce24d4a6ccc5050b6d35661fd932d25e508ae0ec8a011ab2231c978834704560bb44e289d51b06277c0a792690302039c0f28110845727f46ac88c7045626cc4d0825b13fa268429b85d5140216e4aea854722c908ae0ec834725e218fc4fe85d51402028c9b593bb04aa27142dc95d513be08ac18a89a10a8e14dc8fe4d5993fa17545008d592776277c6cc89a104ce27142dc95d5062a44926ccc11513aa27146c1c315054935669a9863b13fa175450089b304c227142dc95d5224a0c545cc89de975319c45d441eb84ce07ac6a2c0950aa61e849df80c49a670bbc2e486009a5f09842a9866b27620feca7e442189521082679d1272339332607096c0998b474c8e5838b238d32ee29f850a994b0ec41e34c9b8a1e144492d4c83a33e46ec21a90428cab19549004c6f8b920ae2602c21f03012d4e1488b6294830a5c0b58a40963702ec0454a2f804e05ac04741ef9c5e36fc0d481b1066a36645a98cf303de37b46638cb51ce234cc0c082a302d628aa0f7ccf3003e0cc40d481b106660cd417f96bf16361b4415486c51c1a07bc9768d33030205ac51741ef803e08c41198ca503de39aa5fec019001a042a5fdc16b14852d4e00f82451b312cde949933c958f07340e888ca8e3f155caeb4711ab823e840b78fc48aab15541f381bd035613ac069895a8aab3ad41e08e690e3e002438885551989298e0f080790ce91c7e1e08e691d1a1c7a501c2c529691ee627484eb06811c7e3888cc48aab0e1c2aa471189d213ac1ca838900120d0474346f38cc60b643bc87132ba21c4232ad233086648b231ac8bf118209cc45e44fd89fa1b3c11f4623934e289407c8ac4854b0b1c13986090b3a0a943798701166d187eaa980af2d6d16c626481c9281912ae9d892cf2d55107603081328833171c24543a98b5e142a1d1c3f915010d0628f837a82b305641d140b78682138c26f84e5075230ec05b85970c6a064c0ce862b2d6e107420c84ab092a27cc62296511976015cab682bf05a64a0c5e944ab883a106405b84ab0a6717ac24e44ab87520d0420e8cbb29e2141405b85b106820ea420e84df09ca1064b5b84e3187602dc2f792831bde27cc5e98487858a2e5220ec3e7083a0d9c06883a912b5107626f83a909ca224c2718c3b09c230fc05b845d08c60d9420e93d50b9e06b4359434189ca137c1d4889309c630ec2708c3f0682106432a83671a8a50ea1a0c4df075213942718c3b016e165c31a8193033a18ac4f98341188a127422e8e4b19923a8c5e9434189be0ea4272834114fe138c61d80b7092a17ac61b8d5901f6524c94380351a720e3464644198752298c20c932509550d061d484e509c2137c61f84d7016e0ea427284e109be30fc2718c3b06822fec3089265090e16da1a0c4df09ca0ea42708c3f02a2061ca3581d912b2303462380b70b2e18c40c9862b0622187c67787b9017e1c641a043db8e3e133a1ebce471c6210ec69743a987ce0ea41ed83d7016e4e4c26985b689bb2a6c1fc88e6883f076c1a343dbadb20f5c27084df07ce229463583f912da0294701850a87af0f5c05b85870a120ea4321863f0c7a138427184df07ce31941ed848f255e06b40d281b502462f7c503928d075a4a0420f84dd0b5e4f1c5d88c6f18da04e454944dd89c2137426f8c511d7e32fc1b38ac71cc610d46a5441f89c2137c1f38c9a87b70f5c1d480b70bd20f6c22e849c87b7138426f80b70a0a18d40c9819d0c56150465d805718da165c50396cf2ad90f5e05b8587075218fc31d83e707560f74311928c875302dc318819309be0f9c1ed8a03180a12dc1d485850b0e160c1eb8af9083e52043d88dc90c46123c946845918ba2a245fe8c592c360c5c1fc8da912c214d42b2853918b64f6c57894591825107e05b863509c2137431584df18a2118c22c85af1b3a10642978b5287af02dc1d48587180a280c1ed863509c2137431584df07ce0eac62884591b3a0f5c20f43a994060f9c6c18533075258041d58c8287530f9c5018d83075214ce1af835d06b614ca1d4c3a90a15360e6028a0307b602dc27084df07ce2294628844d08b2107c1b9850a980b02dc5018d8306e6301426f84e11c4618ac26e863507b6) (ReplayFast.packedGroup 6 0x1dbc9794195854e058c25b939906ba0d7c9dd931b26a60afc31d863f0ce252043e093990ae222c4456887d18064bcc18a81948ae3360c3fb887b10e621e41f99548879b058c40d880f103219ac40c8b8f0fd90a9610489b484e7072c02f8d6282ef02d423c817726cd06860ec945682ef4eec9cc84b702c609cc408886f108a21740ec9353062a0d1c434867120360afcaf1886c816b11e49b38163096e4e641ad835f038a4eec0d080b5054a09cc430884510ba139404b831501f20ca40a0860902ee1abc35a86830f6e045c08e931f10ca21b42e38492854b00449df886e816b06849dd81632732006c28482a7051e057c1528897016a21fa152c1c5096e0a94439884709ca025c18f82c5079a050c43b84d310f2582443a43cd82360cac35d9424854b046c19581c5096e050418b83cd109a139404b87510d061dec3578571109e134c42a8d7b10a506860b193990342025c3fd41a182c606843fa8273822a26d20d0d39904e64eec0d081410fed09ce27287fa83434eec19581c5101a1fdc18b82a503421c14a3182730fe50a96284850706b60d7c08b811f0ffe124c2e3880b054a1fca3ecc64d04a11f3e40087b10fed13ce1ad835f023604741a6c8691cf222820b1c7e50fce058c3e781c927321f7425b85510cd60fbc27987770fc61fa433893990fba13941ad835f27761f64194834d0f0a16ec9c7834b0fae06942e084930fc11f8e33584b702c61f3c0e493990fba0fbc27987770aa213941ad835f27761f64194834d0f0a16fc2de87d18fae39e43f0434d8c121faa0b1d3990fba139425b835d06be058c3eb832b069a1fa433385bf0fce15441f787d10ede1e0430294810fc6181c3f547d18cce13b21a6c1d928ae26d20b1c1d902c60d343f441638faa0d6c1af8e790fc216f433381150fa24e643ee82dd0fce0fbc29b816309d94f160e7941ea77f04540f35367a7320d641ae9366a75312549f948a983b2514a3e0c8b310fe225c45488b5101a21bc2a886650652052427280970c16072c3e0501b87e20fec44a5003902239e440a4f9d86b20d6c79949b58022079a05ac4e510b609cc40f801b00222034085811b01f20b1405a901a8f4f18ec1a546bda0063e7405d916288f31af423c88130fb64efc444835906ba4ea41e3447986be0d749e386470d7a12b4443888b0fb64e6444083f30a9e193404b8b9910e2223c194860b0292197c44481d309ca0d6c1af945f097655bc3b7875b0f0249cc252847913691af69e3888b0fb6191c32693991102025c272835b06be12dc44481d325e61dbc3bd875b278a204c26b84d91732221c4418871065205243d393d90d794f1644787db096e222c9df888925e61dc43cd92d90cd6074c9ea93c52846221a9f9c5c72bd94f6e1ad835f0b7e16f442f8e791109188607f85a30c414f1e44587db277e4e6444083f306b20d7444481d3278e204c9ed888f274a1dc496c93d5078e4f14a1f8886a7b74e641ff53d9822e26d29e2c35d06be1ec42698871110605042b887f8a753074c445939911020fcc1ae835f0786223c26493d5278a50fc30293a8a7ab0c7cb4253c7a73222049f9888b0cd6074c1f9835906ba0f1c25b84d709b2223c279888711061dc4303879b0c3a168cb4253bf8fb64efc03087f8a77f1f6c445939911020fcc04b888903a6031434b877527614ebe26b928ea73315749cc53ad90e2181c3d88886a75312b4443539986b60d7405783e4a72710c42168f0aa51f05449f65203871e480a431c35b06be046c08e8862913302bc947486390c639e444c538f85de0d229c5c2ef0b920ae40d2834c8b37166cb16461f8c3e094a6bac31d148129ae5208a6b1ae94d9e1ff83c6a6c709a457152f7a5ee2bf29a1c2bb267f149c2e99486a673055c041532d8cd614d41cd5329862251ca993c4c903924e62992c3fd29e12b7e55693b315bd4c1e0259342a5f74bec55f4acb85ae0b1456552fb958a097c55352f791f6098455a52eb82360b4ca1e52cb836a580a950c99504c222e2762d2a11d89449e893826704ca230a962c5870b6d3b165c68ec5124d4a8e560826712414a86950891d04ce2afa950c26504d223c2617c97b04c630ba949c265128d49961318c26a46756cc4c880ff1399459e8b389a6a45b2a2c60a8c5926e23182914c63b0b2946ee474825d147146762e0811d258a4ea2769c1a70c7e094a4ecc9d91da60b2c1628b8ca2cf233413189eca24f22e44ce8269134d109e2c38426a087171cb484fa18c9a18fc3004ee787f61ac2699c6711a653b5e4f8831513b93b4e4e682c113d93b361628b269d8b098c5624eb5acfa3ad4133826512a13ad64bc826318593a8e4b18af304c63052743c26704d22b825fcc31f17f12dc655c826111fd27665b889d905ae2f32501ca031f1539c6acc8b3304b63052736c029017e52ea3c9c7931cda096412b894e9cdb244c1318b3a9cd7426412290ca9cd33b9c23a49e78456279a720c3f113e938be08e92c52b19388e05182548e570fd439595889c1b074cade4dfb8ba656ea6e9cf6d017644920c7c535031d1c0e18a827325961c0c9ef4da78da21b841364d5f87a25ada6a4c2cb04be54822bac5752579348e165940e9a1b3434480826915d13436132826712a52e0698385b286ab0d547204a5f88c632421aac3551a920cc40d481b1065e)))) (q (q (ReplayFast.packedGroup 6 0x498405a87f105be2102298c47d0a1216cc298880b108202d433187e28b33135445388ad097654ba298c47d0b321d4429888028ea30c6c0e686f28b3302d441e80b50fe2023c24d84770ea255241fa883e8a630c6c0ea86f288fb031c047835b06be1fcc23e80b5106614c41699455108914c63f980c710aa126c26f85990cba14c41ad835d06be39e4422875b0fd21e04a3e8607108e1ec442947e98aa6215a3adc6a50ede1e8c9759543072e17722ccc35b06be16f42df851488fb031c215850900360d6c1af82e5039a21549b887e9101e1dcc3bd84d50d4e1d543d2871910a61de425d8311108e053c23e88511cf20a2c182447d8cba04746658c3508fa5abca1e85990eb51fa69a484bb26e2214c26a880e8fc750dc38b87770fc2207426a88ad114e12ec9a447e180360d64008835f02be559c08596388fbb1424283835b06be16f42df87ff1cf21fd23edc2db05ce031a3e8c557282d1f3e9cc882089ab1354947434d86b60d7c2de85bf06991f2e32f865d11611f0627184e1113d06561ad835d03291abe04b80950d5d1ede1ae835f0f9d1e7e18b93468eff0d6c1af88611cf222423aec35b06be1f423adc02301ba4ac434e8747081a0e3cac6475186b60d7c41a8e7910751bfe1ad835f0b7a16fc80146e986b60d7ca65962d113e39e443346d387ba1fea360c83d04be22aa32ac5810ca91aee336825f0add1abe4499399107915ee1348261016a20ea2b8c5c90bf9159e43e87b1114d14c6193832d016a20ca28ac8451cf22142252c5110af23324377879f1929077e2e482b6811f0ba41ac808f136a08d41189219233e077c90d85ff0bae031c14f91ce83bf0d6404782e9136a08c48cf85090a6216ca047c01103ce0d6c1ae808f24460ba411a83872479023e0ef86af05d215c403d8029003600440f38e8d044e129428a87250d76023a28ac56728ed12961a7835b06be447c8fc91f123b247dc85190d50aee145412286c083bf0ba41ad8e8d0af6077c1748e8d12aa1abc2b8807b0052006c25287250d771a3c62044a58a120d641ad9477085612940b341df85d2318c74689550d5e15c4014850906b20d6c1af81df011e51dc2158c83094b52a425285b4811f01ec38e87250d9e1a3c0478a2f201a405c68a902683bf01ec014834f06b60d7c8f891d920a6428c3a580dd03be4de2357c2e90a12143c4da82350462326c8ae91c123ee12942d9465581c20bfc13e86e9048118860a783048a630d6429845718022079c17482350ae115ee8ec838723ed15c61ac835b2d7115b6af08385072248c22b3c35906b60d7c32a838724a610cc92d453789c613842084531a39e129489644ef8d0e1c9c1d3439f9aea29aa174c35905d20d6c7c0926c85d30d641ad926d136a0d64174839f0466467c25291ce85d30ba41c4835b073e0d649368f810a0e151411991a923b2129619c8479821a0f36338834885d30d6c1ac926d0a0e0ba4104854485d30d6c7be835924da0d7c1748229079a4d2c73c939910520dac41342e988f20d6c7be8f2302761b1c36986c90dfe0d64936839f0a0e15147c082331eb20ba42528f4d05223d9a252c35d1f0e142400d828d05fa090479742e9908a0ba45de883285d31754174825f10ad11e628482a700360a2c1ad835924da00440f383cd04660d6c23c838922fe46a415490aa88f33d347ac82a91e450f3600b8507040b08a4102439f86b20d6cab941638c8a18ec2fe413b8a3204ea0a4d081086a4952086c88f11160d641ae8479021a204c4448149096e0e7c26c835b2cee22041e680b51072154c330835f2c3e1fe4a1c81cf0a5e505caf08163110911e61e1814991120434409928f110e12ec1cf83cd021a204c444928f110e12ec0eb866102924c84438884909da0c5497a43cd86b60d741f383ef2cee22021cfc0b51072154c3ed926703a60fec2b6410d821a22220a4c35d06be18249d6410d82920434446865d27b602d441c832d06ba0d7c26f81c909924d943b787770f0a51f49d64149816a20e42a9888a821b0e7c4448661021a052444393a9110a02d441c832d2c8e04743fc439f816a20e41ad835d012a02743ed8881032b0ff4b3b4149821a22241ad835d06be1ec426984ad27da191c0d783e5110221c418b84c906b60d7442486b123b60f2c8f1410d91120724330835d06be220c08687b110e2050418b86090c422122086c883111213240e4815f00360d64008835b06be221c26d8149110a39e442f87f9021a046c07d906920c60e141c484ee829313240e4866126de1d749b240b5816a065442480b5032a4e64440888907d202d40a4819510260d7c1ae839f0f62221c0a1888f1112198418f81c909864d1407c87f8873f02d40a4819510e2223c40993991102222435883ef111506560ed834b0c7e4e0a0bbc49702c74b742494149816a058c05193f710e24e741f39399110213943e580b104860d3c44786091116154432f93af110e052444484bb09da4be43b787710eea1d6ca3e879b0f224e7c252861d0ace0e7c2bd850d0a6214e43bf86e104d5058e00893bf0a0e028c97894db263618fc6a88254816b4e6423c9367096e058c05a8177079a065442688570aa215c4411826726a6215433894ff0a6e031a2b8c163032a215c0ec84b728ae216c06385bf0cbe4e64426855109ca4eec423885528fa) (ReplayFast.packedGroup 6 0xe2464f427580b20d641ad91990726469a125c7b706b60d7c73c8809049609d4180828f11290c0645587b700b20d6c1ae80a52cee536c1f3881b2a660c6442b428f90121edc1ad835f1cf2228c455866f039a1f445de883e84eb228c08e80571156050602c835b06ba0504abd424b8fce20241ad835f1cf2228c08e87b700b222ac33793ca848346648d1838f1ea508ee7aa83871eb505161c48395235502161e6834c80bb0e147ab40598f96017402c880909aa02141f3880303aa4afa042c085028a01741ac835b040f08d49c0414580ba0d641ad8f3d028a14bc02c880909aa1f2c336805d07ce15bc3ca87771062200a0a2c05d1f3905061f396770acd04fe1f283fe810b017400b83590a0e00441ad854500e23cca02ec2bf069a11e419b805d0f9e0cf419d80590a12141c1ad835f0fde1fec4018219042e0b241f4839b0fea0dac042413d912a21ac45583011145017602c805d0fe2097c40440859cf21ffa02ec059057e1fcc1608bbd0fe9016602e8059057e0d34284801b0a0e0a343f085c9010a02d408694592c49021615f850900b2006c146834d0fc231bc0da81df010a01740e682e105ae208c42a884703e620cc42b835b06ba097c09e83e707de59dc426413da4be0c3ca6d880e810b017415f834d2d52043416b82cb00b2005c0088071044e021204ec35b06ba0f9c1f583f52cee224a042c34d0a12006c14681df108901764da8059057e0d34284801b010a02d4165805d013a16c202ec0b52732005c008806f06b60d7c09e875d027e1dfc73c809700b904fe05a9399069a219444888a30af64d7c29795f0827b02d49cc813d10c21f5c1f6836b13be21aa09ec34d0a12006c04ec1f3013902160a08085002e0044037813d028a0ba41a685eb054e01642ea850900360d641af828d027e3cd47a08f3b1e92051e14a84a4828b04f40428017002201bc1ac835b1e6604fe02c834d0a12006c146813f27160974086413d810a01641a6850900360a3409e883282830214030813f80b20d34284801b051a1f5409ed38b05ae043204ec28d03bd021602c82bf013a043404282c50faa0afc02c809d021a02141628833057e016404e810d010a0b1408d834d0ce20ca415f87c5012a211c407814110aa216c330813e810b005c283820700361424147801100de21742d887d7106a051409e869325b220440a081cb0f92006c1ac801106b60d741af884502160c4c07c8f01284a3bfc7878f131e1a3c140b9823b27261284021808504e90516454834c827b211404a81cb00360d64008835b1022042c07c8f011dfe3c2c7868245070a031204ec2cb0b621f5c41a809d0e8a0fe4435409d8d2e1dd4a2e886880bb4e64430886b0fae0734336826907e621a4b1987750d2e16c406240598f960b2c3ee87cb05ae0b8415f80590faa208c0ca8bbd109a0d6c1af8e7910a2073441988550cde1f4202cc09d0f960b5c170813d00b20f24058835b06be39e419b80170022214441188572d0a1c6c33683f326fa1e542b7852f00de57c41a64059827a02743e582d710660164337885480b30d7c1ae87b106b639e43e0825d10a204744298327028a051c02c824b0dba1ddc348405985fa01643ba869080b3155c3e3834f0d2e2154a0c83f104821d1436a805900ba19fa193c1cd064e1a0c3b78691ac662152126c1e9049904f604e87cb05ae0afc3f1835f06ba1ec41ad8e790f820734193883310a2213408e87e9027a06bc34183df0d221faa3f4c34d0fee06d43d181e904ba1fa436e877710ae4ec442a47eb87ce1faa3f4c7e904991fde1ad835d27c60f923f5c0610e891f8e9cc884c813b02743f0c7cb05961f7616b8844813b1f2c17082d7013a0afc5de8822813b027404a8832813b1f54419809d032a21323e5c2bf0f6f11e41a647a38b920aea3cfc66126c91d862a893148ea316fc3a8475ba6524b8c9a4475185a652da38dc8570aa221321dcc6650a6a0ee21a6c34d093a023a37fc31b018d1bc683b843320b91ba67ba8f7f070e3e6a369c0f91afd16c603087d68b33073c9ae456787d20fd444a432986520cb441b453183ae4daa26ac5530aa21fc49cc87fa869b0d3445a808f10b6203424d82df06b60d7c73c886f115e55241fa88b288fb0c6c16c871a869b14c423e8567069a202c40187dd2a8a1ea43bb87a30cba0cb41ad835d09be58643f684d51002181c25d878109da153c2ab83e70da50d3623e85670a1216cc1ac835f0b62166408686f10cba16741a681cf0dfe135426c847301ee1ba425d9365243e1dcc35387a52c5604da37fc65d00360d64008835f02161bfc2399545096e53621a6c5b1103211f429885b10b320434378865d0ace0cb426a88ab0aa61d440c9834d114a1d84aa247518b32043423e85b10de2167432e85670a1216cc26c835906be11cc07b834d09e656fa378c81d03b21f2c456808f039e1bc418a887d029e1522378c4d5114e12ec9b287710f36508a2ccc5b108fa159c18d87510b3220722d8c47d0ace14242d985b1021a198c3f045b18a1216cc008801b02be042c23e8567136a0c7cb1180f90b620bb445686f110d116c6824859d1159159e1ae835f057e59942d8880b263622b440e8661039e0c7c26480f926ca1dc496c8d7f0f3e159a2d8c2bf0b3a0b7c401931b0fda0c7c2d886090c0e1eda298c47d0a62)) (q (ReplayFast.packedGroup 6 0x63e163818e80370b5c00d481b80a23b4240cc15b0c2251a42128308902b087c0c1452983d214a42908098902702b400e44a782860724253481182361662407cb0d17062d9438f8b86901b28c45298a6d0e3e29c2405c5752d6e4a0a3c0c60709761e043b7879e9013193431f85fa8d37072c030869b298d200e291969e802300449fc4801802232ea1d4c01107511ffe0088c808ffb0044b654159802205623fdc0111809087e008821e8ff30044a1947f780224ee23fac0112ac51fce00892e08fe30044b00414b8022052a3f7c01129551fb600894708fd70044a3247e980224c5a3f3c01128611ebe00887ae8fcb004494a4121802204823f1c01125011f860089278803b004400e450b8022142a3efc4d926411f761e384ad088a5a523ebc4b119491d6e331875a8d5f072435746938cce1a4a02cc26900b11aee2a986ba873f0cdc1cf44ab83aa12aa2fcc4150bf11f5624a90428fa719bc41844218b1e10823e7c5111c051f360ea8ac68f9719bcb0947c989a658423e3c0b71a811f1605b8dcc8f8302dc72d47bd816e32da3dbc0b71d711ed605b8eb28f5b02dc6bc47a7816e37da3c9c0b71c351dfe05b8da48ebb02dc6824745816e3a4a38dc0b71d551c4605b8ebc8e1f02dc73d4705816e3aba378c01126991b7632e8ff88d8310c4a5946b7862e1ada357c66114991aa616395468d330724adc469385a656c2348c5cd2ccd1a0e16b95668c4b0c7cb1145f98a0a585a2f1c1c3269d171633086248b631544acd457b8b9a1ed22b7c30d2c19159e165870e8aaf4e6c972451585be5522284c0a52519141e261942489e702dc71d44d582a2135ca3544c180523602252c2f3079911e60ec940686bf18fc0d392d686bb13245bf405983a219b402c435b82a23292098c1cb00be04c21acc30503461e9c9b0434f83921ef21a6c1c328c6132438287770f3d08be290822f26610cf62408bb8864f1254b5342a58bc617a432c42758c9a18fc2fc424b8b8a14b20a4d07902921eb20cac4c1151d0646388921082830c5c5c8413d9fbe47ac0b69050821b1e4c7da40c5818a0c6c18c8a8c818b2e9c18e8a44816b3a8c743929311f102760978f42811f449c8b340859e3e427c1c4909c802f005c7ae838f23a5005e1c483871ed5004600b801110a9016634c96aa803701849c2401780b2006c05a8017002204f43ea883300bb14e46974059802e006c05a810d00ba004409e8059069a0d641ad87d5104620cc69782f32bbd0176008813d0faa0984419401b802e075400d4017854a00441a68017021a51644114017802201743f98017027a19ac008805906b60d7c9e49597023a145202ec011027a017412f88330146016402b94db101e4dc442d4071839a4dcc737405d827a01649fe401b802204f402c87d509562152008c13d013a00441f583f90ff606543e64017827a0fd41254011813a0214047801b04ea0174038933d018a0c9c07f8017002201bc3f693a329ed01c6042808f04ea017404e813d00b20d3428480170a0e00441ad835d2752200c3ff807100de19aca2c9677021a1fec0ea95330fa20c643f8939d0fd903163fe809d810a023c0a08191113a0274008801b011e02140a0819102220cf204ec0110036023c04281410322044409e83f9013a01641a6801706b200441ad835f00de1f7c0628e96832304f40c8824b87f202743f24191869a4ea4450813d00b2005c008835b06ba09d402e807100de59dc449836b0322092c8d34141810a023c09e8059069a005c008866b07ea073c27a87730d4e09d402e8141026e50f4acb807100de4ea407b80f9022e04741a685090036219440a85c903ae5a0c9ab828c84eb01641a6835906b6015c74b85f704ea0e248cd433d81fa0c9e02c834d06b20d7c837903f0bde1bc2174c66b0b3103162f585f719e50216047801b0022021440184f305d2031423c8819021603e41a7833d034e028c19340c589e60f9c09e80590fca0ffc35780610396509c9cc86a9107a1a5c13080c488f300440eb936b03ce0c9e02c834d06b20d6ca2b810d0d823ccc2fb94e885d30d34174889d100613cc09e8059002e004402b807100de032ca2b810d0cda33749de8819061a15240a7887885d30ba407e880285d310ac09e834d003600441ad835f05d2228473c85c710d2200c0888493023606b40d281b5064e0d3ca2b833d021a1f94336826912510d3e09e85071056151429c80651e2d0cf609e834d28b20434a6d866d19ba2062193c803027a01641a680170022015c038806f28b204343368cd303022062174c42b08ee125a125c2f110d1050609e866b00b24f24a0180fd10c502161f3814107fe26d49cc82e9021a0d34179808482830d340a0810d28b226d20a0c3e7027a0164193953304be0c6c18c830d1086207c43f80a327ed04f6404824b00b2005c008886b023604f403787e700c201741f388ab2b9622ca09ec35b06ba0cf4b3b8809136a0d34a2c810d039a092c435811b06be22ac33781410ace04f402b85c72c42124a19ec9b5069a5164086885700b20f9c4559533063622ca19dc1d70a910ba63e9832680bb0ba402c834d06b20d6c74b85f71ea601747aa43298aae4f0a193c0590601092e1a6824b05e226d2180c66f2c51092e125882d1012016400b83590a0e00441ad80710a8a019411d8f52851f) (q (ReplayFast.packedGroup 6 0x35404c8e4e81ab11bc32782bf0c8217ec0dc81e905760352237c2bf0c9e06e40f482bb080a0a4c14e8641035611bc300950888df37ac03b8555076311641b7428f88b64cf206ac1ab2a1101de03b9411076201dc00480d5107a10ac25b84050a0e11bc14795150c0611d476d88451bfe0d9415080db0af23b243cc80d704f60aa42a6822729e9180e03b864f01aa190423785fb113511be1d885070c0601dc04c82a9107a11bc22e80d50c9e06e40f482bb0012101409784e909d621846548c9d0b120a2c00a838710bd21861d885070c060b14165846f09d2126c0d584e726ee515c41bcb89171612ec5c84603907a11bc22e864f00ee02640f485070012084c1d88405025e10ac32984e9106e214c3018ca8906f01dc04c8009013613a4275871d0d8604ec0f88039106e217e1be8cac906f01dc04c81e9107a194c274864f0c0754ac24d852d075111be28380770012026410984050762035441e842b09d213ac42286031cca11bc42982a90e3a1b0c09d94e71d05180e03b83b101aa211432781b9013207a415d80092a5a54ac7418c9701aa01dc320864f0c0210141d88507096e06ac0d984e70766060c688883702da2a5c1698a568a0f03543018e1100ee00241ca8c9f070e141a301c07701aa20f432084e90c9e180c06a8707837a06e40d581b31c41180e22e95068a0f54ac70b446f907a12dc23695151bfd0ec603b8405035603dc1d8428f80ee035441e84b70c8213a432785fb093611ba03bc83d096e06ac0d984e710be01dc22f8183051e141c383898c8a0f0a3c25b81b310be20f403b845f0356060c1e083bb0a0e3a343dc8cad1966322c3018cb8851f217c41e807708be0f041dd85071a7e0a3c6a14707896e06cc42f883d00ee117c0d5818307820eec28387b901aa04bc70b8e1919da3874301c16d0c05141e42f883d00ee117c2228d4701aa387c7468cbd025e06ac1d8c4b70366139c0c1898c851f128403b81ab078206f427384eb01a6255a0f1c7270e8e324a03bc85f107a01dc23081e31cea035470884b7037206ac32783b1052a37c4a0094ef05760a3a1d8c1e310be20f403b84611cea112473080d51c22218421581b90c9e13ac1d89401057635c428394ef1be20aa4b2e940a8a0f035470884b703564c845ba9413055237c21d8c1e310be20f403b84611cea186c719422f8a0e132425d8a4683c73a3442f883d00ee118443081e3045d0a3e990941283c7078c43084e909d60a3c30d8baf06d62e6a147c7b910b9078e14783b1053e078c65143b190be20f403b8461045e2182147c0d503c63a3464f41e38712218203bce8d00ee20f425b886508e6218443381e30712323a0f1c0d5051e54540f182a10526381a0f1d51503c6036c1c48c9c83c70ec40f1883d08561a7438e8103256a04bc66743b1907a10ac64e8e07025e213a0f1c0d7107a10ac117857903c6534a117c389199d078e28892b5109e1c8416994c480ef06e406a864f107a12dc43284732a2a0ae443083530856139c2758e111a6e39d46f882a103c6036c434822f195200f409781030d3a19d403b83b11cb201ec67b422f81b6035470882a110c208bc6b8851900860aa438386e70d8a07c41058dc290d33a34433c8670056009464748679a6e008c654486590c6217a430c85f10c2218e2f5889b10bd21863dc8e5501aa385c41e842b096e3a44288886108e634eca8a92b5054237cc38e872101b615e406b878b109e534c16985a890c3144442f87b9107a10ac2248e7f10c2218c1b187210f1616ac30d8e3490c71ee40148cfc90c3035470b829f1c690e0e27484eb0705081629082048707147c1c1485f89d63a3442a8851837a06ac066484d89d60ffc4284849858a2f2a422c1bd037206ac0d988448d3f33041c48e6481bf14842a240d581aa1a7c66b80df107a12dc42084748d3f03540f48099045a213206fc0d50d3e03540f488490012037c42f838f01aa07a406f838b078232e242fc0d503d2212400480df071e0e1c654485d99460e2471a485b8e46214a424c4e90bee126a06ac653037a212411982312822101412a80d486530e5473a40d5801206f40d584eb0652540c0de81ab09d603544ad8cb8865312dc0de84e9035606cc2758183019a0ffc4ad8d071b9e05b405d88df11c6235447388e9065214d412f88d911d60bbc46e485791da239425d88e690ab256c1ff8eb0909320f425b81b909d2193c2738849109a504442a930503ce003c6b982f50bde355415e48559092193c0dc884d282254fc41e84b709d2139ca75930508e5214e287802b06c521464ad8dce909f4ad40158e88909b4c6441e84b709d2139c98281e7001e35cc2fb854690934c1425b81bd09ce13ac4aa81e7001a32940c583fe908f0e5466048459c4233040978d4c907b20f442388452a39211e2738195108e12e425f8a9e908f139c0ca8a99098a2a4a422c83d09ce2114a708a88908b139c26484c318a1210e2f5933290834c64a08483f8bee0bea41ec4b72a2d20ee4af84c512e120e612f9582906f3a6c2508ec0906b04742cc483384be594a418c03b007a037a416c507177520ae2bb85791cc254546f8482985be28ea413c6612795208ea6e898706222622277c54b09de2cc2410c2a1025e106a40fc2952646526a40ec0dd086a1032283ca4909862ec20a1c1430a0d) (ReplayFast.packedGroup 6 0x24152440580125aca201c0091b790e0e004929886db002459b436b801239f21a9c0090b150ca600496b085eb0024b514215801216320f0c009286903b600480ec837f00243e141b380124a9a0d5c0092535052e00487e481ab002494b409b8012196204cc009037d02260eb814a80ef1fe42fe403d8012206c1bf400981aa026c27484970112002427584e90132539c1c3850f080a00ac04d8057007a01dc2aa842b08b2110c4298e911cfe1c7439287210aee03743a386a30f163b24427881d256206cc2d4409b81120d8427584e90132539c7418ce71d1a0022044c0770aaa0f1404c8e652a5639540f080891cea20ac01e80770aaa13a4275849b092e1754215845b088634dc73080dd01aa002428685a90f321d1c67b840d0136009c1b5836d109619d206ace8d0131033e28285448113195c2748089019d026e03c8d9a8133026404d821501aa327c03b85550c8213a432787070936115c2fd8e110f720e2470b40d5842a10ac04d809900ee1554320864f05ea0ca422b844308b6219c1c185fb0f7206ac10b8de301aa085c2ea8dc3042e14444108dd083570ca404d864f013219041c185fb0f7208542ea835300ee155422d845710ce110c0d5842b007a13a427589a3133e20f41b58d3b1cfe3954288841a8707226c1944353842a01dc2aa832908b6115c17a812f080a34dc3dc8506865306ac04c832925da2112194c2f5035600f46eb8217132d0bd62748cc10936026c66780770aaa08542218cbd0aee115c654851108b6219c215803d037b175403e85a8837315e415494d325223b220d5c0990c8206ac96b809b013200f40dc86410c9e06f42fe80c72622321415d8229001106f604d80990ca606f4320864f065217ec114825505e90ca603b8555042a115c04d8099007a06e432780c726220aec11480090bae0ca217ac03d10a252bc42642158c8206ac04c82f528224b5c32781b928020aec04d84e906a61264988821486a71904274864f2bfd0bd627484970132026c01e86410c9e17f40638edb108a57544e8421581321c1a04dc2150136002442182150136002403b85551a360264760835305ea21121a9c03d09d2139c4e289c90806271a17ac033250e0d4a10ac09b001201dc2aa845908c60d4a04dc09b0112026c2748c91019f125c732409b89d2033c1ca809a819f01dc2aa8459108d026e24b8cc08133033c04c82330012026c54341b3838638ba067c3830132370c65481bd0ca6089412a82331b0a00f40d580cd19ee02ec48182451b35026604c82f5080a002442080770aaa0f1468580cf0366116422183951946333c65e94a125fe11ba0d9c84100ee15540d581b30302139c26d40cf835606cc0c084eb00ee15541de8009037a342c7198ca91cb205ac1e180cf1cba02f446988df042a0f2c62a4099a60a399417a8098870701dc1e2855486a71ee41a9434fa74e0d3a1a9c69f1d050bd61a99305108201dc2aa81b90c8213a40d581b30c9e139c0c0834b07060bec17a85ed057a53ac23884da870719040d5834b107d0d4e98281e906a617dc2a143538d3e16920f0c35106a6395204dc1bd035613aca814099908e0022044c0770aaa11642318e64807b022403b8555013600f468d95151c0d00f604c808900ee155401e8955193a07840048395078a37c20f0c099011208cc98281e71be2002c1c183891be500f604d8099108219240d981e1061614a47468233260a079c433800b001e0e0ca8c8e911ab63b2c68f8db5199e39d41a9803d01ba05ac5318687098114a604c89550c9206cc185809b00ee15541e280090a520ca61948cce8a5302642c495190512003c0f382f10b6511be287874a83c3026c7278589013201dc2aa864903660c2ca8c8289001e079c178940508b2390a04dc46f080a0a8c67884e709d20264420852929d611bc20282a31c7e03742bb83570012143404d80271b2e078403c854d0d7e19fc41889551945153603b85550a960ef471c4529811237ac1518d2688df026411981e700160e0c746930508de0a8c42e8e3288df026411981e700160e0c7468841260a153206ac5071a6d026604480d50c9206e40d9864f1bce02647168e0b054634ac20294010576217a04cc0d50112379c2c4864f037211bc04c81e905760a2c00781e70ca613a432784eb0a1608e4a73852c88df03540d981bd037206ac42a408981aa06f40dc81ab036611bc14c82970a520224710846f052e035414c85290112101469580770aaa119c42145299ab614a4a084089880a17b4044446f81aa11bc14d8e0b1c9e363c7214089846619040d5808890ab218c710465780ee297c2aa460380164f3a294d3191c5911be06a8e0b1a624c642024203917e0b0446140d588de035432b86530c9206f432086030a5208a40f3800b04a6080a301c46f0356035474681bd019a06e415f864125ae193c27582bb179e17ac42a446f88de07a43018861052a0a7c15f864f03720aec32481b310be37aa430c2bf0c06193c0dc846f03d20aec32481b31c9e0a44703885f8616504a301c1ab0372035474682bf0c9e11bc0f482bb00ee155432084e925ae2f3c2fe87b9092e115c301883d999e39d41c48e908c07035474682a10a9b34dc6478507871234ea237c0d508de0a8414f8d31280235aa237c0d51b1250046ad829d1c9d035620282a1053a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2542665d2bd03fa4dfa664d217243610f48304cbba3de472c21f9050992f162464b4cb9997232ec18d831d14912b0e56182d705aa2692561c9cb05c22b0a662d355272d1d366b4874d1991330609082b8997b5a3453c49df8862277c90a4bfb853a2fea65dcb8b063e29d265cca9f18560c645dd4cb798320c7c53745f9893617e424e4cb38b9a0aea225c4b508961962656c2df182d32a616c82d713fd31268cf8f59071246a2447cc49111d221e4439194909321244ebcca913960b044eb4ca985960b5c5b74ca581de026242ac85503cd328e8ca910104363d4264fcf1d21152c0620a955495b344441c89102959f2b3c5808ac315fe360c56c433f839a0c6c19f4b5ba59211ca596c2871dbe0a2219fc663067d2c8e5ad8b2316b22c4c6c18b2c97f32b0c580831f144505060a08b768adf15bc5fc4c9d8fc6123a4dad257136a484c2734ad5873e2b5264dc0cb019202624afc95f01351eae2ce87ab08f91abe18b86ae8de70c6c3794c978b0e03d25d7cbaf229532561c58f8299273d9c8fb839723d1323e0ac84ae820b10c40824c8b835a020c0904149884a0522642c3330242007404c80ef0579320e08d861893f3198498041bf93f227ec25d8a00825706fc095456dabc215b4900838b243131de3ed8c7705aa0b744f74c7798ee031a640c5cf0a5931de17382e313812a661988098897312e454c4c559e5a312e62583970726468a625cf5307223d6a620c5fb29261802410c023104130d6140850a90bb002442e809885eb218cb5d82f4980b5adc6fd4c03932e267416c89a897e3448c79c839522292f564118992979f448c1c59116976345741c8912c975f44b41c2913697571faca6d4b978396239a5cac5cd05712dae03088d2969f11146484a878b9a0af2457c329115d21064208a8705be3b32543ca871371177633285dc966f199c32e8c76930357644c080ff135918be31795a2964f26349234179a5b605e254acef9169e3fc2203c407099212ec54a4b1b8c9a18fc2fe4ac78c1e2002547c51f2d6928b62648a2c950f0b1c4d744ff80d213fa539c153013203ac1844a71a57a2ee2536c3ad251929ae0d481bb0199298ead9923313f9297e179886094af0ca42d94a4d957628643128ab4948f00241c04a3b842e082c7914897912e031a27bc4f7124928be2e6809a9427284c77a83951fe5284e7f38fef071e3bca4efc43b09cd26d6273843f24ad21265c5884913d52596307850a92bf0ab42e7850a92af0054960483f907e30a249ec5bf058e2f12494c953129650fc4a648f9923a22f4165891891c71274b5d849691bf51cca118bf0916b29cc618488f9796223c61448b392ce24844b2892f1b0624f2158c7730dea031c4e882b116e920ee41d84b90976259a458c1cf118522be1a98472915b4e0c31f952891573ebc77483951f4d229e2238d16914b229421d843d234922968d0843f2385228e21c9044914310fc21e9216913f106c1bf489d913a419478b838920d5227644e8395070e3c3244ecf0b071e416a2e8cf57236e0e3c8d345cd8ba21734285489b8ffe056425942758ab60ea413a481fab6e55022bcc579103d00467118010912f27345d584f7176d22564be89750c4a23aa449d5611241217e42f88931ebe0e147ae4893871a0e4c8e34891a57a126a447c2d313d521a64348f66911b3d448c483892315222e941849a8fc31f843f5808291132c9c16589b8910f0e448c448859dd63edc1ca8fc0910733640f74881998a569c8f6838723ad21fe3fa830a90fb43148668391219121ee6ef95c290ef21dc7b5887b1ec521de43b91dd071a47b243bc87710f70e2c1cb8f5e90f346547a88397231921863fc85fa802f005c43091c690ef0e3c8eb48759ffe592c7f54873868e0d240d393fa90e35404a7b486f91d225044b986af12f521ae4358fde90db24d4165894e90d702fc05d8f6290d304bc829486783d2007c10a850a90cb12545dc48638c8a18ec2fd412b82560262430d1dd072a3d7a42fd1d71ec60e248e5485d890a0df242ac00f0d7d214623085b8909f3f7477883951fc92136946895a9097039c00e4847808a56aa422c845108e22f407f88b6908f03ec07e88d6908b231c49080f911c1210e94193109083031cb2289ac907f0b1c5e5483d8fc6124a418c1a90376034a415d6a90a8d1ee61fa87b8903b1ffc256481b808e587c0374007804e1a84346800690071fdc98847e599aa568450947d38f460aec3e1c51d0a811ee61f48bd48f3308d4982474b970e271c1658b6a8e0f0ea403b401180de005400846c1a976298c343469f8d3e312c1fa8c468d7f0854145469f87d60fa463b467f87d629fa33ac67507d6368233acb9707ea2e5232cc7ff0965195e01386c0820b03740b6802703c61a7408244298fd600742148159075e020a0abc1570ca7054c00e464f80422c6a324cf6707124762320c5d52ba6131492c461f87ea1f4a2d2c3f706011636aa192cf2599162e054809f07fd15561628dee8a9b055c9f243ef87de232a2a1c02702da4ac2294c45d1921141ea72861f2aa513ae2478123022113a601680d489cf139c274907d0872417a274c42d085e419a273d07b21091306aa994ad05e24af224cc6672afe4a7c975417b838e0b5c0bd44718132087c06a446f88aa4b12004c0091035106e0048802854b) (ReplayFast.packedGroup 6 0x16445cc4e1b97162dbc58989cb19aa2eda70cc1210579329699d8c07194a0e548418e1782d6400262ed5dd095d22ae0b781711155301e7b491d1072a47ea5ffd67318320c345ff4bf3974229142648ba68b1f163c5f9831b061a301a4afc63d12bd2fde6098a89063a31722c7cbf7171503cea6f80f30b1d384670884c7098a293a708ca4909962eea2c7d361060a163cab84e0b8aa65482703c11b12592df60a884ae897f2a7c25f8a92827f0edc09f495f8c8a19344af434f976e292c5df834f16f9380ea6f941c9bff240418b88f497030f0c5c0400782d6001a6b5c9831436292c5158a3f1ad6235a532ca9f062a29926fbca8111ce0fcc53f4df38c8a1934328895e9be3292c5df831716f937be5868b3d05be26c26f5d54f2b02481c1c79220896b1ffc25a4de7a33610cc8d8495392a6132446e4de3863a2dfa6ebc2910ca93746771850a9b9f02ec87f4dcd9b9a0a8414a90309b9b416414991789b873d7405d8fdc9b7b44541c49116907f20fc16082d917c921ae43580bf01823bc2523cfc5223602f479c49ff85220aa45b2428d801e0a322d6ccb907ee1cb2286c5d70a1a2082120c9ff13ce0b644e2415d8702291c009815c8407080c47c423ba5723f5a0a2c241028a08ea171c2e30b59227e24b889f092523c693f89d6824f23c448088fb0c4a234a02ac12700a936d6030899c870b0e147c148af892a22bca044d739e8a44e41c4912e99173f3c1ca8eec914b3dcc05d8fea80ab02b402a472daa1e1cb446e48a3914a40e44519048983b440c79b83932211223e49b83f7111d25460da8c8a85a3254460e82d113d5307616f82d718512f5614c82a3205d25460638b8b05ca272a168c2d9141d07160e288ca858f074c0e488b685870b1c16182d09187130c63642e385c60b844a842e391860b8c46746498c92473a163c2c705a10b3e08387ec85930b24167482390462f544f8830f13c529e660e8a78859f0b3ca464acbad6e2b2a569c51f07c90276886809d204d2436777890d22112b2e941837b1ef6149c15d49bdad0e26f47cb83911ee526f61cb8393243116b645c88ff05ca23da2d3c5cd056d13ee2d684fb0b4d0b560e6942e858f0b544d482c713310b5616f8ad2859f2b2c6b942c985aa0b3c4e082c913790b3e17082cf16c936c62f38da5865216da65bc4c312d9302e29a915c81df03bc18547db81d60a32161c7db05ba0b0a550c313063e302a384c7f107b90c8654e88eb07f62a82003c0070e120c8225cc195098a12e25fbcb7b06222eea53cca7917ee0c5c61840c5818a32dc5c241ed8d8607b21adc54909b20d6a6bcd44715fd29866bc8a6118320c5c5f74da387d203e433f4c2ba8820c6433f4bf397e60c546154d7994c20c741878bfe99e325dc188893e9467154c2a88a32994b32947f6816f1f4d29e660e8a78994b05c40b59062957b06b467840fb9a2e03ec6b1499787de0fec72042d1818e0b440638abd05a6265a4efc63d0691269681282a322a116d622c85b484af56544d289b704ae27b2075c0eb194926d687e9145217619548ab44e7936a139c21e89de934b0994aa8497f92fe26926b9c999058226724cdc3c308e517ee32886430bf525fe4cd897e9a3f35e497d42d185ce0b424d5cd1f1ae5266e4cb899b0d6226aa565c2db159507f60fe824a953349d42c480ef01d62a641444da1818e14ecab24d9b99e6550a161c2c313b52b4e3ed82c515a50b5616d82d50586274a6bccd7904ca096c5864d97a542269a6c7cb85138a0b845604b5f96be25ea4facaf307ea2bc23a0c28305790fa63a089f507d2283209bc0f9026d36269518ba286bf0f7c1af83dc9b0b0ea44044d7f826e073c9ad4d79971a095c58a4c77a9ce521c2ac8508980731dc6018d791af70b94afa4d79ac9a2b9a5d8cbb1229523164628ac511e2098455348c5918a09641338b14918b249c12d890287df23341f788c48e1b19c42e4870c9aeb0b5416d89e685a30b444de4d1f8a76347c6164d739a3e2b92517c333145d35c68f58ff702d641ca6a4cd492ab135ae0e581ea9a373ff40b5907e9a2f346c68b82652c3935a6af28e689a7f099c69f4d639ce246f25e7cbcf2235356e812843d22a1354602594e29a37346c53b4d4d8fd6368a003c16b000d352612f8aa90596265233dc0790cf5351e2ca850a8cff512c33f8a9a9a87170c2854d41a2be44b421c915a9a7f09944a64b718c8e092a530ca61151a0c445374b5d96ba2dc269dc26115512d7e474886f062e250248bcb5f04b6099c48b4b5f92f609645af4a81950223a41f88a9a9a6f28945828afd0d5e2b6a5aecb5d04b6099c48a4b5d96ba09644bc4b7196e22c0a698c7f107c534ae8c59195070e4622693c6450c8e14b268fc5390a6a2b9a68dd61d04ae28e268bd61d04b628c256ac53915a934461fe85089a17442c7e19107221e041480e4d078b9a1fda682d5530a56155a0a4c42b029133f688f915f0546409a340c6e50d024a22386c2ef0e1933c60d2818083730a840dc4821886e2082253c4bd094d166e32e859a99ab07346784b378cda33523dfc665166d15360e487be814f029c2a647d582461f5267bc1c31b61166e169859a99e71994a284cf18aa63522676c2692cf5339e33695e899bb0fd49964cd98fb6557266ac5392c75334e18a8e24999f111c6b0495185ce)) (q (ReplayFast.packedGroup 6 0x1561db83ff07860f9c15f81e500aa0bb41a28f3317e25a4c24e849b09020dcc40e840d06b209e45a8440d8bb22634b498f330936120424e85db01ee11cc6aa840d117e0a5c0308f348bb7263435e8a6914ca176c45f45d9ac7e4582206c0c71be214d44da434580aa0bb40f2822511060edc1ff83c307ce296c15f808d0bb208ac1a2920b109e301c24e849b08ee12041b9881d2cda142c4c68573081a11843a888bf01763c9c7b086571e111d4611786bd02da293a206c98d085611cc07b930f01b2103439487210d7a22fc6e187cf1ba51af6063891b105a176e3df946684572a0c1ac92c904f2139c239822b093a3e642ed8893112a20145a545db9412329452245d9876e0f940d38813069618f4296850b24da51d424d4345876e0ffc1e183e714b60afc1ea8345093a126c2408373103a0d3c5348a65117e1efc35e8e0d03a6165c3b987a50bb6176429a85bf0ea11af623980f729de519c4c686bd1642360c2ce824513750d3e063891b1be21efc29a826119e6516c58943458786296c1a78a5717020d1406a434f9cfe3e641a78a6911271684449434f80ea28241a7405583ca089444183b707fe0f0c1f38a5b057e19cc54f8b5b26f60f5452b8b5f17e2050499c81dd05ee126c2e6805519092d7e5f4896b295e28f4a99884f180e254c594859d1ba5296e9cd83ff1cca3a5a50eca1d1a6e4fac55d4a4d918a365c526812717b6098408d8827160915463df8bf914b615425adc017147a3cca54fd693147a482a52dd45b1a6e14d46794a4794ca0fdc1fa8b5e937f0fe46f847518f022faa158c0c7137e1efc3a883170562511251bca8f2d4e15024c9c8cd04b622ea49cc2330a8d246e492892b11ae1abc48d48bf917e24e44ba486b90d6291a4c7c2811c31250e0b781711f51201e4038474927323ac4be86b1128523564c9851514b922fe45988bf0a2a2364b47893885633a4c35782b091a325d445f89248f0358645e285bf14b504e650287bf02720724b0c936512723a6c4684321816e0c843df878111aa263c52c8a9f153628dc54981cb065616fc35485532ad123561fd81d326ca264474d8a5a8f031efc09c88d911da22dc47488e511aa073c19585bf0aa61e025acc8d511d2096c9f54a39918a06444c188d71436017c6b54127824e22e2460c16d02e2415a27bc4f71245155e46091f921020a5c8c2414999fa34142ab8a391f32052444948c983a638345b087730eea1e943c885d90b7e232227bc4f711792d461ac8a8316b51d4651f89832b2229221a7c0c70b721d441a78e871a764084130898095431ebca3a824e941338445f9424f8de2093a449c8930b3a20145a64a05912a233a09cc1391195278672d905123de0a6c8b949db9d122f744ba880516b111ee7448f990b3a11ec3058805164511ee23d81cf03a622ca23dc4f50ee61d5431a847b100a2d42381ca0513b6278450b8703141129a65508aa5062a29a2532ca650626581a461c8c318f12f7671c883517ba166274dc6a90ee51e2613387889d27072427a4e879d0e40a2748cb0715fe13245134d83a1260a6485849bf96c626fcac88b7a9a772de45d38ba10d5e29125edcd3b15a12c8679880bb1f7d28e67cc88c191820a8c14d9174918340d414c9052917f25dc4998d83127d22ce45f88cf1182360c4684751818e22cc4958919117a1d44492413992ee239c09c893292631eec23946f5a29a3fdc05d8f8c8c6b1bd43aa86352b1a1aa4498478994720964512460b922225b4499896912e624fc4ba860b0cca154c3c448c996422f6a31ac8bf119218d49ef4e89ad2e447a590d4211641176633385d896af099c12c8b569d0f3c5405d8fac9d0727f4463826913cd39fe23a846b01d24c3a51ed4af147a1cb273ed12b226610bc8974babaa022eaca7b4e7b87fe0edc44c4e75a7d62e32167c109059d39c60be81129cdf2ee495794ac9cd3270441a8b8694f7412c82b83951e11196699594ed0a0a19622abcd050aad131ea9984c7098a29ea732d39b2d6e1ebcb21824e9cc300cc9da8c709cbb00cc5b94e5b9cb640cc15191829cb70a5c14c90768aaf1ebc2828556818b03140a080f309cd39661ca8f3e9c33394470c49a5934a446a72ad4ef261e038c15e4e4f80ea0f0ca354e419eda47f41ca91d48fb335543ec4a8792d63e2c41a89489107390444147d9950e0bda3a0c2fb05ee079411287d90e8109d613a82509757041c0848baa98e309443d7824f0c9a191c37880e718e1390e71681110242039c15e47418f5e093c0da87410de119ee33d8f5c95074c242d94059954629ec02c8a829c830cbc1988140943b0c7c50e4cbdacb632f233dc021213a433c8b691c9239a00ec33d4e079ef20e5c9104a418b1e29043e583010b32519c7034a419dae0c3418d89e28adf17dcb138f6e82830504520839f0add05061cf81411481287618a8a1c9c7f0fdc1fa88fc87e7126c224837509250fbe1f789f307e628323c2c5530f0938ee1808a7714664afa71cc7bf0cc219ac63d48138152204a71ad4cd24a12abe7528aae9c670144b014dff86022edc7058b12955f299c71e8301257e154c5868b2b062628c22a8cdff11a505fe2a98551155d05f60bf817d013138b600694a69c4b251c4b3831d11c1388604187e286af4834921843324a10d461a883572411387ea09927b1c3b) (q (ReplayFast.packedGroup 6 0x1f2c54a864902e205ac9178d7f0712485a140c2332c4d05a612f8b0e8143001c0508dbf000e540406c816925da21c468b828d11560a02146c84f14f605b4140c3c3194905a60039501014208941e1946b02d2005c0a0830b16e225920b4c0072a02028417883c328d60ff406c8a6b07ce0afc9bd81692416213c60385f50bde0a040b68a7b1c9e180cb56837c8503430ca9984c714de5ab4406416982820c2c182863b29de1afc00a837d0faa369406240d98a6239949c1951f0502005c2a782251c7a299c4118ad52b45028615783e707860edc003950128d6062c963953125e218f40508017142649b424e849b0926377c22484470fd622746f5816b054607945258a2b04b6286a050c0072a024bc431d818b0142076c19795311cee5954b5b837d0a0a4d6418580d905f2079c146946081b351ac978863b061611dc0c581db065e39dc963865b057e0bb40f282890fd603640b4920b109e301c24e8ddf085659b41a2871d1c821f3c33d43458e8e078ca4d91708563031c416822f080e2e6c29a85b082d305a444282b114d229941a781c906a10ac60638df1056214d412290052002186c58c4169868a29a4532834f02d20d46749831f06261dcc4f186a9178d0d3e46a8315130e14545284345818e37c429a8cf3068a05a4749817116f62eec0b586b6868b28fc519878e86433994a5642af85f60abc046832105ee0d14112849b190257dc285434586420bdc0039531044a07943ec849b093a12046fd8bab04f2266a190c2f72416001ca809531044a07943ec83c30b9a51ac73f8e4301890abe003853107ce0afca8082810492399400b4281a7c64e0a124ca7914ce208c71e85351b3508b624d957518b908ae11680de843f245c55d8b0504c2240208ccbe9295e16740314007800e0464119856f0a8d016602c88ec824f47548ef83891ed9046600383ff076e04642a396272c6e17dc2f98e7b07ca069c1a5810d2ae504661198006815738d4703839107263e7a031cb290491016eb4580ab015e0df202ac7af2742093a003c2bf000e015486e9523137a016c6ce85ef14b604344b594af05e23e2ca5a806307ee0fd44bd831b129d018e08d81cf1c6a0a8c14c8599026a189c157405b800e016c9a9863f14b601544de952321ba018c46292ed28f6062498183bd109a049a031c00700b601540ec89bd1d2e079424e849b0a92053410f837506b5016e003805514b6437408682250ce63ca40468be92bfa25ac4de8e97057e3e2c24e849b05ee13642408dfb0666062410a80f70a16519c1b9895b1dee0d44a01859900b64b9c08c86c080ab001c1f383c307fe062407b805500c636741158f3317e2176497680f71b3a08ac15f82f11c3e18842c78a410f960c04734883706e63742115c2bf021a25ac17887cb1f162044a5a4063a7360ffa02ac3c3000e49cc0c483ff00aa3cccb49849d0936120c083810907e6087c9c6801c80ab001c1e1818925da0f0c003927324de062407b83b707fe0f9c9cd808d07ca08940f2806300aa0cbc9a981d9241611c431e813987e6127202ac05503ca08941ff83b7000e0f0c937818924e64e6c04683e506d203dc1f382bf00c60cbc9a981d927ea11e4176865b0c7a18ec238941306ee0dd4285849b10ea04e42c3822b114a02ec0148f2f1f0e3e542778f92845722cc30581cf2a822f7431a877282731654200847b13b61c0a031c2bf0ce62fa417b8a2f2bfa173415e859118fe2a1a02ac1e5044a0ffc1db8007078649bc0c49273273602341f280f707ce0afc06394af0f7e0cbc9a981d927ea0bb431e863b08e2504c1bb83750a16126c43a8055080216542cb8063100a23245914063924a22f441a892280ab126c063889709ee14d405d8f96800f0afc52d805521ba548c4de8a3d000e17d417982ef06960a040d194830689001e02a952321ba296c74b8007118a554c4de8e9705f2126c6fd8d55024e256c03183731869001e02a952321ba296c51e82bf05da08940f28007045604e4031ca4700c504e674b836921ba3bdc1a788bf14d2299437a81d3017605c466e878111a9001e4de90dd14b628f424d849d1d2e0794176808d057e12dc1de8909000e256c2698373251a142c40993a100c60c8453283f70271018e4df891a800f26f4981849d085628f419b8ef71c6a0d6417e80630546001a1acc34f054622fc05d8f10829302ec7c741279c6a0a8c9768063a0ba41d41ca8f1080ab296c1f383c3110601540a492ed03ce003c0938f3317e25a4c0c8937b0bea17bc1ea82ef069628e435f81c106b2299450e8b5900c63d2414c8f3487ab050406294df115d049e52d82bf021a0bbc338834b03460d1414382812416213c60385ef024e370c6e980bb1e121db47a54127824e21bc4c9853900ca3daa1a2c3590616183c1454281918a29941a28a4c8293220c1ff83e714b60afc17982f103ca3a940ee8b5b07aa03540a48bf1155e17640c88cb929be101c18093eb146105264b594af147a3e2ca5a87cb2a66301c5c7895280ab015497683c305f2052479982812d2505261e1805525da0be42a882fb07fe0f9c52d82bf16ba23140a4840c8aa3482c00b8281893a126c28384811bf63554239414985f217340f3800f25da2a0c1ac82b30502142c3f8852d06e6126c6b48148881b23142a88345922e0c5418f878911b5) (ReplayFast.packedGroup 6 0x263e13282e10685261e353811d284d1a6e04a855304c21a6a4bdd44107d2308c33f86752bfa5a924b2d37701a1254e9bb92d4928b1124a4b42e987ea0ba2227c44f292d250e15b85890a1524e616d943c8d77097c7de86ba8f730b2c58443eb87d2510416587b907d20b2c1f592ee907b171c41e47fd8a821ff46ee40438a32010c4594923940652ba47ace59225123969f483fe89230dcc24848db890a126a46ac80501a123262f98496918718f491448a5914a272c0e68b8a917b22f47d58d1a917b414c7f0816d23e922cea7982451b89164e2918592916322c41cb8c94916348dc1c68f9e83833e44928838f2455016602c81c0914b073c0ea89c08fd7229462c417d8fd605f242ac5b70bfd106e20d8380828f0aa40a3453b935614ec42a48aba2da3d2c1c4916e82d32e140b48ba2914b5a7460948979d424aaa44ad18f232e10cc8c4489380a60072444c5eb0a8d1846308925d28d12216275849291072ee400b4875985619d2437c5352a7121b65f38a5909862f7a2a4cb19177e097c5c843eb87d62f4a29dc53b0a72152242ac3011af120b63e6882c909b1f3442681cb129903d60da80f5102507160e181c4909f2b6c555826111e921363e6882d13d520de5168c24906b006420b8c9c905b074c4584823887210b48ac481189be138c2728c3a901b1954b5348058782001a3f0d107216636a439d47dd85522d4a30ec65d0c391eae8ca950d23111bd66ae81fb26fd194e1828e510ca5061e8ad8f9501763ff2060c6f50182061a3c0c7811ed117ce08894970be51e3e8aa843322c51e0605d8fe28edb25443d14751a44e3e341c7924c8e8321b4466455b85be4f120fec55b03f91cb603587e08e07521442a444b8ffe112a17ac5fb05e91bde3388a5e8d370fe434d46f185b21eaa19fc2d7067d12fe6659282897333fc25c84be8d231a44360c1fb0a1513ee3c584fa8c17182c54e8aa509762a5a35fc29f22bd1af64a88cb28d6f222459e467b86923b4c1a3465986920d1c31f946e8caf14b46a34655835a06d47104303950237dc1fd83028c6b17d40b8816f1f45189603c8d81262608fa084c109020e0072305c8c3099212f463940ef851603bc14442f985f235c22fad037232605b47e940c1818202fc77d45f381c6124a2edc8412ab6172e130955e8b63254415c42c7839e0b1a2ccc6f10fd115be6f391b88aa3098449d454998ea0c0461644418882031a27bcdff161a39d45c544eb8c7a37ca23dc965061510de23d8436898f3734b3a448392a20ad214cd10122260a6487a447b88f640b414e912488f70a7c150901e88e72fa416f8f8a888337bc17289ac886f440488982a3203903ae0758286861f299c1fc8b550dee251418788ec87ab32f406343a3942a264418e89ec85f71f740aa92b2829b05340414151a51a0f7c2ac8380827b2ecc5c48b6d139233545884119a1721cec8a1405982a210f4217906e8007001c1dd840d00b2000c15f83c1031200dc9828cd7046208cc178811903220f542d683a322450466752813d12b616b408c83e110d6018c4b58f8b07ea1894474413d85f652bc031896b147a2784a1f886b027a380c472440d878a001a200c2692b250fce7e2901f22324484082911c87ab446c4d2836d149d0bee3d78e65049e4e840a08876857b356c8a64119a95e4fa448f405985f6046417b8225000e000c15f8233078a06440c483c107760164018806f108e012c1ea40598b9a0f141e083bb006e254415e80592246446c1d1c3971e7101663968141131e09fc1f6805907460db21f6c8131d15046611882330006001c1e2818907821d0451e811923fa3db41cb91ee87ab064402c8bcf12b60db21d1c3ed07450db68a8861b22990d6e2de811d139e11fa17cc943027909e66868c2f160907060a89241086e41ca0c3cf45017a3f320a8d077248a10c4927400380064bb2072d4ed02a21962001d319000e00d41e0878701ca2dcc22f80f7057e09e40af8cd70462398470f82a705e24abc0018f8b12d625245f481190f96073ca6540e581ca001c1dd81c108be061a0e0d489000d061e74482f881cb001c1e08035078a0d841188e6101ca117ca5780f7057e3e2c0c38a3d1925061e031862112d61f2ca33966f1925039603194af167e168c07b8075022203940c381c112d61f2c262844086b35adc1f08e6e86a3172c27540039e8645748478fcb1d52000c75b434fa2a245342179148868b43fc8ac90bd0caa451a17cd0b7223e450487d865522a508de11b9376800f001c9bb8231000d0ac68ed91fb070e4742157c81307c50a361fa840685030a0449383f7176d0a061fc83f5124909260ac84b4845700744098a6c81b3148ca4340a186da060201ed13d29923d22003c007014200f4ab985f7127100f61408007814208ac00395012d2600f42fa90dd07ce0afc5f892f107860ff42ec946b1d4a05c406c8e3b197108ae6458fc6807b028479996930936120c003950114d6120424e90dd07ce0afc5f88bab078617641db83fd095e5adc4c6822b03b64bc401e863b06164d64158847314d2299472a8515069e189425e8be08457028479990dd000e0afcb49849b17e212745d583c32a0212041f38249060a3554a7784728143001c06880a10502001c49c9501078651ac0038dbf0bee08ac15f82332c6e388c68b8257104a)))) (q (q (ReplayFast.packedGroup 6 0x9b214dc1cd272a1a9c38986a50ea60474abb93bd2d42189ca9a8c4284db070c43a4135826a19d20e1c675026a0fa433f81c307d2015c9bb945902ca308c9ca85bd1c5e563c355838b0f524a942ee8667188507b61f482d705be5104a2c8c22826b4ddc0b281ed28b204d20f6c3e900ae51040e693950d4e1c4ca3f869e826b0fa461182df09363a3434f859d026a0596a7c83f5187904d63df83e706b60e2c92d80890b71047e825839120ad02ae0b28559251a02a41ee837306ee14241f080ab026a0da4295851f023e069c0d7850503ca08c400e80070c2e32443f383c50b66055400182ed069618ec649830b1236299445f828d07ea42bc48941358ab214241ee852b0a3e0ddc07a411f81ea069ca2b894912d60afc17894af296a3e2c416811f275646743ac80570df21ab49ef8135052e324a055c55907ba0dcc24d8559251a069c1ee837306ee147c29583690a120f84a2b8949015603d696082388157069ca2b896b035e0afc2f782f1295e52d47c5882d023e4eac8ce875900ae1be435693df026a079413880f7053603d45a780aa82cb156494681a70a120594982810d000e0d1a0b2d3e90a5650b2020c1ed000e010478c902d209205947d880bb14d2406482c807909fa09b20b2c1ed20ce01040b28f1883db0f0484081ed20ee1b7c836851f0a8a158c8248e8d14d23c6236fc1ed1d1a0e3478c456383da3a3478c85f70a82147c1c6906c84db037c80741ed83da010478c41eda10e0f045364165872a421a020d02d1d1a421c9bb8231044e412453d906d00964b0402090770aca273a020d3770462089c746902d14f641b402592c10162421c8078517209208240178d571aa2032c06482551f6207b42b1901920b2107c3fd8245067228c4459816502e2010401f87b3197107b69bb822704623a348168a7b20da012c96080c91aa209540589087201e145c82482092032091458a826d136e0b140f686de94f73a34843838b070e41dc1e0906694f308249bb4a6d872e41da534c229205a3ec480c900f20b202ec03c84fc94bf0dcc20c493b8c0e12ec4fc4183835e069c0c14867a57a219c94142ad80a614ac1c0837f296217a428585850b120ab42ae84c081231184048469b97ea24ec34d8b2a880f101c59c4a5b899232da15ad60515a61502092c1250569296687b9125052a44024efc2ed26362ff4a7782ed13be3302528d58b18b1180e32986210c0523ce5ed88f280030a64148829f00012936b3185b291bb29dc20088dc813718f4322864d0135291e1998335065e38244918dba920f0cc419a832f165e241c59542cd818e2dd41668b90948300a45da4a3982de28ce21d8a2f8056340a516c96116fe251a214c0ed0851286e51695db143528b607c963c8c3b12dc30e45718ce20bbc2b849e39a7e25ca183d36d060d26fe6518219042e3daa4afc5771acd088603281cd0cda14e4110898e91b7257c24544fba56a0a8427d87208907120c79589bf11b642d411890c7044e3a34873802f0782438420f86bd0aca276246dc4831e5626fc11890c7216a01a474690e7005e367c86c8fb911b6159487080c901964394868841f13c60ce4516901491b7120c7958e8d21ce26fc1138231218e00bc1c390df21ca236c4ec89512685236e11894592a52556c31e88db2cd526fe24193771e55120e517848311aa431a241c2bf137e015c5198483217e28e486c838921be439428f954d0a821f4c2ea85eb259243a487185111042405470f94ee94730f040684a33937e57aa241d0d1052226fc84482a904e20afc85a841f03ca0ce42418b64945f28bc873930521b2151428f838921bd28be5199305145d28ce29789bf00ae235411c4a2f872a43624dfc9bf21be0e3c8738a138452037a4dfc52b00a6141c11490e706fe0ff41cb90e08c1b04a419044238a3e533a15bc03508be2dca137d33f056d06ae28f80e928861204211860d06820f4c0d54005805a4a12000cfd1000209bc7a780b121fe02fc8c18e8d230e0f048be8387137e4602000c26f1e9e3a348c38a1322d6000410c90fe800309bc7a78e8d230e45e4509916b0002001411390ff212a0ce428b88b32181001613793771e9d00061378f4f22f20014000808b0d121b849bb8a1322d6089c87f9095195e4302516c7fb17f5278e23880d5035a0cec05044fd8672085c01d8caf048a22cc27e86de84df00848bc90c11b9e52ec34486e1145a45f49828209142645ac87f8339195e09bc84a8229230e15944f14a2da18200846e794bb0d121b848bc8a1322d60e548c390ff042e0ce4657826b212a090c50ec229198911962328c90942725547a790ff1fa202ec5099187043628749828cd711aa425428b803b218222cc19b8002943b25547a78a13230e0e548be4a13846628269828006940708cc0f349e38782460a4edc04b092a31dc03749cf939e556cb0f8cb2939f51644ec961f0f45235611888d49393272418f831d157d272650d831b143d026e04d82a527cd26fe02592c0937700cca4b49b997aa59e482449b5a506554c2ba4441888237bc16c82d7137126ae93982ba934b49cc3d14241848226946548cac934b031c1728b848f9b4d04aa143438f9a0d0a411d68b11311e3e73e88230f1d266e2f7940493271fcc9bb49918b922f02413c661104e066c9e049878cc2073c27a89870ee5) (ReplayFast.packedGroup 6 0x412c0dd81f1023d091e74680d083e30f140f7c1ef048e407c0f78fa503e2415c3cc8f0907ce03444ad83c90776413c03d864f0d0e1c9ca5c901283e3414c0f781f104fe4c1c1dd83c1009600c41b3818920aa524ca9289db0082323c11890370bae182a13fcf09072e091e1e0905083e341341e0838b20a107be82a901f03de07c4828895b048e0eac7d28189017e0a3426e8a5b12ed091e1e381f183de0f9c1db83ff1f4a0624827807b209600a41e49055203e001c80981f129720d241a3873d0cb618ec0d186d70d1e12cc372808b080e091436c41f180f60f2480f9013273652e44b580630e7a132434793f083df412c82a901f0162404c0f783b707fa3e940c4904f005252ec34386cf0e4e1b949448245048e127c80596b7209a101c4c6838704be001c20f95a32c1d07be825905103de047e746811e83df41440ddc3931e1104860ab847a814f0cdc1cf81bb03de0afc16582e105ca06c40f680c70b923b1c05381e502ae07c40da961f024209de1db808283e3172476387a3057209fc0e141ef8376597c19b80a72cae097c16a87170eee187c65c41bb93a20c744c140a78282028c12986470616068c06680a726ed06de1298647014d06c60d881b716ca0c745ba41b7863e0c645e841b194a628fc18d8a5c8353125420c4185865a1e120c0c305035e0c1a0a9d3b31705029e053830b02a6079400e812d83ea093a000c00114b1021e8a7910922a235f4812403f87660f9200fc03f003e1e644aa86510c8631040438cb1007e06dc328951106a9021e01f83c11061007e0c0801f03d206ec0d4808704720334197803f19220d5422e8002810f1aac043803f0c960cc40d481b1065e0d546908b4f096206140a08693025a26320c0d305007d04b66508e09025e34b2043c087007e115c1aa4087992200fe352808703de0604043803f1a4a021c0f786a50722372c29783a500960d54a0d83351b720ccc19793110bf611846cc9324807f1a942978087074a012c9bb83351b720ccc19786d513b20ccc04383351b721a346638db705260cbc00f82a916ca1be406d81ef0d4a0e4463e83250aa619b401f86e704f615fc2be8276807f0ccc04383351b721a346638db705260cbc00f82a916ca19b437c85530baa036c35281ef070e0e4429782130a2e143c0f486c50dfa07c401f82eb025a03d436f8b67109223c451c92e88dbf021c0f786a507220ff46e546d586660cbc0438335262236e2346c087066a36e4352852f0eb2378219ac955010e1a940f78181872a3262043c0070d4a14bc00f8333065e021c4ec93110bf6331c0c0824504be36544ff8d9083030ccc19a832f03022c343dc89ac83030ccc19a832f03022c7416289b083030ccc19a82c105ae26ba043c6df0162001c0f78d9319d200a46748079003e09141988335065e38240c08cb51bca5afc17f86d516562c2c3468319010d06067048ce9066206a40d88335065e34a40c0816b14ce28c44198a2a8dbf001c36f86a503de0e1c1998335065e4b04491804b1c251d662fd8d7c8df3007c19983350eb11b7e352852f003e07a419a832f047229ac08646a58dbe1e246d78d950d4a1be465a879e8f13362c36fc7890dbe1e7e19881a903620cbc0c081408f13392435586a5148d1b7e65a87890f3e39246f486ab0d4a1b7c704479f803e1e241228cb506620cd4197879f1c020bfc5958007067238a23cfc331066a0cbc352890700c60c4442c4789996a007c19883331bb636ec6db86ab05fe1f746dc475985520a4c58446f98d5636446c986df803e0ccc19a832f055252d2355c23329151a967468a6a8d3f10fc0dc469386620cbc0a08e448ceb0a54a48466790260f7a31cc4a112e10a8e151861b149d18d631a816f02da3f9231ace1723f5189e06e889681e303c4313825b12221a4c4824627926a1a4c4b940f196ae096413380f08c2f3324450843b24b1183e86e85f5ac4e3cf2078cab7164a550c3b987a50cce56442df8dc901e1177698794ef01c631ba2e9c211200d173e9bb8f028b7b07344c74563815e208a29dc33114e513f6007883485eb131417a44918b9e12420e4c82d109907160e481c489af4b7444f42fb89a60bea23cc8af08e9105e307830a87d708243c443e989ae11e21adc3ab1a210d2e3f9950085eb073c3cf429b865619742df8638838322c40e04299853246ac1c68f5a85330e2c1cb8f5484db14ec88841ed93922ba456483191451070e935850b03f60a2a0b2c6350bea3f640b59044826b13ac3fc849a81df1fc4284409f87ce255404f8c910112015c077841f12f503be1f3937712aa027c64880890cea368c0f6813528b21f54615930f206d027e9bb8231083e4ddc7468165026a0f9cb0f805700d209b414d84932d6e19d40f68ed51c460dfc28281c327460fa41a58089263a16dc24e809f05ea218c3eb865b096e21fca3d80ef01ee0a646bf87eb0b1e22521a5c67507ce30ac3d5429b87ce18f42e392dd2a5202244bd426d891e1234293837e82cb070c9bb806b07ce04d4746823102ca51641f5826d0bfe161c33a885529320224226867f185617d2136c3e7090254120b2d377046201ac09a8e8d00ae0f9c0b28089082e35344bd4165893a059495d919e83874ddc1f3961f026a174cb354135826a4ddc0b2c1ed0ce904d602b83e902ca070ca20829b026a)) (q (ReplayFast.packedGroup 6 0x144427084df06c60ef439082db0f690996666873328ed01fe03f80070906088c1328e0f07860edc7338e57199a1cf418c8e3084cb01fc002822309c2137c13243198c3605c419142658a2200a41e183b706c61c7439087270ece333474e84cf02e238da03fc223000a336c67783c3076e344c680861b00fe5b0c18c40058906088c00287c10786088c241800519ea10ac733843d085e34d41328e5e86471c2c7188339053e0c8a132c0e90f820edc72b807b199a1cf4347864f267a329a002c439086613341328ecf0f6a344c7618029076e3a746d684e500f252e439e868f1b0e193c0af80051985133626683c30efd133626683c309e51336219843f0856139427083c30f8e1c6c07983bd0e8a1cec34082ff048a1e9c3d686f525d9120e1118ce10f8a36341e08dc1090610e41e18dd8890714443e28483099914f60b88a40899b0edc6e344838a7a51da18cc4e109be133216dc767099a186c2794265887210fc6a742238e220f04739871107860edc7708d1d1d4e00a4666873d0d1e2cc4726422180c20cc434a813283e70b246378c02816b01e403d8482801300241be40a39ac602d412180a2826f07cc0328137167e2c3c3389353146a2d3418f8075013626ca0f9c9b303e6088459982d7161d08860f98221156235d45874221894a04da0f9c06512162d1c1fb8b4700ca242c4d98061104e2d320e5c06103961dcc3ba86a70d2e4f8209bcb4916962d1c032890b03a626cc24e806119ba0da409b83b9168a4cbc58f413780ca242c29a81d307ee549c16f8b0e80cb04dc19b81f30446028c4d98b491ac60192102c52f041d028e05181f326ee536c1118137040a088413282db1402262c6f683f51bc50b6e33782db0b7909de1f3896484430cdc4fe82e124590816102833718b227ec5fb8265270e1c543c882e104ca088459b81e927d230da111c1f3026e2ac457880a326ee536c11189a113ea54cc16b8ac08447288418c8ac0840b07540e689fa80cb19b42de82e10e261b34032822283eb07d44ea82c1138902860eb80a083e7172c09b833703e606dc53080a303ae14c4050c34b014107ce2e585d303e6089c29841f585ae0b2c5b441f38ba6089c2e585d303ea07cc10280750b96174c2b382250bf6028c3f481e503ea4b44a989501192e09dc00e45fb90124e0a2b3c137066e09042e585d303d207cc17b8c910452089c2b38c4b2a65159e2b389fa8ba7547c2e5456797ae159c62d45cb968e172c09b89b3039a2d2458782d705b65a822e5c137161e0c6c5a642db8e2e1ddc30f41378ba6172c16d85470b960b6c09b8233083d172e2e585d3169614d45a442db8bf6172c58789e70ba62d2c16f85b9169a235416d45fb8b962c3c2e98b4b15624ddc982820f2aa616e45a6859d1bd5174e6df81368ba30e9401680cc8b9704dc963813712aa22b2192cba314fa317a09bcb33026e0c9403a8df5182e2e142dc8c190b3a0102192c137182e09040518c15170a536c9bb8e8d064a14d42dc8c1905b716748e24137814630545c289e7182619ac2e583e72a821dc43cd813714de536c0eb93f700ae4ddc034806b13262fbc1d28815013230645ff84b7022e1824ae5930b0542207a09bc9e7182a19acaa087730d4e54dc5e4813715c20bc45de413780ca0b6c09b45cb982a028c5c2931d14de01d46fa8c130cd6279c1fa953720e22f2424b95f315c24ddc0328f10813703e408f401f803e026a2ccc01f2b3910a600f84288357007c0d5457f803e236a20dc01f083505f600f817c81d7007c07540a1803e02822bec01f1ce111e600f847882bb007c0ae44d7803e135a2a6c01f1b6113a600f87da89bb007c64d412b803e04aa25cc01f10b9127e00f8a5688e3007c2384405803e13a2004c01f00110a9600f82a48807007c20243a5803e100a1c1c01f07050dae00f836a86a7007c1a94329803e0ca210ac01f042903b600f80ec8367007c0d9414b803e052a06ac01f01a9026600f8098873f09a41fd927e85330a642e843558d66104cad24195897251340ca8c56866b4ddc976887083e310ec0f843338626047a198c1cb27a10cbe71f88fb07f22bf2196c1cd1a45082e10585d31e05082e10b820b1dfd0c96051823129b50b96172962e836f028c0db4179ad6e284c74b40b981f2132418f80b90a9a02fc0bc430780c21a6216ac3192d4a54cc02b83e701a10a3629a87cc84ff036c1498a328427595c5864211876a0f92107c20926ee084413f8219193e084c107427f851a083c1088f25041609fa146c20f0422085c13fcc9f04270d84003420f84220824107821b041a4c14854420f84220824109820f260a3c82109c209260a3dda108c2130412084413f421d8b0e229a108c21d04224242109cf4704123c6c109827f9412327a0c0d129051a060413f91ca8303472c86d919b25da00cc19c801322f60bfc14882d5060e19ec0c08b76860f180c5bb8b0b094a107c2e542d58066277c5de8b77295e4e8c1824013a5da00cc2c4927701ce166416a801303f2341a16ac40f01ce49dc2c4875f25da35540e189a529dd09fe9768033051a466c13f83390b1249dc07389df21b6166459d82450d82429a146d319012225544de427fa2f6466c19c829100662e344ef84a52ab507c621c804083df015c06841bb878607ba08fc1ef023e0f0c828411f83e2) (q (ReplayFast.packedGroup 6 0x304216dc7a3059104960fc812485371adc6558d6485231e840f4870c84fb109494192c884db0ff428d855f1426547a132c8492afa276211bc07503ae174205ac0b1016a022a111c4190b0e1d0a110c52706f213f400e41f1808a0f920f1d20f240e0e347bc41bb83c61a1c6c341b390ae296c4b884bd12ed06a60a08648833f144477e419d880257220ccc4dd0192032c3fa84e8832705b4812400d801a3a7a0c2cc0304d90016002818482c3001414d40e9800a0582070c0050f05034e4258cc0816f034406980a5013d01fe664861703e241fa038c3290a1500ae5388320800b03841e184df09c2064c05b8a9304460014038836101d20f5a002c4e109be064c05b8a9309ca30fc03880e1044600ac628807f07a200140b68d3906aa0e241918d5280ff064c27084df016e2a4c07083c301d201fa002c0e109c2137c2728193187e0f4411183b509c2137c2718c65000a392c5ef8e85070e0e2476e8ecf1986125411b8c6d140e0b4c713419381c20f0c0c984e509be02dc07083fd14fe03a44f980b100e200ac1118029000a165c31881990c560edc05a8c47011633dc34383190e4e33341cc419381c20ffc1d59389016e137c03f80e914ca292203fc07101c2088c1b0802b1c6e06ec1eb807f1c8d03a6038802b02d605c46a740b780e203841e1818880e30014237807101d202dc0028193095a16142db41938786038205bc0e900e203841118361000a02dc31b84e309be119c22a84610c5212b42578b7d0c8a18ec0d181ad0d6620445488c6918020ff418b896918ce33b40038c1a81d3038427284e109be30fc07483fd18d6001427084df12da4cdc2718c6508c24abc5ef84e5187e281c1dc8c6d0b5e297c28540e989c2137c2718c65000a4cdc038802b03264abc74c8ebf24ee03a20c9c4e109be281c2728c3f01ee038400280b7032606740cf809107fa25b4635822104d2308498d807481d337f4666928b081101c60388005035203a4a5e8d9906fd03a626f81a909ca03a45e984e1187e0ebc13280050366024413e85eb13e60a4470a83551c550a4627284df090d09f613281a909be01c427284e1187e0ebc0748bd3093a06ce27284df044627cc07b81b30b8e3a042ef8389005a32fa0d9c4df09ca31140028597032618aca7d40e984ca03a400292bd0366024499741b384ca06a40748c0483530994070800509c2137c1e881a907564cdc73c8bde835300140d483ab266d06a607083d10366099407b81a901c20f441328071075a4b7424980330fc506a6002859709c2064c31584df091610642468645035a12c413e4071836603dc07080050b2e13840c9862b09be11542308265255e01c41e881a90916123432281ad09622f7c13ecc6d29f6281a038c1b3000a1154230826509ca138426f8c3f0afe13ac16d80e1000a115423080f704ca139426f8c43255e2f4c6af8d7707fe01c49788c0c80e3139426f89f3059601c412f8e23168101c60ce807084cb5b5cb6c41b3876a0382074c0e1076a03a41b7800481d3001440b927709c2138c26f845508c251a49578c6481c303a4070871a81d3099407480050f8e119c2c393370742358425481b30f6d038613280e909e600143e3840f0f4e119c27084e301c2160420887050e9e1bbc2dc80050bde1e4c148827d05fe1dfa074c4f301d21ed4111802b0052138426f8171099e1dac34794c30efd03a63da8223085a1c6c38282650f8e00142c394430e1e10ac0748389267a1ef21aac387044509961df87b7000a0d5438d82651ac2111c38243bf86aa1c6c111802b09c2137c28783a10f6a10ec0b683db28ed0e861118005089a35841c383950e0a1c3c3de85e900961204210841a86ab00ac111843508161d2439b876509c2137c6668745077a5b1c3da42238056001411194a506aa1f1c648800509c2137c215846308a21ed4702871a86ab0ecc1aa439989c2137c74e8d3d1c0a3a521aac005294a0d542948d4a86ab00141df84a3006e534474c807f1d9d099600285eb0e0906ce3f781b284470e84015826506aa1ce411143558ece10ac73384e109be3b9216dc63b06a909963e0802b05b6329c1db8e5704ca370216dce630742399c01583991ca6088c39a867905b6318c6b7439980ae02dc1b483990e621ab402584131ada397a209c0570f8213940c9819d09be088c39c8729082634d4099941b07fa27ca209c4310815088e11187c087430f0c3e0402b800a00ac66883a1294a33d2204c58101c214da1d0cd0f074200ac66880052982120467d84610a660e1c68c43a19a1200140158cd10eba33bc66d809119d6004c1db8ce51bae3402015c75d000a139427084090856104c67a802b076e340468784471a12102c3a487290e6e1c841d084f906c5104e1e0875c881300146878413081233ec217838719e910be1b3838f191110262048c89072a324467a44099a1e102468984e309be0d9c67a843b10a61c743a3840b1db23422209c5331a3110261e1875c86473a34646431989ca137c4088413186d0b6e27284e329a901fe03d84e509c25b1403f4223876e333472b407f89c2137cb6340058446120c00283c10eba0eec3a2807f0f7a099603d8ccd2552193a03fc4e109be0d9c1e2842b199a1ed439c87290ece1024267871b02da114c3e3400580fe00143ae87c10446144413287450052) (ReplayFast.packedGroup 6 0x117447a914f0bd6151c00f8087004645442309025004a442422e88f5229e08a403e8102804b008c0489150804745242cb80870856007c79f8023225223d4012914f02de409422d814a82d7007c47a914f2632442414a940100fa43e20a5d319221215dc2cb911b053e05aa011d149010e10ac00f8f3f08be00dc22b9025229a008c0a58a0322120a84097862709420eec89f414b803e021c22f84570b2e0e848a69025032608ba043c08722a2052c812801f19224524894843311ea453c98c910922360a7c79f85771e7a1444012851f037a15020b5d151225214448a6836d0cfa067a0a5c087029632440b74091812240940b5821c8373007c877414b803e453c64888f4810f06e41b0801f21de108c79e401f92aa442400f9025010e00bc0f38c6304dd021e00f80872049007e1038e8d229e007c8a8814b0892117c8a4912912aa44242eb8c63211a051c14b414b840e3a3400f9151229e32449bb82312212175c8948c63211a00b413d949721f2051c8a4401f88c201d400f939d162e12746cc85e90295081e016820700dd0a5e13d90f8840f52f4025937708be081a03ed1091d1a3cf414791290a3e3a34a67854125923cfc8a885d52292009428884330aee01f42d4829f223501f603e9128851f552c79e87d304fb147caa6427b810e4094073827b08564cf213dd129010e4094073802f221209ec4a2828f229245342bb840924e21e7439187cf1f9109ee2978bb0810f021c9bb426f81ae4232117c21d22a203dc8a6911b03120a8a10ec21d229208bc8a6843101ee446c0c4826f08ba001a137c99b148a0a5c87c422f8bde4c0a0dccc91225105ae7e4816b223505be89491491d1a3cfc8a885112cc217542fb88212211040e06b908d045243748a78f3f057e03dc648838f226a452c22e833d0741035e87c8293057e036c10481e9055205bc11c8f3f004604bc06b869d0df6040c175842b0baa3244b30416f846a453c29782bf03d208e487c816f22a235f434f85ff069e44a20b7d14b0a5e0afc0f48239037205bc87c82a90526524c22c9129070e44d41378b68837308d4215914b292644a421a91491ada4e020b7d0f9044e423411a914f0462442407b816f037259a4a49914a837308c48848235229e089c84690f902de4534154829301ee06e40ef8b7516de13240c48a3e8373423488490f90552036c14985b30b4e15cc2c3914b16ea09ec8a494930dda1d3489486a10986337a0b7c0f722a20af40dc4087846244240438231221209f48a54087846a08c4043816f053a446a0b7d14d01ee12940c4911b02de050452794df045d021e07b8d55010d09f607b8235046209f404385890b6909f61d88235229e452c1a791290a1e089c84685d504624544150869f087e43e4205914d04fa45244af885b0f3909f6221827c881710fc27d84098c36446a1a7c02f169e4fbca68834f229245348a885770542321c3ce86a10a863f22200c13f07c50f6e292855e872f0e5c84b83f70e810e5e1fc83f51266253416588ca84cb276442483f504c90cee03a8df501e502863f980c9067602821b5c63d0c8a19345cc836a87170a7c14e804084770d2ca35416983ea0f6c0b482c51791082e20f83cd10e6176a05ec847240901b6036820b0476467a036c0bd1eb20f04036910d1fae432c8cf9377076e00a411391af2132345498980b480db0f041e183b7233e3f5c8df91af005201b4204910d219639ac2a5862480db02f40368f58841746cc10592ba847708ec9d191b3017a3d640189287013e022488691b3041647042b283bb078a02ac2258407237d08ee8d9820b238202f47ac838b196246a2105c0bd1d1a3d6205ec23b2366082c7eb823b236602f41cb91c10042015c2008229213244347eb90cb0776102ca5d423b872e47047eb802100ae443411d90cb14264264a5d83b708171a1cb2c91ae872f0e5c1e092c2881305c48c84397872e46ca200d3051eb2467c1c483952352589c8e043db87b627f412f89e687df265c1f743db80ca3a0a1e8c60d1771064e0c98fc883c7078cacf43bfab6601d408f43af923a2e345868d2f17150e868129109229e3cfc8a8850d22910e4e1438e1d05150e4683991b524823e34926850d249d0d76563838281af1b0c06b8cf92851082e1c9919e8377267c4ca89a30e3e26620b6c31d06b9009e013816d037503ce80e83a1207203cc7838395208e284c7d180f31e0e0e4481f83b7207a01ec32786870d861b3c10543a187220f0481f43919f460e4481c83e707420efc80e43a187423c1c1c8879920710e861c89039077640f480e807b0c9e1a1c36186cf075e411c02b8a1304174024105803b074240421d7c3e7075d0e461c883931e0d03ce80e83d107b603cc81f43d7a6fe2e52079d03901e60f5c7d183b7207a01ec1e1850f02ca2902079c3c3208a40e4215842d1146410481b81891ac203cc1e6814087b740e41c8c39107af3a3482343d187821e641dfc3bf1e0e29e41e883bf1e0e411c81f838b196240ea1e8c3bf1e0e411c81f856501624ddc1dd903d2022089c80482451b4e1b921dfd047075f0e5c81f43a1a9e60914ab543998b4601021c6d377137908361fa95888417082c783820d20110e163388349041228221aad52907fd078e0f1839307090c8e94181fb10cd0c6615f81e5044e200a17fcb8305be))))) (q (q (q (ReplayFast.packedGroup 6 0x82c0dc408185020b62038ca4d0bce14fc03880811d1a09b40684081949a179c29f85e100e2153c2f5834f094a14bc1148943039209940364009878e02040d381af07b2002424087d683c32c144d381e115e60bd4568811b158a0b1430c8afc85eb2c140f08af3158a269c07e840b11fa2bf417a86610ef61c64a1b8ae5077e0c7c5128ba919b2519a1dfc9a7160a2b140f08af305ea1dec38c943715ca13142ad83bf1752071a198c5a30c120c54a0a41e1934e2bf4582833103c2103a198c9a7144a0cc40f081c715ca2bf4582840b158a0c6c197953a86632b140ec83310fbe2b6a198c1e1038e2c142ce8afd081623f40e98609062a503425d83e915f507865828afd08262b941988a2509b20fa40ec93f524e649bc57d8ac517522b6c0f084bb15a20c548bb433188262b945828afd081623f40af84c908224e943b8877525b21a5c20c8ac50d622b6c9dd8ab7134e188c04a86d3023e2bec99a84d30f020cc220ccb05063e2b12209cafd160a198420588fd03a62b1418d84130ef21c5c3bb945a88272b1416b89a68823102c197440f838e5a3c562440b88162b9420f840b01b22b92205c40f15e6102c562440f95fa269c2078ac52b9e2c12207c2d71589102e4d38afd0cde0b5c9bb82d517562892180c5c30b2906760ce88dc80170fcc74b800b27023aec18083f3295e3a5c95b950508e6248c2e4802f18c61fda1b5c02f18c6093a005c40b07e63a5c4ab800b25810c06207863d27020c04a828e9718c60d1c10581a506d5103e1808348833b06748dd4409a4c62cbc12e894087e73a5c08184092d52318c9bb93a300d615b43fc888107e6050404488c929ed102e9bb8e96881315b4a828e970936318c20f88428603255474b425784ae0fdc1fc8a0c84af23341fa88ca829732c4a88403580de00d41ff412b8fea14ec09540fb84ae345c07c8d1e819b21a48c840a5883e39940528ab715ca269c1f3836915fa19bcaa0876f0e7e4ecc1fe8aea814b399405283e706d22b8c335814b2a821dbc39f83fd15bd0296732830106d239940a581cd26ee0f9caa9825f01f62b2c94180a51566209408e8ba50b760aec0d280cc81f7097c1b48e6502964ddc6a48aa90236209430f82e900da1dcc07b87550f4a4eac6738ab3038e125443880fa86030da420f955307ce052c18081cd156a154c56195208603073430f858d27d60c0495f8773038e0b2c319875515521e8c941811708fe2aca0a5c3e7132a095c4ce855327ae1e5439783fd02950fce1858d2708f50fb64f68a7701f22e321f2c55310710ee616288cc8763066c95643a1973e29145d08ba70c0e19842534335866a131a1c7c7f90c010db64c0813686d759ac9bb42db85b6300a1a7c5ed14990b66a57801e83c3078407542cd859a22d416082d917d9050e5f082cb141504b618f81428017002c0964335871626e2175c0d910550b960e682e4859f19b42de414f9732053c2c8830482b700cc4ef412582b61842016d37712aa4f4ca0d8049263652f4230804b12ae4adc0168945059e3a3412782eb024a18841a7883d10120cd41258d42869f4c44afd8d2b295e2fa47c58063062a542c34d43358936218c404865685d70e4c1b58ec6859f117c1b3428f8a0e083a0d9c1b307f2101a13bc3e712b605561d581550f920fb41b283c6838f2bfc1678b07144e071c56e8b03051e23fc13b82cf144e2c1c0e38bad15b90a3e77380c6838f0b3c0e382cf1d220bac55c816b11fe0a3c58142eb859e4eec0e342cf866a2b9c167834f05d649fa19ac34f059e007c402931a859f0db419a8b5d018e2c1c9dd8add26a618fc1a78cd315ea0b3cb05436d96062b9c75a825f15724ddc29842eb85d62b9a1a7c3f516050bae37f8b06838f2c0c5138ae7160e2bfc4d48e91063a071c175862f13f10bae5838ae7144e198c74886831b410af695e8320854724cc1fa8934852f0fdc613428fa5fa4bca146c3ff12b6007a0efca7103bd09eeb13957284df125403a423f81be1eba117cc5904d2304a10ec13f1edd081e0b1854d2619080626d83c683e3141442a41d780ea075c1d241e790120f74027402380460ffa0e5d5310f4506f62e487f68373126c036419f87ce21e4018888683270fdc0e5945a82df0ca42db416b81b2107a061c4070c1626340d983b9018621b20a5c9952766267a06cc80501b1040e27f937681b34f744a940b787ce02da06bc3f505190246aa9820107c5021e988806c80fb101c29a860a80631e6401883c1077602449bb83e1078a32444aa80d72926117c22280871012023403e40d7908e206c03785092cee03bcb0180d88123013c1e090d307823f7c1dd91e100f6007c1e291eb0f3247b4018854b12aa318c8c690a10d7a091411f86810da2128436291e72592338c8b9408787760f046888cb107b901f621b83f2809f027c4ad403f8fe651aa01ac04b03e100961ff83ad07c9008e409803e803f452c01a8d210122008c01a80250886007ca4490dd0886510c282954d293e013c2be403580462d3c03e4025804a00d403ed025010e007c47a914f045208cc846910900fa035a01ac035003e348489480230892453498c8a130a6644248469151087205ac147807d21f20aa45b44091803e3cf201ac1b9006a2514011408780462d3c00f88f50bea453a012cb4f0047007c043802322a2) (ReplayFast.packedGroup 6 0x25c09b939b1725045608a870d026e07a42a982610f4104ce6ce833713ce02440c680a3026204b403a80b301f24ec41fd866b1436362402f92d30a0204dc9cd81d8816704b425283fb0cd60cdc4f393b10ee61dc43ba86a725b21a5c059827315822bb408e813302e602ec0a441738bc62bda059c197033604cc02f80b3158205cc0ba8313096e12f456b881915dd052624b9026826301d419b89e7025a2a245d080f9026203cc6ba82c515e22f5c08a813714a2154c1488ba115120cdc4f380f90db61a9c626811d0839028e6ce8075031a0cdc4f38091025a028c5448ba101f204c40798d75058a2bc45eb9283022a07a409b8a5100c20fe46a2413181f20bcc0a48af08147063419b89e71b3a04b43358131148a129451080a3032504c66ce8075031a0cdc4f38091025a12940bd8137277604c40e2814915ed04c6098809b062e2de20bdc33713ce01d425283fb0cd605ec9d2809b25a62b020bdc075066e279c0e28ba715ee017c6ba81eb02f603ca098c3fb0cd613249d287730ee21a9c3cd821d28e62de45e180f9058a046c09880f305e62b5a10ed3a50ede1c0417792bd04e2518c1838b78831b36744b38075108a063408f41d9986608b45c941939aea064a0e2ca8d01f22e9a0c6c8e1063e24820a4c0a3029105ee17782f3125e2b34133814980be173a096c12d02f607841c2818c825b05ec0f0812d182a05244fe417b831a05ec2528c1482f707140bd418d83b20c942dc807514c601020bdc17b18be087438986a713fa04b44b181d914c651220bdcc6103b22a2c0c687130d4e27f4096896300c209541788ba317b2046c0bd425583b206ea10ec66903b22a2cb1a8ba283b327f45d1812d03b230544b18c610cc650dc38b877728b631620eccc5903b2318410e812d12c6198498d8d9d13fa127415f8061130e519cae68c4f01ee2f649579357174616e43dd8556845b35d4aab421d98b204b41fb896283ff074c1fb95410762207a0ddc07514c603ca096c16b18c207fc0dd8c53182a27f45d1831b286e1c5c35a812d1516585461c93b718b107fe60a81c593fa0b5c5d141bb974613545458c1513fa0b5c62c866f05a905264b182e104c6169462c40a3870a028a082ce65001501f6056818301520422003c1f727d1000e0038c91020a001c00183bb03760ea422e83c5294a2824038807d100a335c13a818902420be40ce801e8243256c13b85ad015606cc89041058006001c03e82f7006e335c1dd89510fb1030e0a08030800701f40dd800280fb2824179821d093a01f422f800680fb001c0dd8a0900fa0a044ad82f3043a127424d895505da201415f83c5088a0eec1b2818915f209dc0d9837506e6030450287bf0546095c04886a90ee613c409088d080fb08740dd840d000e34840c48a0905e612741b283bb088a117417681050936255440282bf0caa1ff417c89e105f601f447388eb116e23b446c81cf127901f600f80c1018601f40a4410594120bcc063821d093a126c4aa82ed100a06ec15f801f000e1034690844507760d9409a8189038a030408280c3045a323c1bc881c838b249448c892711ae16fc43741bb900a4f74504405d9456292c46b805d1491041605d8f851f120414788406588ea01fc032409b863e026a048c1c5058e2e5a026c1ff009a02420bfc00702fe09540dd827b041e3a34ab9427b82fe09540dd80df295109560bf93770376095406f926c84ab28ec62441bbac4e0d7c107417f876e0894003825502fe0ff4086889906be4fa20bfc3e707fe4ddca98817f014a49b20bfc1e10a5e589cb1b80df146e4e0c3d181bb104a05fc3ab4255a6ee09ecb49422583160876003818b01b20bcc98240d98316036410e4221acc65944384421d8316001c10e818b07760f041e2935307d2062431f94a50f0e49bc946895b2472491c92591e912aa48fc30d8ea90c7108760c58007260a062c119821d0316036412a895b04aa062c40289552d12062c0038037192208944aa82ed04120f1440280d9066e0b4c289935904420df475490eb215a00e445942218a4e141411084fd17fa0a2c17c89e11d52235a169c50b06fe38cc1bd42558316001c1dd880501560f84285808d251a59049658c90843b062c00383c5100a0364146801f192205540d9915a831708741a383490c7e069c0d282d9031636cc2a2834f08020d7c1078255196607840e3838d11e64a84169806c86bf554c93e8bb9097e4aba16cc3cd043a0d7c16c438d8a8e078460581c686bf36cc2828347069206940d3863d092206e417a852b05760b0a17ac7f1027e34c216cc18b05b2107c146895b079a107c2a382f526b2302216cc16b07fd062e10e82d906be0ffc2a2937703165954936435f85b208742a2838c85b308741dd83c1078a259498d850b12b60a342a2834f26ee0b6460482f58cf62d7216cc587294a207435c8b26843b0bd410e8235069218ec1a381a3083e4c6c10e82d907760f041e28cb109660d7c4ad924900fa491a16cc41f043a0b640f2806f0096002a16cc21d069218fc20f83b7005e00d210ec2f505b20d2431f867b068e06940d3841f043a08e44de813f0a560c841eb8e6e843b594410e42d9878203441dd82f5068e19640d2828d071e15041148a8f19660b621c7c2392d6e5a2217ac34f00e20bd21a7c671071d0bd6338807685b3)) (q (ReplayFast.packedGroup 6 0x344b0f896521b6472c20f822704120ce4853951f008609144d891ff161a4d0c1628b1c801b00fc4aa8799001a218c40480a31922318c9f78d21006e4ddc00883bb031200c41e689db0282079c43f8a3d003d00366318955006e02cc00680c307761af498840c3814634849f781890062318ca92803f12aa00dc1dd8097086e342a006c0a31a424fbc0c480310166318c4aa961f27460eec0a08cb3082e4c4407781650cfe028c6908955007e0032059c955083e255405180370692206c31e814a814725540368799007e17fc05180b3013e36aca8983f505a102ce01b881b0146318c4aa806d0f3200fc2ff818b1966223a051c79912aa01b401f85ff1812492c063829f0061025e0a08055147900fe01b9287014600fc63184512926255401b80970b66160c40d848f0371028e01f8c6308c611a4a4985af0f322554986803710361e8c0c48c0f0185028606a89d8807f2554234937718c64c6ca49841f094a0d1c1a48cb126b2069c31e863f12860f8c051801f041601b2006d1b901e63f541e283bb236a46b421e8027236254940364005a6ee23549bb806900d603240658005074a101408483b702990016002803f01663a3443193770192032c19a887f01da03aa002c005139a4ddc05994591382032401f8e8d1012094c4d6825f07ce22949f589ca800b4ddc0599459114a043c09180c9007e3a3440482530bfe01a403580cb07ce015c09480a102b2137408b8143279213d44ec87730eee1a9c095817b16ee2c345b28609000a1704155874b069a125432a87e314860ed4006417b85962d8c584831104be49fa0a1cb8b0b1e050a094c7cb171619b45db40a1a6ee02cca2c88a5021e048c064803f1d1a202412983e700ae028426e834b028204a408d8b6f16ea24ec5b640a18166043c09180c9007e3a3440482530bfe4ddca2c83e700ae045c0508128828721249de413d927604f2095cb75065a2e42094c8a5028204f470d893b279204965ba82cb1721048e064803f1d1a218c2ff937700d6032c1f387f5061204ac0a192c9092a0e7464881d726ae04941da84e70741043e05980eda6ee01ac63183b70ed902ce0658103068e040c1fe803f26ee0f9c0768123025219bc0ea817b2a264c445de810f0882126c059825f0d7e49fa0bdc0ed02520754091937702060ff41f3806d2a6602841ea80a70de605ea094c123020600fc7468a0d1396283c1688535238a1674508412381da040c1fe8057039a35ec03681b9021e048c094832d0d4e1c4c0c696a105ca31d20c6d377014232e2094cbe316de2f9429a882917cd048e1fe810301da35ec0dc810f00da4ddc1f380570cde54ccacb80a1036103b608183fd07ce03b45c68c2d13da309ca8985150372043c5e640ed82060ff49bb80ed177a043c0dc82d1088219ac2a98123039e0bfc3e88c1f05be2e1a091c9ef13ca0f3c4f4410f95964ddc034932f257a04a42fc819881db040c06583e7262201b424e80ed138227ac4f789d30a6a16fc0c7953d13ba1f7c75240ed82064c440dc806d26ee3a34035820900ae063408b8655090a048cabc83b32bf630a45e58535021e0dac07690cc831b4c449bb810300d201ac06480cb07ce015c26e8471069603cc0c6866b2b2e5a6a0c6ca7501f22e2a0bdca15142e1d844fb4143a6ee032406587f50a761cb208ec1cf1bf227ba076c0b10086091442091aa8167272c4e389ad0fa2270a01fc0ed076e4ddc034806b07fa02cc2db92c50b0a00fc2f484970caa135a01fc0ed016616dc2e1858526ee01ac03483c3076e3a340018d9911360ff41bf803f02f651641e080c90196088c095814281670ff407683b726ee01a403580c9019616bc05980ed26ee516406480cb076e3a3400183c3007e10140bd8a99078201a40358c8f08da0474329814382820ac46958849022a20dc25e84c9028503b61db9377078201a403580c9019616e49ac85b30786161c1fe803f06fe1014b27849b0caa2212059c44701da10a4396880d016653c20bdc3b726ee000c03585c912a216c42c48198823b0ff49bb80690192032c1bf84b90167149c1fe94e7035a4ddc1a5804b00d6056408e85050fea184c064852b0196354400182bb01660d1c9ac8141054a464445e8114823b136c2268459091d03f6215803302222dcc071806301fa05ec4a4811d031a18644b5418d857e31bc491417b81fa10ac0318033137638b45b9883d098225ac6fd94b51246320a07ec1c90856018c5f4865d00662dcc07e859b2bf252d44a492bd2c6237ea0bac409165615442048bf482e703f41cc41499b1e35d44d082d715c104ce00183cc826309dc0d9412f803e1ae47c54115822a290c4c182cb147d045608a89890582261208ac2d7058a294a074c09500e205fa04bcd55012d03561fa8848816700cc06a40a392ba247c18183ef01f20b7c07940978b4e4c4204ac071111102467b8812f20b9009e06e8026803704b40488c1312c208bc04b8137174202541fc866d003627ea04bc961012208bc9cd828c8123063419b89e71b3a024409680a30262025c5228a85023a4ec43b986a701d202cc51040e980be24e2059d3b10ede4b7c522866b066e279c08a8b8f14a9025e19b89e7031a01846ce833713ce02440c680a3026204b403a80b301f22e749d8876f25be04cc08a877d065604741fd80e9012a) (q (ReplayFast.packedGroup 6 0x6a01bc037001200140688c6327d2027a01bc0052c3e03440818c63048e00341f99343006e05ac004804f07ea15944248005048e02c443e819f1fb6426c8d182451cda1a1c34486cf0dc208f4135830d06221522027c0052c3e03444b2810318c6091c00683f3268605ac004806900d64e8c4ec819f009e51ac0a083a310fe194ca6f860529de03cc0b2840707da292c19f8aa2809f00140688103001a587c631824707e64d0c0b589d90012067c9d183bd009e001458b80ab08f60502042c00d001501d606294ac80b30c640dc4037800a08244b24011aa861dc43cd87730f4a0b7c18a86dc801300140f7800501a20014004800d006d00260b58065000a3a341b0800b06d201949bb8231000a007c035881b18c600443d18e8d001201644ec8e6502d2022475288490e5600140b488491d4a04544ec850f041a1dcc3aa80751f663f7c7fa8fbb03620ce424a824527562cd203ac005016200a41b187250d1e52ec05a90d3077a05c48764059800a02c402c4011800a00249bb8c63046201ac40d8e8d06c202c40089343262201667ea91b70052143c1b187250d1e52ec8644011800a002a004d377000a01ac40d8e8d06c200246ea800b18c64ddc1189343010d00260028e8d06c2002c2159377046200149d1806b103601a47468361014a00247328ed50b26148cb0a8201291e12d2004c0051d1a4ddc035806910364e8c118842b014a0da463187a306c2030c43184970902004400481d700b100461b080051d1a0d5c00f9377046215bc4ec8561109201ac631801108564e8c40d84b72b0e1dbc39f8075014e585404240a786c2001465d94f70716029c0a9821280eb12dc424800500ea242411b91690b3213540498549114a04f4ab783391705030e2f4816e814b17fc0f88fa110aa53c4a43822b192e161c1a8408586b6136a03ac03329de039c0be4065800a034200ecf33070655ca002c003083e029400280c32a0254c40f2807504da4e0c50e807100ca0f041db8083010a147429f851f078659fc73f887b0039021603a826d014a4e0c50e8003000a54c43e980c32a0201c403283c107ce150423d8141019617c41c18495080618141fe8341024e021444688ab0552212408a8295264e2dd2065c3c31cfd029603a8003000a151c06f82eb014a072c16440a580ea0bac06f962707820014001854704da4e0c62485f1012a53a40e58d1f25da1c0c19a407580ca000c1e080052a62032c03a816b18060b240f982db014a030ca778507113a03ec9c181fd1b0901d60658003078200140a2828f00e9032e002800302d6079406182392a0254c403283c107ce0ff41db96b7010605140629311064e029400b8141067259c40d881b7058a203a062c0030d21030e0618064814b5a4c4328f3280eb000c1e080050149019600280eb00ca032ca8083c3092e14cc13693830a5e000cb5483c128d601d47528a1d018a4a0c08f80ed06da298c2a9826481d7032c00180ef01d618ec0b7886281df01940658003000a20246cc92c507fa157ca988e6502ed03ae075938301dd0296052814481df019424b800301965aa400292ed2a0221c41858141136a047c16480ec81d7019406582a52706125c001800504720794a80830b01d60ff440540eb892e4b7400180cb2d520f0400294ad0be6005c1e181890189019600180cb2d520f0400280eb01de4e0c03285ff04725404962836f060a0f0c11d8e6f03510196001800501d6032c07783b72a0201c429782072d520f041f383c3096608ec0ca80751d4a0314032807f025a1aec2a9951b279903be001826d1f4103b600180cb2d520f9c75281bb06760db412f8e0a81d7032c06ac3c102fd032e001849d00da032c06c8c028197000c24e806d01b24c445de85b90006127403683c1000a0f9ca89824105a2110406581cf03aa27c44f783c30c81032e2a993eb262a55f412f80c70a5e30c42d18f9881933ef42b540838b16020a061c005175502ee29a8539038d024603081fe804300dc690802123d1019e11c92ec8043008423280670c36491a010c465294a47bc92787871ff60eec922923b001a3e4401084ef21e1019e23294a529121e1c21583bb00ce47bc9278ffb248a48ec0b884a109a21d8c393928921e1019e1dd948908561e1c00191e900da491c7fa923f24720a7c0b884a109a21d8c3b487270f3a0e9c27c85aa8087014c1ac837f075a224a01fc03f042e08647c7403f9eae086c8db403b8d72023a01bc03f00763a347b88037003e000c8cd96511fd2472c09980bb0672019c48e403b8076399401f403b8076483401b801f0006466c8e58043295e019e14f829d241e060482e40438006466c01b801f068e12941a481a50bb618f415c815b1aaa41746be920e8077483401f8037003e4c1caa9810d1ee2429c10783370a2e00ec7f490db017622ca01fc00b0006010c01f8037003e04342a380df26364ddc1c2870d043e4bdc7b88d97118a23cc330953716d5010e0058235001647fc7b882090006466c00f8a13214e3fa486d91cb01760ce4021403f800600dc00f919b007e3fa40338f71042e02ec8cd92ed012222e2033d377007f466c12191ff0412002c1148235214e2ef47b8803b297e1b2c36386850dc600dc00f8fe925ce02ec01f8066816736d447b403f84d60b2c16b8918806f02c400f80032336) (ReplayFast.packedGroup 6 0x1e4042c809004501e611a83870096440c89995c7222a0a7c30d812513a1019601b8009005e01bc022804b04220ffa02ac3870052002475d805500b3440c89985d7018e0a7c88a4057806e00a4004802f00de012c0398235078252a202ac03700123aec0398029005e01bc025804712ae4adc14680230c9a579c02c40518ab2361201bc009005e01bc0258073046a0212014c02f001201bc0258073046a02140048c6311ca002475d802f00e608d495b8c63005200dc0de834f124601b201bc00900e60234631802f00de255c75d82350052012c011816700a2176a014c00907fe00bc037804b008e01cc11a8c63005200c409a852d0a1616142c382a52b8900c63f8808d0b0e16bc0bb4029805200240398235006256a40464031801200bc037804b00e608d463181350dee14b424d849d1602142a014c3e700123aec017806f008e318c4b587cb00524a0c3d1849a805300247c580571246565ca5a4027833a2cfc0ba80ff0665005e004941a800b00dc00283c11eb900160018ef10052003c009850f1ea2009c2158055000a175c7b6846108b200c4223811f26761c947b280dd0d46040416f8a2e800b3ce4032800f137e01540138361006e00140f0801703ca08e41db8e6510ca0cf4295805317d209241e1931b0c163da2032c02708563bc4014800f0026143c01b83b71e4e3d8403c854b28ee1c7439286cf29ad009e0138055801e0d84905402780aa3d4401380651eda4a7400780130a1e3da47a8802700ca3db408f933b04fe0dbc7a540659ed2003c009850f1de2175c21c87cf0e421e2c33a8f4b1cba047c99d82a1148901561e180368063003c009850f28ee3bc2013c055023e39747a5806500663d444a281111eca038c0138f6d10a22e54454803080cb015408f803300ca3db421984391eca113c7b4406580aa047c01b846f1eca10b41e18f6880ab003c1b08065086a01547b2406582be3d4400780130a1e01947b6836f1e96036c1498a2e80cb00dc07b8abd1ea2003c009800507ce175c15080c7174222a40188b85029217243458b3f24fd01566b68016804f003c00985d70a1e0d842198579028e11dc4418f1e801f00dc0028065045208cc78f8f391ea2009c7b380951eda5944b318f5f011e047c052809f05523d2c1458289001e01542ed409f9ea20a8479c8f1f041200dc002813b013e1b247a586eb29a5029611982291115027eaad82891232079402a82611611023e0138f672ca23d7c0329663012a3db41198f5104523c7c1048d211eba3bc4047813b0d961c8c3e78ead1ed1023e15382a924f63d2a013cf6700ca3ce409982331ea208a401b8005012a17947b6802701164fa4a5782951e96039c019930f0222248c26c89aa811700141ff40278266001408f82a1004d0196976811f006e00142a3813300ca02542fb8f6d1ea20a847628f3880cb4c142a2851f0c9100de0018f51011601947a58f631e72284c01b8f2710d6169c78f8015048a0aa442f8e65120901967b1808f00ca004c2b28f3880cb023c03280331ec64bb4a008f1f1e7201c401b8f2718e221ac12283f51221023e032808f013e4c647a880d110d6249c1dc893502b6253c16b88cc813f0194a9182b71925023e976806580ca022e7b18f39006e0054a9140659ec6019479c808b006e0052045c0031ea2047c7b682a11e7200dc5098f2710d6217c78f82451cca240a032c003012a01c40668f3912ca0894047403183ea279c5e482c5170900360328009801200dc7468103001a2b640028103001a3a340058c63000a587c004803126860282006c005001900c60ed80b68027004c0019194804f0ffc9f494ae802747dc009811f0062474c04580a507860edc8fd8fe50c6a062421d83ff013e022c05283ff0026047c01891d3078647ec21d8fe5076e479415f83cd06920d1c013849b0c7e069c8f984810801027e8f2808b07ce029404f80ab033a009c9f48899067a47ca055d0f324fe29dc053c56b26d2083204fca7511ce2a6c0e882690191004e976809f1ed60afc0458239014e3f94891808b0782474c1db91e500f6193c347872507121f3c8ee91fd1772004c15e40a7878647ea04fc0a5005a47da045c08b23da029400a408b9fca029c8f2912323da474c01480bf00f6022c343872721ae52e41e5809f23b9029e89191ed014a0ef47f291fb017e435cad7952300164ddc01682271cca062446086152149029601b9122806300c41e091ed01a2005204fc7270d9e1b94a5c824507925adc8524099806631c4a57408987820032035c6e900cf48741ca920280a34adc6834043977214ac1e8832107ae123a00ac0030776010c64883c506ca0f9c035895b0cb204c41f083c902aa0774033801500a20ddc1ba805302ba32cc17e81190b5a248c8c9406787ce000c1dd895b0cb2010c0ee800d19220f1409880c107c20d94033928d02a219343f88655082a123c04c849502ae0c3c8c99121011a0b8a033c0030776010c64883c506ca0f9c035895b0cb204c4054881300ce048428540678a0a15ec9d08067061e4c448c9406b87ce256c32c81310e12199c9a88015274215ec18783972325019e00a87d50701010e64883c507760f9c001895b06ca01f403583df0c7e15640c4845f08a6041c05e870700860884033406b80fa4a32034c20f04720cba027c12d07ea)))) (q (q (ReplayFast.packedGroup 6 0x4aba026ce65003a000c04794ad005a00d4055865f0a5e02fc2a98225006e03b42b487970e3201bc1658150805b002411c401d805a03e403c801d0006284c0f2867b177a4e6c73288491542038c02f401d805a01e4026801d0a520412026c003079a00b407c800300f22ef4047806f006e0b2c02680150012312a026c02d01f2000c03c8bbd011e01bc01b82cb00be12540428035009a46e42d180cc80bf000c05a805b00b202f404595b4805b00b40b380ab092a031c2a980bf00b60162016c0b9012a14bc01a80ab0006021405083e707860f042b590210f1e1e5c016805f03561c6401b814b007a35cc30d93868143125c05c8003003e00545098009079a307494180a0818f01bc09980370296031c29780b9803a02e4065c015003d031e055922505ae033205cc01d015f002486e407980060f3407640598aba02bc0b5404d8096022c01a8003010a0164026805fa63609bc24b4059819a05cc037401d8096022c00188610ce20074026d39b01d90076001804b1012218c1e083b7078600d4026808520421e3c016801d0bb2120426580e5008d0136025800310c219c401b8863076e022c01a83e7015612540a58563017e0f94093831d1732011a025c00301160f0c1e080e900120f349cd80ed2d263ccc2f483d3065200d406685b708c201bc0c4809b008d00e6001800480230c2c1e18930800b0014008825904c20782008c01101f2151a008c0f9023e00e4008804b018e4c6c09880c9017204e2025c039000a096c026931b0156012c05c80da809b347c16e820f2aa64c1463181448073048402c4011866e0432002c011000a2d5c05f400581f2047c008803904ce26dc02f800501e22c941f383f109322d0c0268204800b0044090812526ee00e40088267136e017c00280f9023e0b9c0e9810d2d1e167418a83eb165e4c6c9a993f524d212dc15984f1040a4d0201cc0f9023e004401c807905ce04d4092859d01ad02e6b47812480232ad408d8125019607841fd8139017203e40e395430ee21e6c3b987a505be04d42ce80112a8a0524316861d27e902e650c80b90269046e08d8aad01962ad407c81c728ba1dec38c847d154d046e5748abb04ba016207cc175021a19c41a48175021a0e1409c82ef02ba046c15f812502fa03e40f082e9026105f60ba810d070a07846ce8a1904c203220bdd377260a49b20bbc08b001505d60ba9305004d05d6067823e82a74d8c04f40a5852e0292006c00d0201048e0a9812324c9009e9cd808b020900360068026802b003400a4099801a0262027c00d009d01a60068068816700340594171801a080a07ec00d01f905be0068174812f003404b412f801a04ba01dc00d007505ae006840080bb003402e401b801a006a0b4c00d05e902060068080805b00340164167801a0a32012c00d004903d600680f482cb00341d7415f801a223a09fc00d027d03c600680f082bb0034479415b801a06720acc00d04f1055e0068a2c82ab00349024153801a278a0a8c00d068505360068922829700340e44149801a213a0a3c00d0bb5050e0068280827b00342394063801a018a09dc00d123504e60068d96826b003410f4131801a4bda095c00d065d04a60068e24824f00346784125801a2312091c00d1a7d04860068916823f00345ae4119801a23e208bc00d12510456006883a8223003475a410f801a3b12086c00d0219042600694b48207003459f4101801a52ba07fc00d2b5903ee006893681e700344a440ef801a3e2a076c00d12d503ae0068be881c700344ad40dd801a231a06dc00d11990346006892a819b003449240cb801a23ba064c00d11a5031e00688f68187003449f40c1801a243a05fc00d122102f60068958816f00344ba40b5801a25a2058c00d128d02ae0068972814b00344a7409f801a23ea047c00d12650216006896080f3003445d4073801a2452037c00d1195019600688ce80b300344804055801a25f2028c00d1259012e00688e8808f00344734045801a25e201cc00d122500de006894c806b00344bb402f801a25ba014c00d12d9008e006894a8013022401180370052002475d802f00de012c0238073046a318ca548039088e0a34442849b00a216bc1258e8f006900e60048073046a00a4017806f009652a402381770012008c4ab8587084e00dc0148009005e0a343f883ab0069008e022802f001201bc025802900e608d402a913b18c6424428c916500ae00e4146849b093a0f2423b83710cee1c740119131256a0164815845b22c1008e0228057006e0024017806f0096255c032802280b31f3c7e74045805e0024037804b00e608d401b8ebb008a202409f405580123aec039823500aa2024004802f00de012c01b8045027d0156017800900de012c01b8045027e00bc004806f00963aec0148055220a44f402b804718c6193415d8059262101960148009005e01bc0258047051a579c24d40598c7e1934017800900de012c75d8029220a00dc0238355027235f4811405580ae00a4004802f00de012c0238055051a019424d95e700aa01940048ebb070e00dc014802f00de012c4ab802300b101960048ebb00520a3402b8037005e01bc0258073046a255cad480850ce20684032803511c64c3c1d5847880ab00dc01480091d7600bc037804b00e608d44ab92b718c601540de880900ca) (ReplayFast.packedGroup 6 0xf9c1e183c10026003c00c802d067a2194015878f025a397409b801b031243cc9f54019801a059c00783d300260edc1f3939b00060f340f283c9000e14bc2f88801142608541a9876d00021f840b289d711e227649ba801d0689003e009800d07820f0c0b3939b0006002400c852f007a35cca74801d1b7a003a00ec61b053e2eec5df8b191a5e034200cc0091e65004e00683c1000600240038095005a0ab4799400d80060f340068013000e2004038852f000600640f28a13003a0084690845b013231c403180ef0046053c08389a502de0a1c08483150aa9008e0048003012e17740a6888c80430794b0580970042018c07781010136056a010c14b000601645de825101c6022c2a782652319007624b800680330034009800710021254a3a801900b200240f2808b250e05e41274019800e1254009807100c603bc081810101fa05ca006c013000e200400c8133003a00342408ee31cca03b4031859302b61ec4357816e801b191c02d9681293a1f249c894df0226003200ec013003204cc2a7800704fa0da40018a131cca1e8c076806302121f2c195801d01e617049d587530eaa1dbc070945b0c0e0304011825f005d00760848101092a03bc0a68c830205006600183cd0032000c00980070be2200410a81df0a7e0e0c3ff835d06d2399400380130a5e03b4031816f02121f2c00e84ed0eb61dc43cd88df062a040200ec0ed00c61f2c2628103029603bc24a839b01e60404030831528f2045a00cc0130a7e001c1c187ff06ba038c50993e901da018c0b783f507ee029401784bb0eb5004e0038003005a004c1f380150016219415686f7003a0062009c003005a001c0108647101214942cb82ad0a160ea42c48c9100260f6c01280ed00c6040c0808cd30b8a05bc417815a804b001c0019453034a00c2010c003079a000c0168007004221940128863004e07dc009850b011234841e2844507820d9418087ed050a21dc0c48140804f00840038003005a21940128063004e022c00580891a420f1422281c10722186c43b402780c603b40b581af034e02b405487e702b613240138089078a0f043a8402781da018c26480ef00160f0c033869902010096003859708ba1164009800b020203b4031808b027e171403e815a8043324400c801d0026002c076806307861314004806a803b000c0168007067a2ee42958053055a5aec28588c31cca03bc076806324d605bc1988100803332440138102802701640bb40078026000c00c852f003a14fc0388b1b00420f9c04583c3076e0f04112850b079201dc32d80251a8208d40f2802901ee00cc40387c908d6204c3f6937f027e077c00087e11c36001c0c38091292900ce0a5801b014e04b2014cd410006058c04e847513fa279c00d80dd140205b46ac898b272206fa012c0191426008411283b70116004c00e800327d207943b6814d00d90086001801900ae01b475480068033004c00c801d81f201e406a801e803300640018009005a004c3fc80432d1100660018013001200b41e087f9008649b2009c0d90006021c009801902f6000c00c806d002600b45de81f9003a0f0411294a9027a040200ec00b02aa5a2200cc01300062b2c00c802d177a07ec737848907ad00660019377003226f41b080150042007c06c803a8033000c1e0969306be4fa401c4017800600b41918bb88027000c2a085470f865944b0280d90a422ef47638cb3002e06d400983e72daa038a009c003001200741e0812e800f14bc00380030026006403280450a8e0364ad180fb0aa62ef403940198032089408c817105ae0b14028401980060094038801916362642012c00301f2589c06f80cf02ce1e8c0da816880331724001853f1d8e00640ef805f070100660018071163615c42e48ec7000e005c00c816701c6022c07780090d7100660018b1b00320f741f183bd07760eac0c1847500fe04540948103009e055a00cc3e707860f040b5847500fe060c094810324fe02c200bc0030066005c0698019005202a401282ae8053038c045802106c23dba00ec13f1edd004e2ea80d901fd001e0038003009a01b2003c0070156007405b8535000600d40098029019a011c18d931b006d00a6009831f0199001e003801d0006598c2a08521009a00a498d8047006a0d1c06681a500de06e424e809b08921ff2014c7af01d9001e02580ab003a02dc29a86650006059c01a80852cc615043e19651000e14840b480bf036a154c15d8569011e1e440b086070c1200a4a6f80c2810b02ac00e80b70a6a000c888804d803a02dc06682df00dd012e00e809f0a8e083c9bb85070096140c799404b800600e433d8122803b02ac00e804b013e03e429c8225009a15ac03cc3e7002a2ebcb138bb0809b02ac01b87970e320b3c037404b803a000c026804b00b2038c0458079010a00247b7408586c21e6401086b900dd01e600185ff005a002cb4481f707520d9a025c04d003a000c03c85ff009615b4051968880f3007402680790a5e00d411280ab0cbe02fc2a9803701da15a43cb87191092054203cc0ab017e154c00185c900f214bc0388b1b0ae217f4076865b02ce15a40b5878d012606d496f824d0f4501e600185ff1a6603b402580cb2951013600e8003009a077c03c85ff005a1624295850a80f3000c0ef85c91d8e14fca4e805fa6fe)) (q (ReplayFast.packedGroup 4 0x124799400f80160f9c0008673001a001c24f8013001e052c98884f68027000c191849a801f002c1e183e70002003c0098017107e1f9414d811d27d5005e001910f2226186c880401380aa31ec63c82cd095630c2007c00b07820edc1e180010006003c2d0859f0b3a0b348818fc3220e443c03d853d2201003e005800100064c44889400b801a0004003800300160f9c339800f01d60234076810100c6126c0a58323127a0422007c00f0017003400080030026005c5de8e65001602249888298802f00042a096050a420942009c0010ce6003400380eb011a0204031849f0b3a004cb2880170012078a00bc0031a42005402091b9053a47ba009c013001602240e04013800600b400b94ac801b004c006810f0002044401c93770a8e000c0ac939b01c600fc0f0815301761bc40598f8e8027003401c800fa736022a006c0010a8e000c00683e7030900369bb801f002a183a000c00101f24ddc982860f001a000407c81672736000c98292ed000e4ddc1e181910312017421b8095051e3cca006c003079a000497680f90256078400f83c3032206240648a23143e07b41cf4001801a059c003800303ca0f349cd800f0102004c0388a13086e000472e80e708b6042c4d2839280270034007801f002a02ba007c00d02ce4e6c00183cd000e) (q (ReplayFast.packedGroup 3 0x126c004931b01c6202c0a38b2d121a45a409d4011800600149c686592daa0eec62a802d018a051a007c001000e126c001808b076e020c09f82b506ea01d407a400d8006002c98d8001000e059c1a383490346069c24e849b0c7618fc0b5848106e6142c46194ef086e050c00f83c10021002e00080070006003400581670ce6003c00f8143002e057c44880131aaa1fc42e680031d8e007c00a81e5086e15ec72e845b2855005e00f80150006002460e400f8016059c9cd800b02ce003400080070006003c32696050fe24dec016801711223b1c14181c30aea126a00bc003001a002c000800f2c0a00b49bd83c1246a) (ReplayFast.packedGroup 2 0x4003800300164c6c0028597012a333c2d98d550b06224400483471506069424d84930642083c016806903c2071c56782c301ae25fa002c00d0006002c0008009068e19ec0d181a7000a02340f2800f0022002c001867b068e068c0d3800d000a000404681e5001e0d2431d830b000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33817 : (runProg 6 (evenMask 217) (s33817,get4 s33817 0) p33817).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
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
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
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
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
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
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3918 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z3922 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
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
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4109 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4111 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 44] [16] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4315 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4389 := (m.poolC true [25, 38] [16] 0 0 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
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
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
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
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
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
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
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
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5899 := (m.poolC false [23] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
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
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6165 := (m.poolC false [9, 57] [30] 0 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6295 := (m.poolC false [20, 23] [46] 0 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [18, 24, 45] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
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
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [24, 29, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  intro h36 h44 h76 h82 h86 h88 h90 h100 h102 h112 h118
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u22 := (R u86 Z1076 86)
  have u85 := (R u118 (R u86 (R u82 Z1109 82) 86) 118)
  have u94 := (R u118 (R u86 (R u82 Z1120 82) 86) 118)
  have u70 := (R u118 (R u86 (R u82 Z1121 82) 86) 118)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u114 := (R u118 (R u113 (R u82 Z2574 82) 113) 118)
  have u54 := (R u118 Z2753 118)
  have u117 := (R u118 (R u102 (R u86 Z2789 86) 102) 118)
  have u120 := (R u118 (R u102 (R u86 Z2795 86) 102) 118)
  have u126 := (R u118 (R u102 (R u86 Z2799 86) 102) 118)
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s33817 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4104 u76 76),(R Z7031 u70 70),(R u1 Z3 1)⟩,⟨(R Z965 u81 81),(R (R Z5041 u76 76) u126 126),(R Z7736 u44 44),(R Z965 u81 81)⟩,⟨Z2083,(R Z5694 u112 112),Z2083,Z2083⟩,⟨Z3122,Z6438,Z3122,Z3122⟩⟩,⟨⟨(R u65 Z233 65),Z4524,(R Z7166 u44 44),(R u65 Z233 65)⟩,⟨Z1274,(R Z5169 u120 120),Z1274,Z1274⟩,⟨Z2217,Z5915,Z2217,Z2217⟩,⟨Z3326,(R Z6583 u44 44),Z3326,Z3326⟩⟩,⟨⟨Z481,(R Z4783 u126 126),(R (R Z7501 u88 88) u94 94),Z481⟩,⟨Z1470,(R (R Z5309 u112 112) u126 126),Z1470,Z1470⟩,⟨(R u49 Z2518 49),(R Z6071 u70 70),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3589,(R Z6733 u85 85),Z3589,Z3589⟩⟩,⟨⟨(R (R Z718 u70 70) u94 94),(R Z4906 u76 76),Z7604,(R (R Z718 u70 70) u94 94)⟩,⟨(R Z1815 u100 100),(R (R Z5531 u90 90) u126 126),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u49 Z2932 49),Z6278,(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3769,Z6853,Z3769,Z3769⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4196,(R Z7085 u88 88),(R u1 Z36 1)⟩,⟨Z995,Z5066,Z7767,Z995⟩,⟨Z2130,(R Z5743 u112 112),Z2130,Z2130⟩,⟨Z3200,(R Z6474 u44 44),Z3200,Z3200⟩⟩,⟨⟨(R u79 Z331 79),(R Z4680 u112 112),(R Z7346 u94 94),(R u79 Z331 79)⟩,⟨Z1304,(R Z5190 u120 120),Z1304,Z1304⟩,⟨Z2300,(R Z5986 u94 94),Z2300,Z2300⟩,⟨Z3418,Z6618,Z3418,Z3418⟩⟩,⟨⟨(R u79 Z550 79),(R Z4819 u90 90),(R (R Z7518 u88 88) u94 94),(R u79 Z550 79)⟩,⟨(R Z1521 u22 22),Z5437,(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨(R u113 Z2624 113),Z6106,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3637,Z6769,Z3637,Z3637⟩⟩,⟨⟨(R u15 Z741 15),(R Z4930 u76 76),Z7648,(R u15 Z741 15)⟩,⟨(R Z1892 u38 38),(R (R Z5568 u90 90) u112 112),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨Z2981,(R Z6320 u85 85),Z2981,Z2981⟩,⟨Z3854,(R (R Z6887 u70 70) u88 88),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4364,Z7112,(R u1 Z102 1)⟩,⟨(R Z1048 u22 22),(R Z5103 u90 90),Z7819,(R Z1048 u22 22)⟩,⟨(R Z2162 u44 44),Z5830,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u127 Z3251 127),(R (R Z6514 u44 44) u94 94),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z372,(R Z4739 u76 76),(R Z7422 u85 85),Z372⟩,⟨Z1395,(R Z5228 u90 90),Z1395,Z1395⟩,⟨Z2355,(R Z6012 u44 44),Z2355,Z2355⟩,⟨Z3467,(R Z6656 u44 44),Z3467,Z3467⟩⟩,⟨⟨(R u15 Z621 15),(R Z4846 u120 120),(R (R Z7541 u44 44) u88 88),(R u15 Z621 15)⟩,⟨Z1630,(R Z5484 u112 112),Z1630,Z1630⟩,⟨(R (R (R Z2694 u100 100) u114 114) u120 120),Z6143,(R (R (R Z2694 u100 100) u114 114) u120 120),(R (R (R Z2694 u100 100) u114 114) u120 120)⟩,⟨Z3683,(R Z6800 u88 88),Z3683,Z3683⟩⟩,⟨⟨Z758,(R (R Z4968 u76 76) u90 90),(R Z7679 u44 44),Z758⟩,⟨(R u118 (R u102 Z1962 102) 118),(R (R Z5586 u90 90) u126 126),(R u118 (R u102 Z1962 102) 118),(R u118 (R u102 Z1962 102) 118)⟩,⟨(R u63 Z3037 63),(R Z6363 u88 88),(R u63 Z3037 63),(R u63 Z3037 63)⟩,⟨Z3884,(R (R Z6943 u70 70) u85 85),Z3884,Z3884⟩⟩⟩,⟨⟨⟨(R u36 Z159 36),Z4440,(R Z7132 u44 44),(R u36 Z159 36)⟩,⟨Z1192,Z5131,Z1192,Z1192⟩,⟨Z2178,(R (R Z5851 u120 120) u126 126),Z2178,Z2178⟩,⟨(R u63 Z3267 63),Z6548,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u1 Z426 1),Z4761,(R Z7461 u85 85),(R u1 Z426 1)⟩,⟨Z1411,Z5261,Z1411,Z1411⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z6047 u70 70) u88 88),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3546,Z6699,Z3546,Z3546⟩⟩,⟨⟨Z676,(R Z4885 u112 112),(R Z7561 u88 88),Z676⟩,⟨Z1712,(R Z5508 u126 126),Z1712,Z1712⟩,⟨Z2866,Z6242,Z2866,Z2866⟩,⟨Z3741,(R Z6831 u94 94),Z3741,Z3741⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5000 u76 76),(R Z7705 u94 94),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2027,(R Z5646 u126 126),Z2027,Z2027⟩,⟨Z3099,(R Z6398 u88 88),Z3099,Z3099⟩,⟨Z4028,(R (R (R Z6987 u44 44) u70 70) u94 94),Z4028,Z4028⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4112 u76 76) u120 120),Z7056,(R u1 Z18 1)⟩,⟨Z970,(R Z5049 u76 76),Z7748,Z970⟩,⟨Z2104,(R (R Z5706 u120 120) u126 126),Z2104,Z2104⟩,⟨(R u63 Z3128 63),(R Z6450 u94 94),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R Z269 u38 38),(R Z4540 u112 112),(R Z7299 u85 85),(R Z269 u38 38)⟩,⟨(R (R Z1283 u81 81) u90 90),(R Z5174 u112 112),(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨Z2230,(R Z5955 u70 70),Z2230,Z2230⟩,⟨Z3373,Z6590,Z3373,Z3373⟩⟩,⟨⟨Z503,Z4802,(R Z7505 u88 88),Z503⟩,⟨(R Z1496 u94 94),(R Z5418 u90 90),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u113 Z2537 113),(R Z6079 u70 70),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3603,(R Z6737 u94 94),Z3603,Z3603⟩⟩,⟨⟨(R (R Z722 u70 70) u94 94),(R Z4910 u76 76),(R Z7633 u94 94),(R (R Z722 u70 70) u94 94)⟩,⟨(R u36 Z1822 36),(R Z5537 u90 90),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u113 Z2947 113),Z6292,(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3808,Z6863,Z3808,Z3808⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4232,(R Z7091 u88 88),(R u1 Z42 1)⟩,⟨(R u82 Z1000 82),(R Z5072 u126 126),Z7779,(R u82 Z1000 82)⟩,⟨Z2135,(R Z5748 u112 112),Z2135,Z2135⟩,⟨(R u63 Z3234 63),Z6482,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4708 u126 126),Z7359,(R u79 Z341 79)⟩,⟨Z1343,Z5209,Z1343,Z1343⟩,⟨Z2327,Z5992,Z2327,Z2327⟩,⟨Z3436,Z6628,Z3436,Z3436⟩⟩,⟨⟨(R u79 Z557 79),(R Z4824 u90 90),(R Z7524 u88 88),(R u79 Z557 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5442 u126 126),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2635 113),Z6122,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3644,(R Z6783 u85 85),Z3644,Z3644⟩⟩,⟨⟨(R u79 Z745 79),(R Z4935 u76 76),(R Z7655 u44 44),(R u79 Z745 79)⟩,⟨Z1897,(R (R Z5573 u90 90) u112 112),Z1897,Z1897⟩,⟨Z2989,(R (R Z6331 u44 44) u85 85),Z2989,Z2989⟩,⟨Z3863,(R Z6894 u70 70),Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4380 u90 90),Z7117,(R u65 Z117 65)⟩,⟨Z1135,(R (R Z5111 u90 90) u112 112),(R Z7824 u44 44),Z1135⟩,⟨Z2166,(R Z5835 u120 120),Z2166,Z2166⟩,⟨(R u127 Z3255 127),(R Z6522 u94 94),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z386,(R Z4745 u76 76),(R Z7427 u85 85),Z386⟩,⟨Z1399,(R (R Z5234 u90 90) u126 126),Z1399,Z1399⟩,⟨Z2364,Z6019,Z2364,Z2364⟩,⟨Z3503,Z6671,Z3503,Z3503⟩⟩,⟨⟨(R u15 Z634 15),Z4853,(R Z7546 u88 88),(R u15 Z634 15)⟩,⟨(R (R Z1654 u88 88) u94 94),(R Z5491 u120 120),(R (R Z1654 u88 88) u94 94),(R (R Z1654 u88 88) u94 94)⟩,⟨(R u49 Z2717 49),(R Z6150 u44 44),(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3701,(R Z6805 u88 88),Z3701,Z3701⟩⟩,⟨⟨(R u15 Z762 15),(R (R Z4974 u76 76) u90 90),(R Z7689 u94 94),(R u15 Z762 15)⟩,⟨Z1977,Z5601,Z1977,Z1977⟩,⟨(R u127 Z3051 127),(R Z6372 u88 88),(R u127 Z3051 127),(R u127 Z3051 127)⟩,⟨Z3922,(R (R Z6952 u70 70) u88 88),Z3922,Z3922⟩⟩⟩,⟨⟨⟨Z173,(R Z4456 u112 112),Z7141,Z173⟩,⟨Z1202,Z5136,Z1202,Z1202⟩,⟨Z2182,(R (R Z5859 u112 112) u126 126),Z2182,Z2182⟩,⟨(R u63 Z3271 63),Z6556,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4765 u120 120),(R Z7467 u85 85),(R u65 Z441 65)⟩,⟨Z1416,(R Z5267 u126 126),Z1416,Z1416⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6054 u70 70),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3557,(R Z6713 u70 70),Z3557,Z3557⟩⟩,⟨⟨Z685,(R Z4890 u112 112),Z7571,Z685⟩,⟨Z1765,(R Z5514 u90 90),Z1765,Z1765⟩,⟨(R Z2881 u54 54),(R Z6250 u94 94),(R Z2881 u54 54),(R Z2881 u54 54)⟩,⟨Z3747,(R Z6835 u94 94),Z3747,Z3747⟩⟩,⟨⟨Z917,(R Z5006 u76 76),(R (R Z7713 u44 44) u94 94),Z917⟩,⟨(R u36 Z2035 36),(R Z5650 u120 120),(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨Z3109,(R Z6406 u94 94),Z3109,Z3109⟩,⟨Z4044,(R Z6994 u70 70),Z4044,Z4044⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4140,(R Z7070 u85 85),(R u65 Z23 65)⟩,⟨Z978,(R (R (R Z5053 u76 76) u112 112) u126 126),(R Z7754 u44 44),Z978⟩,⟨Z2109,Z5730,Z2109,Z2109⟩,⟨(R u127 Z3166 127),Z6456,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z4628,(R Z7317 u88 88),(R (R Z273 u22 22) u38 38)⟩,⟨Z1289,(R Z5179 u112 112),Z1289,Z1289⟩,⟨Z2240,Z5966,Z2240,Z2240⟩,⟨Z3392,Z6600,Z3392,Z3392⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R Z4809 u112 112),(R Z7509 u88 88),(R (R Z509 u76 76) u90 90)⟩,⟨Z1504,(R Z5426 u90 90),Z1504,Z1504⟩,⟨(R u49 Z2549 49),(R (R Z6084 u44 44) u70 70),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3615,Z6741,Z3615,Z3615⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z4918 u76 76) u120 120),(R (R Z7638 u44 44) u94 94),(R u15 Z728 15)⟩,⟨(R u36 Z1830 36),(R (R Z5541 u90 90) u126 126),(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R u113 Z2956 113),(R Z6298 u85 85),(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3829,Z6868,Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4315 u90 90),(R Z7096 u94 94),(R u65 Z65 65)⟩,⟨(R u82 Z1010 82),Z5091,(R Z7788 u44 44),(R u82 Z1010 82)⟩,⟨Z2143,(R Z5752 u126 126),Z2143,Z2143⟩,⟨(R u63 Z3239 63),(R Z6495 u94 94),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z353,(R Z4724 u120 120),Z7394,Z353⟩,⟨Z1366,Z5215,Z1366,Z1366⟩,⟨Z2344,Z5999,Z2344,Z2344⟩,⟨Z3452,(R Z6636 u44 44),Z3452,Z3452⟩⟩,⟨⟨Z586,Z4832,(R Z7528 u88 88),Z586⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5453 u126 126),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u36 Z2653 36),(R Z6128 u94 94),(R u36 Z2653 36),(R u36 Z2653 36)⟩,⟨Z3660,(R Z6789 u85 85),Z3660,Z3660⟩⟩,⟨⟨(R u79 Z749 79),(R Z4955 u76 76),Z7667,(R u79 Z749 79)⟩,⟨(R Z1923 u117 117),(R (R Z5577 u90 90) u112 112),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R (R Z3012 u114 114) u126 126),(R Z6339 u85 85),(R (R Z3012 u114 114) u126 126),(R (R Z3012 u114 114) u126 126)⟩,⟨Z3873,(R Z6900 u70 70),Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4400 u90 90),(R Z7121 u94 94),(R u65 Z129 65)⟩,⟨(R (R Z1177 u85 85) u88 88),Z5115,Z7831,(R (R Z1177 u85 85) u88 88)⟩,⟨Z2170,(R Z5843 u112 112),Z2170,Z2170⟩,⟨(R u127 Z3259 127),Z6534,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R (R Z402 u70 70) u88 88),(R (R Z4750 u76 76) u126 126),(R (R Z7436 u85 85) u94 94),(R (R Z402 u70 70) u88 88)⟩,⟨Z1403,(R Z5244 u120 120),Z1403,Z1403⟩,⟨(R Z2373 u38 38),(R Z6031 u70 70),(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨Z3519,(R Z6676 u44 44),Z3519,Z3519⟩⟩,⟨⟨(R u79 Z648 79),Z4857,(R Z7551 u88 88),(R u79 Z648 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5498 u126 126),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u63 Z2814 63),Z6156,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3708,(R Z6818 u94 94),Z3708,Z3708⟩⟩,⟨⟨(R u15 Z766 15),(R (R (R Z4978 u76 76) u90 90) u126 126),(R Z7693 u94 94),(R u15 Z766 15)⟩,⟨Z2004,(R Z5607 u126 126),Z2004,Z2004⟩,⟨(R u127 Z3062 127),(R Z6380 u88 88),(R u127 Z3062 127),(R u127 Z3062 127)⟩,⟨Z3984,(R Z6970 u70 70),Z3984,Z3984⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),Z4472,(R Z7153 u44 44),(R (R Z191 u76 76) u100 100)⟩,⟨Z1235,Z5142,Z1235,Z1235⟩,⟨Z2186,(R (R Z5867 u120 120) u126 126),Z2186,Z2186⟩,⟨(R u127 Z3297 127),Z6566,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4770 u90 90),(R Z7473 u85 85),(R u65 Z450 65)⟩,⟨Z1429,(R Z5294 u112 112),Z1429,Z1429⟩,⟨(R Z2477 u44 44),(R (R Z6060 u70 70) u94 94),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3563,(R (R Z6720 u70 70) u94 94),Z3563,Z3563⟩⟩,⟨⟨Z691,(R Z4897 u126 126),(R Z7580 u94 94),Z691⟩,⟨Z1791,(R (R Z5518 u90 90) u120 120),Z1791,Z1791⟩,⟨(R Z2885 u54 54),Z6256,(R Z2885 u54 54),(R Z2885 u54 54)⟩,⟨Z3759,Z6841,Z3759,Z3759⟩⟩,⟨⟨Z941,(R (R Z5011 u76 76) u126 126),(R (R Z7718 u44 44) u94 94),Z941⟩,⟨Z2039,Z5658,Z2039,Z2039⟩,⟨Z3114,Z6412,Z3114,Z3114⟩,⟨(R Z4064 u76 76),(R (R Z7004 u44 44) u70 70),(R Z4064 u76 76),(R Z4064 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4176 u112 112),(R Z7081 u85 85),(R u65 Z28 65)⟩,⟨Z988,Z5058,(R Z7760 u44 44),Z988⟩,⟨Z2115,(R Z5737 u126 126),Z2115,Z2115⟩,⟨Z3189,Z6464,Z3189,Z3189⟩⟩,⟨⟨(R u15 Z315 15),Z4652,(R Z7338 u44 44),(R u15 Z315 15)⟩,⟨Z1295,(R Z5186 u126 126),Z1295,Z1295⟩,⟨(R (R Z2291 u76 76) u112 112),(R Z5974 u88 88),(R (R Z2291 u76 76) u112 112),(R (R Z2291 u76 76) u112 112)⟩,⟨Z3397,(R Z6611 u44 44),Z3397,Z3397⟩⟩,⟨⟨(R u15 Z513 15),(R Z4813 u90 90),(R (R Z7514 u88 88) u94 94),(R u15 Z513 15)⟩,⟨Z1512,(R (R Z5430 u90 90) u126 126),Z1512,Z1512⟩,⟨(R u49 Z2610 49),(R Z6091 u70 70),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3619,Z6747,Z3619,Z3619⟩⟩,⟨⟨(R u15 Z734 15),(R Z4924 u76 76),Z7643,(R u15 Z734 15)⟩,⟨(R (R u36 Z1840 36) u44 44),(R Z5564 u90 90),(R (R u36 Z1840 36) u44 44),(R (R u36 Z1840 36) u44 44)⟩,⟨Z2966,(R Z6310 u85 85),Z2966,Z2966⟩,⟨Z3842,(R Z6877 u44 44),Z3842,Z3842⟩⟩⟩,⟨⟨⟨Z88,Z4328,Z7108,Z88⟩,⟨(R Z1021 u88 88),(R Z5099 u120 120),(R Z7798 u44 44),(R Z1021 u88 88)⟩,⟨Z2153,(R Z5820 u120 120),Z2153,Z2153⟩,⟨(R u63 Z3247 63),(R Z6504 u94 94),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z363,(R Z4734 u76 76),(R (R Z7407 u85 85) u88 88),Z363⟩,⟨Z1390,Z5220,Z1390,Z1390⟩,⟨Z2349,Z6004,Z2349,Z2349⟩,⟨Z3460,Z6643,Z3460,Z3460⟩⟩,⟨⟨(R Z590 u44 44),(R Z4837 u126 126),(R Z7535 u88 88),(R Z590 u44 44)⟩,⟨Z1617,(R Z5460 u112 112),Z1617,Z1617⟩,⟨(R u36 Z2666 36),Z6135,(R u36 Z2666 36),(R u36 Z2666 36)⟩,⟨Z3666,(R (R Z6795 u88 88) u94 94),Z3666,Z3666⟩⟩,⟨⟨(R u79 Z753 79),(R Z4964 u76 76),Z7672,(R u79 Z753 79)⟩,⟨(R u102 Z1955 102),(R (R Z5582 u90 90) u112 112),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R (R (R Z3017 u90 90) u114 114) u126 126),(R Z6354 u88 88),(R (R (R Z3017 u90 90) u114 114) u126 126),(R (R (R Z3017 u90 90) u114 114) u126 126)⟩,⟨Z3879,(R (R Z6938 u70 70) u85 85),Z3879,Z3879⟩⟩⟩,⟨⟨⟨Z146,(R Z4416 u90 90),(R Z7127 u94 94),Z146⟩,⟨Z1188,(R Z5123 u112 112),(R Z7845 u44 44),Z1188⟩,⟨Z2174,(R (R Z5847 u112 112) u120 120),Z2174,Z2174⟩,⟨(R u127 Z3263 127),Z6540,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z406,Z4755,(R Z7445 u85 85),Z406⟩,⟨Z1407,(R Z5254 u112 112),Z1407,Z1407⟩,⟨(R u102 Z2392 102),(R (R Z6042 u70 70) u85 85),(R u102 Z2392 102),(R u102 Z2392 102)⟩,⟨Z3536,(R Z6687 u44 44),Z3536,Z3536⟩⟩,⟨⟨(R u79 Z659 79),(R Z4879 u112 112),(R Z7556 u88 88),(R u79 Z659 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5504 u112 112),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u127 Z2849 127),Z6167,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3724,(R Z6824 u44 44),Z3724,Z3724⟩⟩,⟨⟨(R u79 Z787 79),(R (R Z4988 u76 76) u120 120),(R (R Z7700 u44 44) u94 94),(R u79 Z787 79)⟩,⟨Z2016,(R Z5635 u120 120),Z2016,Z2016⟩,⟨(R Z3094 u44 44),(R Z6387 u88 88),(R Z3094 u44 44),(R Z3094 u44 44)⟩,⟨Z4004,(R Z6978 u70 70),Z4004,Z4004⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4500 u112 112),(R Z7158 u44 44),(R u1 Z200 1)⟩,⟨Z1257,Z5146,Z1257,Z1257⟩,⟨Z2203,(R (R Z5871 u112 112) u126 126),Z2203,Z2203⟩,⟨Z3320,Z6574,Z3320,Z3320⟩⟩,⟨⟨Z471,Z4777,(R Z7494 u88 88),Z471⟩,⟨(R (R Z1444 u76 76) u90 90),(R Z5303 u112 112),(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨(R u49 Z2510 49),(R Z6066 u70 70),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3579,(R (R Z6726 u44 44) u70 70),Z3579,Z3579⟩⟩,⟨⟨Z696,(R Z4901 u120 120),(R Z7587 u94 94),Z696⟩,⟨Z1811,(R Z5525 u90 90),Z1811,Z1811⟩,⟨(R u49 Z2921 49),Z6267,(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3763,Z6847,Z3763,Z3763⟩⟩,⟨⟨Z951,(R Z5037 u76 76),(R (R Z7726 u44 44) u94 94),Z951⟩,⟨(R u36 Z2049 36),(R Z5662 u126 126),(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨Z3118,Z6428,Z3118,Z3118⟩,⟨(R Z4080 u76 76),(R Z7019 u70 70),(R Z4080 u76 76),(R Z4080 u76 76)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4108 u76 76) u112 112),(R Z7033 u70 70),(R u1 Z4 1)⟩,⟨(R Z966 u81 81),(R (R Z5043 u76 76) u112 112),Z7737,(R Z966 u81 81)⟩,⟨Z2084,Z5700,Z2084,Z2084⟩,⟨Z3123,Z6439,Z3123,Z3123⟩⟩,⟨⟨(R (R Z244 u70 70) u85 85),Z4528,Z7167,(R (R Z244 u70 70) u85 85)⟩,⟨Z1277,(R Z5171 u126 126),Z1277,Z1277⟩,⟨Z2223,Z5939,Z2223,Z2223⟩,⟨Z3327,(R Z6584 u44 44),Z3327,Z3327⟩⟩,⟨⟨Z483,(R Z4799 u90 90),(R Z7502 u88 88),Z483⟩,⟨Z1471,(R Z5310 u120 120),Z1471,Z1471⟩,⟨(R u49 Z2524 49),(R Z6074 u70 70),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3593,(R Z6734 u88 88),Z3593,Z3593⟩⟩,⟨⟨(R Z719 u70 70),(R (R Z4907 u76 76) u90 90),Z7617,(R Z719 u70 70)⟩,⟨Z1817,(R Z5534 u90 90),Z1817,Z1817⟩,⟨(R u113 Z2940 113),Z6280,(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3773,Z6855,Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4200 u90 90),(R Z7086 u88 88),(R u1 Z37 1)⟩,⟨(R Z996 u18 18),(R Z5069 u112 112),(R Z7771 u44 44),(R Z996 u18 18)⟩,⟨Z2131,(R Z5744 u120 120),Z2131,Z2131⟩,⟨(R Z3201 u54 54),(R Z6475 u44 44),(R Z3201 u54 54),(R Z3201 u54 54)⟩⟩,⟨⟨(R u79 Z334 79),(R Z4684 u120 120),(R (R Z7348 u44 44) u94 94),(R u79 Z334 79)⟩,⟨Z1307,(R (R Z5191 u120 120) u126 126),Z1307,Z1307⟩,⟨Z2301,(R Z5988 u94 94),Z2301,Z2301⟩,⟨Z3420,Z6619,Z3420,Z3420⟩⟩,⟨⟨(R u79 Z551 79),(R Z4820 u90 90),(R (R Z7519 u88 88) u94 94),(R u79 Z551 79)⟩,⟨(R Z1526 u22 22),(R Z5439 u112 112),(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨(R u113 Z2632 113),Z6108,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3639,(R Z6774 u44 44),Z3639,Z3639⟩⟩,⟨⟨(R u79 Z742 79),(R Z4931 u76 76),Z7649,(R u79 Z742 79)⟩,⟨(R Z1893 u38 38),(R (R Z5569 u90 90) u120 120),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2984,(R Z6322 u85 85),Z2984,Z2984⟩,⟨Z3858,(R Z6889 u70 70),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4368 u126 126),(R Z7113 u44 44),(R u1 Z104 1)⟩,⟨Z1129,(R Z5104 u90 90),Z7820,Z1129⟩,⟨Z2163,(R (R Z5832 u112 112) u120 120),Z2163,Z2163⟩,⟨(R u127 Z3252 127),(R (R Z6516 u44 44) u94 94),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z375,(R Z4740 u76 76),(R (R Z7423 u85 85) u94 94),Z375⟩,⟨Z1396,(R (R Z5231 u90 90) u112 112),Z1396,Z1396⟩,⟨Z2358,Z6015,Z2358,Z2358⟩,⟨Z3498,Z6659,Z3498,Z3498⟩⟩,⟨⟨(R u15 Z622 15),Z4847,(R Z7542 u88 88),(R u15 Z622 15)⟩,⟨Z1631,(R Z5485 u120 120),Z1631,Z1631⟩,⟨(R (R Z2695 u114 114) u120 120),Z6144,(R (R Z2695 u114 114) u120 120),(R (R Z2695 u114 114) u120 120)⟩,⟨Z3684,(R (R Z6801 u44 44) u88 88),Z3684,Z3684⟩⟩,⟨⟨(R u15 Z759 15),(R (R Z4971 u76 76) u90 90),Z7684,(R u15 Z759 15)⟩,⟨(R u118 (R u102 Z1964 102) 118),Z5591,(R u118 (R u102 Z1964 102) 118),(R u118 (R u102 Z1964 102) 118)⟩,⟨(R u127 Z3045 127),(R Z6364 u88 88),(R u127 Z3045 127),(R u127 Z3045 127)⟩,⟨Z3885,(R (R Z6947 u70 70) u88 88),Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),Z4444,Z7133,(R u36 Z160 36)⟩,⟨Z1199,Z5133,Z1199,Z1199⟩,⟨Z2179,(R Z5852 u126 126),Z2179,Z2179⟩,⟨(R u63 Z3268 63),(R Z6551 u44 44),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u65 Z434 65),Z4762,(R Z7462 u85 85),(R u65 Z434 65)⟩,⟨Z1412,(R Z5264 u112 112),Z1412,Z1412⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z6048 u70 70) u88 88),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3547,Z6700,Z3547,Z3547⟩⟩,⟨⟨Z678,(R Z4886 u120 120),(R Z7563 u88 88),Z678⟩,⟨(R Z1737 u38 38),(R Z5509 u90 90),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2877,Z6244,Z2877,Z2877⟩,⟨Z3742,(R Z6832 u94 94),Z3742,Z3742⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z5001 u76 76) u126 126),(R Z7708 u94 94),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2028,(R (R Z5647 u112 112) u120 120),Z2028,Z2028⟩,⟨Z3100,(R Z6400 u88 88),Z3100,Z3100⟩,⟨Z4032,(R (R Z6988 u70 70) u94 94),Z4032,Z4032⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4116 u76 76),(R Z7057 u94 94),(R u65 Z19 65)⟩,⟨Z975,(R (R Z5050 u76 76) u126 126),(R Z7749 u44 44),Z975⟩,⟨Z2105,(R Z5707 u126 126),Z2105,Z2105⟩,⟨(R u63 Z3140 63),(R Z6452 u94 94),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),(R Z4544 u120 120),(R Z7308 u88 88),(R (R Z270 u22 22) u38 38)⟩,⟨(R (R Z1285 u81 81) u90 90),(R Z5175 u120 120),(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨Z2236,(R Z5956 u70 70),Z2236,Z2236⟩,⟨Z3375,Z6591,Z3375,Z3375⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),Z4806,(R Z7506 u88 88),(R (R Z506 u76 76) u90 90)⟩,⟨(R (R Z1497 u85 85) u94 94),(R Z5419 u90 90),(R (R Z1497 u85 85) u94 94),(R (R Z1497 u85 85) u94 94)⟩,⟨(R (R (R u113 (R Z2540 u81 81) 113) u114 114) u117 117),(R Z6080 u70 70),(R (R (R u113 (R Z2540 u81 81) 113) u114 114) u117 117),(R (R (R u113 (R Z2540 u81 81) 113) u114 114) u117 117)⟩,⟨Z3604,Z6738,Z3604,Z3604⟩⟩,⟨⟨(R (R Z723 u70 70) u94 94),(R Z4914 u76 76),(R Z7634 u94 94),(R (R Z723 u70 70) u94 94)⟩,⟨(R u36 Z1824 36),(R (R Z5538 u90 90) u112 112),(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R u113 Z2952 113),(R (R Z6294 u85 85) u88 88),(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3823,(R Z6864 u44 44),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4240 u112 112),(R Z7092 u88 88),(R u1 Z44 1)⟩,⟨Z1004,(R Z5088 u90 90),Z7781,Z1004⟩,⟨Z2136,(R (R Z5749 u112 112) u126 126),Z2136,Z2136⟩,⟨(R u63 Z3235 63),Z6483,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z4712 u112 112) u120 120),(R Z7365 u44 44),(R u79 Z343 79)⟩,⟨Z1345,Z5210,Z1345,Z1345⟩,⟨Z2338,Z5994,Z2338,Z2338⟩,⟨Z3437,Z6631,Z3437,Z3437⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z4825 u90 90) u126 126),(R Z7525 u88 88),(R Z562 u76 76)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5443,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2636 113),Z6124,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3654,(R Z6785 u85 85),Z3654,Z3654⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z4936 u76 76) u126 126),Z7657,(R u79 Z746 79)⟩,⟨(R u102 Z1899 102),(R (R Z5574 u90 90) u120 120),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2990,(R (R Z6332 u44 44) u85 85),Z2990,Z2990⟩,⟨Z3864,(R (R Z6896 u44 44) u70 70),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4389 u90 90),(R Z7118 u94 94),(R u65 Z118 65)⟩,⟨Z1153,(R (R Z5112 u90 90) u120 120),(R Z7826 u44 44),Z1153⟩,⟨Z2167,(R (R Z5836 u120 120) u126 126),Z2167,Z2167⟩,⟨(R u127 Z3256 127),(R Z6524 u94 94),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z397,(R (R Z4747 u76 76) u112 112),(R (R Z7429 u44 44) u85 85),Z397⟩,⟨Z1400,Z5236,Z1400,Z1400⟩,⟨Z2367,Z6020,Z2367,Z2367⟩,⟨Z3505,Z6672,Z3505,Z3505⟩⟩,⟨⟨(R u79 Z645 79),Z4854,(R (R Z7547 u44 44) u88 88),(R u79 Z645 79)⟩,⟨(R (R Z1656 u88 88) u94 94),Z5492,(R (R Z1656 u88 88) u94 94),(R (R Z1656 u88 88) u94 94)⟩,⟨(R u49 Z2719 49),(R Z6151 u44 44),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3703,(R Z6807 u94 94),Z3703,Z3703⟩⟩,⟨⟨(R u15 Z763 15),(R (R (R Z4975 u76 76) u90 90) u112 112),(R Z7690 u94 94),(R u15 Z763 15)⟩,⟨Z1978,(R Z5604 u112 112),Z1978,Z1978⟩,⟨(R u127 Z3056 127),(R Z6374 u88 88),(R u127 Z3056 127),(R u127 Z3056 127)⟩,⟨Z3930,(R (R (R Z6954 u44 44) u70 70) u88 88),Z3930,Z3930⟩⟩⟩,⟨⟨⟨Z179,(R Z4460 u120 120),Z7142,Z179⟩,⟨(R Z1203 u22 22),(R Z5137 u126 126),(R Z1203 u22 22),(R Z1203 u22 22)⟩,⟨Z2183,(R (R Z5863 u112 112) u120 120),Z2183,Z2183⟩,⟨(R u63 Z3272 63),Z6558,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u65 Z446 65),Z4766,(R (R Z7469 u44 44) u85 85),(R u65 Z446 65)⟩,⟨Z1418,(R Z5289 u120 120),Z1418,Z1418⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6055 u70 70),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3559,(R (R Z6716 u70 70) u85 85),Z3559,Z3559⟩⟩,⟨⟨Z688,(R Z4891 u120 120),Z7577,Z688⟩,⟨(R u36 Z1770 36),(R Z5515 u90 90),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R Z2882 u54 54),(R Z6252 u94 94),(R Z2882 u54 54),(R Z2882 u54 54)⟩,⟨Z3749,(R Z6836 u94 94),Z3749,Z3749⟩⟩,⟨⟨Z922,(R (R Z5008 u76 76) u112 112),(R Z7714 u94 94),Z922⟩,⟨(R u36 Z2036 36),(R (R Z5651 u120 120) u126 126),(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨Z3111,(R Z6408 u94 94),Z3111,Z3111⟩,⟨(R Z4048 u126 126),(R (R Z6996 u44 44) u70 70),(R Z4048 u126 126),(R Z4048 u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4148,(R (R Z7071 u85 85) u94 94),(R u65 Z24 65)⟩,⟨Z979,(R (R Z5054 u76 76) u120 120),Z7755,Z979⟩,⟨Z2110,(R Z5734 u112 112),Z2110,Z2110⟩,⟨(R (R Z3175 u117 117) u126 126),Z6458,(R (R Z3175 u117 117) u126 126),(R (R Z3175 u117 117) u126 126)⟩⟩,⟨⟨Z300,(R Z4636 u112 112),Z7328,Z300⟩,⟨Z1291,(R Z5183 u112 112),Z1291,Z1291⟩,⟨Z2241,Z5968,Z2241,Z2241⟩,⟨Z3393,Z6603,Z3393,Z3393⟩⟩,⟨⟨(R Z510 u90 90),(R Z4810 u120 120),(R Z7511 u88 88),(R Z510 u90 90)⟩,⟨Z1506,(R (R Z5427 u90 90) u112 112),Z1506,Z1506⟩,⟨Z2594,(R Z6087 u70 70),Z2594,Z2594⟩,⟨Z3616,Z6742,Z3616,Z3616⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z4920 u76 76) u126 126),(R Z7639 u94 94),(R u15 Z730 15)⟩,⟨(R u36 Z1831 36),(R Z5559 u90 90),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u113 Z2958 113),(R Z6302 u85 85),(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3830,(R Z6869 u44 44),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),(R Z4316 u90 90),Z7100,(R u82 (R u65 Z69 65) 82)⟩,⟨(R u82 Z1011 82),Z5094,(R Z7790 u44 44),(R u82 Z1011 82)⟩,⟨Z2144,Z5817,Z2144,Z2144⟩,⟨(R u63 Z3241 63),(R Z6496 u94 94),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z354,(R (R Z4728 u120 120) u126 126),(R (R Z7399 u85 85) u88 88),Z354⟩,⟨Z1369,Z5216,Z1369,Z1369⟩,⟨Z2345,Z6000,Z2345,Z2345⟩,⟨Z3454,Z6639,Z3454,Z3454⟩⟩,⟨⟨(R Z587 u44 44),(R Z4834 u112 112),(R Z7530 u88 88),(R Z587 u44 44)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5457,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u36 Z2661 36),Z6130,(R u36 Z2661 36),(R u36 Z2661 36)⟩,⟨Z3661,(R Z6790 u85 85),Z3661,Z3661⟩⟩,⟨⟨(R u79 Z750 79),(R Z4959 u76 76),(R Z7668 u44 44),(R u79 Z750 79)⟩,⟨(R u102 Z1951 102),(R (R Z5578 u90 90) u120 120),(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R (R (R Z3013 u90 90) u114 114) u126 126),(R Z6340 u85 85),(R (R (R Z3013 u90 90) u114 114) u126 126),(R (R (R Z3013 u90 90) u114 114) u126 126)⟩,⟨Z3874,(R Z6925 u70 70),Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4404 u90 90),(R (R Z7123 u44 44) u94 94),(R u65 Z130 65)⟩,⟨(R (R Z1179 u85 85) u88 88),Z5116,(R Z7834 u44 44),(R (R Z1179 u85 85) u88 88)⟩,⟨Z2171,(R Z5844 u120 120),Z2171,Z2171⟩,⟨(R u127 Z3260 127),Z6535,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R (R Z403 u70 70) u88 88),Z4751,(R (R Z7437 u85 85) u94 94),(R (R Z403 u70 70) u88 88)⟩,⟨Z1404,Z5245,Z1404,Z1404⟩,⟨(R u102 Z2379 102),(R Z6032 u70 70),(R u102 Z2379 102),(R u102 Z2379 102)⟩,⟨Z3521,(R Z6679 u44 44),Z3521,Z3521⟩⟩,⟨⟨(R u79 Z656 79),(R Z4858 u126 126),(R (R Z7552 u44 44) u88 88),(R u79 Z656 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5499 u112 112),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u63 Z2815 63),Z6159,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3716,Z6819,Z3716,Z3716⟩⟩,⟨⟨(R u15 Z767 15),(R Z4980 u76 76),(R Z7694 u94 94),(R u15 Z767 15)⟩,⟨Z2009,(R Z5628 u112 112),Z2009,Z2009⟩,⟨(R u127 Z3063 127),(R (R Z6382 u44 44) u88 88),(R u127 Z3063 127),(R u127 Z3063 127)⟩,⟨Z3992,(R (R Z6971 u70 70) u94 94),Z3992,Z3992⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),Z4484,Z7154,(R (R Z192 u76 76) u100 100)⟩,⟨Z1236,Z5143,Z1236,Z1236⟩,⟨Z2187,(R Z5868 u126 126),Z2187,Z2187⟩,⟨(R (R (R Z3316 u112 112) u120 120) u126 126),Z6567,(R (R (R Z3316 u112 112) u120 120) u126 126),(R (R (R Z3316 u112 112) u120 120) u126 126)⟩⟩,⟨⟨(R u65 Z452 65),Z4771,(R (R Z7479 u44 44) u85 85),(R u65 Z452 65)⟩,⟨Z1438,(R Z5295 u120 120),Z1438,Z1438⟩,⟨Z2478,(R Z6062 u70 70),Z2478,Z2478⟩,⟨Z3572,(R Z6721 u70 70),Z3572,Z3572⟩⟩,⟨⟨Z692,(R (R Z4898 u112 112) u120 120),(R Z7581 u94 94),Z692⟩,⟨Z1808,(R Z5519 u90 90),Z1808,Z1808⟩,⟨Z2912,Z6260,Z2912,Z2912⟩,⟨Z3760,(R Z6843 u44 44),Z3760,Z3760⟩⟩,⟨⟨Z948,(R (R Z5032 u76 76) u112 112),(R Z7720 u94 94),Z948⟩,⟨Z2040,(R Z5659 u112 112),Z2040,Z2040⟩,⟨Z3115,Z6416,Z3115,Z3115⟩,⟨(R (R Z4068 u76 76) u90 90),(R Z7006 u70 70),(R (R Z4068 u76 76) u90 90),(R (R Z4068 u76 76) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4180 u120 120),(R Z7082 u88 88),(R u65 Z32 65)⟩,⟨Z989,(R Z5059 u90 90),(R Z7762 u44 44),Z989⟩,⟨Z2116,(R Z5739 u112 112),Z2116,Z2116⟩,⟨Z3196,Z6467,Z3196,Z3196⟩⟩,⟨⟨(R u15 Z318 15),(R Z4657 u112 112),Z7340,(R u15 Z318 15)⟩,⟨Z1298,(R (R Z5187 u112 112) u120 120),Z1298,Z1298⟩,⟨(R (R (R Z2293 u76 76) u100 100) u112 112),(R Z5975 u88 88),(R (R (R Z2293 u76 76) u100 100) u112 112),(R (R (R Z2293 u76 76) u100 100) u112 112)⟩,⟨Z3399,(R Z6612 u44 44),Z3399,Z3399⟩⟩,⟨⟨(R u15 Z518 15),(R Z4814 u90 90),(R (R Z7515 u88 88) u94 94),(R u15 Z518 15)⟩,⟨Z1513,Z5431,Z1513,Z1513⟩,⟨(R u113 Z2621 113),(R Z6092 u70 70),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3620,(R Z6765 u88 88),Z3620,Z3620⟩⟩,⟨⟨(R u15 Z735 15),(R Z4925 u76 76),Z7645,(R u15 Z735 15)⟩,⟨(R (R u36 Z1843 36) u44 44),(R (R Z5565 u90 90) u126 126),(R (R u36 Z1843 36) u44 44),(R (R u36 Z1843 36) u44 44)⟩,⟨Z2977,(R Z6312 u85 85),Z2977,Z2977⟩,⟨Z3847,Z6878,Z3847,Z3847⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4348,Z7109,(R u1 Z91 1)⟩,⟨Z1037,Z5100,Z7802,Z1037⟩,⟨Z2154,(R Z5824 u112 112),Z2154,Z2154⟩,⟨(R u127 Z3248 127),(R Z6507 u94 94),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z365,(R Z4736 u76 76),(R (R Z7408 u85 85) u88 88),Z365⟩,⟨Z1392,(R Z5221 u126 126),Z1392,Z1392⟩,⟨Z2351,Z6007,Z2351,Z2351⟩,⟨Z3462,Z6644,Z3462,Z3462⟩⟩,⟨⟨(R Z591 u44 44),Z4838,(R Z7536 u88 88),(R Z591 u44 44)⟩,⟨Z1623,(R Z5461 u120 120),Z1623,Z1623⟩,⟨(R u36 Z2667 36),Z6136,(R u36 Z2667 36),(R u36 Z2667 36)⟩,⟨Z3668,(R Z6796 u88 88),Z3668,Z3668⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z4965 u76 76) u126 126),(R Z7673 u44 44),(R u79 Z754 79)⟩,⟨(R u118 (R u102 Z1956 102) 118),(R (R (R Z5583 u90 90) u112 112) u126 126),(R u118 (R u102 Z1956 102) 118),(R u118 (R u102 Z1956 102) 118)⟩,⟨Z3018,(R (R Z6358 u88 88) u94 94),Z3018,Z3018⟩,⟨Z3880,(R (R Z6939 u70 70) u85 85),Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u36 Z150 36),(R (R Z4420 u90 90) u126 126),Z7128,(R u36 Z150 36)⟩,⟨Z1189,(R Z5124 u120 120),(R Z7847 u44 44),Z1189⟩,⟨Z2175,(R Z5848 u112 112),Z2175,Z2175⟩,⟨Z3264,Z6543,Z3264,Z3264⟩⟩,⟨⟨(R u1 Z414 1),Z4756,(R Z7446 u85 85),(R u1 Z414 1)⟩,⟨Z1408,(R Z5255 u120 120),Z1408,Z1408⟩,⟨(R (R Z2397 u112 112) u126 126),(R (R Z6043 u70 70) u85 85),(R (R Z2397 u112 112) u126 126),(R (R Z2397 u112 112) u126 126)⟩,⟨Z3539,(R Z6688 u44 44),Z3539,Z3539⟩⟩,⟨⟨(R u79 Z660 79),(R Z4880 u120 120),(R (R Z7557 u44 44) u88 88),(R u79 Z660 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5505 u112 112) u126 126),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u127 Z2850 127),Z6168,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3733,Z6826,Z3733,Z3733⟩⟩,⟨⟨(R u79 Z792 79),(R Z4989 u76 76),(R Z7701 u94 94),(R u79 Z792 79)⟩,⟨Z2022,(R Z5640 u120 120),Z2022,Z2022⟩,⟨(R Z3095 u44 44),(R Z6390 u88 88),(R Z3095 u44 44),(R Z3095 u44 44)⟩,⟨Z4008,(R Z6979 u70 70),Z4008,Z4008⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z4504 u120 120),Z7159,(R u1 Z201 1)⟩,⟨Z1259,(R Z5147 u126 126),Z1259,Z1259⟩,⟨(R Z2210 u44 44),(R (R Z5872 u120 120) u126 126),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3323,Z6575,Z3323,Z3323⟩⟩,⟨⟨Z472,(R Z4780 u112 112),(R (R Z7496 u44 44) u88 88),Z472⟩,⟨(R (R Z1446 u76 76) u90 90),(R Z5304 u120 120),(R (R Z1446 u76 76) u90 90),(R (R Z1446 u76 76) u90 90)⟩,⟨(R u49 Z2511 49),(R Z6067 u70 70),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3581,(R Z6727 u70 70),Z3581,Z3581⟩⟩,⟨⟨Z697,(R (R Z4902 u120 120) u126 126),Z7590,Z697⟩,⟨(R Z1812 u100 100),(R (R Z5528 u90 90) u112 112),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u49 Z2926 49),Z6268,(R u49 Z2926 49),(R u49 Z2926 49)⟩,⟨Z3764,Z6849,Z3764,Z3764⟩⟩,⟨⟨Z952,(R (R Z5038 u76 76) u112 112),(R Z7727 u94 94),Z952⟩,⟨Z2050,(R Z5683 u112 112),Z2050,Z2050⟩,⟨Z3119,(R Z6430 u44 44),Z3119,Z3119⟩,⟨(R Z4092 u76 76),(R Z7021 u70 70),(R Z4092 u76 76),(R Z4092 u76 76)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4109 u76 76) u120 120),(R Z7035 u70 70),(R u1 Z8 1)⟩,⟨(R Z967 u81 81),(R Z5045 u76 76),Z7738,(R Z967 u81 81)⟩,⟨Z2095,(R (R Z5702 u112 112) u120 120),Z2095,Z2095⟩,⟨Z3124,Z6440,Z3124,Z3124⟩⟩,⟨⟨Z258,Z4532,Z7169,Z258⟩,⟨Z1280,Z5172,Z1280,Z1280⟩,⟨Z2224,Z5942,Z2224,Z2224⟩,⟨Z3357,Z6587,Z3357,Z3357⟩⟩,⟨⟨Z484,Z4800,(R Z7503 u88 88),Z484⟩,⟨(R (R Z1494 u85 85) u94 94),(R (R Z5311 u120 120) u126 126),(R (R Z1494 u85 85) u94 94),(R (R Z1494 u85 85) u94 94)⟩,⟨(R u113 Z2531 113),(R Z6075 u70 70),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3595,Z6735,Z3595,Z3595⟩⟩,⟨⟨(R Z720 u94 94),(R Z4908 u76 76),(R Z7626 u44 44),(R Z720 u94 94)⟩,⟨(R u36 Z1819 36),(R Z5535 u90 90),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u113 Z2943 113),Z6284,(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3774,Z6856,Z3774,Z3774⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4212,(R Z7088 u88 88),(R u1 Z39 1)⟩,⟨(R u82 Z998 82),(R Z5070 u120 120),(R Z7777 u44 44),(R u82 Z998 82)⟩,⟨Z2133,(R Z5746 u126 126),Z2133,Z2133⟩,⟨(R Z3203 u54 54),(R Z6476 u44 44),(R Z3203 u54 54),(R Z3203 u54 54)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4696 u112 112),(R Z7350 u94 94),(R u79 Z335 79)⟩,⟨(R Z1310 u18 18),(R Z5192 u126 126),(R Z1310 u18 18),(R Z1310 u18 18)⟩,⟨Z2318,Z5990,Z2318,Z2318⟩,⟨Z3432,Z6620,Z3432,Z3432⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4822 u90 90) u112 112),(R (R Z7521 u88 88) u94 94),(R u79 Z555 79)⟩,⟨Z1553,(R Z5440 u120 120),Z1553,Z1553⟩,⟨(R u113 Z2633 113),(R Z6114 u88 88),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3641,Z6776,Z3641,Z3641⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4933 u76 76) u112 112),Z7651,(R u79 Z743 79)⟩,⟨(R Z1894 u38 38),(R Z5570 u90 90),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2986,(R Z6323 u85 85),Z2986,Z2986⟩,⟨Z3860,(R (R Z6890 u70 70) u94 94),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4372 u90 90),Z7114,(R u65 Z115 65)⟩,⟨Z1130,(R Z5108 u90 90),Z7822,Z1130⟩,⟨Z2164,(R Z5833 u112 112),Z2164,Z2164⟩,⟨(R u127 Z3253 127),(R Z6518 u94 94),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z378,(R Z4743 u76 76),(R Z7424 u85 85),Z378⟩,⟨Z1397,(R (R Z5232 u90 90) u120 120),Z1397,Z1397⟩,⟨Z2360,Z6016,Z2360,Z2360⟩,⟨Z3500,Z6663,Z3500,Z3500⟩⟩,⟨⟨(R u15 Z631 15),(R Z4848 u126 126),(R Z7543 u88 88),(R u15 Z631 15)⟩,⟨Z1651,Z5488,Z1651,Z1651⟩,⟨(R (R (R Z2696 u100 100) u114 114) u120 120),Z6147,(R (R (R Z2696 u100 100) u114 114) u120 120),(R (R (R Z2696 u100 100) u114 114) u120 120)⟩,⟨Z3686,(R Z6802 u88 88),Z3686,Z3686⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z4972 u76 76) u90 90),Z7686,(R u15 Z760 15)⟩,⟨(R u118 (R u102 Z1967 102) 118),(R Z5595 u120 120),(R u118 (R u102 Z1967 102) 118),(R u118 (R u102 Z1967 102) 118)⟩,⟨(R u127 Z3049 127),(R Z6366 u88 88),(R u127 Z3049 127),(R u127 Z3049 127)⟩,⟨Z3886,(R (R (R Z6948 u70 70) u88 88) u94 94),Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),Z4448,Z7134,(R u36 Z161 36)⟩,⟨Z1200,(R Z5134 u112 112),Z1200,Z1200⟩,⟨Z2180,(R Z5853 u112 112),Z2180,Z2180⟩,⟨(R u63 Z3269 63),(R Z6552 u44 44),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u65 Z437 65),Z4763,(R (R Z7463 u44 44) u85 85),(R u65 Z437 65)⟩,⟨Z1413,(R Z5265 u120 120),Z1413,Z1413⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6051 u70 70),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3553,Z6707,Z3553,Z3553⟩⟩,⟨⟨Z679,Z4887,(R Z7565 u88 88),Z679⟩,⟨(R u102 Z1756 102),(R Z5510 u90 90),(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨Z2878,Z6246,Z2878,Z2878⟩,⟨Z3745,(R Z6833 u94 94),Z3745,Z3745⟩⟩,⟨⟨(R u86 (R u82 Z902 82) 86),(R Z5004 u76 76),(R Z7709 u94 94),(R u86 (R u82 Z902 82) 86)⟩,⟨Z2029,(R Z5648 u112 112),Z2029,Z2029⟩,⟨Z3105,Z6402,Z3105,Z3105⟩,⟨(R Z4036 u112 112),(R (R Z6989 u70 70) u94 94),(R Z4036 u112 112),(R Z4036 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4120 u76 76) u126 126),(R Z7063 u44 44),(R u65 Z20 65)⟩,⟨Z976,(R (R (R Z5051 u76 76) u112 112) u120 120),Z7751,Z976⟩,⟨Z2107,(R Z5728 u112 112),Z2107,Z2107⟩,⟨(R u127 Z3162 127),Z6454,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z4548,(R Z7313 u88 88),(R (R Z271 u22 22) u38 38)⟩,⟨(R (R Z1286 u81 81) u90 90),(R Z5177 u126 126),(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨Z2237,Z5959,Z2237,Z2237⟩,⟨Z3378,Z6592,Z3378,Z3378⟩⟩,⟨⟨(R Z507 u76 76),Z4807,(R (R Z7507 u44 44) u88 88),(R Z507 u76 76)⟩,⟨Z1501,(R Z5420 u90 90),Z1501,Z1501⟩,⟨(R u49 Z2543 49),(R (R Z6082 u44 44) u70 70),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3613,Z6739,Z3613,Z3613⟩⟩,⟨⟨(R u15 Z726 15),(R Z4916 u76 76),(R Z7636 u94 94),(R u15 Z726 15)⟩,⟨(R u36 Z1825 36),(R (R Z5539 u90 90) u120 120),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u113 Z2953 113),(R (R Z6295 u85 85) u88 88),(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3826,Z6865,Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4244 u120 120),(R Z7094 u88 88),(R u65 Z63 65)⟩,⟨Z1005,Z5089,(R Z7782 u44 44),Z1005⟩,⟨Z2141,(R Z5750 u120 120),Z2141,Z2141⟩,⟨(R u63 Z3237 63),Z6492,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4716 u112 112),(R Z7378 u44 44),(R u79 Z344 79)⟩,⟨Z1362,Z5211,Z1362,Z1362⟩,⟨Z2342,Z5996,Z2342,Z2342⟩,⟨Z3439,Z6632,Z3439,Z3439⟩⟩,⟨⟨Z577,Z4827,(R (R Z7526 u44 44) u88 88),Z577⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5450 u112 112),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2645,(R Z6126 u94 94),Z2645,Z2645⟩,⟨Z3656,(R Z6786 u85 85),Z3656,Z3656⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z4952 u76 76) u90 90),Z7660,(R u79 Z747 79)⟩,⟨(R u102 Z1901 102),(R Z5575 u90 90),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨Z2991,(R Z6335 u85 85),Z2991,Z2991⟩,⟨Z3866,(R Z6897 u70 70),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4392 u90 90),(R Z7119 u94 94),(R u65 Z126 65)⟩,⟨Z1154,(R Z5113 u90 90),Z7827,Z1154⟩,⟨Z2168,(R Z5839 u112 112),Z2168,Z2168⟩,⟨(R u127 Z3257 127),(R Z6531 u94 94),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R (R Z400 u70 70) u88 88),(R (R Z4748 u76 76) u120 120),(R Z7431 u85 85),(R (R Z400 u70 70) u88 88)⟩,⟨Z1401,Z5240,Z1401,Z1401⟩,⟨(R Z2369 u38 38),Z6027,(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨Z3510,(R Z6674 u44 44),Z3510,Z3510⟩⟩,⟨⟨(R u79 Z646 79),(R Z4855 u112 112),(R Z7548 u88 88),(R u79 Z646 79)⟩,⟨(R Z1657 u88 88),(R Z5493 u126 126),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R Z2724 u54 54),(R Z6152 u44 44),(R Z2724 u54 54),(R Z2724 u54 54)⟩,⟨Z3704,(R Z6813 u44 44),Z3704,Z3704⟩⟩,⟨⟨(R u15 Z764 15),(R (R (R Z4976 u76 76) u90 90) u120 120),(R Z7691 u94 94),(R u15 Z764 15)⟩,⟨Z2001,(R Z5605 u120 120),Z2001,Z2001⟩,⟨(R u127 Z3057 127),(R Z6375 u88 88),(R u127 Z3057 127),(R u127 Z3057 127)⟩,⟨(R Z3976 u76 76),(R (R Z6955 u70 70) u88 88),(R Z3976 u76 76),(R Z3976 u76 76)⟩⟩⟩,⟨⟨⟨(R Z188 u76 76),Z4464,Z7144,(R Z188 u76 76)⟩,⟨(R Z1205 u22 22),Z5140,(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨Z2184,(R Z5864 u112 112),Z2184,Z2184⟩,⟨(R u63 Z3273 63),Z6559,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4767 u126 126),(R Z7470 u85 85),(R u65 Z447 65)⟩,⟨Z1425,Z5292,Z1425,Z1425⟩,⟨(R Z2475 u44 44),(R Z6056 u70 70),(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨Z3560,(R (R Z6717 u70 70) u88 88),Z3560,Z3560⟩⟩,⟨⟨Z689,(R Z4894 u112 112),(R Z7578 u94 94),Z689⟩,⟨(R u36 Z1774 36),(R Z5516 u90 90),(R u36 Z1774 36),(R u36 Z1774 36)⟩,⟨(R Z2883 u54 54),Z6254,(R Z2883 u54 54),(R Z2883 u54 54)⟩,⟨Z3756,(R Z6838 u94 94),Z3756,Z3756⟩⟩,⟨⟨Z939,(R (R Z5009 u76 76) u120 120),(R Z7715 u94 94),Z939⟩,⟨(R u36 Z2037 36),(R Z5652 u126 126),(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨Z3112,Z6410,Z3112,Z3112⟩,⟨(R Z4052 u76 76),(R Z6997 u70 70),(R Z4052 u76 76),(R Z4052 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4168,(R Z7074 u85 85),(R u65 Z25 65)⟩,⟨Z980,(R (R (R Z5055 u76 76) u120 120) u126 126),Z7758,Z980⟩,⟨Z2112,(R Z5735 u120 120),Z2112,Z2112⟩,⟨Z3183,Z6459,Z3183,Z3183⟩⟩,⟨⟨(R u15 Z308 15),(R Z4640 u120 120),Z7331,(R u15 Z308 15)⟩,⟨Z1292,(R Z5184 u120 120),Z1292,Z1292⟩,⟨Z2271,(R Z5970 u85 85),Z2271,Z2271⟩,⟨Z3394,Z6607,Z3394,Z3394⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),Z4811,(R (R Z7512 u88 88) u94 94),(R (R Z511 u76 76) u90 90)⟩,⟨Z1507,(R (R Z5428 u90 90) u120 120),Z1507,Z1507⟩,⟨(R u49 Z2597 49),(R Z6088 u70 70),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3617,Z6744,Z3617,Z3617⟩⟩,⟨⟨(R u15 Z731 15),(R Z4922 u76 76),(R Z7640 u94 94),(R u15 Z731 15)⟩,⟨(R u36 Z1834 36),(R (R Z5562 u90 90) u112 112),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨Z2961,(R (R Z6306 u85 85) u94 94),Z2961,Z2961⟩,⟨Z3831,(R Z6874 u44 44),Z3831,Z3831⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4320,(R Z7102 u44 44),(R u65 Z70 65)⟩,⟨(R u82 Z1012 82),Z5095,Z7791,(R u82 Z1012 82)⟩,⟨Z2145,Z5818,Z2145,Z2145⟩,⟨(R u63 Z3242 63),(R Z6500 u94 94),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z356,(R Z4732 u126 126),(R (R Z7403 u85 85) u88 88),Z356⟩,⟨Z1388,(R Z5218 u112 112),Z1388,Z1388⟩,⟨Z2347,Z6002,Z2347,Z2347⟩,⟨Z3456,Z6640,Z3456,Z3456⟩⟩,⟨⟨(R Z588 u44 44),(R Z4835 u120 120),(R Z7532 u88 88),(R Z588 u44 44)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5458,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u36 Z2664 36),Z6131,(R u36 Z2664 36),(R u36 Z2664 36)⟩,⟨Z3663,(R Z6793 u88 88),Z3663,Z3663⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z4962 u76 76) u112 112),Z7669,(R u79 Z751 79)⟩,⟨(R u102 Z1952 102),(R Z5579 u90 90),(R u102 Z1952 102),(R u102 Z1952 102)⟩,⟨(R (R Z3015 u90 90) u114 114),(R Z6348 u85 85),(R (R Z3015 u90 90) u114 114),(R (R Z3015 u90 90) u114 114)⟩,⟨Z3875,(R (R Z6927 u44 44) u70 70),Z3875,Z3875⟩⟩⟩,⟨⟨⟨Z139,(R (R Z4408 u90 90) u112 112),(R Z7124 u94 94),Z139⟩,⟨(R Z1180 u88 88),Z5120,(R Z7836 u44 44),(R Z1180 u88 88)⟩,⟨Z2172,Z5845,Z2172,Z2172⟩,⟨(R u127 Z3261 127),Z6536,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R Z404 u88 88),Z4753,(R (R (R Z7439 u44 44) u85 85) u94 94),(R Z404 u88 88)⟩,⟨Z1405,Z5247,Z1405,Z1405⟩,⟨Z2381,(R Z6038 u70 70),Z2381,Z2381⟩,⟨Z3524,(R Z6680 u44 44),Z3524,Z3524⟩⟩,⟨⟨(R u79 Z657 79),Z4876,(R Z7553 u88 88),(R u79 Z657 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5500 u120 120),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u63 Z2820 63),Z6160,(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3719,Z6820,Z3719,Z3719⟩⟩,⟨⟨(R u15 Z768 15),(R Z4984 u76 76),(R Z7696 u94 94),(R u15 Z768 15)⟩,⟨Z2010,(R Z5629 u120 120),Z2010,Z2010⟩,⟨Z3071,(R (R Z6383 u44 44) u88 88),Z3071,Z3071⟩,⟨(R Z3996 u90 90),(R Z6975 u70 70),(R Z3996 u90 90),(R Z3996 u90 90)⟩⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),Z4488,Z7155,(R (R Z193 u76 76) u100 100)⟩,⟨Z1241,(R Z5144 u112 112),Z1241,Z1241⟩,⟨Z2188,(R (R Z5869 u112 112) u120 120),Z2188,Z2188⟩,⟨Z3317,Z6568,Z3317,Z3317⟩⟩,⟨⟨Z455,Z4772,(R Z7489 u88 88),Z455⟩,⟨(R (R Z1441 u76 76) u90 90),Z5296,(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,⟨(R Z2479 u44 44),(R Z6063 u70 70),(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨Z3575,(R Z6722 u70 70),Z3575,Z3575⟩⟩,⟨⟨Z693,(R Z4899 u112 112),(R (R Z7583 u44 44) u94 94),Z693⟩,⟨Z1809,(R (R Z5520 u90 90) u126 126),Z1809,Z1809⟩,⟨(R u49 Z2917 49),Z6262,(R u49 Z2917 49),(R u49 Z2917 49)⟩,⟨Z3761,Z6844,Z3761,Z3761⟩⟩,⟨⟨Z949,(R (R Z5033 u76 76) u120 120),(R (R Z7723 u44 44) u94 94),Z949⟩,⟨(R u36 Z2047 36),(R Z5660 u120 120),(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨Z3116,Z6420,Z3116,Z3116⟩,⟨(R Z4072 u76 76),(R (R Z7017 u44 44) u70 70),(R Z4072 u76 76),(R Z4072 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u81 81),Z4184,(R Z7083 u88 88),(R (R u65 Z34 65) u81 81)⟩,⟨Z990,Z5061,Z7763,Z990⟩,⟨Z2121,(R Z5740 u120 120),Z2121,Z2121⟩,⟨(R Z3198 u54 54),Z6468,(R Z3198 u54 54),(R Z3198 u54 54)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4660 u112 112),(R Z7343 u94 94),(R u15 Z320 15)⟩,⟨Z1300,(R Z5188 u112 112),Z1300,Z1300⟩,⟨(R (R (R Z2294 u76 76) u100 100) u112 112),Z5980,(R (R (R Z2294 u76 76) u100 100) u112 112),(R (R (R Z2294 u76 76) u100 100) u112 112)⟩,⟨Z3412,Z6615,Z3412,Z3412⟩⟩,⟨⟨(R u15 Z519 15),(R Z4815 u90 90),(R (R Z7516 u88 88) u94 94),(R u15 Z519 15)⟩,⟨Z1516,Z5432,Z1516,Z1516⟩,⟨(R u113 Z2622 113),(R Z6099 u70 70),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3632,Z6767,Z3632,Z3632⟩⟩,⟨⟨(R u15 Z737 15),(R Z4926 u76 76),Z7646,(R u15 Z737 15)⟩,⟨Z1871,(R Z5566 u90 90),Z1871,Z1871⟩,⟨Z2978,(R Z6314 u85 85),Z2978,Z2978⟩,⟨Z3848,Z6880,Z3848,Z3848⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4356 u112 112),Z7110,(R u1 Z92 1)⟩,⟨(R Z1044 u22 22),(R Z5101 u126 126),(R Z7809 u44 44),(R Z1044 u22 22)⟩,⟨Z2155,(R Z5825 u120 120),Z2155,Z2155⟩,⟨(R u127 Z3249 127),(R Z6508 u94 94),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z366,(R (R Z4737 u76 76) u90 90),(R (R Z7410 u85 85) u88 88),Z366⟩,⟨Z1393,(R Z5222 u90 90),Z1393,Z1393⟩,⟨Z2352,Z6008,Z2352,Z2352⟩,⟨Z3463,Z6651,Z3463,Z3463⟩⟩,⟨⟨Z618,Z4842,(R Z7538 u88 88),Z618⟩,⟨Z1624,Z5462,Z1624,Z1624⟩,⟨Z2669,Z6139,Z2669,Z2669⟩,⟨Z3670,(R Z6797 u88 88),Z3670,Z3670⟩⟩,⟨⟨(R u79 Z755 79),(R (R Z4966 u76 76) u90 90),Z7677,(R u79 Z755 79)⟩,⟨(R u118 (R u102 Z1958 102) 118),(R (R Z5584 u90 90) u120 120),(R u118 (R u102 Z1958 102) 118),(R u118 (R u102 Z1958 102) 118)⟩,⟨(R u63 Z3024 63),(R (R Z6360 u88 88) u94 94),(R u63 Z3024 63),(R u63 Z3024 63)⟩,⟨Z3881,(R (R (R Z6941 u44 44) u70 70) u85 85),Z3881,Z3881⟩⟩⟩,⟨⟨⟨Z152,Z4424,Z7130,Z152⟩,⟨Z1190,(R Z5126 u126 126),Z1190,Z1190⟩,⟨Z2176,(R (R Z5849 u112 112) u126 126),Z2176,Z2176⟩,⟨(R u63 Z3265 63),Z6544,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u1 Z415 1),Z4757,(R Z7450 u85 85),(R u1 Z415 1)⟩,⟨Z1409,Z5256,Z1409,Z1409⟩,⟨Z2401,(R (R Z6044 u70 70) u85 85),Z2401,Z2401⟩,⟨Z3542,Z6691,Z3542,Z3542⟩⟩,⟨⟨Z669,Z4881,(R (R Z7558 u44 44) u88 88),Z669⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5506 u120 120),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u127 Z2852 127),(R Z6234 u85 85),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3735,(R Z6829 u94 94),Z3735,Z3735⟩⟩,⟨⟨(R (R Z810 u76 76) u112 112),(R Z4991 u76 76),(R Z7702 u94 94),(R (R Z810 u76 76) u112 112)⟩,⟨Z2024,Z5641,Z2024,Z2024⟩,⟨(R Z3096 u44 44),(R Z6391 u88 88),(R Z3096 u44 44),(R Z3096 u44 44)⟩,⟨Z4020,(R (R Z6982 u70 70) u94 94),Z4020,Z4020⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4508,Z7162,(R u1 Z206 1)⟩,⟨Z1260,Z5167,Z1260,Z1260⟩,⟨(R Z2212 u44 44),(R Z5899 u88 88),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3324,Z6576,Z3324,Z3324⟩⟩,⟨⟨Z475,(R Z4781 u120 120),(R Z7498 u88 88),Z475⟩,⟨Z1447,(R (R Z5307 u112 112) u120 120),Z1447,Z1447⟩,⟨(R u49 Z2514 49),(R Z6068 u70 70),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3582,(R Z6728 u70 70),Z3582,Z3582⟩⟩,⟨⟨Z704,(R Z4903 u126 126),Z7596,Z704⟩,⟨(R Z1813 u100 100),(R (R Z5529 u90 90) u120 120),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u49 Z2927 49),Z6272,(R u49 Z2927 49),(R u49 Z2927 49)⟩,⟨Z3765,(R Z6851 u44 44),Z3765,Z3765⟩⟩,⟨⟨Z961,(R (R Z5039 u76 76) u120 120),(R Z7731 u94 94),Z961⟩,⟨(R u102 Z2060 102),(R Z5689 u112 112),(R u102 Z2060 102),(R u102 Z2060 102)⟩,⟨Z3120,(R Z6431 u44 44),Z3120,Z3120⟩,⟨(R Z4096 u76 76),(R (R Z7027 u44 44) u70 70),(R Z4096 u76 76),(R Z4096 u76 76)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4111 u76 76) u120 120),(R Z7054 u88 88),(R u1 Z12 1)⟩,⟨(R Z969 u81 81),(R (R Z5047 u76 76) u112 112),Z7740,(R Z969 u81 81)⟩,⟨Z2096,(R (R Z5704 u112 112) u126 126),Z2096,Z2096⟩,⟨(R u63 Z3127 63),Z6448,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R Z268 u22 22),Z4536,Z7171,(R Z268 u22 22)⟩,⟨(R (R Z1282 u81 81) u90 90),Z5173,(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨Z2229,(R Z5954 u70 70),Z2229,Z2229⟩,⟨Z3372,Z6588,Z3372,Z3372⟩⟩,⟨⟨Z492,Z4801,(R Z7504 u88 88),Z492⟩,⟨(R (R Z1495 u85 85) u94 94),(R Z5312 u126 126),(R (R Z1495 u85 85) u94 94),(R (R Z1495 u85 85) u94 94)⟩,⟨(R u113 Z2532 113),(R Z6076 u70 70),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3596,Z6736,Z3596,Z3596⟩⟩,⟨⟨(R (R Z721 u70 70) u94 94),(R Z4909 u76 76),Z7631,(R (R Z721 u70 70) u94 94)⟩,⟨(R u36 Z1821 36),(R Z5536 u90 90),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u113 Z2946 113),Z6290,(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3793,(R Z6858 u44 44),Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4224,(R (R Z7090 u44 44) u88 88),(R u1 Z40 1)⟩,⟨(R u82 Z999 82),Z5071,Z7778,(R u82 Z999 82)⟩,⟨Z2134,(R (R Z5747 u112 112) u120 120),Z2134,Z2134⟩,⟨(R u63 Z3233 63),Z6479,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z340 79),Z4704,Z7355,(R u79 Z340 79)⟩,⟨Z1341,(R Z5208 u90 90),Z1341,Z1341⟩,⟨Z2319,Z5991,Z2319,Z2319⟩,⟨Z3434,Z6627,Z3434,Z3434⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4823 u90 90) u120 120),(R Z7522 u88 88),(R u79 Z556 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5441,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2634 113),Z6120,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3642,(R (R Z6782 u85 85) u94 94),Z3642,Z3642⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4934 u76 76) u120 120),Z7653,(R u79 Z744 79)⟩,⟨(R Z1896 u38 38),(R (R Z5571 u90 90) u126 126),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2988,(R (R Z6330 u44 44) u85 85),Z2988,Z2988⟩,⟨Z3861,(R Z6891 u70 70),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4376 u90 90),Z7115,(R u65 Z116 65)⟩,⟨Z1133,(R Z5110 u90 90),(R Z7823 u44 44),Z1133⟩,⟨Z2165,(R (R Z5834 u112 112) u126 126),Z2165,Z2165⟩,⟨(R u127 Z3254 127),(R Z6519 u94 94),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z379,(R Z4744 u76 76),(R Z7426 u85 85),Z379⟩,⟨Z1398,(R Z5233 u90 90),Z1398,Z1398⟩,⟨Z2361,Z6018,Z2361,Z2361⟩,⟨Z3501,Z6664,Z3501,Z3501⟩⟩,⟨⟨(R u15 Z633 15),Z4852,(R Z7545 u88 88),(R u15 Z633 15)⟩,⟨(R (R Z1653 u88 88) u94 94),(R Z5490 u112 112),(R (R Z1653 u88 88) u94 94),(R (R Z1653 u88 88) u94 94)⟩,⟨(R (R (R Z2699 u100 100) u114 114) u120 120),Z6148,(R (R (R Z2699 u100 100) u114 114) u120 120),(R (R (R Z2699 u100 100) u114 114) u120 120)⟩,⟨Z3697,(R Z6803 u88 88),Z3697,Z3697⟩⟩,⟨⟨(R u15 Z761 15),(R (R Z4973 u76 76) u90 90),(R Z7688 u94 94),(R u15 Z761 15)⟩,⟨(R u102 (R Z1972 u70 70) 102),(R Z5597 u126 126),(R u102 (R Z1972 u70 70) 102),(R u102 (R Z1972 u70 70) 102)⟩,⟨(R u127 Z3050 127),(R Z6371 u88 88),(R u127 Z3050 127),(R u127 Z3050 127)⟩,⟨(R Z3918 u90 90),(R (R Z6949 u70 70) u88 88),(R Z3918 u90 90),(R Z3918 u90 90)⟩⟩⟩,⟨⟨⟨Z162,Z4452,Z7136,Z162⟩,⟨Z1201,(R Z5135 u120 120),Z1201,Z1201⟩,⟨Z2181,(R (R Z5857 u112 112) u120 120),Z2181,Z2181⟩,⟨(R u63 Z3270 63),Z6555,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4764 u112 112),(R Z7465 u85 85),(R u65 Z440 65)⟩,⟨Z1414,Z5266,Z1414,Z1414⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6052 u70 70),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3555,Z6708,Z3555,Z3555⟩⟩,⟨⟨Z681,(R Z4888 u126 126),(R Z7567 u94 94),Z681⟩,⟨(R (R Z1762 u100 100) u114 114),(R Z5513 u90 90),(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨(R Z2880 u54 54),Z6248,(R Z2880 u54 54),(R Z2880 u54 54)⟩,⟨Z3746,(R (R Z6834 u44 44) u94 94),Z3746,Z3746⟩⟩,⟨⟨(R (R (R u82 (R Z914 u81 81) 82) u90 90) u114 114),(R Z5005 u76 76),(R Z7712 u94 94),(R (R (R u82 (R Z914 u81 81) 82) u90 90) u114 114)⟩,⟨Z2030,(R (R Z5649 u112 112) u126 126),Z2030,Z2030⟩,⟨Z3108,Z6404,Z3108,Z3108⟩,⟨(R Z4040 u120 120),(R Z6992 u70 70),(R Z4040 u120 120),(R Z4040 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4136 u90 90),Z7067,(R u65 Z21 65)⟩,⟨Z977,(R (R Z5052 u76 76) u112 112),Z7753,Z977⟩,⟨Z2108,(R Z5729 u120 120),Z2108,Z2108⟩,⟨(R u127 Z3163 127),Z6455,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),(R Z4552 u126 126),(R (R Z7315 u44 44) u88 88),(R (R Z272 u22 22) u38 38)⟩,⟨(R Z1287 u81 81),Z5178,(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2238,Z5960,Z2238,Z2238⟩,⟨Z3380,Z6599,Z3380,Z3380⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),Z4808,(R Z7508 u88 88),(R (R Z508 u76 76) u90 90)⟩,⟨Z1503,(R Z5424 u90 90),Z1503,Z1503⟩,⟨(R u49 Z2544 49),(R (R Z6083 u44 44) u70 70),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3614,Z6740,Z3614,Z3614⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z4917 u76 76) u112 112),(R Z7637 u94 94),(R u15 Z727 15)⟩,⟨(R u36 Z1828 36),(R Z5540 u90 90),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u113 Z2955 113),(R (R Z6296 u85 85) u88 88),(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3828,Z6866,Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),(R Z4313 u90 90),Z7095,(R u82 (R u65 Z64 65) 82)⟩,⟨Z1006,Z5090,(R Z7787 u44 44),Z1006⟩,⟨Z2142,(R (R Z5751 u120 120) u126 126),Z2142,Z2142⟩,⟨(R u63 Z3238 63),(R Z6494 u94 94),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z4720 u112 112) u126 126),(R Z7388 u44 44),(R u79 Z346 79)⟩,⟨Z1364,Z5214,Z1364,Z1364⟩,⟨Z2343,Z5998,Z2343,Z2343⟩,⟨Z3451,(R Z6635 u44 44),Z3451,Z3451⟩⟩,⟨⟨Z579,Z4831,(R Z7527 u88 88),Z579⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5451 u120 120),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2647,(R Z6127 u94 94),Z2647,Z2647⟩,⟨Z3658,(R (R Z6788 u44 44) u85 85),Z3658,Z3658⟩⟩,⟨⟨(R u79 Z748 79),(R Z4953 u76 76),(R Z7662 u44 44),(R u79 Z748 79)⟩,⟨(R u102 Z1906 102),(R (R Z5576 u90 90) u126 126),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨Z2994,(R Z6338 u85 85),Z2994,Z2994⟩,⟨Z3868,(R Z6898 u70 70),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4396 u90 90),(R Z7120 u94 94),(R u65 Z127 65)⟩,⟨(R (R Z1176 u85 85) u88 88),(R (R Z5114 u90 90) u126 126),Z7829,(R (R Z1176 u85 85) u88 88)⟩,⟨Z2169,(R Z5840 u120 120),Z2169,Z2169⟩,⟨(R u127 Z3258 127),(R Z6532 u94 94),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R Z401 u70 70),(R Z4749 u76 76),(R (R Z7434 u85 85) u94 94),(R Z401 u70 70)⟩,⟨Z1402,(R Z5243 u112 112),Z1402,Z1402⟩,⟨(R Z2370 u38 38),Z6028,(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨Z3517,(R Z6675 u44 44),Z3517,Z3517⟩⟩,⟨⟨(R u79 Z647 79),(R Z4856 u120 120),(R Z7549 u88 88),(R u79 Z647 79)⟩,⟨Z1659,(R Z5496 u120 120),Z1659,Z1659⟩,⟨Z2806,Z6155,Z2806,Z2806⟩,⟨Z3706,Z6817,Z3706,Z3706⟩⟩,⟨⟨(R u15 Z765 15),(R (R Z4977 u76 76) u90 90),(R (R Z7692 u44 44) u94 94),(R u15 Z765 15)⟩,⟨Z2002,Z5606,Z2002,Z2002⟩,⟨(R u127 Z3061 127),(R Z6376 u88 88),(R u127 Z3061 127),(R u127 Z3061 127)⟩,⟨Z3980,(R (R Z6956 u70 70) u88 88),Z3980,Z3980⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R Z4468 u126 126),Z7152,(R (R Z189 u76 76) u100 100)⟩,⟨(R Z1208 u22 22),Z5141,(R Z1208 u22 22),(R Z1208 u22 22)⟩,⟨Z2185,(R (R Z5865 u112 112) u126 126),Z2185,Z2185⟩,⟨(R u63 Z3274 63),Z6560,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u65 Z449 65),Z4769,(R Z7471 u85 85),(R u65 Z449 65)⟩,⟨Z1427,Z5293,Z1427,Z1427⟩,⟨(R Z2476 u44 44),(R (R Z6059 u70 70) u94 94),(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨Z3561,(R Z6719 u70 70),Z3561,Z3561⟩⟩,⟨⟨Z690,(R Z4895 u120 120),(R Z7579 u94 94),Z690⟩,⟨Z1783,(R (R Z5517 u90 90) u112 112),Z1783,Z1783⟩,⟨Z2884,Z6255,Z2884,Z2884⟩,⟨Z3758,Z6839,Z3758,Z3758⟩⟩,⟨⟨Z940,(R Z5010 u76 76),(R Z7717 u94 94),Z940⟩,⟨Z2038,Z5656,Z2038,Z2038⟩,⟨Z3113,Z6411,Z3113,Z3113⟩,⟨(R Z4056 u76 76),(R Z6998 u70 70),(R Z4056 u76 76),(R Z4056 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4169,(R (R Z7077 u44 44) u85 85),(R u65 Z27 65)⟩,⟨Z987,(R (R Z5056 u76 76) u126 126),(R Z7759 u44 44),Z987⟩,⟨Z2113,Z5736,Z2113,Z2113⟩,⟨Z3184,Z6460,Z3184,Z3184⟩⟩,⟨⟨(R u15 Z309 15),(R Z4648 u126 126),(R Z7332 u94 94),(R u15 Z309 15)⟩,⟨Z1294,Z5185,Z1294,Z1294⟩,⟨(R (R (R Z2290 u76 76) u100 100) u112 112),(R Z5972 u85 85),(R (R (R Z2290 u76 76) u100 100) u112 112),(R (R (R Z2290 u76 76) u100 100) u112 112)⟩,⟨Z3395,Z6608,Z3395,Z3395⟩⟩,⟨⟨Z512,(R Z4812 u126 126),(R (R Z7513 u88 88) u94 94),Z512⟩,⟨Z1510,(R Z5429 u90 90),Z1510,Z1510⟩,⟨(R u49 Z2598 49),(R Z6090 u70 70),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3618,Z6745,Z3618,Z3618⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z4923 u76 76) u90 90),(R Z7642 u94 94),(R u15 Z732 15)⟩,⟨(R u36 Z1837 36),(R (R Z5563 u90 90) u120 120),(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨Z2965,(R (R Z6308 u85 85) u94 94),Z2965,Z2965⟩,⟨Z3832,(R Z6875 u44 44),Z3832,Z3832⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z4324,(R Z7107 u94 94),(R u82 (R u65 Z71 65) 82)⟩,⟨Z1016,(R Z5098 u112 112),Z7795,Z1016⟩,⟨Z2146,(R Z5819 u112 112),Z2146,Z2146⟩,⟨(R u63 Z3244 63),(R Z6503 u94 94),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z359,(R Z4733 u76 76),(R (R (R Z7406 u44 44) u85 85) u88 88),Z359⟩,⟨Z1389,(R Z5219 u120 120),Z1389,Z1389⟩,⟨Z2348,Z6003,Z2348,Z2348⟩,⟨Z3458,Z6642,Z3458,Z3458⟩⟩,⟨⟨(R Z589 u44 44),Z4836,(R (R Z7534 u44 44) u88 88),(R Z589 u44 44)⟩,⟨Z1606,Z5459,Z1606,Z1606⟩,⟨Z2665,Z6132,Z2665,Z2665⟩,⟨Z3665,(R Z6794 u88 88),Z3665,Z3665⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z4963 u76 76) u120 120),Z7670,(R u79 Z752 79)⟩,⟨(R u118 (R u102 Z1953 102) 118),(R (R (R Z5581 u90 90) u112 112) u120 120),(R u118 (R u102 Z1953 102) 118),(R u118 (R u102 Z1953 102) 118)⟩,⟨(R (R (R Z3016 u90 90) u114 114) u126 126),(R Z6350 u88 88),(R (R (R Z3016 u90 90) u114 114) u126 126),(R (R (R Z3016 u90 90) u114 114) u126 126)⟩,⟨Z3878,(R (R Z6936 u70 70) u85 85),Z3878,Z3878⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4412 u90 90) u120 120),(R Z7125 u94 94),Z141⟩,⟨Z1187,Z5122,Z7839,Z1187⟩,⟨Z2173,(R Z5846 u126 126),Z2173,Z2173⟩,⟨(R u127 Z3262 127),Z6539,(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R (R Z405 u70 70) u88 88),(R Z4754 u90 90),(R (R Z7441 u85 85) u94 94),(R (R Z405 u70 70) u88 88)⟩,⟨Z1406,Z5251,Z1406,Z1406⟩,⟨(R u102 Z2383 102),(R Z6040 u70 70),(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨Z3525,(R Z6686 u44 44),Z3525,Z3525⟩⟩,⟨⟨(R u79 Z658 79),Z4878,(R Z7554 u88 88),(R u79 Z658 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5503 u112 112) u120 120),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u63 Z2826 63),Z6165,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3721,Z6822,Z3721,Z3721⟩⟩,⟨⟨(R u79 Z786 79),(R (R Z4987 u76 76) u112 112),(R Z7698 u94 94),(R u79 Z786 79)⟩,⟨Z2015,(R Z5634 u112 112),Z2015,Z2015⟩,⟨Z3086,(R (R Z6384 u44 44) u88 88),Z3086,Z3086⟩,⟨Z4000,(R (R Z6977 u44 44) u70 70),Z4000,Z4000⟩⟩⟩,⟨⟨⟨Z194,Z4496,Z7157,Z194⟩,⟨Z1242,(R Z5145 u120 120),Z1242,Z1242⟩,⟨Z2189,(R (R (R Z5870 u112 112) u120 120) u126 126),Z2189,Z2189⟩,⟨Z3318,Z6572,Z3318,Z3318⟩⟩,⟨⟨Z459,Z4773,(R (R Z7490 u88 88) u94 94),Z459⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z5297 u126 126),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u49 Z2509 49),(R Z6064 u70 70),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3578,(R Z6724 u70 70),Z3578,Z3578⟩⟩,⟨⟨Z694,(R (R Z4900 u112 112) u126 126),(R Z7584 u94 94),Z694⟩,⟨Z1810,(R Z5521 u90 90),Z1810,Z1810⟩,⟨(R u49 Z2920 49),Z6264,(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3762,Z6845,Z3762,Z3762⟩⟩,⟨⟨Z950,(R (R Z5035 u76 76) u126 126),(R (R Z7724 u44 44) u94 94),Z950⟩,⟨(R u36 Z2048 36),Z5661,(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨Z3117,Z6423,Z3117,Z3117⟩,⟨(R Z4076 u76 76),(R Z7018 u70 70),(R Z4076 u76 76),(R Z4076 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z4188 u126 126),(R (R Z7084 u88 88) u94 94),Z35⟩,⟨(R Z994 u18 18),Z5062,Z7765,(R Z994 u18 18)⟩,⟨Z2125,Z5741,Z2125,Z2125⟩,⟨(R Z3199 u54 54),Z6472,(R Z3199 u54 54),(R Z3199 u54 54)⟩⟩,⟨⟨(R u79 Z328 79),Z4676,(R Z7344 u94 94),(R u79 Z328 79)⟩,⟨Z1301,(R (R Z5189 u112 112) u126 126),Z1301,Z1301⟩,⟨Z2295,Z5984,Z2295,Z2295⟩,⟨Z3417,Z6616,Z3417,Z3417⟩⟩,⟨⟨(R u15 Z531 15),(R Z4818 u90 90),(R (R (R Z7517 u44 44) u88 88) u94 94),(R u15 Z531 15)⟩,⟨Z1519,Z5436,Z1519,Z1519⟩,⟨(R u113 Z2623 113),(R Z6100 u70 70),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3635,(R Z6768 u94 94),Z3635,Z3635⟩⟩,⟨⟨(R u15 Z739 15),(R Z4929 u76 76),(R Z7647 u44 44),(R u15 Z739 15)⟩,⟨Z1885,(R Z5567 u90 90),Z1885,Z1885⟩,⟨Z2980,(R Z6318 u85 85),Z2980,Z2980⟩,⟨Z3849,Z6882,Z3849,Z3849⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4360 u120 120),Z7111,(R u1 Z100 1)⟩,⟨(R Z1046 u22 22),(R Z5102 u90 90),(R Z7818 u44 44),(R Z1046 u22 22)⟩,⟨Z2156,(R Z5828 u112 112),Z2156,Z2156⟩,⟨(R u127 Z3250 127),(R Z6512 u94 94),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z369,(R Z4738 u76 76),(R Z7415 u85 85),Z369⟩,⟨Z1394,(R Z5224 u90 90),Z1394,Z1394⟩,⟨Z2354,(R Z6011 u44 44),Z2354,Z2354⟩,⟨Z3465,(R Z6655 u44 44),Z3465,Z3465⟩⟩,⟨⟨(R u15 Z620 15),(R Z4845 u112 112),(R Z7539 u88 88),(R u15 Z620 15)⟩,⟨Z1629,(R Z5463 u126 126),Z1629,Z1629⟩,⟨Z2682,Z6140,Z2682,Z2682⟩,⟨Z3680,(R Z6799 u88 88),Z3680,Z3680⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z4967 u76 76) u90 90),(R Z7678 u44 44),(R u79 Z757 79)⟩,⟨(R u102 Z1961 102),(R (R (R Z5585 u90 90) u120 120) u126 126),(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨(R u63 Z3025 63),(R Z6362 u88 88),(R u63 Z3025 63),(R u63 Z3025 63)⟩,⟨Z3883,(R (R Z6942 u70 70) u85 85),Z3883,Z3883⟩⟩⟩,⟨⟨⟨Z158,Z4428,Z7131,Z158⟩,⟨Z1191,Z5127,Z1191,Z1191⟩,⟨Z2177,(R Z5850 u120 120),Z2177,Z2177⟩,⟨(R u63 Z3266 63),Z6547,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u1 Z424 1),Z4760,(R Z7453 u85 85),(R u1 Z424 1)⟩,⟨Z1410,Z5260,Z1410,Z1410⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z6046 u70 70) u88 88),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3545,Z6692,Z3545,Z3545⟩⟩,⟨⟨Z671,Z4884,(R (R Z7560 u44 44) u88 88),Z671⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5507 u120 120) u126 126),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R (R Z2855 u117 117) u120 120),(R Z6238 u88 88),(R (R Z2855 u117 117) u120 120),(R (R Z2855 u117 117) u120 120)⟩,⟨Z3737,(R Z6830 u94 94),Z3737,Z3737⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4995 u76 76),(R Z7704 u94 94),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2025,(R Z5643 u112 112),Z2025,Z2025⟩,⟨(R Z3097 u44 44),(R Z6392 u88 88),(R Z3097 u44 44),(R Z3097 u44 44)⟩,⟨Z4024,(R (R Z6985 u70 70) u94 94),Z4024,Z4024⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4512 u126 126),(R Z7163 u44 44),(R u1 Z213 1)⟩,⟨Z1273,(R Z5168 u112 112),Z1273,Z1273⟩,⟨(R Z2214 u44 44),Z5907,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3325,Z6580,Z3325,Z3325⟩⟩,⟨⟨Z478,Z4782,(R Z7500 u88 88),Z478⟩,⟨Z1452,(R Z5308 u112 112),Z1452,Z1452⟩,⟨(R u49 Z2515 49),(R Z6070 u70 70),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3585,Z6732,Z3585,Z3585⟩⟩,⟨⟨Z710,(R Z4904 u76 76),(R Z7600 u44 44),Z710⟩,⟨(R Z1814 u100 100),(R Z5530 u90 90),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u49 Z2930 49),(R Z6276 u44 44),(R u49 Z2930 49),(R u49 Z2930 49)⟩,⟨Z3767,Z6852,Z3767,Z3767⟩⟩,⟨⟨(R Z964 u81 81),(R Z5040 u76 76),Z7734,(R Z964 u81 81)⟩,⟨(R (R (R Z2081 u100 100) u112 112) u120 120),(R Z5692 u126 126),(R (R (R Z2081 u100 100) u112 112) u120 120),(R (R (R Z2081 u100 100) u112 112) u120 120)⟩,⟨Z3121,(R Z6432 u44 44),Z3121,Z3121⟩,⟨(R Z4100 u76 76),(R (R Z7028 u44 44) u70 70),(R Z4100 u76 76),(R Z4100 u76 76)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33817 ok33817)
