import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1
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
private def s41428 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3227913) (lf 8560235087493820203028) (lf 57349)) (node (lf 1564815) (lf 9298122862643030704144) (lf 1564815) (lf 1564815)) (node (lf 57729259986953) (lf 9150449850652492824628) (lf 57729259986953) (lf 57729259986953)) (node (lf 66527500754985) (lf 972882535221231672) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 5033517067) (lf 3178821) (lf 1098971775351881770) (lf 5033517067)) (node (lf 11142112669538808283150) (lf 9298059818845317169180) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 1695823) (lf 9150566947541339553850) (lf 1695823) (lf 1695823)) (node (lf 16040911023) (lf 7748299118475156291592) (lf 16040911023) (lf 16040911023))) (node (node (lf 10805715081) (lf 3178869) (lf 8560262128882793775160) (lf 10805715081)) (node (lf 1499191) (lf 927847081589604392) (lf 1499191) (lf 1499191)) (node (lf 12617969311018801217558) (lf 9150666036628746534988) (lf 12617969311018801217558) (lf 12617969311018801217558)) (node (lf 16712130743) (lf 6272559594774731063308) (lf 16712130743) (lf 16712130743))) (node (node (lf 828750302433935496) (lf 837748699420786704) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 35738221977645) (lf 1116994970222805036) (lf 35738221977645) (lf 35738221977645)) (node (lf 105181121517887267174711324) (lf 122604942622732) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (node (lf 68727329235005) (lf 9002983962463372509196) (lf 68727329235005) (lf 68727329235005)))) (node (node (node (lf 1089541) (lf 3391773) (lf 8560054953404329705510) (lf 1089541)) (node (lf 352291) (lf 1134992876326158364) (lf 352291) (lf 352291)) (node (lf 1044953874296258696) (lf 1135006070466052148) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 136905372803273) (lf 1004418178912763974) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 42333143965709) (lf 3490127) (lf 9002839868166017318962) (lf 42333143965709)) (node (lf 16107700398) (lf 9298140883638609985564) (lf 16107700398) (lf 16107700398)) (node (lf 925775) (lf 9150512907644345892928) (lf 925775) (lf 925775)) (node (lf 7852679219) (lf 7305676339897124077576) (lf 7852679219) (lf 7852679219))) (node (node (lf 14161207443) (lf 3416479) (lf 1098989367538040892) (lf 14161207443)) (node (lf 9076653868811560468630) (lf 1117004865827602472) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 5973401673) (lf 1080981565829988436) (lf 5973401673) (lf 5973401673)) (node (lf 113643749955258445950812216) (lf 7453232280287582666764) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 12550627467) (lf 7600869285471334072336) (lf 12550627467) (lf 12550627467)) (node (lf 1581247) (lf 1117002666804314156) (lf 1581247) (lf 1581247)) (node (lf 1585337443753328672) (lf 1044957719029415956) (lf 1585337443753328672) (lf 1585337443753328672)) (node (lf 1007735) (lf 9002758786880050085908) (lf 1007735) (lf 1007735)))) (node (node (node (lf 2617319431) (lf 3309867) (lf 909818389160493094) (lf 2617319431)) (node (lf 127005875298439) (lf 7084360458003596869660) (lf 127005875298439) (lf 127005875298439)) (node (lf 120410416439435) (lf 7527172402059630149686) (lf 120410416439435) (lf 120410416439435)) (node (lf 16846250187) (lf 1099000918718709842) (lf 16846250187) (lf 16846250187))) (node (node (lf 112710479093893) (lf 3359067) (lf 8560235103986494619698) (lf 112710479093893)) (node (lf 102816619585683) (lf 136347495268392) (lf 102816619585683) (lf 102816619585683)) (node (lf 12470512451469814947858) (lf 8043708267617806041160) (lf 12470512451469814947858) (lf 12470512451469814947858)) (node (lf 68727597867109) (lf 7748461248061741924360) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 99516339626131) (lf 1116999922052169780) (lf 9003002008747719229510) (lf 99516339626131)) (node (lf 136901614297269) (lf 1135039055815114792) (lf 136901614297269) (lf 136901614297269)) (node (lf 12765696388745191374922) (lf 122606687084582) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 141303956185273) (lf 7748434228663000907788) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 86322065875085) (lf 7527136352371890192400) (lf 86322065875085) (lf 86322065875085)) (node (lf 5704884297) (lf 1080981565829988396) (lf 5704884297) (lf 5704884297)) (node (lf 1089999768121016514) (lf 1004421475300212774) (lf 1089999768121016514) (lf 1089999768121016514)) (node (lf 1958111) (lf 7969795161945964691476) (lf 1958111) (lf 1958111)))) (node (node (node (lf 40134926016521) (lf 3178809) (lf 9003056034351061729318) (lf 40134926016521)) (node (lf 90068884532267569981440010) (lf 9150422815860589019164) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 761933) (lf 8043645209526441345082) (lf 761933) (lf 761933)) (node (lf 110016824868412175078228012) (lf 630578718649188360) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 13892706443) (lf 3260771) (lf 990893079265771576) (lf 13892706443)) (node (lf 64325255864341) (lf 900819985864507432) (lf 64325255864341) (lf 64325255864341)) (node (lf 6241853525) (lf 9298276015816687157320) (lf 6241853525) (lf 6241853525)) (node (lf 136905641205941) (lf 891787500258377736) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 14429905047) (lf 9150287701274697891856) (lf 1098993765584830546) (lf 14429905047)) (node (lf 138001260044443) (lf 1135006070465789996) (lf 138001260044443) (lf 138001260044443)) (node (lf 1810525) (lf 122604674187272) (lf 1810525) (lf 1810525)) (node (lf 16980599019) (lf 990868890009960460) (lf 16980599019) (lf 16980599019))) (node (node (lf 221199) (lf 8855355968876922372112) (lf 221199) (lf 221199)) (node (lf 127007083520135) (lf 963865983540953134) (lf 127007083520135) (lf 127007083520135)) (node (lf 7449927751) (lf 1004403883919212594) (lf 7449927751) (lf 7449927751)) (node (lf 17249050865) (lf 945837291111677972) (lf 17249050865) (lf 17249050865))))) (node (node (node (node (lf 90119) (lf 3178765) (lf 8560262109091584475156) (lf 90119)) (node (lf 4362346525) (lf 9298275985030361579536) (lf 4362346525) (lf 4362346525)) (node (lf 7047159881) (lf 900818887158333492) (lf 7047159881) (lf 7047159881)) (node (lf 66527500509225) (lf 1099000916973879352) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 13624254603) (lf 3293509) (lf 9002920928561263624234) (lf 13624254603)) (node (lf 11745452175) (lf 8043699236229295472668) (lf 11745452175) (lf 11745452175)) (node (lf 131405532717255) (lf 7600959383852160712768) (lf 131405532717255) (lf 131405532717255)) (node (lf 62129856946281) (lf 666607518889443336) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1812111379) (lf 3309941) (lf 9003002001051137835064) (lf 1812111379)) (node (lf 93696104730989123407757334) (lf 1135012667535654952) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 135804250415315) (lf 981897974504915022) (lf 135804250415315) (lf 135804250415315)) (node (lf 16577781943) (lf 7305577262904345001996) (lf 16577781943) (lf 16577781943))) (node (node (lf 972878685320429704) (lf 927820693310373904) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 68723839311917) (lf 927847081589604396) (lf 68723839311917) (lf 68723839311917)) (node (lf 139103053652125) (lf 860280997248581652) (lf 139103053652125) (lf 139103053652125)) (node (lf 114852675792889672121417788) (lf 1044912086612508684) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 1409392645) (lf 3408159) (lf 7748434242956652068902) (lf 1409392645)) (node (lf 1867956) (lf 864776894657429532) (lf 1867956) (lf 1867956)) (node (lf 58829979639883) (lf 9150566944242804670516) (lf 58829979639883) (lf 58829979639883)) (node (lf 1117020816129425608) (lf 122608834936902) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 80999653353768227677749252) (lf 3162451) (lf 972875381952970802) (lf 80999653353768227677749252)) (node (lf 16107700368) (lf 95660598984744) (lf 16107700368) (lf 16107700368)) (node (lf 925773) (lf 9298140903429819285568) (lf 925773) (lf 925773)) (node (lf 16846332147) (lf 765686710691774472) (lf 16846332147) (lf 16846332147))) (node (node (lf 7748434236364146507923) (lf 3359103) (lf 990910671452045372) (lf 7748434236364146507923)) (node (lf 66524279136309) (lf 1117005965339246632) (lf 66524279136309) (lf 66524279136309)) (node (lf 8120901717) (lf 1117012562409111636) (lf 8120901717) (lf 8120901717)) (node (lf 136905775554793) (lf 9002758782482003574796) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1286173) (lf 8855247882485865283600) (lf 1286173) (lf 1286173)) (node (lf 1581121) (lf 1080976068271767596) (lf 1581121) (lf 1581121)) (node (lf 876647) (lf 1098983322371915796) (lf 876647) (lf 876647)) (node (lf 2105595) (lf 7305676346494193844244) (lf 2105595) (lf 2105595)))) (node (node (node (lf 9597689991) (lf 3359023) (lf 91266713354278) (lf 9597689991)) (node (lf 126456052375686) (lf 9150395794262824747036) (lf 126456052375686) (lf 126456052375686)) (node (lf 8634058123378647646346) (lf 918834385179476022) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 62129722712109) (lf 1099000919121363032) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 918820095555379338) (lf 3244381) (lf 972875383295377458) (lf 918820095555379338)) (node (lf 1089973376620331187) (lf 1116988373152940072) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 981902380672499858) (lf 963880277192114248) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 68727329169461) (lf 828737105475076104) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 99516339626117) (lf 1080977167783411747) (lf 9002956974950468698186) (lf 99516339626117)) (node (lf 136902151184565) (lf 900815587817930796) (lf 136902151184565) (lf 136902151184565)) (node (lf 121510733439179) (lf 1004384089891045384) (lf 121510733439179) (lf 121510733439179)) (node (lf 9445854497302812360888) (lf 828739301277106188) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 121506840682645) (lf 9150449830861283524624) (lf 121506840682645) (lf 121506840682645)) (node (lf 1459221260487163908) (lf 1135026961187029036) (lf 1459221260487163908) (lf 1459221260487163908)) (node (lf 860261) (lf 105014501408806) (lf 860261) (lf 860261)) (node (lf 2105473) (lf 9002812830075578630164) (lf 2105473) (lf 2105473)))) (node (node (node (lf 9740205152083120300038) (lf 3359035) (lf 801734199408476202) (lf 9740205152083120300038)) (node (lf 102266259726474) (lf 7600923335263932383260) (lf 102266259726474) (lf 102266259726474)) (node (lf 7315496973) (lf 7527172404258653405242) (lf 7315496973) (lf 7315496973)) (node (lf 7584210991) (lf 7969624018563054534664) (lf 7584210991) (lf 7584210991))) (node (node (lf 7600842263877932630150) (lf 3211625) (lf 7969885253729721565240) (lf 7600842263877932630150)) (node (lf 11363716799950966136852) (lf 1080963973643681832) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 7852499029) (lf 8855365009061525962828) (lf 7852499029) (lf 7852499029)) (node (lf 1135043461982863540) (lf 8117513223126915891208) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 12416376969) (lf 819734300642836496) (lf 9003056061838852423768) (lf 12416376969)) (node (lf 1126004372998013082) (lf 100061195714604) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 6241869853) (lf 1004384090159480844) (lf 6241869853) (lf 6241869853)) (node (lf 16846315707) (lf 7453376395475658784780) (lf 16846315707) (lf 16846315707))) (node (node (lf 1319067) (lf 7896134284241535614992) (lf 1319067) (lf 1319067)) (node (lf 7896134315035445444742) (lf 7379517383576880857140) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16577798375) (lf 1004418177570586674) (lf 16577798375) (lf 16577798375)) (node (lf 17248952513) (lf 81371108704276) (lf 17248952513) (lf 17248952513))))) (node (node (node (node (lf 1106053) (lf 3408145) (lf 990873289130475540) (lf 1106053)) (node (lf 532513) (lf 837755296490520604) (lf 532513) (lf 532513)) (node (lf 57730333745161) (lf 918833285667848244) (lf 57730333745161) (lf 57730333745161)) (node (lf 108807751488355205487591464) (lf 120959097602108) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 13624369291) (lf 3227975) (lf 9002983978956046925866) (lf 13624369291)) (node (lf 16040452239) (lf 927827290783072284) (lf 16040452239) (lf 16040452239)) (node (lf 1071978770998050958) (lf 9298059838636526469184) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 7584194665) (lf 747672308961034248) (lf 7584194665) (lf 7584194665))) (node (node (lf 3422773267) (lf 3424633) (lf 909835981346619452) (lf 3422773267)) (node (lf 101717107859607) (lf 963880277192015912) (lf 101717107859607) (lf 101717107859607)) (node (lf 9076798002144061571270) (lf 8043744299713359953998) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 66528440393833) (lf 8117234002149041668108) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 6107144219) (lf 1116971880478507024) (lf 6107144219) (lf 6107144219)) (node (lf 68723570810909) (lf 1080969471201902636) (lf 68723570810909) (lf 68723570810909)) (node (lf 1135028616763637916) (lf 81368088805396) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 1153060609606975708) (lf 6567788569145960087572) (lf 1153060609606975708) (lf 1153060609606975708)))) (node (node (node (lf 10000343173) (lf 3309863) (lf 9002812839971183280166) (lf 10000343173)) (node (lf 1368103) (lf 85767544471580) (lf 1368103) (lf 1368103)) (node (lf 12175328519691929477130) (lf 8855274924974350483510) (lf 12175328519691929477130) (lf 12175328519691929477130)) (node (lf 7449976939) (lf 1004423676739420234) (lf 7449976939) (lf 7449976939))) (node (node (lf 81000834017453136196747268) (lf 3391829) (lf 1098976173398392882) (lf 81000834017453136196747268)) (node (lf 92487031319406406334308386) (lf 105557411594280) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 925713) (lf 7600977402648716738632) (lf 925713) (lf 925713)) (node (lf 16577880243) (lf 7748434226463977652232) (lf 16577880243) (lf 16577880243))) (node (node (lf 10182836931262867980292) (lf 3506559) (lf 1044956066809086012) (lf 10182836931262867980292)) (node (lf 35737953542185) (lf 136347495596072) (lf 35737953542185) (lf 35737953542185)) (node (lf 14564384969) (lf 1135043453861691476) (lf 14564384969) (lf 14564384969)) (node (lf 136905775325369) (lf 7305676342096147333132) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 51131384569877) (lf 9150404794865009737744) (lf 51131384569877) (lf 51131384569877)) (node (lf 11806492703664705568800) (lf 1080977167783411756) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 13060808272824844976162) (lf 1004400584578973734) (lf 13060808272824844976162) (lf 13060808272824844976162)) (node (lf 2105535) (lf 8560054943508725055508) (lf 2105535) (lf 2105535)))) (node (node (node (lf 11208351879) (lf 3277107) (lf 909818391442309158) (lf 11208351879)) (node (lf 57728185999369) (lf 7527091322972686172188) (lf 57728185999369) (lf 57728185999369)) (node (lf 6241755211) (lf 1080963973643927606) (lf 6241755211) (lf 6241755211)) (node (lf 68727060930637) (lf 127558314983528) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 3154255887) (lf 3440993) (lf 9003001997752602951730) (lf 3154255887)) (node (lf 1482805) (lf 900818886352863272) (lf 1482805) (lf 1482805)) (node (lf 5973385299) (lf 1135017065582329928) (lf 5973385299) (lf 5973385299)) (node (lf 112434528969722038816768052) (lf 945830694041911304) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 1237139) (lf 6862891436130552741904) (lf 9003056054142271029322) (lf 1237139)) (node (lf 1531963) (lf 819754091852234796) (lf 1531963) (lf 1531963)) (node (lf 121510733373595) (lf 1004400582565707784) (lf 121510733373595) (lf 121510733373595)) (node (lf 9445854496202495295672) (lf 8117396131735627300876) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 8117288054694580748428) (lf 900799095949033488) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 12027736550504854519879) (lf 810743596075876398) (lf 12027736550504854519879) (lf 12027736550504854519879)) (node (lf 16443580645) (lf 1004403883382341674) (lf 16443580645) (lf 16443580645)) (node (lf 8658067521) (lf 7748461254658811691028) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 13490004103) (lf 3350935) (lf 8560118005998136262698) (lf 13490004103)) (node (lf 1053944579064422538) (lf 9150449837458353291292) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 59929625468941) (lf 9298059835337991585850) (lf 59929625468941) (lf 59929625468941)) (node (lf 7449731119) (lf 9002641686692668473352) (lf 7449731119) (lf 7449731119))) (node (node (lf 18143082815497) (lf 3178861) (lf 8117477220718175928376) (lf 18143082815497)) (node (lf 12148170901) (lf 900822184887795752) (lf 12148170901) (lf 12148170901)) (node (lf 102762974726248130400632852) (lf 981896874993287244) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2023543) (lf 972852293551194120) (lf 2023543) (lf 2023543))) (node (node (lf 14563942549) (lf 918813493921382416) (lf 1098999263142969436) (lf 14563942549)) (node (lf 35738222026781) (lf 1135007169977434156) (lf 35738222026781) (lf 35738222026781)) (node (lf 6241820749) (lf 1004400582834143244) (lf 6241820749) (lf 6241820749)) (node (lf 9298289549712696230074) (lf 7969903243938975268876) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1826977) (lf 9298086833846011674640) (lf 1826977) (lf 1826977)) (node (lf 1646665) (lf 837768492375031860) (lf 1646665) (lf 1646665)) (node (lf 16040911015) (lf 105015306715186) (lf 16040911015) (lf 16040911015)) (node (lf 3195139) (lf 9002902902068126203924) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 1138823) (lf 3277077) (lf 1098959680724369428) (lf 1138823)) (node (lf 1319057) (lf 927827290380107804) (lf 1319057) (lf 1319057)) (node (lf 128107668906121) (lf 8855364995867386429492) (lf 128107668906121) (lf 128107668906121)) (node (lf 136904835915977) (lf 14966161468) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 15944059559947) (lf 3162443) (lf 828760191998033970) (lf 15944059559947)) (node (lf 16174817455) (lf 981870486714220572) (lf 16174817455) (lf 16174817455)) (node (lf 7583948877) (lf 9150503900445091135552) (lf 7583948877) (lf 7583948877)) (node (lf 140753663541480) (lf 9002758780282980319240) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 10403094675) (lf 3187075) (lf 1098987168514752572) (lf 10403094675)) (node (lf 7010591510958326464662) (lf 1135017065582231592) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9076798001593970114710) (lf 9150666037728258162766) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 66528306077753) (lf 6272640659568023879692) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 12550643867) (lf 6862999522521609830416) (lf 12550643867) (lf 12550643867)) (node (lf 532543) (lf 927851479636181036) (lf 532543) (lf 532543)) (node (lf 1827031) (lf 1004413777510744084) (lf 1827031) (lf 1827031)) (node (lf 139105000128732) (lf 7969741118750436147220) (lf 139105000128732) (lf 139105000128732)))) (node (node (node (lf 1220741) (lf 3522857) (lf 8560118003799113007142) (lf 1220741)) (node (lf 88859811120682653817520134) (lf 1116978477548273692) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 129207314784459) (lf 7600923349557583544374) (lf 129207314784459) (lf 129207314784459)) (node (lf 7449960523) (lf 1004421478253002834) (lf 7449960523) (lf 7449960523))) (node (node (lf 112710479093899) (lf 3424599) (lf 909824988512075826) (lf 112710479093899)) (node (lf 100617462112403) (lf 5637505064) (lf 100617462112403) (lf 100617462112403)) (node (lf 63228026200147) (lf 9150503904843137646664) (lf 63228026200147) (lf 63228026200147)) (node (lf 9224480056519836713138) (lf 9002812823478508863496) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 83418980840616371454885892) (lf 131948911853603) (lf 1099005860212703292) (lf 83418980840616371454885892)) (node (lf 11511308769138242404404) (lf 1080983764853276712) (lf 11511308769138242404404) (lf 11511308769138242404404)) (node (lf 1794139) (lf 9298239996915272777818) (lf 1794139) (lf 1794139)) (node (lf 136905641238745) (lf 9002776796880513089548) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 85837127663781805736280084) (lf 8855274904083629555728) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1153027620231119008) (lf 119852807913516) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1876163) (lf 122606687060006) (lf 1876163) (lf 1876163)) (node (lf 2056383) (lf 801722101559345172) (lf 2056383) (lf 2056383)))) (node (node (node (lf 13356032135) (lf 3424565) (lf 972868786225610790) (lf 13356032135)) (node (lf 32438747504683) (lf 7379535384781250838556) (lf 32438747504683) (lf 32438747504683)) (node (lf 5167996941) (lf 9298276005921082507318) (lf 5167996941) (lf 5167996941)) (node (lf 110016824881924623630630988) (lf 6124949611188743929864) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 9731956871) (lf 3539297) (lf 891813885987225656) (lf 9731956871)) (node (lf 64325524299827) (lf 1116991671687872552) (lf 64325524299827) (lf 64325524299827)) (node (lf 51132995624981) (lf 8855419050058031251528) (lf 51132995624981) (lf 51132995624981)) (node (lf 136905641320629) (lf 74774038937608) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 12282159251) (lf 7600761199080276983824) (lf 8560280157574954451026) (lf 12282159251)) (node (lf 94905178124558541550600218) (lf 98961684070444) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 8191345281055680184474) (lf 1004418174752014344) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 8389615675) (lf 891789696731414540) (lf 8389615675) (lf 8389615675))) (node (node (lf 990879889489035404) (lf 9298059812248247402512) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 118211393167559) (lf 7527172397661583638574) (lf 118211393167559) (lf 118211393167559)) (node (lf 7449944167) (lf 1004421475568648234) (lf 7449944167) (lf 7449944167)) (node (lf 1056881) (lf 828743702544842772) (lf 1056881) (lf 1056881)))) (node (node (node (lf 900799099506311300) (lf 3473729) (lf 972870983906459690) (lf 900799099506311300)) (node (lf 59927477723149) (lf 900805693018800156) (lf 59927477723149) (lf 59927477723149)) (node (lf 13758972044) (lf 1080966172667183162) (lf 13758972044) (lf 13758972044)) (node (lf 16175194287) (lf 6789068426640514777096) (lf 16175194287) (lf 16175194287))) (node (node (lf 9731956873) (lf 3309933) (lf 8560235107285029503032) (lf 9731956873)) (node (lf 16443187381) (lf 1116994970222805032) (lf 16443187381) (lf 16443187381)) (node (lf 65426915254343) (lf 8855401037858544992332) (lf 65426915254343) (lf 65426915254343)) (node (lf 7986667575) (lf 1044909887589253128) (lf 7986667575) (lf 7986667575))) (node (node (lf 12416458889) (lf 1116971880478474256) (lf 12416458889) (lf 12416458889)) (node (lf 68723570860085) (lf 927843783054671916) (lf 68723570860085) (lf 68723570860085)) (node (lf 6241755165) (lf 1004418175020449804) (lf 6241755165) (lf 6241755165)) (node (lf 70926889558125) (lf 9002956940865608237068) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 1826971) (lf 1116971880478834704) (lf 1826971) (lf 1826971)) (node (lf 4899528713) (lf 7527136372163099492404) (lf 4899528713) (lf 4899528713)) (node (lf 9076870068535266164902) (lf 122607895019576) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3318163) (lf 909808495837659156) (lf 3318163) (lf 3318163)))))) (node (node (node (node (node (lf 90117) (lf 3260681) (lf 945837292856688660) (lf 90117)) (node (lf 1826959) (lf 9298140877041540218896) (lf 1826959) (lf 1826959)) (node (lf 729161) (lf 9298023803242437673012) (lf 729161) (lf 729161)) (node (lf 66528037642313) (lf 1004421476508172344) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 9597722763) (lf 3195205) (lf 8560181056392919564330) (lf 9597722763)) (node (lf 11142328850567594852366) (lf 7600977378459460927516) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 5302214727) (lf 9298239979323086733370) (lf 5302214727) (lf 5302214727)) (node (lf 16040714415) (lf 7969660047360073564168) (lf 16040714415) (lf 16040714415))) (node (node (lf 720655664502898824) (lf 3195253) (lf 972878681830260792) (lf 720655664502898824)) (node (lf 31339772796967) (lf 105558753935400) (lf 31339772796967) (lf 31339772796967)) (node (lf 12618104419557713788950) (lf 9298239989218691383372) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 16577880279) (lf 6567707499954620760076) (lf 16577880279) (lf 16577880279))) (node (node (lf 972865490509791368) (lf 864770297587662864) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 35738221977629) (lf 1135009369000722476) (lf 35738221977629) (lf 35738221977629)) (node (lf 139103053766861) (lf 1099000914021089292) (lf 139103053766861) (lf 139103053766861)) (node (lf 68726792364093) (lf 8560280119092047478796) (lf 68726792364093) (lf 68726792364093)))) (node (node (node (lf 872488965) (lf 3490077) (lf 765703203366191142) (lf 872488965)) (node (lf 417827) (lf 810733698323677212) (lf 417827) (lf 417827)) (node (lf 1044953874296258696) (lf 8855401024664405458996) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 9150666052579048063176) (lf 1004421477447696454) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 42334217707533) (lf 3178833) (lf 891810587452342322) (lf 42334217707533)) (node (lf 16107552912) (lf 9150666010240467468316) (lf 16107552912) (lf 16107552912)) (node (lf 647185) (lf 1080969471202066496) (lf 647185) (lf 647185)) (node (lf 8255332403) (lf 7453250292487068925960) (lf 8255332403) (lf 8255332403))) (node (node (lf 12013756563) (lf 3441021) (lf 990907372917112892) (lf 12013756563)) (node (lf 1515577) (lf 1135019264605519912) (lf 1515577) (lf 1515577)) (node (lf 8120901719) (lf 1117010363385823316) (lf 8120901719) (lf 8120901719)) (node (lf 113643491687329514818043960) (lf 7969741114352389636108) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 14698111115) (lf 810727103401459728) (lf 14698111115) (lf 14698111115)) (node (lf 1564859) (lf 1135017065582231596) (lf 1564859) (lf 1564859)) (node (lf 843877) (lf 81371108728852) (lf 843877) (lf 843877)) (node (lf 1007727) (lf 6567806583544469602324) (lf 1007727) (lf 1007727)))) (node (node (node (lf 4764803079) (lf 3391789) (lf 972868784883204134) (lf 4764803079)) (node (lf 100067236438150) (lf 7379508363183486566428) (lf 100067236438150) (lf 100067236438150)) (node (lf 8634058124478226456770) (lf 900819986669961270) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 16846250155) (lf 1004423677678944344) (lf 16846250155) (lf 16846250155))) (node (node (lf 702640716170477700) (lf 3391835) (lf 945853785531105330) (lf 702640716170477700)) (node (lf 133603213631667) (lf 138546786959400) (lf 133603213631667) (lf 133603213631667)) (node (lf 12470512453668838203410) (lf 8855365006862502707272) (lf 12470512453668838203410) (lf 12470512453668838203410)) (node (lf 68727597867093) (lf 7969822176946659196936) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 10537312389) (lf 927851479636181027) (lf 1044943972449714246) (lf 10537312389)) (node (lf 12953526455) (lf 1135043453861691432) (lf 12953526455) (lf 12953526455)) (node (lf 12765561280206010400794) (lf 122608834625599) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 141303956054201) (lf 8560090967907697573900) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 121506572230805) (lf 7600923328666862616592) (lf 121506572230805) (lf 121506572230805)) (node (lf 1459221260487196744) (lf 1117010363385823276) (lf 1459221260487196744) (lf 1459221260487196744)) (node (lf 1876069) (lf 1004423674323501094) (lf 1876069) (lf 1876069)) (node (lf 1958079) (lf 8117369114535909539860) (lf 1958079) (lf 1958079)))) (node (node (node (lf 9740205138888510980100) (lf 3277113) (lf 1098969576329019430) (lf 9740205138888510980100)) (node (lf 102816082649227) (lf 9297996768450533867548) (lf 102816082649227) (lf 102816082649227)) (node (lf 893005) (lf 8855301948771138011194) (lf 893005) (lf 893005)) (node (lf 110016824881924623227781164) (lf 7305541231908302716936) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 11745222791) (lf 3309923) (lf 1044936275599523896) (lf 11745222791)) (node (lf 64325524299797) (lf 918834384642424872) (lf 64325524299797) (lf 64325524299797)) (node (lf 7852466261) (lf 927853679062138956) (lf 7852466261) (lf 7852466261)) (node (lf 139104664461493) (lf 9002902895471056437256) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 10134659209) (lf 9297861653864642740240) (lf 8560280160873489334360) (lf 10134659209)) (node (lf 855786745484361882) (lf 864791188308672556) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 6241869909) (lf 1098983321566609416) (lf 6241869909) (lf 6241869909)) (node (lf 16980599003) (lf 1044912086343712780) (lf 16980599003) (lf 16980599003))) (node (node (lf 188431) (lf 9150503874056812068880) (lf 188431) (lf 188431)) (node (lf 127008023109831) (lf 1116988373153251374) (lf 127008023109831) (lf 127008023109831)) (node (lf 7986798663) (lf 97860763222066) (lf 7986798663) (lf 7986798663)) (node (lf 17249050817) (lf 972858889278554132) (lf 17249050817) (lf 17249050817))))) (node (node (node (node (lf 155655) (lf 3244301) (lf 972858890620960788) (lf 155655)) (node (lf 270365) (lf 85764860084252) (lf 270365) (lf 270365)) (node (lf 5973286921) (lf 8855337974269622157364) (lf 5973286921) (lf 5973286921)) (node (lf 108807751488355205487820872) (lf 122608834625596) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 11476787339) (lf 3342661) (lf 9002956957358282653738) (lf 11476787339)) (node (lf 16040452267) (lf 8855355975473992138780) (lf 16040452267) (lf 16040452267)) (node (lf 113813078204559) (lf 900825484228100160) (lf 113813078204559) (lf 113813078204559)) (node (lf 7584211053) (lf 9002677715489687502856) (lf 7584211053) (lf 7584211053))) (node (node (lf 3422724115) (lf 3342709) (lf 1044936275868319800) (lf 3422724115)) (node (lf 101717107957927) (lf 918844280247222312) (lf 101717107957927) (lf 101717107957927)) (node (lf 119311441748119) (lf 1080977167783460942) (lf 119311441748119) (lf 119311441748119)) (node (lf 16577650871) (lf 7453151215494289850380) (lf 16577650871) (lf 16577650871))) (node (node (lf 972878685320413320) (lf 79170474704912) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 68723839311901) (lf 105558753935404) (lf 68723839311901) (lf 68723839311901)) (node (lf 138553297944780) (lf 1004396185324437524) (lf 138553297944780) (lf 138553297944780)) (node (lf 114852675792886373586534460) (lf 9003056020057410568204) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))) (node (node (node (lf 106501) (lf 3440927) (lf 8117369124431514189862) (lf 106501)) (node (lf 1867908) (lf 900805692213264412) (lf 1867908) (lf 1867908)) (node (lf 50033081278475) (lf 9150666023434607001652) (lf 50033081278475) (lf 50033081278475)) (node (lf 1117024664621465800) (lf 1099000917913403462) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 81000833945388945089052676) (lf 3277139) (lf 990889780730888242) (lf 81000833945388945089052676)) (node (lf 1466419) (lf 98959536521256) (lf 1466419) (lf 1466419)) (node (lf 630801) (lf 9150666030031676768320) (lf 630801) (lf 630801)) (node (lf 16443662547) (lf 9002776794681489833992) (lf 16443662547) (lf 16443662547))) (node (node (lf 1220629) (lf 3383707) (lf 1044953867785797692) (lf 1220629)) (node (lf 35737953558569) (lf 1135020364117164072) (lf 35737953558569) (lf 35737953558569)) (node (lf 8120901705) (lf 1135026961187029076) (lf 8120901705) (lf 8120901705)) (node (lf 136905775554777) (lf 6567806579146423091212) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 51129505521677) (lf 9150395787665754980368) (lf 51129505521677) (lf 51129505521677)) (node (lf 11806492703664705601592) (lf 1117004865827602476) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 942183) (lf 1099000914557960212) (lf 942183) (lf 942183)) (node (lf 2105591) (lf 7453250299084138692628) (lf 2105591) (lf 2105591)))) (node (node (node (lf 10134560903) (lf 3440943) (lf 1098969576328626214) (lf 10134560903)) (node (lf 31338833174537) (lf 9297969746852769595420) (lf 31338833174537) (lf 31338833174537)) (node (lf 8634058124478159274122) (lf 9150503894947532996662) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 68726792478765) (lf 1044957723861254236) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 918820095354028164) (lf 3318163) (lf 9002983983354093436978) (lf 918820095354028164)) (node (lf 1089971177462849682) (lf 819754091852234792) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 1089988771729391762) (lf 981894675970031688) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 112434676557187077582389332) (lf 9002839845076273135624) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 810733704834072708) (lf 702640709391581200) (lf 972888577434910794) (lf 810733704834072708)) (node (lf 16711622837) (lf 95663149137964) (lf 16711622837) (lf 16711622837)) (node (lf 138003542139091) (lf 860278797419986952) (lf 138003542139091) (lf 138003542139091)) (node (lf 9445854497302812229816) (lf 7305739392490930634764) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 121506840682637) (lf 9298023783451228373008) (lf 121506840682637) (lf 121506840682637)) (node (lf 1459221260487196676) (lf 1117024657037197356) (lf 1459221260487196676) (lf 1459221260487196676)) (node (lf 7852630117) (lf 122606687453222) (lf 7852630117) (lf 7852630117)) (node (lf 8658067577) (lf 828743699323617300) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 9740205152083120300036) (lf 3440955) (lf 9002812842170206535722) (lf 9740205152083120300036)) (node (lf 128655344124075) (lf 864776895999770652) (lf 128655344124075) (lf 128655344124075)) (node (lf 7315628109) (lf 900822185693216826) (lf 7315628109) (lf 7315628109)) (node (lf 7449960527) (lf 8117197971152999383048) (lf 7449960527) (lf 7449960527))) (node (node (lf 1187857) (lf 3260777) (lf 8560181064089500958776) (lf 1187857)) (node (lf 12416622771) (lf 1116992771199516712) (lf 12416622771) (lf 12416622771)) (node (lf 6241820693) (lf 9150512914241415659596) (lf 6241820693) (lf 6241820693)) (node (lf 1117027414004498612) (lf 945830695786921992) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 14563860617) (lf 837748699420753936) (lf 1098997064119713880) (lf 14563860617)) (node (lf 9224227823600260169882) (lf 963870381587218476) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 68725718605909) (lf 860278797688422412) (lf 68725718605909) (lf 68725718605909)) (node (lf 16846250203) (lf 8560181039900245147660) (lf 16846250203) (lf 16846250203))) (node (node (lf 1319063) (lf 8043708236831480463376) (lf 1319063) (lf 1319063)) (node (lf 8486430125394151096454) (lf 9150404814656219037748) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15638257863) (lf 1004423675128807474) (lf 15638257863) (lf 15638257863)) (node (lf 1157563659344281792) (lf 1098959680723976212) (lf 1157563659344281792) (lf 1157563659344281792))))) (node (node (node (node (lf 1138821) (lf 3457297) (lf 9003001981259928535060) (lf 1138821)) (node (lf 1319069) (lf 864776894657396764) (lf 1319069) (lf 1319069)) (node (lf 128107668906183) (lf 8855355988668131672116) (lf 128107668906183) (lf 128107668906183)) (node (lf 108807751488355205353373736) (lf 122610311200828) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 13624500363) (lf 3260743) (lf 1044928579286925354) (lf 13624500363)) (node (lf 131403384971407) (lf 7896134290838605381660) (lf 131403384971407) (lf 131403384971407)) (node (lf 1071978770998018190) (lf 7600977398250670227520) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 8657969261) (lf 7969741112153366380552) (lf 8657969261) (lf 8657969261))) (node (node (lf 5570256915) (lf 3449251) (lf 990900775847247932) (lf 5570256915)) (node (lf 135802102669479) (lf 981894675969933352) (lf 135802102669479) (lf 135802102669479)) (node (lf 8191327264458147414166) (lf 8855401038958056620110) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 70926621122665) (lf 8559955859918876213260) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 6107389979) (lf 1134986279256424464) (lf 6107389979) (lf 6107389979)) (node (lf 68723570745373) (lf 1116998268757737516) (lf 68723570745373) (lf 68723570745373)) (node (lf 1135028616763637916) (lf 105013293056020) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 140754468946164) (lf 6789149498030877360148) (lf 140754468946164) (lf 140754468946164)))) (node (node (node (lf 1122437) (lf 3326247) (lf 828753594928267302) (lf 1122437)) (node (lf 30239724216359) (lf 963856087935975452) (lf 30239724216359) (lf 30239724216359)) (node (lf 120410416455883) (lf 9297996782744185028662) (lf 120410416455883) (lf 120410416455883)) (node (lf 8255283307) (lf 1044957722653294666) (lf 8255283307) (lf 8255283307))) (node (node (lf 81000834017453136398098436) (lf 3424597) (lf 8117459203021131530290) (lf 81000834017453136398098436)) (node (lf 92487031301390908245950482) (lf 109955994976296) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 12396716463577138528272) (lf 918844280784126024) (lf 12396716463577138528272) (lf 12396716463577138528272)) (node (lf 16846315731) (lf 8117369107938839773192) (lf 16846315731) (lf 16846315731))) (node (node (lf 10182981046450943836164) (lf 3539327) (lf 120953527566396) (lf 10182981046450943836164)) (node (lf 66524816023605) (lf 138546787287080) (lf 66524816023605) (lf 66524816023605)) (node (lf 16711885015) (lf 8855419057754612645974) (lf 16711885015) (lf 16711885015)) (node (lf 141303956283625) (lf 7969759128750899150860) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 51131384569869) (lf 9297978747454954586128) (lf 51131384569869) (lf 51131384569869)) (node (lf 12953526433) (lf 1117005965339246636) (lf 12953526433) (lf 12953526433)) (node (lf 1892581) (lf 860288695038050342) (lf 1892581) (lf 1892581)) (node (lf 2056439) (lf 765693307761541140) (lf 2056439) (lf 2056439)))) (node (node (node (lf 13355835527) (lf 3309875) (lf 9002920926362240368678) (lf 13355835527)) (node (lf 1333096278779019272) (lf 819740899725983772) (lf 1333096278779019272) (lf 1333096278779019272)) (node (lf 7315497035) (lf 1116992771199762486) (lf 7315497035) (lf 7315497035)) (node (lf 68727060930605) (lf 1099005867393450088) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 5301723147) (lf 3473761) (lf 1044932977333436466) (lf 5301723147)) (node (lf 31339638579221) (lf 918833285130780712) (lf 31339638579221) (lf 31339638579221)) (node (lf 64327403610195) (lf 8855401035659521736776) (lf 64327403610195) (lf 64327403610195)) (node (lf 112434676543674628493180980) (lf 972852292208787464) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 1237127) (lf 7084252365015470014480) (lf 1098989367538319434) (lf 1237127)) (node (lf 33539064487979) (lf 837768490630152236) (lf 33539064487979) (lf 33539064487979)) (node (lf 120410684874907) (lf 122604673794056) (lf 120410684874907) (lf 120410684874907)) (node (lf 2056315) (lf 8560117989505461846028) (lf 2056315) (lf 2056315))) (node (node (lf 990879889489084564) (lf 8043681215233716191248) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 12027664488512367419398) (lf 9150395804158429397038) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 1908965) (lf 122606955495466) (lf 1908965) (lf 1908965)) (node (lf 8658034801) (lf 7969822183543728963604) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 9731907717) (lf 3375425) (lf 828755797172748330) (lf 9731907717)) (node (lf 33538124898317) (lf 9298023790048298139676) (lf 33538124898317) (lf 33538124898317)) (node (lf 121509793849485) (lf 8855355991966666555450) (lf 121509793849485) (lf 121509793849485)) (node (lf 16175194347) (lf 6124985639985762959368) (lf 16175194347) (lf 16175194347))) (node (node (lf 1140957193) (lf 3195245) (lf 909828287046959160) (lf 1140957193)) (node (lf 16443154611) (lf 918836583665713192) (lf 16443154611) (lf 16443154611)) (node (lf 1761367) (lf 1080976068271833164) (lf 1761367) (lf 1761367)) (node (lf 8121147479) (lf 9002983960264349253640) (lf 8121147479) (lf 8121147479))) (node (node (lf 12416360585) (lf 927820693310341136) (lf 1099005860212736104) (lf 12416360585)) (node (lf 68723839311931) (lf 864793387331960876) (lf 68723839311931) (lf 68723839311931)) (node (lf 8389369941) (lf 1004403881369075724) (lf 8389369941) (lf 8389369941)) (node (lf 2072701) (lf 8560199054298754662412) (lf 2072701) (lf 2072701))) (node (node (lf 1269911) (lf 963849490866536464) (lf 1269911) (lf 1269911)) (node (lf 598087) (lf 9150422829054728552500) (lf 598087) (lf 598087)) (node (lf 16577781959) (lf 122607492759602) (lf 16577781959) (lf 16577781959)) (node (lf 3219847) (lf 7969903248337021779988) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1204359) (lf 3293461) (lf 6789167522324991524902) (lf 1204359)) (node (lf 1581217) (lf 85767544438812) (lf 1581217) (lf 1581217)) (node (lf 127557845983430) (lf 9150512901047276126260) (lf 127557845983430) (lf 127557845983430)) (node (lf 136905372803301) (lf 134153237332028) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 24740957888523) (lf 3195211) (lf 7748461271151486107698) (lf 24740957888523)) (node (lf 16174669969) (lf 1080949679992766492) (lf 16174669969) (lf 16174669969)) (node (lf 647241) (lf 9298077853035035983936) (lf 647241) (lf 647241)) (node (lf 1990771) (lf 6567806576947399835656) (lf 1990771) (lf 1990771))) (node (node (lf 12013707411) (lf 3219847) (lf 990902974870536252) (lf 12013707411)) (node (lf 9076653869361651925158) (lf 927853678659469352) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1777753) (lf 9298239990318203011150) (lf 1777753) (lf 1777753)) (node (lf 66528305946681) (lf 6789149493632830849036) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 14698127515) (lf 7084360451406527102992) (lf 14698127515) (lf 14698127515)) (node (lf 516155) (lf 109956800512044) (lf 516155) (lf 516155)) (node (lf 1827023) (lf 1004418175557320724) (lf 1827023) (lf 1827023)) (node (lf 140754468896988) (lf 8117315071340380995604) (lf 140754468896988) (lf 140754468896988)))) (node (node (node (lf 1105927) (lf 3162411) (lf 828753598149492774) (lf 1105927)) (node (lf 100617059360903) (lf 1134992876326191132) (lf 100617059360903) (lf 100617059360903)) (node (lf 120410282221707) (lf 864791189650931766) (lf 120410282221707) (lf 120410282221707)) (node (lf 7181262891) (lf 1004423677276291154) (lf 7181262891) (lf 7181262891))) (node (node (lf 86321394720901) (lf 3490135) (lf 9002920932959310135346) (lf 86321394720901)) (node (lf 133602945179827) (lf 117653515894824) (lf 133602945179827) (lf 133602945179827)) (node (lf 63228026216531) (lf 9298077857433082495048) (lf 63228026216531) (lf 63228026216531)) (node (lf 2007157) (lf 828737102253850632) (lf 2007157) (lf 2007157))) (node (node (lf 10182981059645553156100) (lf 109955994976291) (lf 134148204101692) (lf 10182981059645553156100)) (node (lf 11511308765289750364200) (lf 1117012562409111592) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 51133398278219) (lf 9298276025712291807322) (lf 51133398278219) (lf 51133398278219)) (node (lf 136905641238713) (lf 801717703512834060) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 85837127663781805736280076) (lf 9150422809263519252496) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1630403) (lf 131948912214060) (lf 1630403) (lf 1630403)) (node (lf 1925351) (lf 1004411579695415334) (lf 1925351) (lf 1925351)) (node (lf 2023663) (lf 7305712375291212873748) (lf 2023663) (lf 2023663)))) (node (node (node (lf 7305658333200028598407) (lf 3359031) (lf 9002983976757023670310) (lf 7305658333200028598407)) (node (lf 90068884532267570048622626) (lf 7527109337371195686940) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 59929625469003) (lf 7379562422871689527354) (lf 59929625469003) (lf 59929625469003)) (node (lf 110016824881924623630630956) (lf 6272523563778688778248) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 11745239183) (lf 3162467) (lf 909828284765143096) (lf 11745239183)) (node (lf 64324987412501) (lf 1135006070465789992) (lf 64324987412501) (lf 64324987412501)) (node (lf 7852433491) (lf 9150566955237920948296) (lf 7852433491) (lf 7852433491)) (node (lf 139104664576181) (lf 1098953083654209544) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 14429642899) (lf 702640712344371216) (lf 9003002015344788996178) (lf 14429642899)) (node (lf 102816351084699) (lf 963869282075574316) (lf 102816351084699) (lf 102816351084699)) (node (lf 9224371956933029675162) (lf 1004421473286946824) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8255266907) (lf 909804095509331980) (lf 8255266907) (lf 8255266907))) (node (node (lf 270363) (lf 7600977371862391160848) (lf 270363) (lf 270363)) (node (lf 127007486189767) (lf 900815588623450158) (lf 127007486189767) (lf 127007486189767)) (node (lf 7986815079) (lf 1004423674591936554) (lf 7986815079) (lf 7986815079)) (node (lf 8657969217) (lf 9002839851673342902292) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 1138699) (lf 3506497) (lf 990885382684377130) (lf 1138699)) (node (lf 1351112876580225036) (lf 8043681221830785957916) (lf 1351112876580225036) (lf 1351112876580225036)) (node (lf 120960038027404) (lf 1135009369000935482) (lf 120960038027404) (lf 120960038027404)) (node (lf 16040943823) (lf 666607515668217864) (lf 16040943823) (lf 16040943823))) (node (node (lf 88520417976457) (lf 3342701) (lf 945857084065988664) (lf 88520417976457)) (node (lf 134702591025301) (lf 1135009369000722472) (lf 134702591025301) (lf 134702591025301)) (node (lf 65426781003847) (lf 9150548943038434689100) (lf 65426781003847) (lf 65426781003847)) (node (lf 16712130803) (lf 9003056017858387312648) (lf 16712130803) (lf 16712130803))) (node (node (lf 14563942537) (lf 1134986279256391696) (lf 14563942537) (lf 14563942537)) (node (lf 33539064438813) (lf 102260219002924) (lf 33539064438813) (lf 33539064438813)) (node (lf 8389369885) (lf 1004421473555382284) (lf 8389369885) (lf 8389369885)) (node (lf 70926889492541) (lf 8117540246923703418892) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 1237135) (lf 1134986279256752144) (lf 1237135) (lf 1237135)) (node (lf 7047028807) (lf 864790090139303988) (lf 7047028807) (lf 7047028807)) (node (lf 1908841) (lf 1004411580903374904) (lf 1908841) (lf 1908841)) (node (lf 3350935) (lf 9002920916466635718676) (lf 3350935) (lf 3350935)))))) (node (node (node (node (node (lf 155653) (lf 3293449) (lf 9002956945263654748180) (lf 155653)) (node (lf 8191210140627507527822) (lf 9150666003643397701648) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 860233) (lf 7527172400960118521908) (lf 860233) (lf 860233)) (node (lf 66528037642281) (lf 1004423675531460664) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 10403029131) (lf 3227973) (lf 891806191956049962) (lf 10403029131)) (node (lf 11142328850567594819598) (lf 918820091528314908) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 7449731143) (lf 9298276008120105762874) (lf 7449731143) (lf 7449731143)) (node (lf 8855513644349823500462) (lf 8117233999950018412552) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1204243) (lf 3228021) (lf 9002983986652628320312) (lf 1204243)) (node (lf 93696104730989123407855654) (lf 1080969471201902632) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 12618104419557713690646) (lf 9298276018015710412876) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 16577880247) (lf 6789068428839538032652) (lf 16577880247) (lf 16577880247))) (node (node (lf 972878685320429716) (lf 900799095143497744) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 68723839311925) (lf 900825483422728236) (lf 68723839311925) (lf 68723839311925)) (node (lf 121510733389981) (lf 860278798225293332) (lf 121510733389981) (lf 121510733389981)) (node (lf 114852675792889672658419804) (lf 990868891083964428) (lf 114852675792889672658419804) (lf 114852675792889672658419804)))) (node (node (node (lf 1409359877) (lf 3522845) (lf 9002776811174164250662) (lf 1409359877)) (node (lf 15369412741) (lf 819740897712635932) (lf 15369412741) (lf 15369412741)) (node (lf 127557845983368) (lf 9150548929844295155764) (lf 127557845983368) (lf 127557845983368)) (node (lf 1117024664621465828) (lf 1004423676470984774) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 24740957888517) (lf 3211601) (lf 909824986230259762) (lf 24740957888517)) (node (lf 131954281660560) (lf 9298239962830412316700) (lf 131954281660560) (lf 131954281660560)) (node (lf 630857) (lf 1116998268757901376) (lf 630857) (lf 630857)) (node (lf 7718199347) (lf 7969759126551875895304) (lf 7718199347) (lf 7718199347))) (node (node (lf 14161240211) (lf 3506557) (lf 1044950569250865212) (lf 14161240211)) (node (lf 35737953558581) (lf 113255335444520) (lf 35737953558581) (lf 35737953558581)) (node (lf 66526426882121) (lf 1135024762163740756) (lf 66526426882121) (lf 66526426882121)) (node (lf 113643749955258445145505848) (lf 8560036924712169029644) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 14698373275) (lf 7896017190651223769104) (lf 14698373275) (lf 14698373275)) (node (lf 1564855) (lf 927853678659469356) (lf 1564855) (lf 1564855)) (node (lf 876645) (lf 105013293449236) (lf 876645) (lf 876645)) (node (lf 1007679) (lf 6789167512429386874900) (lf 1007679) (lf 1007679)))) (node (node (node (lf 4764917767) (lf 3440941) (lf 990883183661121574) (lf 4764917767)) (node (lf 126456052433063) (lf 7527082315773431414812) (lf 126456052433063) (lf 126456052433063)) (node (lf 8043708269824413548682) (lf 8855337975369133785142) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 15772246187) (lf 1044957723592818776) (lf 15772246187) (lf 15772246187))) (node (node (lf 7526974222789667537028) (lf 3490139) (lf 9002956961756329164850) (lf 7526974222789667537028)) (node (lf 133603213598867) (lf 95663149137960) (lf 133603213598867) (lf 133603213598867)) (node (lf 120410953375891) (lf 9150512912042392404040) (lf 120410953375891) (lf 120410953375891)) (node (lf 68727597867061) (lf 8117396129536604045320) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 12147990677) (lf 1080976068271767587) (lf 9003056051943247773766) (lf 12147990677)) (node (lf 16711622839) (lf 810743593928343596) (lf 16711622839) (lf 16711622839)) (node (lf 12765696388745191374874) (lf 122609103093823) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 136904835801273) (lf 801717706734059532) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 121506572230797) (lf 864770298930003984) (lf 121506572230797) (lf 121506572230797)) (node (lf 1459212463857270788) (lf 1135024762163740716) (lf 1459212463857270788) (lf 1459212463857270788)) (node (lf 7315726437) (lf 1044940128051331110) (lf 7315726437) (lf 7315726437)) (node (lf 1827007) (lf 8560090972305744085012) (lf 1827007) (lf 1827007)))) (node (node (node (lf 79791760605864921497911300) (lf 3309881) (lf 801734196187250730) (lf 79791760605864921497911300)) (node (lf 129205167055019) (lf 7379562406379015110684) (lf 129205167055019) (lf 129205167055019)) (node (lf 630797) (lf 9150449853951027707962) (lf 630797) (lf 630797)) (node (lf 1957999) (lf 7453115184498247565320) (lf 1957999) (lf 1957999))) (node (node (lf 13892706439) (lf 3342691) (lf 101162318004280) (lf 13892706439)) (node (lf 11363716799950966136882) (lf 927841584031383592) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 5973385237) (lf 7896134317226884448332) (lf 5973385237) (lf 5973385237)) (node (lf 1135043461982863588) (lf 909801898767892488) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 12416376981) (lf 79167790317584) (lf 9003002018643323879512) (lf 12416376981)) (node (lf 1126004372998078634) (lf 900819985864507436) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 6241869901) (lf 1099000913752653832) (lf 6241869901) (lf 6241869901)) (node (lf 16980598971) (lf 76973062193164) (lf 16980598971) (lf 16980598971))) (node (node (lf 516111) (lf 9298077826646756917264) (lf 516111) (lf 516111)) (node (lf 118211393151111) (lf 1135002771931168814) (lf 118211393151111) (lf 118211393151111)) (node (lf 6912794663) (lf 122607492366386) (lf 6912794663) (lf 6912794663)) (node (lf 17249018097) (lf 990873288056471572) (lf 17249018097) (lf 17249018097))))) (node (node (node (node (lf 155659) (lf 3293453) (lf 9002983966861419020308) (lf 155659)) (node (lf 4362346513) (lf 810733698323644444) (lf 4362346513) (lf 4362346513)) (node (lf 7047028745) (lf 9150485879449511854132) (lf 7047028745) (lf 7047028745)) (node (lf 108807456308923179341512744) (lf 122609103093820) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 13624270987) (lf 3162439) (lf 8560262121186212380714) (lf 13624270987)) (node (lf 11745419407) (lf 9150503880653881835548) (lf 11745419407) (lf 11745419407)) (node (lf 1071978770998051014) (lf 8855337980866691924032) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 7584211049) (lf 6272640657369000624136) (lf 7584211049) (lf 7584211049))) (node (node (lf 5570207763) (lf 3252619) (lf 9003056044246666379320) (lf 5570207763)) (node (lf 101717107957911) (lf 927851479636181032) (lf 101717107957911) (lf 101717107957911)) (node (lf 135804250415303) (lf 1117005965339295822) (lf 135804250415303) (lf 135804250415303)) (node (lf 9150697582724241866934) (lf 7748299120674179547148) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1269787) (lf 963849490866208784) (lf 1269787) (lf 1269787)) (node (lf 33538661785629) (lf 963875879145439276) (lf 33538661785629) (lf 33538661785629)) (node (lf 121510666272924) (lf 1004400583371014164) (lf 121510666272924) (lf 121510666272924)) (node (lf 139105067245789) (lf 1098955282677858316) (lf 139105067245789) (lf 139105067245789)))) (node (node (node (lf 172037) (lf 3490079) (lf 8560090982201348735014) (lf 172037)) (node (lf 15302295684) (lf 918820090991181852) (lf 15302295684) (lf 15302295684)) (node (lf 12175256455500821782538) (lf 9298239976024551850036) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 1117024664621449416) (lf 1004418179181199434) (lf 1117024664621449416) (lf 1117024664621449416))) (node (node (lf 81000834017446539126980612) (lf 3293523) (lf 1044932977064640562) (lf 81000834017446539126980612)) (node (lf 32439284441139) (lf 100059182366760) (lf 32439284441139) (lf 32439284441139)) (node (lf 925769) (lf 9298239982621621616704) (lf 925769) (lf 925769)) (node (lf 16443662515) (lf 6789203534629336137736) (lf 16443662515) (lf 16443662515))) (node (node (lf 46731190509587) (lf 3408255) (lf 118754504278076) (lf 46731190509587)) (node (lf 66524816023607) (lf 117653516222504) (lf 66524816023607) (lf 66524816023607)) (node (lf 12691900403601495457864) (lf 1117024657037197396) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 136905775456473) (lf 6789167508031340363788) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 33537050976269) (lf 9297969740255699828752) (lf 33537050976269) (lf 33537050976269)) (node (lf 96718788228421268288241696) (lf 1135019264605519916) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 942187) (lf 1004396186532397094) (lf 942187) (lf 942187)) (node (lf 2105583) (lf 7748398204264028389396) (lf 2105583) (lf 2105583)))) (node (node (node (lf 11208302727) (lf 3162419) (lf 891803992932794406) (lf 11208302727)) (node (lf 57728185999399) (lf 7084369465202851627036) (lf 57728185999399) (lf 57728185999399)) (node (lf 1679437) (lf 9150512902146787754038) (lf 1679437) (lf 1679437)) (node (lf 59930564993069) (lf 122610311331932) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 918820095555379332) (lf 3375457) (lf 8560280139982768406578) (lf 918820095555379332)) (node (lf 1089973376486105234) (lf 837768490630152232) (lf 1089973376486105234) (lf 1089973376486105234)) (node (lf 1089990970752647314) (lf 1080973869248577608) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 112434676557187077582389300) (lf 891787497708158984) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 1237015) (lf 702640709660016656) (lf 9002983996548232970314) (lf 1237015)) (node (lf 16711688377) (lf 1080959575597105196) (lf 16711688377) (lf 16711688377)) (node (lf 121510733439131) (lf 1004393985495842824) (lf 121510733439131) (lf 121510733439131)) (node (lf 9187586568371679461560) (lf 7453313345080875483148) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 121506572181645) (lf 7527172381168909221904) (lf 121506572181645) (lf 121506572181645)) (node (lf 1630279) (lf 1135039055815114796) (lf 1630279) (lf 1630279)) (node (lf 893029) (lf 1098983323579875366) (lf 893029) (lf 893029)) (node (lf 8658067569) (lf 7305739396888977145876) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 9731907719) (lf 3506491) (lf 828755793951522858) (lf 9731907719)) (node (lf 128654538793098) (lf 7896071240443822080028) (lf 128654538793098) (lf 128654538793098)) (node (lf 6241755149) (lf 8855337977568157040698) (lf 6241755149) (lf 6241755149)) (node (lf 7449927759) (lf 8559919828922833928200) (lf 7449927759) (lf 7449927759))) (node (node (lf 9346855575561) (lf 3309929) (lf 891813888537444408) (lf 9346855575561)) (node (lf 101716973740181) (lf 1135007169977434152) (lf 101716973740181) (lf 101716973740181)) (node (lf 64327672045589) (lf 9298086866831360507980) (lf 64327672045589) (lf 64327672045589)) (node (lf 1135041812513980596) (lf 9002956938666584981512) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 14564139159) (lf 864770297587630096) (lf 1044956067077619804) (lf 14564139159)) (node (lf 35738222026805) (lf 1080963973643681836) (lf 35738222026805) (lf 35738222026805)) (node (lf 51133398294557) (lf 1004393985764278284) (lf 51133398294557) (lf 51133398294557)) (node (lf 16846250171) (lf 891789699281633292) (lf 16846250171) (lf 16846250171))) (node (node (lf 1319055) (lf 8855364976076177129488) (lf 1319055) (lf 1319055)) (node (lf 8486466154191170060422) (lf 7084387492795500675124) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15638257831) (lf 1044957721042681906) (lf 15638257831) (lf 15638257831)) (node (lf 3162371) (lf 8560181044298291658772) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 1204357) (lf 3490065) (lf 1044916484659019796) (lf 1204357)) (node (lf 10805813393) (lf 900805692213231644) (lf 10805813393) (lf 10805813393)) (node (lf 119310502125705) (lf 9150503893848021368884) (lf 119310502125705) (lf 119310502125705)) (node (lf 136905372803303) (lf 127550328660028) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 7453250302387237781643) (lf 3293511) (lf 9003056036550084984874) (lf 7453250302387237781643)) (node (lf 8781505959233624260750) (lf 8855364982673246896156) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8781650092016033906830) (lf 918839882737614912) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16175194345) (lf 8560036922513145774088) (lf 16175194345) (lf 16175194345))) (node (node (lf 5570453523) (lf 3506553) (lf 1044943972181000252) (lf 5570453523)) (node (lf 100617327796375) (lf 1080973869248479272) (lf 100617327796375) (lf 100617327796375)) (node (lf 9076798002144061571222) (lf 9150548944137946316878) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 70926621122649) (lf 666609717912698892) (lf 70926621122649) (lf 70926621122649))) (node (node (lf 10537361555) (lf 6641611572038928285712) (lf 10537361555) (lf 10537361555)) (node (lf 95509714830349899919687724) (lf 1135012667535654956) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 138553297830044) (lf 122605479100436) (lf 138553297830044) (lf 138553297830044)) (node (lf 1153060609606975708) (lf 747678906030800916) (lf 1153060609606975708) (lf 1153060609606975708)))) (node (node (node (lf 10000375941) (lf 3375401) (lf 7305739406784581795878) (lf 10000375941)) (node (lf 56628540153895) (lf 981870486713892892) (lf 56628540153895) (lf 56628540153895)) (node (lf 129206509478091) (lf 7379562420672666271798) (lf 129206509478091) (lf 129206509478091)) (node (lf 7315742795) (lf 122609103372362) (lf 7315742795) (lf 7315742795))) (node (node (lf 86321394720907) (lf 3359063) (lf 891810590002561074) (lf 86321394720907)) (node (lf 92487031319405306755432466) (lf 112155286667304) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1728595) (lf 8043699260418551283784) (lf 1728595) (lf 1728595)) (node (lf 16846315699) (lf 8560090965708674318344) (lf 16846315699) (lf 16846315699))) (node (node (lf 10182981059645553156114) (lf 900799095143424016) (lf 1098999263142838332) (lf 10182981059645553156114)) (node (lf 66524279119913) (lf 1080981565829988392) (lf 66524279119913) (lf 66524279119913)) (node (lf 16711885001) (lf 9150666042126304673878) (lf 16711885001) (lf 16711885001)) (node (lf 141303956283609) (lf 8560054939110678544396) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 85835946946058649289785356) (lf 7084387473004291375120) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 17248559289) (lf 1135020364117164076) (lf 17248559289) (lf 17248559289)) (node (lf 1925349) (lf 1004403883113906214) (lf 1925349) (lf 1925349)) (node (lf 2056431) (lf 9002776801278559600660) (lf 2056431) (lf 2056431)))) (node (node (node (lf 11208417415) (lf 3326259) (lf 9002956955159259398182) (lf 11208417415)) (node (lf 1333122668064743432) (lf 9150404801462079504412) (lf 1333122668064743432) (lf 1333122668064743432)) (node (lf 6241755211) (lf 1135007169977679926) (lf 6241755211) (lf 6241755211)) (node (lf 62129722466349) (lf 134155384815724) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 5301985295) (lf 3490145) (lf 9003056040948131495986) (lf 5301985295)) (node (lf 64325255864371) (lf 98961684070440) (lf 64325255864371) (lf 64325255864371)) (node (lf 6241820755) (lf 9150548940839411433544) (lf 6241820755) (lf 6241820755)) (node (lf 112434676557187076642734132) (lf 990866690986704904) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 1499287) (lf 7379400270195359711248) (lf 8117540285406610391122) (lf 1499287)) (node (lf 67624059232307) (lf 864790088797028396) (lf 67624059232307) (lf 67624059232307)) (node (lf 138003407790235) (lf 1004411577682149384) (lf 138003407790235) (lf 138003407790235)) (node (lf 8389615723) (lf 828739304498331660) (lf 8389615723) (lf 8389615723))) (node (node (lf 990879889489084556) (lf 8855337954478412857360) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 12027736546106405347334) (lf 837765193840148526) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 2007269) (lf 1004411579963850794) (lf 2007269) (lf 2007269)) (node (lf 1056889) (lf 8117396136133673811988) (lf 1056889) (lf 1056889)))) (node (node (node (lf 13490004101) (lf 3408193) (lf 891806189405831210) (lf 13490004101)) (node (lf 59927477723179) (lf 7527172387765978988572) (lf 59927477723179) (lf 59927477723179)) (node (lf 14765629642) (lf 9298077849736501100602) (lf 14765629642) (lf 14765629642)) (node (lf 16175194343) (lf 6272559592575707807752) (lf 16175194343) (lf 16175194343))) (node (node (lf 10035172900632860393480) (lf 3244397) (lf 7969939296925250109496) (lf 10035172900632860393480)) (node (lf 134702322573461) (lf 102260219002920) (lf 134702322573461) (lf 134702322573461)) (node (lf 48934106587207) (lf 1117004865827668044) (lf 48934106587207) (lf 48934106587207)) (node (lf 8121147447) (lf 990866692060708872) (lf 8121147447) (lf 8121147447))) (node (node (lf 14563844233) (lf 79170474672144) (lf 14563844233) (lf 14563844233)) (node (lf 33539064504365) (lf 900822184887795756) (lf 33539064504365) (lf 33539064504365)) (node (lf 6241820701) (lf 122604942229516) (lf 6241820701) (lf 6241820701)) (node (lf 68727732084845) (lf 909804097791148044) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 1269903) (lf 981863889644453904) (lf 1269903) (lf 1269903)) (node (lf 5973286983) (lf 9297996781644673400884) (lf 5973286983) (lf 5973286983)) (node (lf 16577781927) (lf 1098983324385181746) (lf 16577781927) (lf 16577781927)) (node (lf 3252619) (lf 8117477200926966628372) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1204363) (lf 3326229) (lf 765703200144965670) (lf 1204363)) (node (lf 12953329809) (lf 1080949679992406044) (lf 12953329809) (lf 12953329809)) (node (lf 118760746303624) (lf 1080962874132299828) (lf 118760746303624) (lf 118760746303624)) (node (lf 132506789388489) (lf 134155384815676) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 15944059559941) (lf 3244363) (lf 7969822200036403380274) (lf 15944059559941)) (node (lf 16174817425) (lf 1116978477548601372) (lf 16174817425) (lf 16174817425)) (node (lf 7583948873) (lf 927847081992372288) (lf 7583948873) (lf 7583948873)) (node (lf 8255348851) (lf 6789167505832317108232) (lf 8255348851) (lf 8255348851))) (node (node (lf 14161191059) (lf 3375485) (lf 1044946171204288572) (lf 14161191059)) (node (lf 9076653869361651925142) (lf 112155823800360) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 5973401685) (lf 9298276019115222040654) (lf 5973401685) (lf 5973401685)) (node (lf 66527500640313) (lf 747674507984289804) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 12550627475) (lf 7379508356586416799760) (lf 12550627475) (lf 12550627475)) (node (lf 516151) (lf 981894675969933356) (lf 516151) (lf 516151)) (node (lf 761945) (lf 1004421474092253204) (lf 761945) (lf 761945)) (node (lf 1056891) (lf 8560036929110215540756) (lf 1056891) (lf 1056891)))) (node (node (node (lf 1006706695) (lf 3244331) (lf 9002839861568947552294) (lf 1006706695)) (node (lf 127005875364007) (lf 7527055294175667142684) (lf 127005875364007) (lf 127005875364007)) (node (lf 129206375243915) (lf 9150449851752004452406) (lf 129206375243915) (lf 129206375243915)) (node (lf 16040943819) (lf 1044957723190165586) (lf 16040943819) (lf 16040943819))) (node (node (lf 112709673787525) (lf 3211609) (lf 7969939293626715226162) (lf 112709673787525)) (node (lf 102816485367955) (lf 119852807585832) (lf 102816485367955) (lf 102816485367955)) (node (lf 50033618214931) (lf 927851480038883400) (lf 50033618214931) (lf 50033618214931)) (node (lf 68727597867123) (lf 7305739390291907379208) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 10537312403) (lf 131948911886371) (lf 8560262136579375169606) (lf 10537312403)) (node (lf 106115288719541) (lf 1135026961187029032) (lf 106115288719541) (lf 106115288719541)) (node (lf 51133398278171) (lf 9298276037806919712880) (lf 51133398278171) (lf 51133398278171)) (node (lf 136905641107641) (lf 7305712370893166362636) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 85837127663780156267462668) (lf 9297996761853464100880) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1663171) (lf 136347495596076) (lf 1663171) (lf 1663171)) (node (lf 1990887) (lf 1004413778718703654) (lf 1990887) (lf 1990887)) (node (lf 2023647) (lf 7453286327881157722132) (lf 2023647) (lf 2023647)))) (node (node (node (lf 1122313) (lf 3424567) (lf 9003001991155533185062) (lf 1122313)) (node (lf 90068884478223274941366282) (lf 837755298235498524) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 51132458688525) (lf 7527136375461634375738) (lf 51132458688525) (lf 51132458688525)) (node (lf 110016382146554406048989228) (lf 6567671468958578475016) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 13892722831) (lf 3195235) (lf 945857082320977976) (lf 13892722831)) (node (lf 33538930286613) (lf 837769590141796392) (lf 33538930286613) (lf 33538930286613)) (node (lf 5704933397) (lf 9150666034429723279432) (lf 5704933397) (lf 5704933397)) (node (lf 139104933028069) (lf 7969885227341442498568) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 12282159239) (lf 7895909104260166680592) (lf 1044950569519480914) (lf 12282159239)) (node (lf 138001260109995) (lf 1080962874132037676) (lf 138001260109995) (lf 138001260109995)) (node (lf 9224371956933029609626) (lf 1004423672310235144) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 8255135803) (lf 945832893065166860) (lf 8255135803) (lf 8255135803))) (node (node (lf 270359) (lf 918813494458548240) (lf 270359) (lf 270359)) (node (lf 113812943986823) (lf 918829987132964910) (lf 113812943986823) (lf 113812943986823)) (node (lf 7047274567) (lf 1044957720505810986) (lf 7047274567) (lf 7047274567)) (node (lf 1056833) (lf 891794094777925652) (lf 1056833) (lf 1056833)))) (node (node (node (lf 2885787659) (lf 3522881) (lf 1044928579018129450) (lf 2885787659)) (node (lf 1351139265865949196) (lf 8855337961075482624028) (lf 1351139265865949196) (lf 1351139265865949196)) (node (lf 120960038027404) (lf 8855401027962940342330) (lf 120960038027404) (lf 120960038027404)) (node (lf 16040943791) (lf 7305577260705321746440) (lf 16040943791) (lf 16040943791))) (node (node (lf 9731940489) (lf 3285391) (lf 9002956965054864048184) (lf 9731940489)) (node (lf 16443154581) (lf 900825483422728232) (lf 16443154581) (lf 16443154581)) (node (lf 47834326425623) (lf 8855419052257054507084) (lf 47834326425623) (lf 47834326425623)) (node (lf 16712130791) (lf 1098953083654602760) (lf 16712130791) (lf 16712130791))) (node (node (lf 14564139169) (lf 810727101253910544) (lf 14564139169) (lf 14564139169)) (node (lf 68723570860077) (lf 981886979388424236) (lf 68723570860077) (lf 68723570860077)) (node (lf 68725718556701) (lf 1004423672578670604) (lf 68725718556701) (lf 68725718556701)) (node (lf 68727329366109) (lf 8560262104693537964044) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1564823) (lf 8855401004873196158992) (lf 1564823) (lf 1564823)) (node (lf 4899528713) (lf 7896071253637961613364) (lf 4899528713) (lf 4899528713)) (node (lf 66528037642343) (lf 1004413779926663224) (lf 66528037642343) (lf 66528037642343)) (node (lf 3178761) (lf 7969939277134040809492) (lf 3178761) (lf 3178761)))))) (node (node (node (node (node (lf 286725) (lf 3326217) (lf 8117540251321749930004) (lf 286725)) (node (lf 2214830097) (lf 9298239956233342550032) (lf 2214830097) (lf 2214830097)) (node (lf 598025) (lf 7600959377255090946100) (lf 598025) (lf 598025)) (node (lf 62129453998121) (lf 122607895412792) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 11476770955) (lf 3260741) (lf 8560199070791429079082) (lf 11476770955)) (node (lf 11745452199) (lf 7896125283639350624284) (lf 11745452199) (lf 11745452199)) (node (lf 12322920480632667160590) (lf 7527172407557188288576) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 1974385) (lf 8559955857719852957704) (lf 1974385) (lf 1974385))) (node (node (lf 1543675923) (lf 3277173) (lf 990893080339775544) (lf 1543675923)) (node (lf 93696104730989123407855638) (lf 1116998268757737512) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 119311441748167) (lf 963883575726997582) (lf 119311441748167) (lf 119311441748167)) (node (lf 16577781975) (lf 666609714691473420) (lf 16577781975) (lf 16577781975))) (node (node (lf 972878684649324680) (lf 918813493921415184) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 35738221912093) (lf 918839882200645676) (lf 35738221912093) (lf 35738221912093)) (node (lf 139103053766813) (lf 1004393986301149204) (lf 139103053766813) (lf 139103053766813)) (node (lf 114852675792889672658288700) (lf 9003001976861882023948) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 73733) (lf 3359007) (lf 801731997163995174) (lf 73733)) (node (lf 1474692) (lf 837755296490553372) (lf 1474692) (lf 1474692)) (node (lf 1663051) (lf 8855419039062914973748) (lf 1663051) (lf 1663051)) (node (lf 1080992019110461640) (lf 1044957722384859206) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 42334217805837) (lf 3244369) (lf 945853783786094642) (lf 42334217805837)) (node (lf 131954281660560) (lf 9298275991627431346204) (lf 131954281660560) (lf 131954281660560)) (node (lf 7583932489) (lf 1135012667535818816) (lf 7583932489) (lf 7583932489)) (node (lf 16577896691) (lf 8560054936911655288840) (lf 16577896691) (lf 16577896691))) (node (node (lf 14161436819) (lf 3539325) (lf 1098993765584617532) (lf 14161436819)) (node (lf 31339772813353) (lf 1080977167783411752) (lf 31339772813353) (lf 31339772813353)) (node (lf 5973385289) (lf 1080983764853276756) (lf 5973385289) (lf 5973385289)) (node (lf 113643749955257345633878072) (lf 747674511205515276) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 8043618171440365453450) (lf 8043591143241168617488) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1564847) (lf 112155823800364) (lf 1564847) (lf 1564847)) (node (lf 942181) (lf 122605479493652) (lf 942181) (lf 942181)) (node (lf 14093889000144529899582) (lf 765693304540315668) (lf 14093889000144529899582) (lf 14093889000144529899582)))) (node (node (node (lf 4765048839) (lf 3457325) (lf 1044926379994873894) (lf 4765048839)) (node (lf 126455515504774) (lf 8855247889082935050268) (lf 126455515504774) (lf 126455515504774)) (node (lf 8634004080183119200394) (lf 9150485880549023481910) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1126030764498567338) (lf 122610042896472) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 918813498284261508) (lf 3539291) (lf 8117540267814424346674) (lf 918813498284261508)) (node (lf 837769598330101906) (lf 1080959575597105192) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 1089990970954113218) (lf 9298086864632337252424) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 66528305913909) (lf 8560117987306438590472) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 12147925125) (lf 1135019264605519907) (lf 1098987168515063878) (lf 12147925125)) (node (lf 12953526453) (lf 864786790262095916) (lf 12953526453) (lf 12953526453)) (node (lf 12765696388745191309338) (lf 1004379691844468744) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 9445854497302812360920) (lf 9002812825677532119052) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 88521223348365) (lf 8855301925681393827856) (lf 88521223348365) (lf 88521223348365)) (node (lf 1459221259950292996) (lf 1080983764853276716) (lf 1459221259950292996) (lf 1459221259950292996)) (node (lf 7852597349) (lf 1044957720237375526) (lf 7852597349) (lf 7852597349)) (node (lf 9445859000902036996286) (lf 801722104780570644) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 9740205152082650513412) (lf 3326265) (lf 8560090984400371990570) (lf 9740205152082650513412)) (node (lf 129204361715851) (lf 7527136358968959959068) (lf 129204361715851) (lf 129204361715851)) (node (lf 7315628109) (lf 9298023806540972556346) (lf 7315628109) (lf 7315628109)) (node (lf 7584211023) (lf 7748263089678137262088) (lf 7584211023) (lf 7584211023))) (node (node (lf 13892968591) (lf 3178857) (lf 1098979471933276216) (lf 13892968591)) (node (lf 11363716799950764785684) (lf 100061195714600) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 64327403610133) (lf 8043708269816829296716) (lf 64327403610133) (lf 64327403610133)) (node (lf 9298276040563618513076) (lf 9002920909869565952008) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 14563860629) (lf 810727101253877776) (lf 1044953868054364248) (lf 14563860629)) (node (lf 1126004372998078618) (lf 927841584031383596) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 8389369947) (lf 860268902083624972) (lf 8389369947) (lf 8389369947)) (node (lf 16846315739) (lf 1098955282677465100) (lf 16846315739) (lf 16846315739))) (node (node (lf 10551816850932691550222) (lf 927820693713305616) (lf 10551816850932691550222) (lf 10551816850932691550222)) (node (lf 8486466157489772093634) (lf 7084369478396991160372) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16040927463) (lf 1004411580500721714) (lf 16040927463) (lf 16040927463)) (node (lf 17249018049) (lf 1044916484390223892) (lf 17249018049) (lf 17249018049))))) (node (node (node (node (lf 9518673074317735018500) (lf 3326221) (lf 8560280123490093989908) (lf 9518673074317735018500)) (node (lf 270353) (lf 819740897712603164) (lf 270353) (lf 270353)) (node (lf 7047028745) (lf 9298059832039456702516) (lf 7047028745) (lf 7047028745)) (node (lf 108807751456828358694338600) (lf 122609640030268) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 11476885643) (lf 3211591) (lf 972870985248866346) (lf 11476885643)) (node (lf 16040452263) (lf 9298077833243826683932) (lf 16040452263) (lf 16040452263)) (node (lf 999912930287337614) (lf 9150485886046581620800) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 70926084186217) (lf 6789149491433807593480) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 3422740499) (lf 3375481) (lf 1098979471933669432) (lf 3422740499)) (node (lf 135802102669491) (lf 109956800512040) (lf 135802102669491) (lf 135802102669491)) (node (lf 119311441649815) (lf 1135020364117213262) (lf 119311441649815) (lf 119311441649815)) (node (lf 2039929) (lf 7969660049559096819724) (lf 2039929) (lf 2039929))) (node (node (lf 3959660571) (lf 1080943082922672144) (lf 3959660571) (lf 3959660571)) (node (lf 68723570810925) (lf 981890277923356716) (lf 68723570810925) (lf 68723570810925)) (node (lf 138553297944732) (lf 1004403881905946644) (lf 138553297944732) (lf 138553297944732)) (node (lf 141304224719069) (lf 6272640663966070390804) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 9463472261) (lf 3162407) (lf 801732000385220646) (lf 9463472261)) (node (lf 15302295684) (lf 927827290380140572) (lf 15302295684) (lf 15302295684)) (node (lf 12175328513094859710474) (lf 9298276004821570879540) (lf 12175328513094859710474) (lf 12175328513094859710474)) (node (lf 1925227) (lf 1004421477716131914) (lf 1925227) (lf 1925227))) (node (node (lf 81000834017453136398098442) (lf 3342675) (lf 97863783120946) (lf 81000834017453136398098442)) (node (lf 92484965266054652776169490) (lf 102258474057768) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 598033) (lf 9298276011418640646208) (lf 598033) (lf 598033)) (node (lf 16577880275) (lf 801715504489578504) (lf 16577880275) (lf 16577880275))) (node (node (lf 46732801187861) (lf 3441023) (lf 1098997064119550012) (lf 46732801187861)) (node (lf 66524279136297) (lf 131948912214056) (lf 66524279136297) (lf 66524279136297)) (node (lf 136903762043081) (lf 1135039055815114836) (lf 136903762043081) (lf 136903762043081)) (node (lf 136905775456441) (lf 765688906493804556) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 51129237020685) (lf 7084369458605781860368) (lf 51129237020685) (lf 51129237020685)) (node (lf 11806492703664705601568) (lf 113255335444524) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 942115) (lf 860285396503117862) (lf 942115) (lf 942115)) (node (lf 2105567) (lf 8117333085738890510356) (lf 2105567) (lf 2105567)))) (node (node (node (lf 13355786375) (lf 3227955) (lf 9002902911963730853926) (lf 13355786375)) (node (lf 57727112241161) (lf 7379517370382741323804) (lf 57727112241161) (lf 57727112241161)) (node (lf 630859) (lf 9298086854736732602422) (lf 630859) (lf 630859)) (node (lf 68727060930661) (lf 1099000919389798492) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 1171471) (lf 3408225) (lf 990889781804892210) (lf 1171471)) (node (lf 1089973376620322962) (lf 864790088797028392) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 8929206034056095482002) (lf 1117002666804412488) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 112434676557187077582258228) (lf 909801896486076424) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 5838921751) (lf 6641530507245635469328) (lf 1044946171472969802) (lf 5838921751)) (node (lf 1116998273120780468) (lf 1116988373152940076) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 138003542139083) (lf 1004396184519131144) (lf 138003542139083) (lf 138003542139083)) (node (lf 9445854497302006923448) (lf 7969822179145682452492) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 720662262378037388) (lf 7600959357463881646096) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 47834058006599) (lf 1135043453861691436) (lf 47834058006599) (lf 47834058006599)) (node (lf 958565) (lf 1099000915765919782) (lf 958565) (lf 958565)) (node (lf 1056893) (lf 7453313349478921994260) (lf 1056893) (lf 1056893)))) (node (node (node (lf 110510650499207) (lf 3326269) (lf 7969822195638356869162) (lf 110510650499207)) (node (lf 128655344099466) (lf 8855301932278463594524) (lf 128655344099466) (lf 128655344099466)) (node (lf 7315496973) (lf 9150485882748046737466) (lf 7315496973) (lf 7315496973)) (node (lf 7449927727) (lf 630578721870413832) (lf 7449927727) (lf 7449927727))) (node (node (lf 1140973577) (lf 3342697) (lf 7969903268128231079992) (lf 1140973577)) (node (lf 134702591025331) (lf 864793387331960872) (lf 134702591025331) (lf 134702591025331)) (node (lf 7852433429) (lf 963882476215369804) (lf 7852433429) (lf 7852433429)) (node (lf 1135043461982748852) (lf 8560262102494514708488) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 10805747849) (lf 900799095143464976) (lf 9003056064037875679324) (lf 10805747849)) (node (lf 35738222026797) (lf 1116992771199516716) (lf 35738222026797) (lf 35738222026797)) (node (lf 68725718605853) (lf 801717703714160652) (lf 68725718605853) (lf 68725718605853)) (node (lf 16846119099) (lf 9002902897670079692812) (lf 16846119099) (lf 16846119099))) (node (node (lf 1564833) (lf 9150512881256066826256) (lf 1564833) (lf 1564833)) (node (lf 8486466157489704943750) (lf 7379535397975390371892) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040911047) (lf 97863783145522) (lf 16040911047) (lf 16040911047)) (node (lf 3187075) (lf 891794097328144404) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1597573) (lf 3178773) (lf 9003056024455457079316) (lf 1597573)) (node (lf 12953329821) (lf 918820090991149084) (lf 12953329821) (lf 12953329821)) (node (lf 128106595147913) (lf 9298077846437966217268) (lf 128106595147913) (lf 128106595147913)) (node (lf 132506789404873) (lf 127558314950716) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 1155085) (lf 3342663) (lf 1098971775352274986) (lf 1155085)) (node (lf 12953444497) (lf 963856087936303132) (lf 12953444497) (lf 12953444497)) (node (lf 647245) (lf 8855355995265201438784) (lf 647245) (lf 647245)) (node (lf 17248952553) (lf 747672312182259720) (lf 17248952553) (lf 17248952553))) (node (node (lf 10134659219) (lf 3539321) (lf 108858899480636) (lf 10134659219)) (node (lf 135801968418983) (lf 1117002666804314152) (lf 135801968418983) (lf 135801968418983)) (node (lf 9076798002144061472918) (lf 9298140911126400680014) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 66528306077785) (lf 9002677717688710758412) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 10537361547) (lf 783705505637187600) (lf 10537361547) (lf 10537361547)) (node (lf 95509714816837451367415836) (lf 918844280247222316) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 1827035) (lf 1004411578487455764) (lf 1827035) (lf 1827035)) (node (lf 140754468946140) (lf 7748380189865518874644) (lf 140754468946140) (lf 140754468946140)))) (node (node (node (lf 1155205) (lf 3424553) (lf 7969822193439333613606) (lf 1155205)) (node (lf 88859811084653856798556166) (lf 1080949679992438812) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 113813212455051) (lf 7527136373262611120182) (lf 113813212455051) (lf 113813212455051)) (node (lf 7315742763) (lf 1099000918181838922) (lf 7315742763) (lf 7315742763))) (node (node (lf 112709673787531) (lf 3408215) (lf 9002902918560800620594) (lf 112709673787531)) (node (lf 102816619602099) (lf 113254932512808) (lf 102816619602099) (lf 102816619602099)) (node (lf 50033618231379) (lf 8855355999663247949896) (lf 50033618231379) (lf 50033618231379)) (node (lf 16309182643) (lf 801715507710803976) (lf 16309182643) (lf 16309182643))) (node (node (lf 10182981059645083369476) (lf 1134986279256350736) (lf 127550597431356) (lf 10182981059645083369476)) (node (lf 66524816023593) (lf 1117010363385823272) (lf 66524816023593) (lf 66524816023593)) (node (lf 136354006221000) (lf 9150666044325327929434) (lf 136354006221000) (lf 136354006221000)) (node (lf 141303956283577) (lf 765688909715030028) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 85837127537679366701088780) (lf 837748701165731856) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 17248559265) (lf 117653516222508) (lf 17248559265) (lf 17248559265)) (node (lf 1990885) (lf 105014501015590) (lf 1990885) (lf 1990885)) (node (lf 2056415) (lf 6789203541226405904404) (lf 2056415) (lf 2056415)))) (node (node (node (lf 13355901063) (lf 3375413) (lf 8560262118987189125158) (lf 13355901063)) (node (lf 1400875) (lf 7084387479601361141788) (lf 1400875) (lf 1400875)) (node (lf 7315497035) (lf 9298239977124063477814) (lf 7315497035) (lf 7315497035)) (node (lf 68726792233005) (lf 5460866824533992112136) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 9731956875) (lf 3514795) (lf 1098976173398786098) (lf 9731956875)) (node (lf 33538661834773) (lf 1080962874132037672) (lf 33538661834773) (lf 33538661834773)) (node (lf 64327672045651) (lf 9298122893429356281928) (lf 64327672045651) (lf 64327672045651)) (node (lf 139104933028083) (lf 1044909887320457224) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1761431) (lf 7526974222785304559632) (lf 9002984000946279481426) (lf 1761431)) (node (lf 94905178124558541550665754) (lf 900818886352863276) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 9224371956933029675210) (lf 1004413776705437704) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 8389615707) (lf 9002839847275296391180) (lf 8389615707) (lf 8389615707))) (node (node (lf 990878240020267148) (lf 9150485859658302554128) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12027736550504451858438) (lf 864786791604420654) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 1892455) (lf 1004418177033715754) (lf 1892455) (lf 1892455)) (node (lf 8658034753) (lf 8560117993903508357140) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 13490069641) (lf 3440961) (lf 909820588183748650) (lf 13490069641)) (node (lf 59926403964941) (lf 7600959364060951412764) (lf 59926403964941) (lf 59926403964941)) (node (lf 120960038027404) (lf 8855364999165921312826) (lf 120960038027404) (lf 120960038027404)) (node (lf 16175194319) (lf 6567707497755597504520) (lf 16175194319) (lf 16175194319))) (node (node (lf 9731956877) (lf 3260781) (lf 8117513249515194957880) (lf 9731956877)) (node (lf 12416622741) (lf 1080966172666970152) (lf 12416622741) (lf 12416622741)) (node (lf 48934106587159) (lf 1135019264605585484) (lf 48934106587159) (lf 48934106587159)) (node (lf 7986798647) (lf 9003001974662858768392) (lf 7986798647) (lf 7986798647))) (node (node (lf 14564139157) (lf 1080943082922639376) (lf 14564139157) (lf 14564139157)) (node (lf 33539064504349) (lf 918836583665713196) (lf 33539064504349) (lf 33539064504349)) (node (lf 8389369933) (lf 1004411577950584844) (lf 8389369933) (lf 8389369933)) (node (lf 68727732084797) (lf 9002920912068589207564) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 1564827) (lf 1080943082922999824) (lf 1564827) (lf 1564827)) (node (lf 7047028807) (lf 7379562419573154644020) (lf 7047028807) (lf 7047028807)) (node (lf 15503777959) (lf 1099000916571226162) (lf 15503777959) (lf 15503777959)) (node (lf 3285391) (lf 8560199058696801173524) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 873778601320824964) (lf 3375389) (lf 7305676356389798494246) (lf 873778601320824964)) (node (lf 319523) (lf 1116978477548240924) (lf 319523) (lf 319523)) (node (lf 127556839325832) (lf 1116991671688134708) (lf 127556839325832) (lf 127556839325832)) (node (lf 136904835899593) (lf 1004413780866187334) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 24740957921293) (lf 3293515) (lf 8117396152626348228658) (lf 24740957921293)) (node (lf 12886327440) (lf 1134992876326518812) (lf 12886327440) (lf 12886327440)) (node (lf 5302198289) (lf 8855365002464456196160) (lf 5302198289) (lf 5302198289)) (node (lf 7852679251) (lf 765686707470549000) (lf 7852679251) (lf 7852679251))) (node (node (lf 12013723795) (lf 3391869) (lf 111057922768956) (lf 12013723795)) (node (lf 9076653869361651826838) (lf 1080976068271767592) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 66526426882133) (lf 981902372551442516) (lf 66526426882133) (lf 66526426882133)) (node (lf 113643749955258445950943320) (lf 7305658327697637818380) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 14698111123) (lf 7527082309176361648144) (lf 14698111123) (lf 14698111123)) (node (lf 516143) (lf 1080973869248479276) (lf 516143) (lf 516143)) (node (lf 761889) (lf 1004423673115541524) (lf 761889) (lf 761889)) (node (lf 1056887) (lf 747678909252026388) (lf 1056887) (lf 1056887)))) (node (node (node (lf 1543577607) (lf 3260715) (lf 891803990382575654) (lf 1543577607)) (node (lf 127005338427527) (lf 783712102706954268) (lf 127005338427527) (lf 127005338427527)) (node (lf 129207314800843) (lf 9298023804341949300790) (lf 129207314800843) (lf 129207314800843)) (node (lf 16040943787) (lf 122609640243282) (lf 16040943787) (lf 16040943787))) (node (node (lf 112710479126669) (lf 3277145) (lf 8117513246216660074546) (lf 112710479126669)) (node (lf 133603213615283) (lf 131948911886376) (lf 133603213615283) (lf 133603213615283)) (node (lf 12470512453668972429395) (lf 7896134315027861192776) (lf 12470512453668972429395) (lf 12470512453668972429395)) (node (lf 66528306159701) (lf 7453313342881852227592) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 12147925139) (lf 138546786959395) (lf 972886378411655238) (lf 12147925139)) (node (lf 12416639157) (lf 1117024657037197352) (lf 12416639157) (lf 12416639157)) (node (lf 67626206978123) (lf 122605479125012) (lf 67626206978123) (lf 67626206978123)) (node (lf 141303956185305) (lf 7453286323483111211020) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 85837127663781805736230924) (lf 7379562399781945344016) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1728707) (lf 138546787287084) (lf 1728707) (lf 1728707)) (node (lf 1990891) (lf 1004418176765280294) (lf 1990891) (lf 1990891)) (node (lf 2023615) (lf 7748434233061047418900) (lf 2023615) (lf 2023615)))) (node (node (node (lf 22541129293831) (lf 3506487) (lf 1044926380263669798) (lf 22541129293831)) (node (lf 90068884532266470469812234) (lf 8855274910680699322396) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 59928551710733) (lf 864793388674187322) (lf 59928551710733) (lf 59928551710733)) (node (lf 110016824881924623630434348) (lf 6789032397843495747592) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 11745222795) (lf 3228003) (lf 972878680487854136) (lf 11745222795)) (node (lf 64325524332597) (lf 864791188308672552) (lf 64325524332597) (lf 64325524332597)) (node (lf 64327135158293) (lf 9298239987019668127816) (lf 64327135158293) (lf 64327135158293)) (node (lf 139104933028021) (lf 8560181037701221892104) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 14429642887) (lf 8855139796094808195088) (lf 9003056058540317540434) (lf 14429642887)) (node (lf 138001260109979) (lf 1116991671687872556) (lf 138001260109979) (lf 138001260109979)) (node (lf 9224371956382669815962) (lf 1044957718224109576) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16980599027) (lf 972854491232043020) (lf 16980599027) (lf 16980599027))) (node (node (lf 221207) (lf 8043699229632225706000) (lf 221207) (lf 221207)) (node (lf 127008023060679) (lf 927837186387722286) (lf 127008023060679) (lf 127008023060679)) (node (lf 7047274535) (lf 1099000916034355242) (lf 7047274535) (lf 7047274535)) (node (lf 17249050873) (lf 909808493555843092) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 5033271307) (lf 3547567) (lf 93465736609834) (lf 5033271307)) (node (lf 1433647) (lf 9150485866255372320796) (lf 1433647) (lf 1433647)) (node (lf 14765629580) (lf 8855419042361449857082) (lf 14765629580) (lf 14765629580)) (node (lf 16040911055) (lf 7453151213295266594824) (lf 16040911055) (lf 16040911055))) (node (node (lf 10805715085) (lf 3482023) (lf 8117540271112959230008) (lf 10805715085)) (node (lf 1098979476296319124) (lf 918839882200645672) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 12618104419557713788998) (lf 9298140910026889052236) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 16712130775) (lf 6124985642184786214924) (lf 16712130775) (lf 16712130775))) (node (node (lf 14564139145) (lf 819734300642869264) (lf 14564139145) (lf 14564139145)) (node (lf 68723570860061) (lf 1080966172666970156) (lf 68723570860061) (lf 68723570860061)) (node (lf 68725718491165) (lf 1044957718492545036) (lf 68725718491165) (lf 68725718491165)) (node (lf 68727329366077) (lf 972854492574449676) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1826967) (lf 9150548910053085855760) (lf 1826967) (lf 1826967)) (node (lf 57730333745223) (lf 8043645206227906461748) (lf 57730333745223) (lf 57730333745223)) (node (lf 66527500755017) (lf 1004418177973239864) (lf 66527500755017) (lf 66527500755017)) (node (lf 3211529) (lf 8117513229723985657876) (lf 3211529) (lf 3211529)))))))
set_option maxRecDepth 524288 in
private def p41428 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x91c01b82870feb3d3c8fc906e8b5f175488280fb1d86009c44c90ef081a170c8818457078e22043f788a909e6477487a88870fee241c44287f511ea20bc31a85b90b6a0b4411282f121be3f4c3bf84ef0cb2485c36986d504ea09e42d585af0c0a41bc7a7808704da046400f827f206e00ec11b50f5820a489c09390f509b613028eec0fb1d861034013889921de170c8818457078e22043f788db0baa44142d98e01213a47ec11186a1245217742ef90e9232a40da3a8c7650f8d1d363a887ab0e9943fe3f087909133479c07d8ec30baa44142e185b90b6a10348f98885110e1fd43fb88f5120e22648ee90ff24021124226910308fe1df434880370cb216b490c86d2a40347742ea9105113203ec761840d21fe44142fd91030efa10943488cd1199a1f843b18790a3bb1754882889923ce03ec761840d23e6220c3f988a511021fbc45485fb240214e42a491dd21ea3f4c34f84c3020a045484e9231084a32cc2319102a463161401c82f1029548068f380fb1d8616e42da844908961134239848122063d3c07986910965226627784e909b63f4c87f90f5023a22628f9c5c30b7216d41e383c9089a13a426d92010891479e07d8ec30baa44142e1801d01123d3c011840d2462479c1e491f3113243fa918d103110a1fd440580fb1d8602247a7809320de47e403d9202a40b1df42388660a407008c23480f3015947de446888081f703ec88151f388da115490148998b7216dc26d91f281f703ec2ea91050b8648148fb91e7110a1fd444c88f521de024c044906f1e9e47ae31b827723d9479e1e3802b1e9e02148f348998c6a03ec90285d5220a170c20286911132486c32c489980f600742e185b90b6e23c447a87ef0fea22644428431078614e426d91eaa45f16c4916c8f11232236a915c27f048d48a631a85b0a44f1a7c35090f5024e4272912c6350cb9488e01780fd018d487631b82770cb9481e3bf85a481f703ec2dc8033003e440c2ea90df08c6481c348921ca443084c0c2521da2061754882877f243a1692903d0df0b7200cc00f91030b6a3804701827520de09b41378289044e481c15e82fea43b00cc2ea910511ea1fd444291e3044e04fc7e9521985a2089a906c033241903ee07d804b009200447008e03005600b47a78fd301fa47fe06181c1038e081207dc04b009200442ea91050b8616d47008e0322064864837921d1e9e09b4137827f21be03ec102819901fa475a07dc77f009e43a41fb804d206e087c2ee803b002203ec06380c3089a071c1e38fd31102221444382e309de1fbc3fa87f723fe20bc47a89070cb208dc30286d4a43b440c02790e907ee487490fc27921bd48762e1910308de0f1c44287f511ea175488290df0efe1a442d2521b8efe437a90cd1030c6e013c87483f70baa44142e190df04ea1dfc2319217878e198490ac8852427243447a521184fe03ac907c6870545483607e80c2a417132c87a52098b6a09b28f7c77f0da520ee8f7883aa40f16e4018801f02de045a902c45708de480e87780891e9d480687f854921e947fe31a90ef09de16b4226847323c643fc443877d23fb1fdc48386d2a3f71c2c0b0831ca3f309dc88151f78ba6101488051f58ba644028f9d0f50a9213328f8c89923df246444051ed8d2219728f5c4cd21e947a600c801300f1479e8f18fd31c02380c1e3802b004e3d3c761808323cb05bc0b18204a3c7173c01684ef0795478626f810d0271477e38581610a29477629c854921ea206634f810d09851cce47e88188e531ca439987c6a3b71c9442d892b121d47662e98228a3af021c06151ab88a646aa8eac72d0e7e1f1a8e9c3bd23a5198e188865f80aa09222d2c6630b4a197a8e9c6450126111a8e8cfeb05f23f2a8e6c76d06c9001e003800523990466043828704d9045e08c8117040946f68de882e89231a0c248479b8b361a0c24a47998f321ea43cd51cf85ea463a8d5c0032355473635082b2a397055419f8180a393166c24851c784ea46da419d19704091fee3fd8832912b232c44a51a3a34620ea8e2c9191131470e17e91c18baa08b2446c7ef111946fe00380010bbe08da8d6c007000a0b648d651bd9232239a8ddc919107546e6447889aa36f001c001863704b946d60ab820490cf1fec43348ab8fee22aa8d9c001236317741ea51af8fe623a28d6c3530d420ad2428c7f710a1223e3f9888ea35718d421751a985ee089a8d3c5d304551fe621787f910814696330889923472464478489f8236052a3fcc7f9113d468648c882ea33f213c41ec90d10794676469881391fe204a8cdc15b02be007a8ccc15d02b2007a8cbc15302a2007a8cac059049107962cb8433092107860f281e10eb20d643c48869125624728c9c399075d46461768c6182360b2a377c09f01e91ba637785b70dd130f661e8333064a0cc45754c3d98c230f41938b0698c30ca419a8ade96fb31841c0836d16fa158c5bd4c61a32231841ba8563171d31862b18c60a3232e2c1ba8c5e93e727e429189f2a31f046c35682caa31b07ac0f981d4a317084c0aa8188a313065c0cd8448a30f070c0e48204a30b07b40fa81d4a30713a426a90fca30346047b2846d22654606237846b1ec145fe1fb840d08123b728bec7b10f5206641b3517b896227328bcc4ab13a945de0288055040945d626884e11ffd) (q (ReplayFast.packedGroup 6 0xc661d28318863b0e9418e43ef87760fba1f5c3bb07d50f9e1dd83e687d30eec1f44447877a111a224c3bd089113361df84cc8a23166428845138b32144a1dcc3a107714cee33b81e48abf165c2af455b8b2e156a2acc5970ab115762cb855ca3130ef48c4531987764c6298bc345262d0f7e29883dea56f0efc95b52578baa495a8efc59923bd47ee1d291faa6630e7428d8531183e30943e7933125d120a641481e6a6733e647d084e520b54cde01683c8a66b4b5c09c5333821a4b6240dc8cb103604da41bc913106d22ee46b88baa6631be40a788d106122176489885ca65f146c9868c1ea65b06640e7422d8486091400885b304594cae0b9817708494ca61c48b5ea64f1b44992c3c92647222448452d382164b627cbcf9725a54c86144931f811609b298ed26b12114c6e2fa85ed0e914c6602c85f707dd16e607180df003d005e00b85b904554c5e1d2870102aa0c7298ac7dd0b41489e2549226a6274bd434c4ffd89c63ff2988c37126193ff626d84ef1ff9132e1df84ca9f33138c2778f989f2f136c2778f96a61f0e1c986c57525950f7e0ab83dea61700cc95c85b304554c262f691a700220922983c18f03714c160d180d7040907763ea9301096e2304461892b1242233445b925d03ba140a981c7d50a5215d4974820b11b220940dc41b78faa14a4974820b11b206dc412c87f104906de0dc8279036d4b2e10892caa603064c3ae92ff896e151297ec21903014bee3b28364a5f3166429b52f78bda18a297ac6750ce61702979c3a502aa0c62978c195003d4bbe105857525db1f5492e871f25d72344488c91312214ba610585750b414b9e76b8e6d035a3a1a971d2e325ce06c40d98e56a5cf3a140d68e6aa5cb17b431252e39cf639840d78ed4a5c30a3c34a82a0a5bf115c2378f76a5bb404c26e915aa5b71eac3d98790a5b300b409b92d7a4c60f22265c6b709952e065c08a7114c20dbc51c43df8b321c1c1ef8516a5ab16648ca92b90e0e145a969cfa109ba4152968cdab09ba3902967cfeb09ba449a265c12709954b367ae84dd1e0d4b2e3ee85a1220a464a964c191096e150a958c3bd0c8a17025c0d2b117260dc45c052c7806a475a1b3c3a306cd4b160f481f303014b0e0f881ff03014b06959821303e6074a95fc11d09994af695a92b8a5771eb43cb52b9809a092295bc5970b32131a95ac5f50be21f1a159c22305654ace1098180a5630dec1c38c64a55f0efc08e84caa55b1d941b348f58fc223d2955c7e307714aa61df84caa54f23b4402c8cb1009461e3df87bd230d4a9610c8188a547055418f52a18776104c2f583eaa53f3dbc2418f76a53b17b4122529b8742086c1dc5299842a162494a436987460da294bc3a30eca0da294ac19903a94a4e322809304dd4a463e586c50f0d4a3e2ea82f3045d4a362e4860e8d031a0433e85c0a517088403e825ea513273453a809f172d49c613b9270a50f10341fc913ca50b10342e483c8a50746ec40452818f661ea43a74d0399fa159c681527f8f9a1e1a93ec1570a291fe631d87f924e949ee0159272a4f307a40f98182a4ef0e8c35486ad06c949d6110808104bd49ce2e683caa4e311bc2e68637044201f4015825f10760f2a444c8cb111149be0f481f3031149b62ea86e6a4d7232c40d52698d2e1a543e35267806e089a932c037045d498e445881d90e22072930c7b50f52174c34c4ee99dd2136c77b51958bee465292fc12f037108fe3dc87b5047e0a5292ec5290b41496e3f18796875f1f3c1cc821107120eba92cc7d10759495e17e923ca4ab118c2e683c6a4a701f490152518b961dfc330524f8d42139c0858137056649364268816a49703343ef87c6a4930eec2cd859907dd491e39787410f8d49162738136a4870a5404680e7088d4906040825c909b2464426523f85ee48f601c822ca47708640c5c0dd0205061e0c381eb031548e609384ce860f0e741835237804e0f1c03192358fe6220a84ec399213948ce01383c6a4630eec02980e707dd48b61859194a45302242225227896212844ed521f90e621264958848a43707bc1008102a417233c410c9211041480610d91f982ae0622066c7610ebe1702064c0c9002603328fac089088d47ce3b185870f2d479e0c885468923166c0738490a3bb0224224510590f6235646b88d4a1eb174c877c037045543a61ce832b213b08441d8506f806a045c00f4fd382aa086c1a181889c030e8c3b688f58ce61f1a474c6b7024e0b2a0ecc6a70b821bf437541d783ae07a40ec48998b6248b4330482f85b613bc08581388fff179402383d68fef086408147f392361ffa07dc0fb23e91fbe02180668b5f06a429c87730b2503ee07d8ec3004e226487785d50bf6170c881840d08ae0f1c44088830fde1fcc41788db0ffe23a42d787f711ea40dc700906f21d217747e99228a0df16e42d98059084a0fb27e9c5b50b660884111906f213a0a1c13582b70489380688285b90b6e1a7c913920a91eb087c2ef824f008208dc03292110c191fde07d8ec3081a009c44c90ef0b86440c22b86350fee485c8818227006e487c7a747f7a206175490d91048b5f440c2ea9105243647742db85d5220a03ec7618027113243bc20685c32206115c1e388810fde22a427990f50b5e0b2c0b08e010e160c7c701851700b218d42d99217044e) (ReplayFast.packedGroup 6 0xa645e980d116be0e4c04f8207095e1f3c606933100ba1bbc40888131042234c0df85a109ca307a998c4b118561fa45af8393013e2b6414c8bd307720c8c1a18beb04664cc478e929d232a108aa00c15503094ffe2da85bf0dd54ff63b287e30f264fee2ea8228a75309b4134864527514fe61138229002648229fbc7d11042241c9e4878917e61d4c1b453f58426074a9f9c8b911a14fc61ee8492a7df1d8413753ed8fc21e5a9f5c7970f321ed43af869927d3174437553e79186233a9f2c4b70a814f8e8c981bb27c3208c43d53df8baa1baa9eec36917e54f6e0ab8518a31f066494a8765040a0d9c0e980b50176463c3ca53c1831e4f029ecc195032e007a9e0c37f27814f5e102831505294f560cc9296a31f46648c753d38f561ecc3cb53d1901e23ea9e7c7030f8d1ac635887c6a79b19c414153cb805602c2976c5610ace4bb40ea53c9831e0dc40dd538d87164e329e3c38716bd19be1bf866ea78b00e40c053c38ac215a43cb876318514f063ac8358a36b16648da53bf8f124ef64838874a777050c9cf53b984b20d629dbc8b90a094e063b1819b27014eae0c8818f18522fcc3b193aaa76b07ec0c053b3a3320c7a498c76f0abd1bde37c814f0a0919be3ac818f073615ec3e7820b119a233c4348821120e0d641ab81b903761e243c3893100fa18dc350810b0142197447891bb109a236c12e82b30dee19bc47053b182aa0c729d7c5b705954eb601a80c4858b1da40ce82c506d54eae21993a9834a15729d3c82110514e964128926a747109c2198c290eae15043c384d3183d151e0c98546a743149c03b8c0ca73f04f400f539d982a306c33b9245091a4a161ec9284a48b109c219924518514e6e0f681fb03054e6606780dd050619c460d53978bda4e560268246a72707ec0c253918cf21a629c7c5ed048d4e363e89192a717066c2ae53898bee0fb29c3c1f502054e160c8856f0eae151a9c1c07702054e06219855ca6ff01dc91d537d80ee062a9bdc433092107863ac878903c224744248282a6f310cc0d2876f0ab94dde1ec848ea6eb0f6424993738f76145a9b8c2090fb6464a9b7d1d90d314db63e3936b8d4e1baa40ac81510f509f68c9827d108e21e29b4c7dd23254d9e019822ea6cb482c0dd532f80ee086410585831852307c0c8936518560a7460087dd23264b2c997887b0a3a208c61281b902ae04ac0c1536584161f642508c1b01ba062c04b84730376123c41083d9119e309428e85a0a6c705541a7536181ba4cea9afc5d10c514d760c781baa6b7022406553598fda22029abc03326094d569518078a6a706443ab92fea6a319c4142534f8bda4ae29a6c7570a89479e614842723cd4d2e45c8502a69307ec0c45347920e233a9a2c22700661092927c6772676493c8e45343911220aa9a0c039260b174c11752ef88fe11e4219858ea50b4a1461252ed833630a2951c04900960812942c51d183d49ee33b8492a4bb173c99352598cee1a62929c3d90a2d493e6148427248b1d5c8f352438066089a920c7cf0af61682902c02d264d47fe09386b7059943a6008801b029524ce483878a92631e1c2e58788925f00d48ff41dd8de607720dbc575036d24b629492ec92570e9495149218446493a1dec3bd2485247e29492ee9237009492249198faa4972489c5cb24091bbe10386ee921b165c98248ff88de49ea47ac0272509235e3b088f48ff302043fc439987324962465c63b2481231613b925290ff1f74874482f805a20ba157c223055d0ec61cc83b085070e7c141425b8442096a12fc22104bd0986110826084bb088412e4309873a0c2211cc21f047108de10f8236850b0e7c1424281873e0a02182c39d06090ad611182b48563088c15843ad87320eb21d5c399075521f643f887c907321fc41c41e791ae079a411c8d71045228646b88a090e3235c462481591ae2052437c87110dd203e438880e900f21c4403485590e22152406c8cb101922b646588ac908f23fc42348b3922622ca42cc91310b122e648988b8920f248448f48c39242230a458c9211161210e490884291c324ac47047f192561fc2460c92b118122d649588b490d324ac434485b9256216a47ec8fd120d22fe47e88be90c723f443148c9921a2322453c90d114d2276486889c9017243440548bd923622f2452c91b1149236e48c88da8fdb24643f648a9923222a23d3c9330f4d24a649687a691cb24c43d348e3925e1e9a470c9290f4d16c647085b091bf237c2d848dd91ba16c246dc8db0b6120b647285b09057238c2d841e7905a079a413c82b03cd1fc641381e6801f1fc400747ed8fda003a99fc47f08910d5e1cd835686b30e6c1ac517589ca45d298ac21126294bee1d192faa5570e8495552bb8f6a4aea93ec59924f94ab61d192aca53302fc94c52bf877e4afa99ec347253548b62fb922ca13b1f7484e52758c7649d211fc0e3047d48a61de9228a4731adc91c51dd877a47728fac3bd23e947361d191cca35300e48d44295874e0a5224ac59b0929155e2cb855688970ef42254445877a1112221c3bd0885123e2cd848e891b166c24644938b36124a18dc3a506350c7e1d2831e86430e9419044c7877e131a1b5c3a306d50d961d1836486c70e8c1b144cf877e133a264c3bf09910fb61dd83ec8a33166428c45178b32145a28ac5990a29))) (q (ReplayFast.packedGroup 6 0x15a41ac886d037518ae31585b30c5949160a786f903ce217c18351e7805e030a8c7c0410471463608d82c69903058428b4c2f82ae145a615c5a1268e1e1a0f0c25903c130960cc81d2983f10ec0d1855c982b10cc60a4c1b833e081260ac7a90f5a30362ae81f5239130063ac8757190121b6411886c97e74e9c0dc4beb806a030a5afc15724a52b66155831c935746bc46e4941815a20ce407888a902346bc44146ef92821bbc4198ad910222fac4d58215053a307c6008c1b0b3603745af838906de30bc5f987e10746463a5f5c8110dde2fac6178c0d042e479a5f5c83317d53036377883315b2128c60d859b095630544088941181a2fcc1d18199252a074c06080b916be0e246008299232e0814072801f02360d9c1b1876d04d93036408837d16bd2046377883315b225044088215183e306c06e8677092630a460a84a5181a0f7461280b50176007c0ca813d03a5309606e82150316075c8c681d5006207dc0cb8c24985302fc23f4c1f8dde085441989410936125c6068c15017e234e0eb918503aa234c081481190662b644d58c1f185e1f8440887b90f2d307e4d586ef183e07b410b8c291801307e37788331356128c60d84ab182a250460f80c1017249146008c2b18532b64107936910ea241c43d887111aa1f3c2518c1b0cee12ac60a933b239230a42b393a326294916377883315b226ac2558c15183e02e406084a3183619dc2578c0d12820e848cb8c25185707d4072939f03a530962cd8493040a0f749784c1f95b21bbc41984a3183619dc2578c0d1282075c8c281d525da3d842498195032e03cc1ee801f00623b5256ccc2b096226ac2508c1b0dde08544198941095212b460a8c0d017e062c0eb81d511a700c403793d890671bbc2b08833182a234c4d58ad9053a30049279245185e161c6148c1f094a125c10887dd181a306c06e86772392124c21383cd07b2309425b851d0b42234446688b9118213fc3d08540a50b037433b83d90925493e56c88d313560a746008833182a158424b8c1b01ba19dc24984a525964a146064ad9906630542548c2a91a720cc2558c1490671bbc2c48c2f10662b644698c2b248b0a748f348d38dde02fc10a88d295b320cc3778589185e2b648f3d32918012f4e01892a3003d2b6637789ab096230ac2518c1b0cee12bc60688331282085c3f48bd308e6073406080b915b21a625e9c589185e26ac2588c2b16be0df45f98199042e1fa41dc91a9039d20ce3778589185e1f3c2c28c290eae307c2b088331802084496591930a3a149c43d8875184a303443889070f0e134c2a0842717a626ac05f847897a712c42518c2b183619dc1ec848c906720cc3774ad9891a465c20984170305292689784ef1fc520ce4198c2b053a26ac2518c1b0cee1fa49b74833842e12c425684a11356303460d80bf26f91d4e9a385a08ddf1bbc60a84a5181a499c9ce46ef906630bc9228a490dde30041048753012e2d7c1c3936910f6208c56c8c2b0fc21e5c9e1876527922fca56cc6ef1802292456c875316be0e1c04b8833185e1f7492282090942306c06e93ab27c615a4614843323921eb49e147538dde300452493c7106630bc9228a490dde3004104936910f621c45e98c2b0fc21e5c23d93c30ea61d8c8f34bd38942306c256929690671bbc60087dd149208241c5938d0af621d44198c15095230ac9988b5f012e4f7432b93e3031a4fda419ca490dde30041049245071615ec7088e130fba2b644a08bd3012e03fc07b80bd016e4f8c0c6883297a729243778c0104124e344398849248a15ec1c58ad91ec2493c60d84a118560a6c5e98b5f01aa4f3413b9132a49f292456c86ef180208249c6887b10e2493c94bd3991819493e2bd84ad093630ac9278c1aa48b1bbc6008a49278e4cbc60a93eb012e1bbc60087dd26da30ac9228561149208249f193dd031a063c94b8bf2a8070e1c9f153eba65e3054252939d18194cbe3778c0114924f1c9f58c0d248a158456c932f14914fae60f86ef18022924293930f16bd4db69b686ef18021f6c9228561149208242c18c29095a12840c88c0d18364e6404b93c727c54e669bf8ad8a48b158452486ef18020824617838b0fa24e3443d8823248a30549cc8c2b2662025c9f193c9031a06445f98c290ede0da49eec08715b2125c60d829b01ee19dc13693a18c8a4722998ca490dde30041c59330a73b2b6424b937f18354cc65af865726614e66922936d89523052922ca490dde30041048c2f271a21cc424887b104621c41c5856115b24b2c28d92451856307c2c793a10a3a309410c815723f2060c09581bf012e2b64377829b17a62d7c081834f03ea4e648ef825704b2152c9ee524f81ba493a922c561095a12846068c1b01ba4914942848e97d712c461587e127d52b669b689ab0dde300425884af094630ac6068c1b0fc219dc4088699074e0e9430b8bd317d60d3c1228ad9065608cc6d9536d985e26ac52486ef180208249c6887b10e2235425884af094612ac2bd931518564e7460646efa4ce1bba998c0a71ec91bbe377829d18560874469c4ad094230349be8c1a902720840dd46ef935629244098c2f24ce1bba409c4b118561fa41d08811928212bc2518c0d1836166c33b86990c2e1874066936d0f251bbe10d8b5f013e0e4c377857b1ec11bbe2b084b11856) (q (ReplayFast.packedGroup 6 0x53b625a856129d953c617181ad23c153be3b18556a9db155c29d845d19e153ae143826d0b76091aa74c645089147b623491eca9cf0a1c12354e588d203cc05954e380fe117c05654e1802609b2a6fc17d02da0812a6ec58b03361652a6dc6350d22516aa4ac07f0c6a5252a6cc5dd0802010c1ea51b38bba10048d954d785c647bc0d6890924d64782945c63704ee4a2aa6ac30b0491534e3b28792a31f177c8c754d1881e1a44306549588be10ba457d495115d533e0ab8512a99b11bc1e354cb8f661eaca64c6e30f25531e048809306d14ede38593b6a98b0f9c1f7804f0849469603f863508be46942174c1f85ea307aa61c549257d530647e94bf856a20bca5ec37f0da54f8e10493e290d71c94488886aa977045435284c2a973115c31a8660a96f042c09854b5801a0ad2a59c37316a952c639e86eaa95f1cf437454ad90fa245aa55c8fd11ed51562399454905b0ad442a882ca9531f5c390891710fa0ec2a53c7d7076152961c58b82a947222c40e8132a94311ac939549f8b6a16fc372481b821600b440d549d86fe317aa4dc88923c552668f194979116525640e8136a927005400e80c6a92318dc32e548f8032031aa46c5bd0b6e18a2a45c3cb242a1972a44c6370cc20dfc93a51ef89be1a7c8f75487881a019aa42c7190da1520e1d383a1054d244e31b8912a85b14ec21851b3808646ca6a5c7c30f62352ca1654818bba1a441fd860ca8ff01948dcd2a70c1946ce24183d49b6f0d4c6db51ab890646ac8dc91b2a8fb1774306547ba37210baa3cd43d10822034a1f547786a62bdaa3ac6ab255151ce08681368c471ce43115471a46a0f22a37c027079248d4032546d89e64aa2a35c895105551a6128802728cf222c4038066a8cb00441154c538656314aa31c549098d518627792d281532024054545f80fa02b2a2ec645012609c2a2dc4530cb94a7631b88da9a974a746a554598c7610ba455c5c705b65162449c8ab112551663509446a53b0e941d3929ca8af18843a353e1a7c206e2a2ac54923b9514e2839451809e0fb2a27c0810c7610c2a26c07f2405512e1b8838b18f551262a4858aa88f1c5c27386d0a8870dfc5b9542d874e0e84a164dcd83fa07bc0c04dc98d561b926e2c1270d6e0b3a6dbc003000a097c8cf82b49a97510c6a54db38baa08aa6d7c3a3074e50ea6c2c26b04d235ae2da80130455352e6b58daf1b66352c1d181ef03ee0e941d08db71b92371417e8d85039e06b45128a2714520cb41b98b810dbe28ea6e2cd6b1b6e37246d78db303de07dc1d283a11b8a36140e781ad144a28a41958a0a9b8b37346d78db31a961ec43df8039234e37143a4871907460e84a22c1451701372613c8dc89b5f352c17c82eb05ee36dc6e68daf1b0a510c6b581ad09de20bc399888711fe3722a21c7c30f620e9c1d090f52859510609b931d0da150fe03e80b0a87b0d4c31b928aa877021c134543988021774a1bc04307ad50ce1fb85dd251950c628392aea857141c20994298bd60fb28c6c6a5022a13026a5d3fb285236bc6a58dcd231a3614a15802d09de50c4350881b8566206c4295431a8520b6c6d7518d9b9a0e8c1d283a1231a00e4a198daf045e0b542e98db328620d3aa1ac6a10da150b634c82a0a8570e8c1d2810502160b1c6d74d4ba86a07f40f78d4b24ae17541178033030207f40f7942a9a9750d4a1687b10f7e3734a198d8509de50dca1c8dc50e8e05fc29a8d4b081a3022a1cc1fd03de1d142e99367030550dea169433286a07f43d881ef0f7e1d242e9822f00660602a1ad42d074a0e84377834f1b660cb41978acea86737341d283a1007208bc2e98dc528621bbc1a787191b6550c63d887bf285f50bc3a4542d8f620e943df83a1285236bca168dcd05b60b546c28db3247e0d3c2e9942f82ee1d1aa16d4291b5e07f40f783a50742495c2ea8d85045e0b4c0198db3069e50ae39e8182a38300cc8e0542987460e94a13c2c9058e50962db9423802a08baa10c3a5074e507e0268242a83b0e6c3ac88e097df50745fb837317dd50761bc838518b5506e43e87a6939f506c25884a1139d506e4ea84a319851ac635a86b08f131d643c445258de6149438f54199efa06b4804541782ae060aa0ac08d010611e2a09c0bf042a0752a08c041004e019ca07d235078950360d2876f0ab530ae3e78c2aa817035c06c801ea813065c0ca940780e601b400f4815902a0ec2184c6f9029e0c22a02c57b03754dbe8cc801f05720c72837c08720dd33169b784ad094233129fbc4ad09362a529f8c4a114f94fae10581910ad24d969b285a086b3082c1ac53dda7ba442c38d9172a7bb1c5c38e910ea7934f0c9e3cbc90ad228ea9e1c5670af628d29dbc1610a314eae3798720a75306540e753a3824a0484102514ba29611647bf53a18aee15e42b28aa0a73f15dc2bc8571153d4e761a3818093df12ac24b89eea7330e8c0cc8204a703039433b93f0a6fb06641b44d0d9a1a128c4fc536f99ba126c68c536d829e1be49db8876a6d309b433d93a0a68f4d1c50284a31a314d1e25884a113dd4cc634180e709254cbe178923ca65308449b445478eba151a978c58327014bb697689ef0936275a976c4af0946331294bc497095612944e7524f83324ab260fc6ad0dd521b660f81a527520da2316c1f526420da21acc18f0eba) (ReplayFast.packedGroup 6 0xf2c7108881238a120c21740d3aa46034c71686351c7d044e12891a91bfd034e2d685a908f651e4236802b0856172404b85990b3613541e58881115220046a28e372a5a355c20680d3297612fc261800d0016044c0f381ab1b7a4c6404b820303e203cc23b8103083e27320d5c40d11024684236802b049e463c11b81ab28d2035492241e78b2e166c67340d3881a11b401585c909aa0f2c440888d0b32166c06994d91c3e4c646de824f2821034e2068d450cd614f43ad846d0056172426a83cb110e23f4445880f110222a444685ad0ace1b2c388871311ca2284069848703ce13f4a7940d381a6356a0f3c59f03cd54b60ba8d1ea9e716b42d494f29ab711b401585691ab527f62cc859b13f9339e23b8ce69c0706a46adc4a301552006a3c86351caa347c0ba847b09aa10ac29d86350b2e20046b0840d1995200623d8d1f09aa14ec2cb88010a6a34a2400c63508561c640bb8e06835706ac07888010155347e3de94790f5e1d1c23d842b0b9200acaa68d331102223468f95490e321c5c701954f02e6356c12780412a5a03cca37554f885654a471781732366356aa94c5990b36370498c8e229a3f10ac724954d1c6e1ef43d787472a921c747048d1f2a5216dc91f4d1f9c9216642cb8e410a76148c68f554d89d21384724554b8b32166c6e793191c555526aa48e371c921384a9185971c8214ec69455298b32165ca9455498f6e1ebc2cb84e91a52159c3ca8d3099f310340ba8d5c88f738c423d95231c7610ac3e087af0b32165c726845f0d321a4467e8cf9096e33caa9bc5990b36177c2ee95359b864c647125479a4ae51e223dc09708f553b629a86e8a8f3547c04b81f103f2165c6cf8d9903a2366c29d947909aa2a62a3ccd991b3e547c6cd80970f6e15d423d94ec9ca746bc3054e5186a649d2725c6ad02360bd41664e459222238a400c80100c938f617c82289c6711cc9144e27808e17941ea4e178d3e344c8f04ded8b32165c26492b7003636862de92489aff2274a4a4d5f8b4232fe9758724904f22e441349e98b6a09ba25ec04f249110ae72885cd0f821ebc2cc85970d3232fc70b842b097a38f41df92392a3e548c26492b71bda394c6d08105003616f416d924925b20fcc71344bd9ca217346bf8e3308ae27a425e84bb28f2357ca9a888124e60f0c0168e4b1b4205d472255359ca217346bf8e3308ae18d42cc859b238a10bc2418e272632013c6e39249043e175c46d54799ca217346bf8e3308ae18d42cc859b004e101c9198881238a10bc2418e272632371c10f80410fd910ae65f8e510b9a35fc71984570b3600242158d0b095a12c465e89e7246e01dc6af4cbf997e51e46d092571ca551e627784db2a6e368270bc59b0b2e34243e087af0d32385a932d1fd110d392ea9a83f51c4d385e2508d269bbb11641e5491384ee244a6bfc5990b2e35fc71e859b1bba112c00e84c89bbb35fc71e85bf256d35fe2cb859b1bba35fc91480891ca21134239844b1c9616d42e684d51c2e3684086802d0796222c40e813705a2499270bc59b0b2e37746bf92290112112c2398e4b09aa16d43d787b70f2e3944a3c953d0f06385aa9ec597153e15a46955479828a49926eed5471bba54f46d08e5104ee51e4725954924ae394c3be84d7177d5526a9e8da128f21edc3d7931ca8f354f46d08e512a8e1edc0fc8e1706d25524aa38ddd04ee01f431b85970b16163c22681a9028a04f401580b128f2203c6f688fb059a49443568e52aa931edc3d792570f25551e2cb859b2a8b024c322844aaa871ab4166553d9ca254f4aa0c029021a1374099953f8e66221c47f553d835a385aa9dc7730b1d54e600c80c2aa6f548c71e55358b32166c1f8840b07d2013c6af55338baa4992a98c5990b2e546aa97c5990b2e166c1f383e90b764f3600c844aa63b495c3c84d3388da0f2a689d31d0da5344606a93cc93fb1054a8b48bd917a220a4f4c9e90f821ebc34c49e993d227f42cc859b094212a46724cbf89de1374729951f1c792006405880093fb16642cd8d13092e33e24f4c2030b3207c42cd8d1113d2344c24d84a319a64e0c4fe49e9840616640f8859b094212c42568cbf270627a2688c44d0b32166c6888e4b08e6394471985cd2a5e128425884ad197e27a403b8d33083d54be2cc859b1a26126c251848319a627f471380771a674c646af8dc7008248da688cd110b32158c69085990b3612846834d118b32165c2cd8d33094234429ded3bd0f0d54b62958e45081e356aa95c4d12a4635e2a94c11d099d23ae47e88eaaa4f06a409955258b32165c082810d021635e46b886b7099d548e2cc85972a39548627784dd1b0635e4a8fc6ab256d547608e84c8a9831a8408583c91102222c443884d103a5302a8dc3bf247154666bb93191ad9545e02783e8aa2b1f3c3c5551380ee0aa2a88ca9f2a1f159c54c550d8ede06941b4550b8b9e2404484884d1112001c1e4548b8b9a522a9c4c05927114fde2b986c312324fc6975872094ef4fdc9f88a76aa131f943a747518fc21d42a83c10b0d420b6c09b924da49a0ad2a82c8110c19540e20485c90e3a0934307538783d24e1aa23c5c7288d54061a8826ea9ff011c11b54fd8e8a18a2a16c07f08ba50b2a7dc5eb07d553e62df826e915b22b442954f78fca1d1ca7ac7bb0d3153ce260800b07ad)))) (q (q (ReplayFast.packedGroup 6 0x35a4347c0371b651a2608a86a5105913f601c822a88e3128c5da4045808a10ac6a484fd08e2551c6c585c5005611bc089866b078d11c62158d4909fa0114aa38d8b1b3e11c431b82770b8a00ac08992170f06365227ec42b008a35244898cf909fa548caa386890d1e13446eb468faa8e495c6ef85c50056102401c871724324c9a344c42b1a921714015846f008a244c27e8409078e2214909888b101e22048dd8cf90a3615843d787bd0b2e088403e82770c6e495c6ce928b015a485ca1f865d11b61d1c1cd83511802063c1bf82070d121a3c2ed81b9104a1e9a67cc4fd2a461714aa385ad0d3600ac2378409078e22048dd8cf90d3e1a9492b8df71bbe046c178928b06a20b3267cc5c5005611bc1e388852426551c6eb827723d913f6a91954719f2353c27e8dd69a9f551c34f925709fa377a67cc5c52a8e00ac23784fd1bb233e43878e2d02ea05dc1e38d4f1ba2222c38c8251100e377c3f780670baa0bf43758dd50076368227ec46f0056171427e866b8c6e09dc03e846f005619aa67cc5c51c3e548c6eb84db11fe221c47e86cb0efe374a489c42b0b8a551c67c89131bb6548c6eb84d511fe221c47e8e390d3e380a71cd5471c3f495c6ef4e038efa1b2a6a2c811078d244e21595231226387c2e28d451c061a6c92b8e4109aa1a949388df706a2046c17882cc9c3f10ac2ef85dd24ae552a701c46f005618dc13b822111be236c44c880b110250fc2be88fe9a8b495c72749138c6e08842e289132a6e38ec26d869f268623fa67cc42b1a8a495caa38e2d19f2377c38c91a91ba133e6237802b04ee387c7018cf89c5b0fc41fb840d2a5e05d46aa4e038c6e09dc237802b0b8a485c1e3888b101e15eca1f4cf99c9e33e417e8e029c3f09dc237802b2a46244c71d8cf90d3e36726a2d5470856351438b8dd91c86244e2748913242a23fa6a2d547085635146ec8e4904ee00ac23782fd1c060fc41fb952f1c45380e31b870f0b8a485c6ce87730d3649b26a2c42b0e3a35147278e050baa48fa6a2c42b2a8e495c6a24d9d8c6e08842e283c71102221446d92130bfa19726a2c4710b8a377c0158409078e09dc31b888b242e203ca1f81a91a89365e3638d2e9a9310ac6d38d490b8e365a6a4c02b085601146a48da69b2f495c72a4d49aa4638fc6a492571caa1a7c26d8d5b05a20bdc99387191c0d356e01c82269a930fc4a9783fb1c51044e08983f71b2d34e62b48d389a8b165c9e14d3f822a0ad268fc4831c4d20061bb94bc8cd7165c68f445f9ca6220a22ec48311e24714a4a40d3881a48ca022c04501a6117c015842b10021714a91803924ae117469f88871c5a38dc47e91a90d3e136c6fe87190cd534fe02280d308be200431a807f2a4611bc015842b0b8a165c22e8d1f91162214407921301621984673c1a92a752a4e2ef8041049e08da450c2fd0f2520060158a931ac2228471a880100fe339c440888b101e00e468f814b035211640584d1f820a046c3f682231be5339e40095230072495c11785c308b92a4e21581731c0e1ebc3de81750e9e391c38e87c10f5e166c34c934700ee3312472c5c909f922862cc859b00860104419ce292632372a400c2fd0f6e1ebc2cb8793028a163a22fc0d308561edc3d781f103f21ef422f8e190072470c8d48e551c0e1d241dc82df0e321bbc178836728891d6e206946888bf09e422f8e0c8cd748643684639953a027c4fc445f88be025c21587c104061ebc0f8859b0d221a6423c8ce90936128c65b938313c114fe1fd91aa8a7b390438c8dfe89fb10141e3445d89fa117471684db1c6d117621587af0f7a50bc22e44fd88ca0f2a22ec459097e0f1c22e83f125f112fe22c8409078d12e610887dd0762441498a445d9c5e392471c84db1bb906ae41983c681a710ac6cc80d30b9200ac22c83f7078e22048e28483292a369a069cd9901a6166c2cc8d972632361c10f842b090e1724015845902260f1c4448da70c6a117441587730d364adc6cd84b903551176442921308b2172431a842d8d2219620d5c0451b3210ac22c802b0b920f2c44091c500fe10bc445880f012e165c23c8e030b21044e2cc859b07e210341f4804f1a91034e21581131b3a01fc2e4802b08b2102406941139b2e01fc4fe8d490046116420685c901a70f1c44091c5022610c2022c097085616640f881f90b3651e40698d9f1b3207446d585c7005613a4699888b100e06ac0228d97263227f46c38d49008210a620681e7849e019a022cdab1b3e13a42e3802b1a6622048e2845d00fe025c0f881f903a2146c02284830859011624384e90b8e00ac699888711fa22044468d3f0b32165c29d853f1b360efc91c8d8d04461a840f387110e26236c31c842911ca22ec25f84ff0a060fdc02283d4897f16642cd85691525121e2cc859b0bbe17746c3847ba632365a0f3c6a10d961df46d341ab9b56367c274842b0f5e1ef42cb8d9d0e8e1c5c69485691539044e31a8da681a711eca3c809708561edc3d78d1f2a461724015846d01a6044c7168e3709aa1a7c1e588810356236c3c8847d1c6a1df44a341ab8b32166c2ef85dd1b7a4c6470f411388da00ac21585c92a4616642cd807f03ce39040d584e9081a23d4445880702261fbc7109319282236fa0f3c46d00561354a1691f1079506ae21585c92a4639046ac84e913fa) (q (ReplayFast.packedGroup 6 0x49242de88f5110646bc6cd89490dd60be49614dd78bf6044c01e954b0baa0aac09592c31b570be411749498556316420684870e1e1cf494682511291366e0958d3983fe07c40c14d179bda137468b403d9bda345c2fd811309be0eec6cd8ded1a2e166c2cc9319055631642fd8113004a00f412889491b5649242d98d389b570aac62c85fb0226009424385970b36004400c88331a7216d42258dbd11ea18d444088db044634d417582269a7320cc877894729ae352201ec3bb1b3617ec0898d9d055631640128d390b3236ac38787170e2254a429b83f111ea220444588a9103a201c26084c30266064401e4dab855631642438dd71b56183a6ebc2ab081a31626d5c8ed111223d2419c5990b3620ca6cec10d0216367468b86b71a69369e1f885369a9316642cd8d489b431a447144d9d8b32165c082810d099e345a6cdc5990b2e1a7c3508d17247234d2155c2ab1a9f16cc68ec03304550aae2fd82ab1a6a54c46a78d171292044c68e954b05c21c6434f810d0b9200b426e94409b33137c3684d0989ba3772155c4bd1b7601340ff87bd0556342418e82489b0f213411188db056a18bca804d09897a36ec95c8d091b16552c16d82ab1b0d362e17c91c09b0f05fc19f93172a52470437787172a95209e01780fd00f1121e2eb85df0bba209c62c84bd090e34226a7c4bd1b15121e2ef85dd104e316424382d10bae4d9c8e085b72a960b8416d89491a6a36ec18582cb00365352413c5fb022617742ef88272a96353c24382d10bae0b6c69a8d870022089a6c3d24929aa36ea69ac5990b3634d2413c487007f0b449fd403d80d6019c103803f007a209c2824d4f8bf6044c02e8ca89a870cfc1244d3783621e0470b44878bba177c684848711c713bc26e8d4f2a95121e68485dd0bbe168c2cc859b080a121c98c92d31b6254c49998d16890f342401685a3090e17742ef88e32a9610141e48881109a16ac2eb8dbb1a6e4b4c6f386ad05de0b2c6a0c01b049134de180830b1bce042c15948e38bba177c69b9529090e238c206817f18b1238e684802d0bba177c69b9529090e176c2ec85a30b56175c99383c90e261804445880711c636ec92489fd0076019c62c48e3805a0f2444388fd0da60c8c69c85990b364c646a088e310ba4b4c6f3830505d60c2c5654d418b36166498c87771c1534e62cc859b1a864c646a04d378bba177c2fd8d371a72552c6c381129b1736ec02694d49b0f1c5c2d185ab0812481269cc5dd0bbe34e46a7d51f1a2d352670593191b7134e62048d370b4617ec69c4d3b910a484c32c4d39a666044a69bc5dd0bbe34dcaa5951f09a2345a69bc5fb09ce044a243c5fb090e044a69acde7263236c2243c1ff03e2121c09581849a2f16642cd8dbf26323882684c5fb0225121e2fd8113090e32a609592c2890f32a4a9885dd13fa38840ba848709ba342408685df129204dc93589091a2e552c68ec5d505e64d9a68bc5a30b565212684c5fb19f300b40894ca9995207fc3de831d0bba177c2eb92c313fa4ae46dd4ca98bf630060958c0098b316642cd8d55263235324a4c5990b3637ec98c8db4928f16642cd9518928b46843fe4913810e09b223dcd090ae6345a08cc5970b360224225411392261a3c6008da7180210ac0898c010b36244c2cb8dab023248a46cc863518b210ac2e3848708ae11ec4a38691128a32a24a3cc010b36244c2cb8dab023248a46cc845708f618d462c842b0b8e121c3db87af0d0e32a46ca8793128d11ee600859b1226165c6d581192452366431a8c590856171c24387b70f5e11ec343860b11ce36543c988db128f1dfc4a3447b8b36165c9148d990c6a121c34889451356182a08ccc0118b210ac2e38487122604643e087af089a11cc6cc8da70d32101431a869108f623746548e5288f716642cd821f1292361c241847a9953237c41592131112196436183c298b316642cb869f0d42366ca8d8d8c9803495c4898119039a2cf63db87af0b2e1e4c2c74913808a35a48d48d731b0210ac3d787bd24ae1d2434892571b0610ac38c87c10f5e1a64a918d790b32165c69b8d35096e34b23d3c2210b8a4a7208cc7b70f5e1e9c98e87a7023200e48e189131caa393c3c18e1c9227244c3be87811c31244e726853d8efe384a08cc7a70072011421587af0f7a470c8d487490a7a35f47268e4f1c0a1c645e7891321de16d408c8ddb04ea384a489ce0503fe1ef418f8dc318b20c0c6f5882582360bc49d7932e8a7b1ebc3de8039238646a43a4842b1226209459e95231952300429e85631a61300621581f90b2e166c29d8c011c3a383438c92291a3a504c2518a08980310ac3e087af19f2395471b95471802377a67cc71909ae34c2654cdf91bfe32a429d8dfc9953381c21587c10f5e551c6e88c018d3209d43488bcc967b07c48d487af077200e48e185971a7632a4a91853d167a382426b8d2a967b165c19b8b3c904b07c48d487af077200e48e18597104a30045508d3b19520e1c67c8df8980320940f891a90f5e0ee46008e071bf209d46e895471bfa14eca918dfe980315a46004cf98e323872600ca73154e0cdc510491383e207e42cb8d831ae6075438c8d3b0ad22a9a3d3cd9f1b4e1e9c6d5877d0f6e1ebc3c88d9f1b4e10ac3e087af03e207e42cb81d30d321a4469c8aa4904b165c9e347a7808a) (ReplayFast.packedGroup 6 0x6f60de81db037d53263da87ad299155be097930290234a3440883c2aadb306425189a8aad72c141968ae8aad3216c18455678ac211fa40dc6a1103555964bb84a112e5558e885840d1d9147fe8ff8320aac3012c28c555f99e6194c67b555d8ca6195465d555b8b061e4264fcc97092e327aaacc1a506d5555e02c8246aaab126c64f5235a46a01aa591c6530caa2c8a8dec5df152646f430649ed93da125c4f05553875a5546a5687249b2f1b146cb554f8dea39228bfd17f1ddd553677183f71df5552e02b850f07d955267019016aa730044a9c553b88ae48ca44ac831112a1ffaa9bc17f02d2145a1e7cab7079e2acaa83c4ef2a0d0f3e1e78abaaa5f1bd43905105a62a441491c52a7a54e0192a96c71922d554a65ac8bbf0d8a2ef2a93c01d018502ce37a8724815f02cc00180aea9e7009ca795519a686478aa81c417009e53eaa80c4a3176153ce0329235246553c60cc8366a9cf11cc8fa54e59c8a1c92a6dd4db070a0db45c154db96e60de45ca54d795622b0c1b98aaea9ab021c06354d1975a2ddc1b98b86a97b1b243638bcea977454c22c8f8ca973047c16554b186d24df40d080caa90b009c2068041152625140325481805e031aa3cc215039d51a655f8b1f0cae2d02a22cb0906fa2bbaa1ec02d09de1a8492e543384fe2a4aa17c04f07d550b62ef84050c1a239c47691a1111246fc1e35405880a4952a01c6a102160ad29fbd505078d4f7e584839314254f1e0858d48a787006413653af811e09b29cecd8711014e362db85b30616535400d82cea42f173490b44d98b8e5212155c4d9055534260168d08897f00ac25f53838b8a53428f7c2e323dd39263e58e48a6e3008ca72535384165012436c76f10d9077629181dca57b508495e492185b624821dec3a70779470e27191c2998317346604dcf8246373a6e0c20b1b8136ae2b48daa9a8717246a1475187461d4299ec5df2a054cce01494f09a6700ac699532f8b8a5202993c5cd29714c762e294daa59309d4a1e52c384364e7294ec56d26a549c62b692c8a3db09dc8f65249870e4dc28c7c24f231d4916104938c9197088446552398fba0eaa90cc033234d481606e927a9b8f1f8c99e43ff87fe371a069c5c901a52c6e2518b1aa3db01f431b825ca387173c20583c8a35715242245177822e052a469c21511a53b7e21b80e1091d32063858c809dbb179c2f487c69ca717b4a734e498a524fda183c6f5060d330622b83c293d727ac4e984a31981273e71689ce93d712bc24d89ea9c87015c1f44e3d880e0fcc76e4e398c7a112a716c4af095a126c4f64e1f8bde0faa70bc0530409276e25284af0936276a705c4af095a12944f04e05842a03641024e0389d213bc8074dd7880e375a6efc341048937762ef82369baf10141f98ede9bab4ad48bb82489b9f07e40fb86b10599372e2cd80dd040937062b485a09b37148c6cd4a6994de12845344dbf8cf617026dec20b0fba500a6ddc0910aa211226dcc08704dd36d63ef8746921b086448694071837165c60d4db1842a02fc0c54dad842e0ee26d5c1911b3b082c0dd4d9b8faa4eaa6a6ce372a8e377a6a4c6a10565350e1fb933687a3120c1e84d3785de0b2a69ac4a1173134a6086810b1bd1345e1a18184965b148c5964cf9964a12845974947928e044a654d263027122ae16882288fdf22d448746cb8baa36aa29dc7d527d512ee68584a313ed0ffe2fd8113007a316468b85c907ee14ec6e786cb0d364b6416883ff0e1e4f7a1ffcd170b92316401e83f725b21b2c29d8dcf0bf633e41e48883235e22ac6df83ff1b8216642cb94330fde348c25d8d288fdf07fc3de873d1b6a0c7c193853518851b2e62c803d07ee172468b92d918b200f41fb85fb19f217241e488811152345c4558dbf0986222c40e8597026606a42b486cb0b1e370a365c77318b200f41fb85fb19f217241e48881110a484c6548dbd1b72372c1c694b88a77316401e83f70bf633e42e483c9110a484c44388fd1116201c4558dbf1a2e0ffc6e0869f25b20b8429d8db50ee634d43658dbd02fe35346e587ef08ae18d430286588a7722ac6df85c90d3e316401e83f70bf633e41e488811152345c261888b103a165c69a8dbd0a76370ca93858e9a6b316401e83f70bf633e42e483c9110232a624395471b5a1e9c6e548ab91560fc42cc8597077e48e46d88d1718b21724a8f8dcf05b64b62455cc5907fe370401e85fb0b9233e41fb85990b2e0efc91c8db10a6e547c95b870f1b9e1a6c16d932687ff17ec08985fb19f21724654803d07fe166462c83c9110e23f44558dbf09ea3322455c5990b2e22aa68bc5990b2e04340858dbf2a3636c2455c3bf2472547c6d888ab1b9d32a601e83cd0bf6146c20d4c59928e04ac2cc859718b213bc9688dcf09924adc00a801b0b7a16dc6a1822e98b304ac0ff85990f7a165c27792d11b9e0efc91c92b725860c742de92b89293175471e49478baa20cc71e8ca891c7175417c94b09067175468e466b804a1fba01ec03d0b8a20ca155c2e31a6d00f62fd811311c60aac62c88f511162074206803d1b7617ec0898d9d004a04ac96192d902660b444a4954b05b634d4933830b1066251c11681af1c4a0a1c3358dd4929317ec08985d5045e00dc4a381ad1a9100f62fd811302560aac62c803d2a96175468b8dd70022))) (q (ReplayFast.packedGroup 6 0x5aa62e986269a6b34d45cf4e8d9d4e09347464e599cda093472c505f95622b041968aac95c72c8457f832d15c53a5e82f8ef9049a3a5a82fc2510496417ab53cec92076521488556a58ba65732b51c4a1156d4a0e462928323d95a8675d9033049e438ab06d60d2c155a7e57e8ab3070e2852b4ec40d1cbd5a6e108820b14255a6673183f71cd95a5e20683f922895a5630486071a5958feb1f8cb6a8b30204a2c4b7b971628c41b88b7aad2713a426a8eecad230874955568f977612845d7568da32e4bf27e8cfdb09b63f42b45c337065e2d8ab44c10d09ba4b62b43c44f08c63b92828c44f20a15a162f88246ad07223468f5681804e4972a42c24f290959fe27784dd21f959f62c181a6acf71a7c3508eb0acf359e474084db1d1559e627784dd1dd959de127967588c65812b39c00b25b159c644091c5086159be34f86d2acdb1b7c31442fb85f6060ab35d3db0a6d5326a6490eeacd31ed43d687932ccf532436d92f4ac930dc4b24556baad62cfab32c34b0e9557ee29595faacc753241155661a5962ac2b2fd0372202093c761565d892e330ab2dcb170a522c3a680c6090c0e3402b2cc407080a3a9ab2bc407080a3b5ab2ad197031148d691980272469594e01684ef24b9589635b962491431ed43d688a0ac9b59345328b8506f6316ab28c53123f1593e2b48cf0ac9b59341c3837116e95936515836f14b1592e2948a84ac93063c9f156478302061c0ab8536ac8b0dc41c38b76a95b1f5ca5683b0ac870dec62e5555a74613227ffc4db1ffd3226aaa8c89191955562569554ac830be4ae7563f894232c2b1ec3f91ed532262508c88ac774c3c66656398dbe1d22aebd2fb2bae4ab2b1bc1eb03f6040ab1ac6f309fd446e230844f223558ce3ab81910ade1512b18c36d1909577eaef837307162982aefcaa706e232122bfc3850afe577a48fc6bb123d56860c695a0939726d44e5435783e607ec04a9196860f0c1c0ef8356ac5f1b0c2948573185558ae4d0849b133924ce2518c888aff15fc49954ada95a1c8a4cdc9cb0722266a4dad62b12a60dfc4da562d870a0de4632562b86e60e2c4a85629a95a4eaab13c9070f09271eb1389c696bf14c45af562789522702b12c1270999273694b89db1399588e0a292b2ac43163c23a561f91c21dd438f55f1856e57c41b355538dea0cb4aa94c97896212ac64b561dac3a0e141c5894eac3b258c1c189acac370f9402d5619ab46337ab0bc49b13e158561ee805a9a7f1a8469f47538af61d4ab09d10b08de3d4ab08c5ef07dd32fe65f85a0aaa71f5caa9560f81b2016ab06c40908163b5ab05d12b081a3b4a138c63f04e142662b48575199532b62f783e68d0b16cc3424c6385ae4282537ccad14de0dfc6314727a1ce3f2c16d9098877f0efc39356098666311ab03c7db19b9327e64f84a10952324a342c5b50d0958162e694f2a4db1ab49364b1b810a020c1024973963625cc24b8970ac07126c4b9560180a60faaaffc63f04d957f620f84250a620fbaafdc521166d54dea179536abf3023c10255dda32e577400f534b91a212d49a555f78382032aafac20b2a9d57ce15b92ad2be307cc18e47898f12324c24d8c86ab870584ae18320abdf103473455ed993a126c645535389063222905c57b24164d4aaf5c20f2a9d57a631f826aabcf00dc8eb54f1857e53c265fc6f3197d5316a62841a861308cc18455e586da2abaaf1c5e70c4d578625795a4abbf08241c183acabbb04fc0c055bb867e56eaabdc3332af50e66104838b073252b4ae555db8b7a16fc342415d863a0c6c0ae8246abb30d949d7d3af06cd575e0d0826c837315f40dc55a38f96082cad1468984461a2292fc18f06ee497aaeac2b706cd574e31f8912aba34bac39155a3872215ec36295a30b41573e3da87ad0f2524a64618928ab9b179c3124dbf8cfe36faae5c7cb0d861c82ae4c3911451571e881846f1e9d57162c7847caad355a448743bf877e0eec28855c3877e1adc2e053f18d8e4fc2ae0c1c5019556fe19680b2ab7b05541a292a4ab770aec9d841938eba064c2a255b98c06182455f4727a336145a391c7270f3e1c8aadbc19b099956d63d687bb0dc20d2c3a455b383360742ad8c6c30f0d56be0748204ab5b082c4a955ab8d9204bc27855a98d8e1b1459955a78ae215cc5d655a59312126c4c255a391a2233c48889070e421e8494855a1896a157aac3c5172b0e14429d2d2a90abd33466708cd10d8e303a682cd050d8e305a0dcc787274a06e2acfc6c90ddd5076a0e881eab3b1b143618ad48f13125c2528c888ea71d4c3c45599ab321294acdc49b174956665cc8497172d565e0508a2aab2b0adc8fd559382c20c8258dc4ab163556463a99514ab1f053c281453b8a3614eaac6c4b109422622905d20b0b4153fe3ea8b3e912b2254a7f558b8f9e15cc2d055898af60e2c882558782b613323f9c2b72559003e03287f3001d5616105935d86f64d722abc55d0aae067c9544d199a32125c68055838de61412ac0d319083d4a1e512838b16e145fe943917ea54f010c953947c96d71bd45b5557f977e15dc5d34933926621d2abec56108e955ee1c19104aaf3115c9395577834a0674266557582c20c7aab9cef907f2450aa7fc5e529fd476e8ed8308928b2514549557184120e2c1cc41db918621d20dfc7450c55) (q (ReplayFast.packedGroup 6 0x5e0472788872b2223f429e86d2926b4f44a1f41199afa24d46cf8113004a54d42158e25049e43bc01e85b523ee04647184d7d9b3e10acbc180d31116201c08980252a6a389403349359afa03cc0f8805d0406040c0fc8d9f1802074408980252a6a43142158e250b32166cbc185c901a653cc440888b049e203c6e18ddb2632107c49a895501361fb26cfc5d32f0643d46be802b243235740798e3b111620744078ddb234e08a401c82d12f02367c8628deb013604e271dd0f51afa00acbc185d31c4a48cc1e285cf2f02393ca8f923d1c755e0e23297831af9526601c91a69c27088403e87ec9bd75e0416890c51bd652647274deba18a0b441798deb1c26088c0d68139102e1fb4a9a92191ab95e06bc08e4f05fa547c71dcd9f09ba38eabc1c5970b36113422792291c61376e056945f00fe376caa38e30af0313bc26d97811b3d25064a09232aa6b16642cd8041008654d28fbc44f090623948fb91b09c4b166c20283f3080e10ac71295031ab95e06a918e3aa18b043408590c4ab231a8434f90c59bd654c471d485b8f9e564242bc10d09be130e34f84c2860f0c1c7e484db1f7d0c1e27784dd2189067e0cf812885cb0ca415687590d8a0c1c42b82e4860f216c4348306aeff555c0739728918715ec1058c2a8f3f15ac980479d8f3e1e7425b85030a8a22de46188b6a6cb082c9b2577d8bd60f9abb1c53124f9068e0d19762aef7055cbbcc21303055dde179836687330cb41cc5773834a24c42659772aeeb0694bb9c76f06cd5dc61a6929a924f249c43e9192aedf17aca2852538dfe14bc929576d8ba21a62bb5c8f129215da62e886e4aecf1aac93e57098f5a1eacb84576587b22d7c3dd848caec7067c00f57618696061ab32c7df2cc95d5e21c9756aebf19dcaf1575d83ea122c2af53bf8a2614440fd87bb09250eb69df83acaeb70f6c33f8492aeb307d42af57578b0611d2498c1a512611d9e3b3876b0b815d5633b91c8aea7037424947038bd21c0c2e051ab8a0e15248d585bf098d5d461439556ae9f00dc06148a7914e2242a29c41528a55d3617084d89137229444d574b8cee5d263f28698ae8f0224911520784f2481aba2c089018d5d0e28384c6ae8309fc151573f810a4792b9ec08301124722b9dc11d003d5ce60139467a8ce0f1ab9bc6a505655cd603692a4ae6718d4218475b80821d6ab98c53300d5196e3bf85cb0cb557a658b807712f14a5e019804d00f127364e69297094632c2a2ed5e928ba4722b97c3a50e021f1aa74c09329d15ca602c9728ae5b186c30a85c0ae571bfc3a455978146565ab94c5f707d55c9e383851699a316ec2da862885931ac41644c0999a2567c60486c5199d5c9680884551ff1567e361959eae471acc35787c6ae431c0c3e386b30a31304667b8c110d8a33d2354c8a711091a9e35486a70f8d58a610687d72c520ec2b8fc2070726027c0dd571d8baa1bb2456c6a1022a352445684c0ae3747743b6864506d15c663ab856b0f095c5e3108698829305040a485b8ae2b08341b79192ae270d9c094876f0ed2131a9a8c0d526a15c4637e86fb0b815c3e3f383491b595c361a5862aae170d14495570987b2494c0fd8492ae0f1884a84570581ce1a0cb798490ae07186430f80ccae030f6499856ffa432040a6dac5a527a202ba464c6770fc21a6490c80dd0cee1f8410a81030176469c34c45818dae36d2035c6ff0a2d01a6035800100d113b627691e311921602689c5cf105e1a8468956fd970a0cdc5d056e1adc22c3ab7ac5f30f8d56a6ad496f4addb2fbcb7656fba4f20742b7cc4d509d2457ab7bc143027a0e9c2dc8205032e4eeab7ac6ef16621b245a156f3a5260a52b78c379070a317ab77c20d23255bb6648836d18e15bae0aa8180add30834a5656e780f201240278492adcb0fb402991c8a9672d4ca598b60adc7013c03c56e19662180c5975551aaa20ec2b6fc64108855b761a38dacadb71ed43d48698adb3185c30e80cca3ff058464091df2aae47fa09dc61b0c2a033209ac13b000a04d2b67c37314210eee1dd96ceadaf2bc450a837115f95b565098b0906fe2bbab69c37315495b1657195baacdb465c486566384320514a0481ceab7710141f990ea897f172425f51ef8b9647ba0eec56303b949b6179926ca387009c8e155758e0a56eaa78c76929e155863859574aaaf17dcaab482d844620b2a44c27529114f5e1d393d68bcf1ed43d685e72cda1e4a664c04f2ac1312e66496c50a3a3352450c8a100e6598a61bc6830cee0a82571cae3189630dc64c4c4b86560cdc6254c37865e30dab57c4790b1959b6371966c988f5abc623832f066e30d2b68c561097157eeafd965a988f311c1958c8ead9f17bc2e04f7588c63dd2b66c46308ca3d52b65c7d50b415b2632c96c7a42a0f0ab62c5291993333c2918cc896d32da41198b4aa6b711cc9ad56c3974a12845d45645970e59145164f7588ca113c7ba56c1962a12a458555c3ab86477ab5fc4ad094a126c67456bd880a44aab5dc04f1c3d5ae60b48204ad6f0f6464056b59ffa13942689004ad670fcc2029114ad470134b4248c991922212b20d6a3157d53268af84dd202d4c962e7802d09de4c9436a48a1a9925904b1b88a125f95ac624d8b8895cf0cb457345f18be20912b57cafd162e0cb457056ad863e0b3ab55c2b725f5) (ReplayFast.packedGroup 6 0x5bba45bc8b7260162262198c0cb10f19f414a5885869a0d1c3745883802e08640a193bb281602d40815881841615ecb65587f802e04ec934581b8f661eacc0d8366b0fb005c9c380bb27b161ee3ea80b2acc7005c07e96629a3333ac2508d18b0f3141c9c4550b8d42542c368587786ce0d8cc3ac64312254c4e00b87e50c424c4ac39c287054161c639587350f8d4eb60e68089275961be2d48d3a965b14a4596586da71261aebff892aa94700b4a515869896212a44c345f98dfa17e2c0fc02d021a528ea5183c8a7cf3ff49f3981ea77b1f449de83aa9c7b100c71e5867870a2a3ac32c24f1f2d618e00b87690eda5cb2b3dd67b1d721a947765861804e485ac2ec0e730b9617e073834d30bb037414f45598abe15643b18594b0b7005c0fd80e101ca0624b9d8184ae135c2492c585994362c0cac48b32b0af0fe41fb8ed6b0ab4e1c0e758538b9e0f22a37c5c928dd61461a682a8a8af1f94a2b584f9d7a0fdc763584d87f21034875583d8df260f292fc57524bd58e63ef9638b097103484158498fce1f94152584787164b2ac22c4b709e15c7e3e785a0a74f03449d3971eb087086c1a192aab083086c955583f91020f1aa8cc57309711b0628181df26991af636086bd2a3152ee96f94bab00b1d641089804b07b12dcac7583b8b92350c2ee9342b0730cdcac458378fd236b2983c37f260d60d61b1836503d260ce3d483b8ac4f589c4674309864e0c22bc5c38b2f1560c610981cf305f07cc0c248bd917a0f129f0d3e12ddd60b63ab87d10f0d60ae14d8078b05307e43e3519f86a60ad48cf9274b04f0fcc24197d323e25252bb5c19906c5232e465845723765daa8a5c3f3080a44f27b8d14b08ae3dc2905c7cf24153dc62378f70a8b718d4a2d578d856e0c6c18c87b32f193c8e7918279208554ee2e6953ab04b173413b865d242a48cac11c7b30f521d2ac10c3a90551607e80684dd22ad60763d98792ad6b158c48c53e78a365ad20f0c37d03c14a762bd820b0f9e147494e93e70b41606e0f483b8b033085c95541b9825e1b240dc581782ae14c42895815a2aa136c8b258138cee12323cdc0e70f356046109814503a5603e15b90c4b01b06540a081d2b017085c0e95809868a5002c03c213273156ce10995b2acb7596c2958527166160161b9962e8d531aa425958038dc21d32c00c31f2fff17cc3859450a07308cc81c57fd86865582bfdcaf105ca2c62bfcc57526c9560e2508b0c95330534ac145798aca15e42b88a98acdb01ccb3657f78122112ab5dc6772d755fd6ac4894aab5f2c6cad755c38e16570abf9ca9b1946562469757f18fbe1d3ab69c5490b1d29be53796d314be0e2c64156d386e25b4aa80d501131d5fbe2518b26ab27564c09391deafdb1f7c37657eb8d561332bf4c08b011a191abf3c7bb0f5a1d3abf2c6d70dba1702bf1c4ab135154b6a969166afc3084cb7b818494932924befc4e509c63faabeec3a701be024410257db8a52147459b54d38fc6534abecd7d92016138c80c57d989ca13bc8b557d78baa0bf437657d584da09a43218366afa7119401583c6afa3495c3a657cf87de16ec22557cd8b5a0ad2b63d6c70b495f2e37f8514af8f5f1cbe697cb05f244042728fd6af9b138c2779008af97405c2729168af8f0bdc17e97c6af9300b41e357c7a202138c88657c58d420ad2a16c5c928595f0e01597c18b92177c9fb496992da0cb44b454b586a652d412f4ca9805a11b42758ca9078d5efe33b9610af7b0374baa57bb82ae1bfc2998514af7317b4bd957b78b1211fabdac32f17cd5ece0aa865e84731a8416a8238a5af4b5c09a55938e16564abd8c5492c495ebe10d96eaaf5b0104bd6523da47a4c6291fc5d3247d5eb61258066ab2f565c4c257ab8c82153c22457a98126191413657a7ae461332bd2c54f2dbd5e8e35597a18a921332ad4c2d12b515c2e380970aaf3f0adc98b478b87221b143c551a384ea19848d192748377063c1bf81baaf3b19dc1f28492aee31f9cbb8545d84d20384a2e4bf597ea300c1b78b60af3704142664d3389d234cabccc40d29e55e5e0169496a79f16649e757958d620b3aa20c69f021a5102bc9c28d048d5e4610a81d2ae7700c4b9d578f83de07f40c1578d83e60d9a458c8b1119d5e2e3e881910ade4f8abc4c4330b0619dc60657878b6616f437653c3848a090c2dd93c2af0b44ec13b908085cb0de417255f984d2022cafc5783866e4272b3fc6a106a60ac2acec4dd1fb13f46b3f8fd095b7567456d4d0588ca118c7c64c119822567c6825781ac4a4edab9bc1152e6d5bfe7c487191f1930fe3618c3e9bb7118c6ed5665acca2eb41b98b76accb0e241b78c74aa6b10142329534ab2317342e485cf22e534066808b210c062c7aa9ac1ab015d50fe32a86571a5d4f462dd85b50c4948f68ef9194a3ef3204aab9560a18b1c0418e4e4f85720c62726d3d9039d38ee3e182010f6207bc1d383a105421a6487a96ff053d38c687a96fe9c4b00a40d680b09bd7177c3064ddb88ca11847c24dcf8e724d7a6e1c03122ee070c8f2435f82aa0e943e3892b06420cfc1af8dce9b3f1b7cb324d7d8c6e19826aeca850af633da29ec3c32646136211cc5df0606093430788e72342213411c800b056504666cf842b022604646ae803324860b44726822b0b8a1754bc1802d11ca))))) (q (q (q (ReplayFast.packedGroup 6 0x9946fb98b3128d099667f83ff05a262cc215811327f60992335c5c91a11099633582d11b0609949218d6484cb06b413298d71c824b442e4840d303d33fe1ff826505a2387435698bf07fe251c70e43ffb166044c17183ff1aea19ae168926687ff165c2cc826531ae19aca8d98b302260b8c70784df0d3e10ac2e3848707fe374c1108cff11b6220447f8e1899ff18dc70c43ff8b2e166413298d70cd6546cc59811305c6551c706807f0052383c21585c705a234241ff92431aa50ffec59842b2b1e22042cb859904ca635c335951b3166044c1718e0f021a0b443f6821f07fe0c2c143822c8cd736546f282e31b19099633582d104ca38246fc82e31b1e4d0408947c5803a09ba132c94704ca07fc0f88cfe84cb17443358d951bc21ab416887c50f6e07fc3d781f90f7a473c7258265063d36561688d9505ae47640894d9585a2365416d8e1d23b2251a6cacd9531be30046ca58df8cd648fc6fc466b8cd662ce16891d8a8470044123466b85a210ac08982e12846251c62c803d07ee350c4458807248619ac6b2542382260b4c1708c0108560b442cc8597284637dca8d92d1248662cc6b2542382260b4c16e82d1284562ce3ad88f4a84708c41918de50baa1ef40ff831f0d5a508c1654265983e62cc2e083690e72099487458ddaa623782b5cc2db28c119ae128802500ce19acb5c58db821654f2c69c5cf0606542a8c6c5990b3617ac1f7489389ea634c449918cb1b317b431358d7a47e3002654c1af19514b5e01692d6b1ab00b409c92630789634e27a87feb1a303cc4a058cf8b3655b266bc52b0a46335ac66c6a1318937ce2cc85971be6546c71f58cb8da616b49284d1385b6344ac64c6030c0e287abcbc5c9005a0f2aa9ed79723c55046127840d2821314e19b8c5299ff4be40c2445199fe1142a87c75b01a5114622898c92a1e54f2c64c5630b2e15d42b98aa0aa1f11442cb857b2a1d62464e284a319394be60ff81f10e724be420c8180b0370b4409a52b78b32165c082810d09923902694c5990b2e04142648d289bd31a6c34f86a1256e37a2687c0d50ce26252501c5730ac62f2223dd1a90771114667f856103f21144a09859b08f6158c2b38d0f094627ea23dc5970b3627d4251847a93eb27d42b98a0299ff15843db87af0f2d11462b081f908a2604467f56b9808200f267fc4510ac207c40fc91d924ce30040e84cfd99fa158c6794cf199e215cc2b18cfe95135ae45478567151133c667b856719e15ae62b4857b19fd114622885972c9f5ae42ba964ead732a242b18a84ab1f0104021803ca91f0044a474451ab1e119c2288e34ab1f165c2cd922908d611b46c0527f8a524ba2874c3450e025c2c3a785ed272a091c0c3918b21d11e5626686ab0ebe1e52491c31f06420cfc16647878d9215f43c3491d8f761eb433f867b0db21d2a37cc6f92b1d1c7e19e981b2be20c743d498908d1b1f3c93f8923123a2444470868d0e3d1b8604781792d711b6637086d90b81570eae195571901631e17094408983043426e84c0b18b173c274846b0efa499493958c3834a1dbca8683672f5223a449853b985061e8c9dc555b8ec6556ac60c6ff0e95076e2b781dab17f1cec9f458bda32e060a376c5d10dd9385e02b8e16b177187c30c85c0a81b06943b7940d09960d9ab83c5352e0d62e69ec81d0b16f11243208796b16b084c96281ceb1674ad42f68946b163039400f5401867e5002c57c19b0b0e6042b17c20f2c5d62b605d947883731d640dc58ab842607cc0e7934d816a02ec8cb41db83224d340ed9570b107555c2489728800300040058136a8d751ac1ea56f5880e3bc2afbc7630f25526e04295f6a71b5034a738930894f173c36896531212129ca4d46138f761eb43a4422f85d64e341174611827a620a2d1c6130b461842b36c02500cd17be2f796f4916f22dcc1e5291871e4a4200bc0172cd95f8600b97e0afcb005cbf2573b802e5cea3b3c0170ecd1c0e00b87028347005c0d14e4d802e39329ecc01727b15c0e00b97028277005c09d5711802e5c420a4c01702915bde00b96f6a767005c9d956d9802e5b62b96c0172e59595600b9654ad1b005cb465667802e599ab34c0172cd10d5e00b8356abbb005caee4dbf802e36fa486c0171219234e00b88d2a80f005ca035409802e5022a05c01728154dbe00b936ea777005c9dd506f802e41ba340c0170d012f4e00b8bd2a5eb005c97a524b802e492a0ecc01703b1033600b80cca333005c8cc5197802e465a8cdc0172335007e00b801e8b83005c2e058a98d66152c26758a78826189ac52c5352fce5c5ac51c4052fa5628633b9716b13f5f4c0159358b13b173491b4dbd8ad236f2c4dc10b0d4220b2c4cc8a1311560a6c4c8478b04f188437f852f2a11603e0fb98288ea7082c3a9520b8416482a980c7d12601497e105925eacff1734c1349db85b259fa4e6c9db13995ebe1a0980eaf3b0394bce4d338b9e34cab9ac3432f5d393e0a9973482b3056472745818df616022dcc0170b7115fe3e8857e8ea71f3c3a955e187e25782b0ac0e52c2956fe3eb95beb13311fc2c2844ab12f173432c5895a652487c142489d913a5162c49c155064162460f583b88373063c0dc520f84fe483ab98c1572e61623e294958ab11b17ecc45c7e10d315c5e3f29716addf07ec14a530186e6) (q (ReplayFast.packedGroup 6 0x132a6e8c5cf266d370e16d93c69b4313bc417926330a5365660081c10409363e37f85330e95363619292389b17362c26a84e92009362e7ff90129b07039c93d4d81811e0812461c75906fe230a6bfc217265935ee6bd8b9f172e19445d14d7baaba32dc32b8cde9af3111c22286410ab52b3e37f852f0e9d0586385816123fe564c00f940b03420812565cc3d15961bbc1968ace807b00f470b45ef807a17ba370c03d0dc135de01e987e9aeb00f4c3842c9807a0b226b9c03d2fb935c601e95ae9adb00f4bd34d69807a601a6b2c03d2fc1358601e91d49ab300f4a6f4d57807a57e26aac03d2f290d7e01e835e9aa700f4b9f4d4d807a370a6a1c03d2aa934a601e97209a3300f4b7b4b1b807a2c6a675c03d2e451a9e01e86a699cf00f49aa4c59807a5cba600c03d22ed2f4e01e91e4951300f46ea49fd807a38124f7c03d1db9251e01e92688ea300f43a846b1807a1ac2497c03d273123ae01e906e91cb00f49d148d7807a2f4a452c03d27ad1f1e01e92a28f8300f449747bd807a235a3d7c03d25691ca601e92bc8da300f4923459b807a492a2ccc03d0e51165e01e8e00822f00f408b44bd807a1f1a102c03d0409129ebed8b30890f1f2cad84451866e14a425c442bae221d2a132c49126d107fe01e8e1707d507c600680050159044e2e386d111d6183a022d3a1151100f60f8803d022648640224113807a07c40ff81131ad254ac21541ff83fe044e01e90f5022507fe01e81f104ca07fc3de859b1ad2548c6bc8c01247e4d5ca818d7324ae0bc46bb8d83063a35c49a78d6d060622b427a842b82ea35ea1e2d4970789080e2d685ab085e00241ea403d8b3200f208cc5ad0da500f64f7802d0856172467388e51116221c442881d11fa484c10184272a8e34a401e824d08a213bc2538119090d11462e481f108a212f48f58e551b16381a25ec1f11ae6362c6c1445183e235346c58dd0807b080c6948427005a10ac67388e5110a484c2e48947007a39546c191eb1a9900f62158c59007a080c6949547005a339c4728885242617244f784bd094e1144243c4870c0a1c5c7238dd9243a35ea25ec02d0856339c472888711fa1c64ba6869f090d129e2cb81f1097a05fc3db98dd1bfd121e016842b19ce239444191af0b92121c2cb82650c16129c34886a11be512f621585c90b2e0994b444203805a10ac67388e5110646bc2e484870b2e07c41018e350d22182c4a38e370e2e1c64717817f1bf9080e016842b19ce239444091c5111a121c4f7859704ca080c3488605097a347c241894718b20f5472a8009094e16b421744bd8f821ebc34c842b03e21ef42cd803d1c5209344fe84bd1c0e16cc6c590ef0e8e11e468c42038f821ebc34c842b19ce27bc675803d049a080c2cb81f1114a11e465b807709462782452c1f104ca43bc07e85b30552633c25e83471bf5080e215803d0462165c0168ce711ca220c0f880330f821ebc34c88a504ca080c2cd8ce90966306423c80eb05520a8c14a96dd23ad33ae016842b19ce2394445881d11022234243859704ca347c62c848300020f52673c463089e38d423284631a5236024f7c597005a339c92a85990856172447297d30792113c4f7952099cf16646738883235e165c21584870b92183421581f100661a4411585d51ca9339e0f892190b2e220c8d78ceb19ce10ac243928d265e1c6438b8e4703e205fc7034ceb8b9e07c44fe84bd009e46342eb842b0c1a183c34887171c8d339e2e78883235e165c2cc842b090e36843064599a43207c22cbc02d025607c413285990b2e166c1f883f3080a100c67395171c4610ac0bf92f91c5613bc8f198db1116379c40e951b28e63882673c59b0b3207c41f8951707e6118c71449ef9a5238d2228c4db0b92350c4458887103a23f408cc4ef005a099422881190b2e4784673966e93c727bc67584a313c5348e2908d229aa3179446d4d479a3e120c6bf88909a7303cc23292369a53114408c85970b3638ca684c6a505692cf62db86248f6f173cb5c466b8b9e4b620fcc4a3160107c60fc81ff03e20604a4c8c0087ff00548d341f99a12044c21587b70f5e07e401b86cb0f2600dc36598d704ca114408c85990b2e163c2c581a9089a499c877840505d616dc69484c731aa13bc96841f99a723424089842b31ae07e46b08d4707fe2cf46ab43ff805a099431a83ff021a1374335888b103a04e40d68d5287ff35641ff951f2a6237b41118d651bd23554277983a83f33424089802d0856563c0fc8d811aa235d471a8df308b201fc111810b26b2034a6a8cd3931ae2cf20fccd3931ae07e459ecb3d0b2e166c36588e3002616fc22541f99a12251c684842b2b1e044c01681f918b25484277821f08de38dc95b80d300fe4d620fccd090856044cc6b85990b2e35440829525099207e26a8c8f511162074016826508a204642cb8d509aeb00b413284510232165c08684dd11ea222c40e8d51827206a4b5741f9805a099422881190f6e1ebc0f881f90b2e073c3c98d510b2223d4226888b103a203c6ba81ad027200340868e2504f238fa6bac02d04ca51cc7074d519aa635946ac8d572666498c3354d39b1ae34e2684d0f523b20be4c6b8b3d83e207e40e78451167a046267fc5bd0dd50ffe2cc85971aa2546c6ac42659b2a0ffc132951f2a6237da132c3ff1b2a) (ReplayFast.packedGroup 6 0x3b641279136a0e764ac13c827320e564ae872827720d93a9eb1e8ea704ee5572c94c58d2bee1652c93c0fb22fe311a6b5c229044e16d40098446888b110c6b58444b24b3a7413b8ec8b24743942378f48af6b58f4aae827926812b2e56586ef066e5ed2576caed16120cb45a1592184d616ec32184bd04d6355c2df81570e19647e008938eb23b17a4386591b8432577497e51db8ace476a531c36f0712298a62ed66518ba0df464d5919870e0e4c1bd8c66b22f141c2675913b22632441be8c5ab22b1f843c9591387120dbc6385911a81624bac87c381071a0e3c53951b9a37201a2c86d69d0639642eb4e93b0b21307ec0f68e0108320612a9ec4ef2a79641e32385c0b20b10d43235903811e09bac80cd6d0a3163fe3b68769317563f601a81868fa71f4c39258fb9d6e0fe485a58f9817a02dcb4658f789ca404aaeec1472bb9526e01a949ab1a30e8c25e859731a15bd620196f4b1eb5cf406558f3ae221d1aaacc76f2ab12b3e3f38aceb1e32c6c06558ef807a0fbac76cceb255110de21b91c8b1d73df438c8f80b1d343bc2d9815ca8df00f41f64803804a01a44018733000204dc085810d28de4302c73c6a70dd616cc38644a7965a129ac72c05504850e6637a8398b1c7155c26358e1ad3a12f2bbdc3410db21d22b4cc5312ef558f6b4c840d2c79637e1138229002627a2297c52f083d6376778840d22cd14be212852f2c2151f61138229002251f20fcc1f912d9636e19f93b08f5f1ebc12458d789de45c26c5c4eb1b154b766c584ef25b963463b485c0b19f4f3c38385c0b17f13bc7c0587f8b6e131ac38c95b138a56244fd58578956324e2518c92b097083cb1787a11c9134c601b94d493eb27d42b1856713f52a7654e95891a61601e10d8c00afc33dbc1fc8e70ac2f16ecb0b57dd8942279aa96d3dd2a595f6e80a840d1d115e9e23c85852a895e562a49544aeb313742778f78ae9b23949544f0d9e2e136c786573f9e9e1c5c7a9572f88b23fe2b91cf1508ae3c2ab90d3312a895b4e2ca96d308f15bde27584ef22113f562748fd4ad7334c42bd8a9cad5f15cc553569d8e121c142e0566d84de16fc16749eda44e27b2b1cc641097927b625589ecac2f16fc38656038b6a36e2afcc2c9025157be39887430979578e48995e18b6a43ba3b8c6b50ee1570620383f31d9930d661a8329191d56c60f681fb1bf60602ad7cd5505fd56962038ebaab27022c07450dfa1be564c89c871b2255564e38c871d225d563e10981ceaae700ac95e555daae610341fb8ee0aaab3aa48499085254f009c2e492a69d4f3a9cc258ea09d4f0fdc1fc8ea6aa8f10048725531814e028c4aa552b813e2992a92c16702e208129a0d8572681548eaf78f7caa435a747a950dfa1ce438c38b90de84731c642e38238a2bb457426d91728a1f107c2878424aa3f474c7ba551ba7e61eccb1c5505810e61dc13454df810a030aa4bc4ef0d4260eaa3fc7e12db21e4aa3ec5b3049151ce2749138a45f48bc7b153f7810a5702200c401226d4fce36f93df8fbe1e4a9ebd59124694f1e12493d9233208129dac49b13854e8e0fa81ed03a54e863d987a90e914b469d092d114c94e861c4838715014e660e581c504094e3629a870c9147228c1c48387153d228e653839314d5080e25988a3111a471410188daa6b3021c3229293271a112a9abd3df070e0e24510535589065364453c8a709654d4e35480d2a68344542068ecca66f084c8da532fa32e35a297cc6a70b814b461c98c90a57b17249fb52b782f205a458d52b582f24a8e0b48204a51b177c934c5c92a0a5f4a925c57b19bd491e02085df28fd48e60b5817b040948be38c8f66a4432c6c06343fb87f64d4a8f2d3d90409151608d801e8a0303fc07b820489ff234446688b9118213fc28087a10a89476e3ab971f11a2233445c88c10a0215160ef8544a3ab147448c93f32c6903360668790a363465c91051a3930625fc19689909fff3ffcad2518d812208128bbc1a30ab541be00d84ce9fff57842518b988abb1ee42ae474b8f7e1ec43a54edd812202345e94e0d8dea3832710c33f1c41395635882ca9c4324acb8585e90c513066710849b1c4212b460c4e4b8d2a578a723c6410895390631b91a2961b25bc2518b0c926724cc4df4e3f895e585a71bc7670ab938d631a85cb0d3e48bc9124b5b96b62d5a719c3a330c612f2344c6350d1138be5b08a2316aa60e45554095834610ec04a4e2b869a1f9c3a54e299c3a0812711c1a1003d388660584a1180d29ee2bd856714f538760d08e19833a007a70bc74b0df60b2a5adc52116b5383e25796029c1b08cc19791da9c13502c0814e07842a3816c5581829c0307b49da4dff874a0554102467d868a1c0429a87df2fe21d2c30c861f2fca166c33e90e89bfb5434b124dfb827e051c2dc4df981e63b6a6fbc21901b6081200bc0f90126005caa247038e0612b44b797532b051c0e58a897709365d4c59343bf8e060efa6f9c43f0ed65d6424a4ded867e588a38fc2b70e3d37a6958847885f70bec0c444878afa121a6f3c5b90529379614397a880ab015402882049bc3042c16d953c9bb30fcc3db48ef8d3e13023fec02708ca6342200cfe91db2094488b8043080237543fe8807111a222c47791b11db2100406985c9093251f26eac04304a21004b364dd3aac2))) (q (ReplayFast.packedGroup 6 0xc4617680d501fa1f943f087a90f560a7414d86871bae578c188926721de107c2ea84530f1246a41758365322644647ee87b721451e2687785c30b66107c93380eb0f1257c4c8990d902aa31023c4cc47048a43ac81a8553804e491a229cea104ea3b32101cea3113618d4229820286231a1c176829b053a48143d587a90f621f843f280d501fa6254af18dd701fe1f24075841f328e499c877803723520be417585b506ca644c9aa8311163614047b5878923ea112ca73844d0aa61464625853720f244bc89486372d911e2683b90a51fbe4094890431180860c8c04b80eb0622465cc9d80890f120eac43a884304f6652cb3b9040b297114c2595355a0fa3f9c89c90ad08c6009c31b8da109665b240d4911d26b644c2188c1f306224d52ca3c41f24ce46a417c82eb06ca644c74f8e7b1dae3b6c8128eaeb12b375caf180eb312a43bc2e18043267d4a9e12792a6b1374b440cc9912b12b551c20f83aeaa8f03ac20f8ebb1d3e311c93390ef0c6e118cc7482f30b6a12cc76d8ecf2d92539c76a5247849e491a9aac21931c93dae2299354875f644c9be92d081ab0bb414d829d240a1eac3d487b10fc21f9400b868701aa447c20f93af1eda0ebcbd48f6aa75f107c9c39637275e46a41d797a928f20da4b268f651db2508c89b43af88f23dd465c8c87197608441d7887b11aa623c65953af883e4ebc6238ec91eaa442ca11c0430b9234e29d7c31d063e19c494fc2b705e2644caa3511f802e040468e85b30b6a4e5479897a902ba3d6c842cf6d1ed7421413991169eb700cc92188331eb646a417583651ed601be52b991300de39327b5cfe9227637648574f5ba0e63d520aed3950066490c191994702ba4ecc15b82f10032393452b91371eca445c82485dd049a49a2798d243106603ac23c8f751eb614fc7b6914721da00ac8d482eb1fde445c85a81ad1b4114fe921853f05d636141b28c5d223e229c824453fa1e6229c81d40d585da0a6c14e92050f561ea43d887e10fca005c343853f270e0354bd48c051e6131061918c47063e0c7433882f125f930169c380d52f52107cb1b80eb180a3104af491a928f20da4b26993700863da6231989c98830c8c623831f063a19c415b9913326e3d8c12892a6980b5ea40758279326e2f660218469313919c611482270b66508a06ac41f08f23dd465c8bd9190e32ec5858cb101aa19c4688838904ae09dc12c989518d208cc1b58c41056e49b460286c5253d14fe176829b053a48143d887e10fca1eac3d480170a7e3cfe79f97a91e633d2c79882751eb13d2e13b827920e93cfe68e85b3272a170c92182d110663d6c79f8f4b1ed23dac7b78f1f23520bac31a85df1e123d6479e802d1b420decc4d4f3f9a3a16d4921827704f2436483a82eb1b0b4ebc6c2453f85da1a1c14d829d240a1ec43f087e50f561ea400b853f2f523cfc41992431a3a16cc7a68f732bd246a4175836532936524110863704ea3d9c78394971e75652679c8f2b1e023cbc01699191b4157a679695d984ea3d22812c2210c6e525a7b9d3951eb70c8c49599469e9b3cd47b14f3f85da0a6cbd4868704ee09e468e85b30b864e5483e8a638bba490c419827904ee00acbe99269110646bc3058f3f20e6407484091a905d6087c0238fa714c6419279fc719049a4092790c5b30b7a1b9229fc0eb08f23dd47b98833248634742d99395329214fc7bb8f212bb23d348d482eb1e163d6c79f802d1b421dfc1c38c9aabb31c6412695e88a7f14fc45395d8b29309dc075802b0d5201dc688cbd9190e32ec688921f075d3dce68e85b3272a652479288a71ee5652613c967f2239651e03b8c46b28b112c2a8847eabb33c8424186a8802f005caae80f91a3a00cc2d985b5272a5764036913f2472650e04881a30895005e6eb8d1d0b6616d49ca95d9002e0fcc20296c59ed609dc84155d9a48611e47ba96c505d65accaec8c5cad8b24acb62594184da023c91c58fdb1fa5952c63c025318d516677e84db1dd51aa623186a924a9226e75184831d4112ce24184b311365162c9fc0bd3275229e68f8483114d64ee05b9196b273113ca3dc63b28f55b262e684e90efa5b22a3dc081090651ec68f593581fa3aa299fc463246d0bb687a82eca543163c99f42ed85da469c0098011004200e48ec829b2541627e8cb801f022e0612176c2ed0d2e1a5414d91d92432469c90d80392ec2186c30a872d1ac26344321826aa27f100c1f9913e85db0a6c17691d9234e0044009802100724a869c792a094e764dc13b8fa7203a4194840821f00821734531c10b1b42026cc4f4a57b232298c52b837d14e54a8690c963701d648ec10c991b03060bac17c92a1326a64e4c9d993d04e63c547a287b71f1964f67d990690f6e425ac9dc27904ea3cac79c87b71e0164e6c9a992f326e64e4031880711164952c9cc043008240fac9bce9f04ee3982c9ad5c1080e0fcc77082791cc5575674e8ec904ee397aae1c70b2b86165c8ff42ed8536476490c91a71b0a4e1c009826d0c863344aea82ecb267190c25e59218906525444d84b285db4e1c90d861d0c2e1a5c34a829d05360864c90810331a24c843d985bf323a14c4b289417069e0bb41b3592fb25e44eac98c27904ea3cd472d824f1e3164be7f487b7215d3cd613c82751e6964b61f383e928cb16cca32592ba092) (q (ReplayFast.packedGroup 6 0x426454041ff8f621f0c34c415d8ac62a8202bc05702ae0fba06ac40703fd01be00b82ed00de1f9434c80d505da01bc3f286990cea19cc92c840104fa0a6c00b9557053a1a1c25984530e9205749c396370f8600444fe822705d622841b18a571eca44dcc9590492cae4a32259d5ff003205762978e1e80df100400b82ed053a0864037815d2c6e486c9c3923b020600f406b83af2352060c25983f10a6257f4bdf85b30b7a238c34c822904561f8417598ad06c6295cc9744b3a352005c176829d1c3e580434c85b30b7a1f84114822b0dca0bacc56836314ae595cc9740ff8b6616d407f44538baa1b64114440182ba4e1c90d963700de0bb414d80172aae0a7491d8219020600f406b83af2352114c1f796110b6616f434c822904561f8400a92a90801114e10c815d2c6e005c9c3921b007a040c06b83af2352060c91d806f05da0a6caab829d0a0e14c41f58e1f0b661a643f0822908034e1cb1b80eb05d60be4a3c83630252502c0108a572cae64dc5398f1d00823da21d7d2fd3236356a13ec7ab29e901be0ae82ed05365ea4bde806f04fa57f4188c01100324824115427d8b6616eca70822a80df0a6cbd497bd02ba486c037801683ff1014763415d85da34742d98017006616d403b80ff809e03e4080942f28a24964bde81570f621f84102890d27b2024495040d580ee5aea037c219270e040c0ff85bb2641005e176829d0536035434c87b5002e03f4ae9806f2aba03fc933841f11420ebc88b40ff85da005c07e806f2aba035434c829b2ba603fc33987b5240a0a7434380eb24ce43bc20f82d11142170c2ea815d04fa0c448d482eb18810c463dd8613108509f6075827d2d0e12cc772427d914247d405f92d11db1057693388a12ba61f0c07599352aaa424c12790232d0a0154c4d907e80df0bb406a86990536005cae980ff01fa19d433987c30f6a1eec902829d0d0e03ac93390ef1bae107c45085c30baa01bc0ae827d0c6e09d4766911908c6009c06996c9248e2204889903f238a539c2f8968522225dec00c801b00aa513c0e287890a720bac1b281a684fb43bc2e195d30f863a840139247203e5a1402a989b20e9057634382ed05360a7490280d50d3219cc00b80fd01fe01bc0ae80431bae03ac7b44203849e40720aec5dd21de17542e19267083e375cae9815d044218dc13a820323520bac7578e7b292e3b6a101d5d30f76184caa3415d81d60574101889b1285057645091f5017e4b4474f406f883e375cae9806f210609d488a406fa1de175493388a12ba61f0c075806f2d0a0154c4d907d227218dcca584632d924474a73913080df43bc2ea9267114203ac037863704ea0574a7391f5089a44e4b64913082bb652c88e406f81d6408423188a7210e47d405f92d120f9005e17680d50d3219d43399205053a0a6c343801702ba557420f806f210a557420f806f0f6a1eec075827d0be219c4450977b275d09f613e83111e4e4a9c7374311a8463aa41398ed884fb3e248498273226d057600b82ed01aa1a6433a8673240a0a7414d86871bae4e1cb1b87c301d6107c037827d2d8a0574b42867113fa2284968840082bb17140ae8f1f0aa6398a0aec5c504ee3a840ae901e84fb375c20f87b50f7609f42f886712ef62284602427d80de03ac13e8f4d0b8a0c44023845304ea59dc73044538aa6396a188cf1904ea3c7213ed63704ee09e483e85c50bba09f48d4831108a61c3c30588ed11125f4a229c227002a08a42db93872c6e1ed43dd834f043237fc190862d05990c4613c82f905d664dc0118a7284fb1eec075831f04fa311c309925725f909f6aea901b02bb008c923406f84ae5ea49fc84791eea22841884017802e0bb414d80d50d325a8c3e187b50f76481414e868700de450c7b6904d08ca00ac2ef84050b920f1c44191af0c16490c38788a1223d01be00b82ed0536035434c80f9020219d433987b50f760a7434388332486228403783f31eb60c8c3a4815c80df490c45088332d461f0c3da87bb01d65ea403784791eea3cc429f83230c2501beca0913e802f09f4176829b01aa1a6408086730f861ed43dd9205053a20cc92180331142005c30991a905d636141b296c5080a01bc200cf4b1eb1005e00b8f3e84fb114c13e82ed0536035434c96a302021ed414e868707e6100441992431a3a00cc30985c323520bac531440185360fcc13e9205053a1002229c2ed05360a7490280d50d321eec3da87c304fa005cb5181010cea19cc34388332486347401985c308a646a41758d8514c70d940378d1114c609dcca44a6394c63cba688cf4d196309dc83e44539a3a170c3e187bb0f6a005cb5184011ee6114c13b95d888a73cb453190708803095cbd484791eea01dc188cd11196109f617680d50d32228492140d5a40a0bb414e829b0d0e1f243d587a90fc21f9406a80fd06225574200827d24ce578c20f82eb08a6445a13ec4011dc2450caae809721da094420f827c8803578c751840084fb2bf458c8211071209f2751d55d01d6107c421926721de46a416882f905d6170c620c365322642bc89d94611fd1210e20f80432aba499c87785b30b8616d44218c41253e63a2620cc47048a4a9c81d4843a46e113422791f5229d1006af1955d083e100493382eb1db2114e1b2991288033b24623926731d20adc17899130801) (ReplayFast.packedGroup 6 0xcb45558aad2cc605545058209232621cc4248aa904fa0c7a080c16101f203f40808017053a03fc55887e5187a282c83f851b261a2ae20b0c0fd0202005c14e80ff156205fc0b9807700da01cc7268ab314165a6c994887b11aa4414560852b2d963f8c0d78f5e81ff03fc7178843043238bc0b080ff002e0a7430990512dd600e411382f11c6309f49d8461381fe38bc14d80170d0e439475d95a5004e17342319255110a484ca4892250c2538be90c807702c203fc00b829d053638bc82881552dfa4134b594e2f81fa03fc00b829b1af303ac7a490e3080a119401585c92fa6222c40780ad28be01fc309d06d2f52436a0b0c0ff02c2184c421c21923b2469c71881471c01184e90c816182c203fc812908282c303fc0b0460d8c1a3b5c12590468c1b09441268e908b3f00aca9a41618fca20cc30940ff82c203fc19f91d881ff05842fd8219108603fc8898323053a0a6c00b90f5247e58dc0c581830a3618342cf901e82c3210c07f911306460a7414d801702c208c4aab9205268244720b0c0ff22260a7414d965702c20d3c933822704524fe40aa93872db609f400a85b706d2248a421ce2f240a210c30b861d01fe444c1918017053a43d491f91d9234e107490d938705f2004cc56851b0a620cfc6bc89472db21d9c7b94d798f661c34c8a86af1e3e15849e4847f1af238da7b9d3c91e3d3c9e3eb83aa9c5f210c07f841321ea476490d8e2e9787570c5dbcbb71ee614745e14bb7976e2ef2717c2192c6e4e1c0818183007a035c580c147027e007a421c0ff1086107a4a1ce2f0ddd210e14d80ff084a0fc4aab816124ce08a42d98b0082c346a417582f91dc2210c1278943209503fe88980ff02c2481403b8cd101f203f4080801702d238ec48682052fee3dd423c8f2682c305fc07f911300ee17ac31485d10536013cbb793970202005c14e8073223e0d3c1d28160a23f05cc5249397067e3da45b49042a23b2e845c28b4917321f5c9a8921f075503fe07f9205002e0a7414d807724865acc19f860c81ff03f403b8d1d006603fa472c8e50999444e14e829b002e0d2c1a2911d0e8a14d4299817f2226499c91d992ca23b0d2c8829110a22748149a0860ca22308649338d0fa352343a882c34b248543b60ce94068c1b2e145a48b650c1a2e62875d21f26a1426613e892aa10f086400b851b0a4614ac55d8ab300ee47e2842c527157141fe3f297e70d312aa600b829b20fe2aa2841c21924ce089cb1b93c48c27184c34c507f8462555c9a89205156d41de6ff8091280d4146b458b9306562dba731c3a31cc54136aab9800a0932d3c9a88bb2a08344149b28a28a07f38ec6b0503583024d34b1b50258fca1a6433986750db2184a811c497170d167e2cf902309362e245d9955316cd408e5c28ba12aa62d9280fd1052d613dce2948bb78a462eda7b6d1a903053dae71d88e49ed32e6c2958bbc9eb71604a7b86dd2625165e2dd85bf0e1a165a7a8c6c50eae4ef27a6c21901f250249514f4b8bde51ba79fcba3170a28acbc58b9c9e631a6492c8e389e5b1f9434a872f1c653c9eacd8b969e3f12e45b18b93172a2e2cafa8a289e33569cabf4ee19dc23f9a62fcc5f06f629aa770d0ad0f6e44e2751ced7208e092c8714ea1963215ec50a4e639c3a48e26c2c1d503ae00c49ec455d83ee1572525c61128f12906c878a410712292a6a2d87d03a5296e1b7838714b534a615b8362960308642988b009a235cf4c7e4a7394e65492687d637030533de09182ce9883177c44d4c3d80da01cca048e4d03aa05cc0ba8163230e1d3a602c5c91a8a182a600c0770a6a1092580d3872436062cc774ae5856e636a2bcc5792c9d2b2e3eb96489543107c2f795fc953b146c8fc95fa94f71a9c3724a73a9364e1a42dc57b10b5298e201914a941f34a4b9385c09137172422f83c290072a74652478988c211947a8460d8466343a2a9cae5065a2c0229fccf730b23254542983919e9133e61e8aca85db44e4856943d1fcd01be76d8e7b287a3aba00bc2ed03fe01bc07e829b002e555c14e926721de00dcaf18db30b6a4984c8a8a0f0c1a1e24267992b14ae646405a80bf028a62ac62e968d0a02537417591892d0e4144b92824f004a434c6d09172899f1e24306806f05da03f4933829b2bc643bc9308017141e00dc6d999150b6e16d42e182d103fe555c14e868701d6154c52b9913016a02fc0a298ab2d323174b46850129ba0bac0cd81952312133cb4390512e4a14fc8ae88028f13183403782ed01fa499c14d95e321de498400b85b3141e00dc6d999150b6a07fc14e83f12dea595caa58a570a0202fc8c48c5d080e5a1a306c06f05da03f4933829b2bc643bc9308017141e00dc6d999150b86555c14e868701d61e24306889b14ae02fc2318c5c941f00dc1b294b105d60bc4c7c489b9086226c1278251209640cc8d482eb12873e543db90269137411c020933e90873b5c7488edb049a3aec8d482eb1cf61f0e3db8eae8c1b43bc2e180371b66499c075860d26ae02fc9be8c5d0cae2c241b78afa8c1b1e243068069100e222c23192328c1b1e241688ed71d223b6c74f85df08c64af4306942d000a00b447382591cf6213417897c51d5d1e26b2b82752cb1154e76c9137209214fe2ef91b88a5f00d460044b389d6635a229ca1f141e0cb4509440194f6)))) (q (q (ReplayFast.packedGroup 6 0x49645c4461187da126c6e542fb8c42300217ac29d002e040417a8b930a522e2a17ac51b053a005c08082f5170a149c5c542f58c421482080c0dd002e0a7408086110bf61a5c46982f5144a0bec4a196d9169e23246144943944a5b443cb486d8d4e4fa217dc2f511a6040406e829d002e21b41af894285eb234c30886970bf6040410c80dd002e0a7414d82f519a20bec5b788c9028a598c8e5905118512dbe5a79051066e2e045a9c2b72bad2d3e10884b90ac2407a17dc8d30c2217ec08080dd002e35dc4368b530ae2084419b83b1295a12e424d84a510f61e045da8bad11aa28ec9b08dc117910bd646986110d2e040410c8017053a0a6c03b8b4f2db21e5cc8a85610db60bec209920516de055419f91cb05ea0c6411884b9262a0cdc466884920912dbe82884b885f738ec17d894702aa055cc8e4b4f91a604044368b4e91a71844080801711a61c8c28d86970432005c14e829b00ee187430b8b6f2ca22eda5b7cbc3069d234e08080170e46146c30881010432005c03b88d32db2645417d8157176d234e03b801701ba146c160810104320a6c6bb8b5304220cdc29183b1178a21ec4399651250a235442488d28c2304045cc8a2516de3c7c3084b99b13218425b7c1010a36005c29087239ed2149c2948ba08c23040406e829d002e35dc308886d06be2d4c1088943066e0ec425c887712222d3c2b886092b7e1c8c39287810de228ec5b898db06e244725a7c0171aee03745a9833704220ec4439884910f6235425c829d053638bc5b7928511a70cfc5a7486d8202037414e829b002e234c4368a2586620cdc37748d38202086406e8017053a598c0a291cb20a2234c5124b5b8a024cb2512c4b90ac23dcc61286132cc9234e00b829d0202598c10c81452396414446946118202037400b861116a614ac512857096a728e41c58bce944b146c2904a0386e25292308c51b01ba005c16091050a4301dc21242c18432598c0a28e048203040434a908502021a5406e8017053a0b041af8521223e08641a58a25065612e471793c90a66055c8fc8e3b01f22432290c6210ae21f942908527178a1bfc7198b7a8583040431086950fca037400b829d0536381c0b0886d06620b045b0870106e638cc5a94161acc6280a080c16102020c8c78c4101802e0374080816116b2184478f8b5b070628c42938a2a96b7444c5ab4b598696546a308c1610a6a3d6a080c1610fca30f450181010c220d1478c4611802e3c7c160c33106562d42080c0170fca30f450181611192086414d851b2b7a0b040808323066247e45ad41018c22149c84e921f020118465a48b651732427411990ea85831f9461e8a030c223c620b0c7e501ba005c14e829b18020b042b88b5906be05842998e2f0656289488fcb6114470e2c5114a25944a28ec5b88371262e447615b8b82944b0e2c1b98a272f3e2892717c2111c5d05860b0832306561d3c380928682c308443ee886d097242741a5887b0e9e235437f816096b3005c06e87e50a3614845e286ff0e9e0d2c88e42c1843230f47038a0310da0c8c198832b16c22d441b993172dd605545a982c102866442501c34b028a62acb11486d96b22efc5b084b92b4e536c2b0886d14052d661c2951916b1381e28d8e07220b44748824c3d843203f407c8c3ca23b444c1c28527177d444e2938b58a20b2e8c1c28b569c0f598c0a297608c2301dc10c8e0702ca18440a180d903fe3654081508582766454841ce3b0b3141363b29914a03f1e5c3cc87650d7652b45c04c298972158461495989ee712942bb8ba29e4f1d8c25e4f1f9b1a12e278cc7e504fa1d2471bc6d70dba4bd434c4d8d8ac235e63f08e3696df037414e829b002e05849428b4f2b2a36325a7cb4f1af20402469c01711a52d3e5a78b6f0466412271bd6db0f2d38be3ee909d097221ec46a816091a712e42b088d3017e3c626e5d205171136365bd8b811af349fcc478a3a978b28cc1c58bc49aef1f5c3e88bce9087085405f81028c27504c05f93868ae32e8c1c58a2a86bf0e141c18a3a82c315849e4940d16f64ba4ac58a3a82032d2c5d78b6926a103fe93f8ab881bb03fc00b810115820d7c843816101ba2aca0b0c35f01fe005c0808ac1210e0a7455887d72cc24ca42b0887b11aa2ae493f857114162ad405f88d2820303fc00b81610c422acc84280dd8202005c14e80ff15624ca43ee887b094a126c46a8ab5156e03746d8933b1416370455e41618fca03fc00b861302c22aca309c35f3149058600b80ff093605821afc017053a03fc55883230c2617ec34a86971aee2b043eb8f2710ee21cc4888849155208644218ab30a561c94adf86f1155a0d7c1d281551b96126c55b48438646005c14e80ff156235dc5608f2710ee24443eb86130d2e1a542fd829b0c3a185c421872530f61bc43798aad31a22aec19f853123fd35de3098017053a03fc310873b0e8a1cbc55990852cc244bc71d912d0efa35dc561461381fe005c08086132cae2aca309c0ff0646005c14e8ab10c262b047938877122222e408088432cc2107c21283cd0a622aec55c8d9b09ae58d2421cac10a522ae2309c34b068a005c07f829d15622aac5568d8d10ee22e40808c0115664d041e690852c161bdc2998aba82c3496455b4101a432005c07f816101fa0a74558829b02022b043eb8d790666) (q (ReplayFast.packedGroup 6 0x30f623993ac9877081c9d34c35802e0a7a614c20727c114f62e7853c9283009c4a04c018c6e60925e4c4df28812f160ce971291971734465459f8b92167a3c5c7cb0f152f0e10996fa9757093c8de4ba58922555a5cccc9313812e3e4c384a317492e369ec91e6970f50540744b7d889a547a5b9d21524392dbe231844f21e52d562708b5496c7338c25189dc878b00b41e24abb88c22aea5adcc5318760cbc65246e181161b825acc33f12552d5627198f696a7651423c4b339eea2b8a50dcb332416286a5a8c33725d92d3e8cc831c95ff4eecac74ad395a62bfc1998a2516412bfe57f833519312b4e5698a2517f12d1e2dd8019048d2bbe20a923c95cf30d4192960895bb2cc45738b02957b115c8784abb88c6441a558c12304090afe15f836495531f943a44a2394e20cbc5264a2188de3b2248fc13f0309243e48f890e92872bbc56e832d15f1247eb6a838b06e22bea487ca212d9e284a464c2bd06c50eb610487d1075922ee3cc95f70b19217e2df8643323a12f242ed2f5320d212e4258e6508ae39ba425c46f08b23b923f9d39f0fe514ae62585270a56348a421ca4317ee0e2c607405ba336141c02d47f39aba15cc2ba8a8e8ea75cc40ab85332a060622309c6ff2fe1184697a84bc8a4b633c25e452196c2288c5aa435fa9b652ca193c35f2b922e52182c37f0ea50bee5158ba32b122e1217ad7b3043201546fb8246858300d40a280ca853b00e4178822685370914a32824282c3015412341018c3a170207fcbab170e2eb4c1c8a2c81bb152c2c540b384662d4200bc01705360a7406e80b3156203fc10c810102aa2b0c3f0816114160dc41c18aaf15561d9415b87f316a65ebc19f92f3034a16ec56090872b2a2aa49ca8abd322a1e5c55d884b23961aec2b088b30256611455c4161874a14941938aab0332579207fc0b3002e037414e8ab102022b0c556816114160dc41c18aaf15561d949f98ac1065a1f7484e887b11aa03fa0b0c0b3002e037414e8ab102022b0c4648ab702c22aac1b68aaf2532125c55a4161828a598c16098af31564acc28d8abd064612e42b085650c262ad2080c219070a0e2c1b98aab14162abc0a283a3033262ac5ad40b381ba005c14e829b020205845c980b316aa0bec3f08521060a0e9417a861114520ddc42f8b730eca27bc6e799148c230e9400b829d11920c9c5c481f52812210c81142f58a42005c14d829d01ba040417a8161172602cc17d8b55066a1844514885d170a18244698b8a90bb082c3ea829d002e14c46c68b8d17165b2c37993f08c23005c14e88c91712125c5c385891af10c1600b829b053a037408082f502c22e4c3ea80b305f62d5419a8b4716c608cc182884b11a24d445c488c914520ddc6e08b7331862e3a182c6f510ba244418282d90e41148600b829b053a037408082f502c22e4c3ea80b305f61f845aa83351c76184429085fb0d2a22ec514820b06ee2dcc3b287510f2e1bc42b08d5e91770c9ca04927903824e1a290c01705360a7408082f502c202cc308815517262d5419a821901ba14845c28609220222ec5148f6d01fa05cca0c48d38faa1b1cae8927e917738ec1938f4d0336066493c8b7d0386458a308cb9316aa0cd45a38b63069e08cc7278243206d0bee5aa8219172a536c1c883a31452066417d8327843205546ff89fd0a0203e452542fb97262d545ca86c5066a2d1c5b1834f31ca08cc374903c81670a74080801702c22e4c17a829b05f62e543f088a1064e22ec05983a502aa0cfc2928a2910be14dc38591fb2ac218444a3485f8bf614c4b6c8b8d17166454379891e81670c9c2fd801702020a7417d8b9502c22e4c3ea82f505362d1c5b180b30466245448788d51092217c9a88a2911922e2245dc5fb17261f541608a2910be234448880b302aa0cfc72792a5271e01dc49594cb1c41217e3ea92e91715184615c95570ec66402292c1552cc637b2193c01702020a7417d989917290bee14e8017020205845c987d505ea037414d832705820bec51485fb041649041bf88d116e624440598155067e5e349cb92a4864f2d1c19385250c22055419f8ded145214dc1bf959516e518465c98b850c121f5405989150936129446a8b89170e62046d88a288a4b03e403680732cc6398ca218a28864f2e4c3ea821900ee14c45c68b8b0d860c9c1d28155067e5bac6f68147027e28a4a05837f253a08145b981a5171d0c9e5c986f320a22d8c39082332ad10bee14e8017020205845c987d505ea0a6c1608a290416490446889110a422e1430482fb171a02cc19f91f681672e4c82880b316c50bee5c986090a4a1b0c5c5416182c20bec184c69521090bee00b810111a5058600b829d02020bd40b08b550fca037414d94db17160bec34a98631c66316437f830917190bee14e80170202037417a816116aa2e541c88a291716536c0cc83a30fca086414d8c3d05f614cc5c68309068a5c2cb758dff00aa035c9dd430996aa2d1c5b198c306122e3c42f88bb30790bee06e801702020a7417a816116aa2e541c88a290fca30f4a6d819907460a6c5a3821921d22d8cc728233064e444481b4161802e0a740b08b9516b222848424161802e0a7417d8b8501ba0584514834b0fca0dfc5b983a312861a5430a98631c66358437f8e4f0c21250e00b88d3853a0bec5c287e50936) (ReplayFast.packedGroup 6 0x2bf475092caa11b005c10d92010fd2305c2118a9d22fe2c320fec1ef03fa0622749c23b053d21763d986fb10b91f0601a80871b5e465c3e04a8983da4d224b4c96912f107e696581f885eb0bd40c390592fa1197e0c3926f2316084c0a28189151243c432f47f58bd651ba17ad0591c76061c937908d1d26356c1788039045616cc17a82a91c62061c01c822b211a41cc3fa90510e4603ea3fac1871ab605149378e3b211a3a4c01c822b0b660bd41249539053e0a1c82c90730fea44047aa4a25944a323c19a8bf69d274164839818724de3a4c6ad82f1028a4bcc39191012d424a7c96892ad2c994406623852716b542360c3821b1fa60624846865f0b6613f2846d20120b241cc2958e9284cf099c14a5073884a4166a4c81868f371a0c3cd80e72de53dfe3378ca49efb584c5a38a2108de093c81d4bb397662642791c49301ca4e3a752c9ef0b8139a6ab083e71c8617cc18f494b814e028c4a5475b8b9a3c947998f231d4a39a413f840d0eb65ea47b84ec39d86440488195c7206e01042e697989de363747784f339e663a942068e689de3459c7788f7f20b217243ad80a329093cce2e68ea51e4639a45d58a931062222432a92329cd339a413c8ed28eb71d6c9194ea59efa09e489547f59d2609a475287f504a242347994e939d26597a82bc7ad1bcd3a4e83990571d2539663418e58a74f2c2c847c4ab12dd42367be827721193bbe20384051ddd41ce126824b1ddd415e128824b20ad3d3e7619101081a571c761903722023d3c12797c29e67459c1288ef09e4b3c94799908f04e644b2799c27904ee41e2792cf331efe09d47af4ea59de239a413b8ea49cb3039c14a4b47a0e609ae72c825104963c92134c28726c20a7c38f826b168e09a29cfc295053d4dce0448e46a6c30a1c9e145ef897a17bc38648bd917a14b29aac00b07894d462ca8ddaa67f0a7c15480db05294cd699882a2a627009c03152dd8b92173488552a7804e00b473c50719fb23e9413b8f04a03741c474e824f203541ce7a98e5f049e3c6a7aad0732bd23d5236ac11f059d1b3e04380ca8b4f1b542d386cea3ef109c8fb4ba5974a4c625d9c4a317654a8eb9f8f56a5430a2caff45118a224e22289c017133914468ef91950a22144c2fa865ea53f102c2048ec6a5331a4458a528d813e36aa943c6532a5949063f39240a50b036c98f52418fca0aa2166c11f05992c8e5919468a41736fc24651eb896225e270cc36506ce098c70c511788f211fc8f59292854342bc7f482a12275245e4878a6f122e1814632415d8aea15cc0ae4c65a41631941bf8cae9bb34904648839114c90a866ec9116853f0a8414f4c9b8e02326a93fd2930921326e3408c9aa4d311fc23c854f1c8d489e647860519192a7e9138a9f293a329a920c38507062a0291fc4b9191548f620196bc875b0e2c1d64bef97de5bb46074f1fb0523c7a48bc90f14de1814aef4839922e20e412a523ba25a1a448955227a8962a7a4e1c4ab092e270a68dcd1b13e3128425889f0a44b200cbf9860530b11d1e3a38ceb3175455e2dd92b9310d326e8ab859a982f5efc34c4bf9853e4e441544a4599362fe4522838b182d0a8600b82a09937489464d839114cd48961c19866a43f228c5df8b8b071628c2905d5df14e112fe41d84bea41353a42485205986e58428ffcf3108f147de0c88542a3d75dd42c751bd89462e226c6c1f31b19346e50384a31a352ec601693349563125c5d8411f823e2ac28dcc47509265fda89ecae12ff62c5a6c5cd8b25b943c62d985bd2fd936c66d890f0879f2acc1e78ac12b7244f28cccab3174218145cf5187ae464576237972ea2af08f42fc514f8bba1a843d34dcba27e110a680cd011b95452e89f84488c8318f432086d127a1450e3ef87489e4f1f8c793513f8c7a58e2894ca9b0962256a88fd6c1095a2c7a262c4c52f95447625c8bfa99d3152426449e1a44e27842518ce8a22712ac2548976a2235afcb1f49a1aada12c425089a09eb712845a047af98b21eba601c393070e300a609cf5b1315267e60984b1133d283e9b98a0ea20b4024bd44db18c1236c465550f19b622c12701d5491c0613ac8b745718ae22e12875c3a531c12df69988b7ca1d35dd4a745087a5524f9a6f0c4ef1bc142162dd85b50b7e37a2384c709272936d63c181b31b6941262dd85b50c4d408e384870b2d3a10d41f7501f8b56226a804d33123a53dce80484ef22d13db63d987a90e8d3da6c348ba89eb712c45dd4f4daeea112a78fd6d308fd3c6623c979508fd2cf62de8b3c89ab13548ab4e3393ba12c46794a9f94ba2a7c1b98a6a9c4312e44e24e07b1922a8c3048a1c9c0b2a54251895e9bef5594bf784b12ac937ce6df84929bdb2c7c25889709b972c2c65c8605196d370654584a1150536c63038603160d368667a8b1d0c0a33ca22fc5c908be0f225d7c98b09462eba6c6c1eb039d35e620292689aef1f94719467d874a19f23fec4070ff935862e291ea9a73101c69c492389be631a2bec57d2b550de60aa892283730de40dc478787221e1a6afc4dd303d35760f6985a980311bc6004d538106354a68cc2131a312bbe5779728864f643c1934d3787e664e2691c02d1b41344e2778d12857f1da415f4ca58416490233dc67b1be532663568d36874f0e9c6fb4c9382aa37b2629c7d524fd))) (q (ReplayFast.packedGroup 6 0x217a6e6c1ef1d42373470092c5030e005c3438559019254e406a844d08e65b6cbaa90591e9e5934af383689e9f5a847a750598a622a84afe87e10b7a4e942c74de99bd20b8416a8fb89bd33fac16990b09b03022ca924c3f805a009c73d4b3388f22cca5fbd69d12552b862f58dce87332bf458b8ae1163228541cc8b0e97d3504cb114a0f921e2a7c5078337065e30fa5bec1453169254e25789529607465c9594ae78aea12e229fcae70a7d1c160458d808a7f1c1437741ef83de14fca04485fab620a52382cbe9065a2fda2acc0152a4d07be34a853f0d2e005c0f781ed21ea174c8d38629002617ac4f7849324d2273229fc85f278a476482c841310be07b430e892b2d3a1a54750829f02b20a54322821303d21c14979851b1c7614c430b869721ea2df46f4855905e64a7c3cc8cf5192a2c7419b853e95972cc457a8acb1605217ea4c91d91c761a5434b861d0c2e41642988ea1053e380414a885f21e21702a09c0c10172465a9f8c16727e15026a4c9646a7e32c6c5f553c5a9325baa968d0f508fd4a269e2928892471c642e389229cdb548c20584091cd915c69688570a7c36134c2753c5aa62565a9e1c4e90efa34529d7c4631fd139f61f98e7ca75b1f949bfc01717f14d269548fd0a037035480d4e378fca38da983d52b137d331e66384a313b125ee3e796272e3d25ae4bd896d06e625aa955d7750b154a96ab182792a4128be4a684a3145d252e4a58a17013e25c274ccefb049a3a6294fc4cb053a362a943ca2b06fe2dd24cdc73903f9057e0af899aa4df083cb8f5205a34e526400a95aea20f11bc883517fb17e3c3a68acd1524e537664b697f512f5266e072961a92a758744cd8952908737644214fd5adee3f547ed51679b5e64cc6dc4a219442397a78dcf1b1ea5441e015948aa0e703548394e0f9c1e2c32881d215078d406e3438b732042559c8804b7398ca2d1c80d85cd16e65f4a880c0170d0e41cc4b85021802e1a1c83984b912d93a36746825104964082879ca1907262caa839d0f320e63c6a87dc5df1d1d41ce07997c31d1d3c6e72f802720e63c6a879cec701e63d4a839c5df20e543c635886a705fd41ce95e8f529de3438c2e48ef0a0bf443481e824f1d9539a641d97d2970f4df4a8696de8a1f1a6433984790a1e02445a9450f883e07fc00b8e69007a143c5c38204a0a35e9c23f503bad42319413c8b469f6f0b641718fb698bb16542ad4abd98ba534222ac45508d62af2819c03d003d1156883845521e53d3e8718ebb2066009cbe04ef1a1c63aec5d590329d8734c401b8de69cd31a6420f803d2f7d393e1e3986f2579390e25c8b029a770e4c1be8a10990b0dec6424a6187260df45304d15a42a625a688d59d21f5341e2e68d3b24a93196764903b049e442a61bd91d128d2e6667584c693ff1a9cbb449f393fe27ca4e1c9c317312d465a88932944b289457e8ad106662c5a55bc9d1094632f2556d6e52ef92a762518a9d0a52147468a49ff8a5214744ff4a9d9a1a128c2918d068ab31634c768558941f577c63247f7a0a2417a3adc6071795194655f8ac30ca22ad2053c75b014e028c4ad475b950a027c4ee465f92de027c50a4423839a0322210d7291cd10f3e7d38f0704ee3fa21ddc1570a4a283c3dd9767077507f60fe908d030d07f682c81fd2fa2061a17ad8e7097907f632f8a890eb60f3c0fe82a9186e4a9499f8155232a124a0fec3cf0eb6197c82c82f524de086c90083b925561ea43d6836908422a740fe8ac114162acc5618aaf2b720dfc89541fd85ea07f4544926f220263f487780890b663b0a210c75b04360ee43d69201079e197c17a8d1126fe10844b284b1157d10862538f24879f1d6c32f905905ea10841548e4f254a08640aa81570fee108c54e83cf2202649c87747f7a6321f06902933e8843197c82c82f5030e04ac937821b1fa648041dc92ab03121f243d483690f82108454e8e432202495c877917f01f62c5c58a92871631108682c8421030d1f065608abf156e282c5568ac3155e199c10586f50af65074983475b8cbe2a243e087f70eb607f4544818724de086c90083b903121eb40a990731ab600e411595dd0b66024c761d46f09291d6e3e0865f20b20bd47a7875b055261cc14f80eb254a086413f81571c862a741e78ef11d851d6e3e0865f20b20bd40c3821b1fa648040c48a9d26c2390c1e79257007208ac8bf80fb162e1d6ca964f4f8f82197c5448f4f0fef1fdc1544f4fa0b2061c10d8189084300e411584210b66015a3e0ca89030e1f04043821931f9197e7a790592e96197a799c7e924b1197e8398f330cbe005c17a90f12203596c7924f339e9e4164ba590731d420a7c143827f002e0bd479990f192ca12bc5594f338cbe1a1c82c82f52cb63cca7a7cf4f20b241fa7a7c187211a43c2799cf4f1de33ccc77850f19d42005c82c82f5030e2fe43f090731ffe4d5c92b960d21be2c5a750c7e92535197e0c3865f0cee21741098d1090bb19dc00b973d17d5197e0c38a89002e1f0482c81fd1d421d34bf3928110ba197cc1b939e90bb542437e87e525025f9c01a80172a722fac3d78089052a217414f9803300d3a860c38ea1211b05146ad4ea1802e061c5f580892a722a243e0905905ea49bc13e96db211a0a7c5fc86790fc20a541b4890f20e6620c61793412bf6) (q (ReplayFast.packedGroup 6 0x3fa6b0d3d902513516b5f9100970f474c5c3463f88d235821c0c38129b513161d08f2684cf037c133415b82b61312149c63f052530ee3e5961e80b7004402d4a7382ea29ca1cfc39f1875085610a8d44a0ef086483b5353880e4d4a6cac0351b29518627292d8a8970224c5b54418b9e542a469c52911a550f62039674a8470e84c03541d864654b20aec15d2a215066bd98180897712ec25897dca8131a0c9e2c3dd086d4e9647e85a685770aecb4e831f0d025bba1eec3dd255d38167e88657049a3e5a633d58d2a0129761b78a5c92b3381425889591c092abe1bb8aae8d6b4f640ea438187020dd41c78c668237046c63086b5058d4d5e6e382a894b7296cb2240a18142262a904c0a115690d761ae84bc9ed3482472c4c979ed212ac254898e938f325c4e34acd81ce0a92506ca0d15560dec566429385264c7a839c0751efb01c400f47bf8f561efa774c20f2b59382eb498ee89bd33b2c26d8ec09397399c26d8e708e4f37a439349af866e0cbc4d749b5939626d44de837112c537e676880f31eb92ffe9189319052926766fc8f668cff4724247867f07d9254e94f899d1815210e4a9884297fb1244aab907297cf382c7be48b797da2ffc5f388b717f94c1e0fa8493328520462e48810a583543422452afa036124a94fc4ad095e26a2902c3a3058d10de00f901b086d35366668605199d29b66a681ce949b293437b8a6ca3bf44641fc8edaa32310142038efaa2f763fc1b351798a46308a0a4c14920b11fbe37a8523029e14143f7987a98ef12c42518c76948f253c2588a4687b70f6c20f5159968615ec50f5117ad7215d4b574f7d9efa12a48bc5113898e4f9a390c7d50e41444660492cea20733d42918ceea2034444254965ca0e7123c24680e52d09417e28384ca93db141c98c49e193da278282cc1f503da073a777c4031ddd3386670839114fd414603f8940a07b25bc2588b14a07712bc2568976a06712a453750218912107a6f6d1131bd934f63ea87cf0fb234f280dc0e131613df6705917b196d256625089589e37624c1a74f0d8b2a5374786499d89622672786c1772b1d329e0e481c30409167e079859e8d6b1ad49be4c7b835a3e0a26acceb255d134626a84d089c345bc26d915886db5bc4653836d18f5135627484e109a93b0ebdd91df069d14960ab85150f561492359d50d2c4a1aca268d81509c613448ad46b386ca0d8c35995769bfb2cbc2548b1c8a4b1ecc3dd85249b8b4644165815103051efe3d987bb0f7e14926aad331232a39626a5cdfd1b89267e4cf8bb589525f8a5c4c23b02aa34649594b79976a2e241b98b78846308c46a581cb038a01545ad4c71a7764aca5f4c1c724412d6e0e581c51ae12cce881865c95b70dec1c98c708caf532427784db200103fe07f97710cae4eb23e2d6972a990d76321835d0f8a35524b8c015003a27a4115465781fe07f439c872d0fca5c2c34a8e3b1aee48148ec453f8ece157a22acb0b1566195c58c41ff8d2a35da0f7d5a915b61bba07fc1ef01fe07fcc0c905885f716e414f41ff81fe423407f81ff07e2084cb2341ff81fe07bc599845503fe051413e892b1d4214fa0ffc45516660bec0f780ff042604f40a18b5b002e07fc212816724423a844b8445581fe2ccc0a286e9028604f417d821303de005c22a844d16b630245f444559d861e24ba284549d871ba46088be9a0be443c886903d1d9617145b9c0270082519a5adc1ff083e11fc0e080b920652cce07f82fb2581143ebac8f0c85f73a8428782fb12e303fc10981ef002e09f45fc829f12561eb459984cf028a217c996929285f70bec28781fd1d4203fc0f7868703fe5b344b8829f16e60a24a6e952531690bee28781fd1d42158407f8585053e1a1c0f7844d05f603fc109851b0352408480d847918ca414414492930056120449786a902a2059c0ab80f309923b04aa08e788a1f3a8428780ff039a4acc0a881ef002e2fe414f87ad1d85143e07f8be924cd114e287845295bb2d6c56e4ef19b765d52717c53703f92fde5fb8c4694b7296cb218a669b9b495c52ad2c52eed288e3f0939081ff03fc750829f0fc207bc9c84971ad9a44022a9c4af12e1143e5118337065629521cac55316510bee5a38f1a83f31c6c38e8f8a81ff3a840fc80ff1b9a07bc2ca827d1bb624ac57141f99b9a11fc17d80ff03de09f449581f91d42005c257896883f307bc13e892b1b9a0bec07f8395188e07bc6e682fb072a11e413e892b0ac203fc00b84250a36163c21987f726ae07e21cac01704361fa414c92590a1e2c3217dc1ef04fa24ac6e680ff1d2e2d1c75087f704f2183207fcea11b9a07bc00b868701fe0bec2ca8789253d0bee0fe851b1b9a07bc00b8687089a41cc6ec40ff9d4207f46e681ef05f63df428d903b01fd0bee6e6847f1d420a7c33c8dcd05f6356c14e911710bd0bee2b081ef1b9a2d1c0fe851b1d42005c06a839505f612e498343959d420a7c33c8e01052a373423c929306a207bc13f81fd0a361a1c2988c650b9a2d1c06a97d3111621bc88b8ef1207649b41938e2f072a1dfc82f465f8cbe2aca94fcab512963c6ea908f1aa1e338eca9250598fc24dfa6e6c0170192373423a8f4f81125d3a6e6cdcd03de07fc01a801729be2fac0fe80832a4937366e681ef04fa24ac750801717f2133c14f87ad2bce) (ReplayFast.packedGroup 6 0x62c07b80970a36086400b80eb036a0fc429a853100d200dc05b83a1052e499c34790ef1b8e16cc2e185b7083e5d34aab805702ce29cca92829d16360ebc226818d077260d4979803b2c2a1f242ae87b10f725a3c3e08e97122e1dfc91b8e98922f2dc41978bce8f8348dc6f447b98f723a3413a8e968f7348dc74e82751d911ec6b2090f31a763d6a2aec01701d615743068a112399157650d97f91432128450e405784320604b4680572e7a0b063d683b8816f062c01b8069036a14c429a83f101ee025c28d8219002e03ac3e0816724ae107c933813f05e20b0422680b73236283c71d829f21de4cfc450803b2c2a4bcca92827f0b6e1ed40c6974d06ca15744878a57122e54043fb989d1d8d157600b8a0d1d46183450892248583059cc7882c10f620e8c3dc80890f2616542ae85791c2240cc52d4a0da5e6005c0758a530ac2445c5068a6927ae382a534c01701d647341968c9c94a7005c69e92cb26ca29a2508d0dd09b6439a3e0c219002e5bac0c081530f82107a507c059003d283650685730af6294a506cc4f0942315a1cccadd2ff2114a034c1b50a6214d41f8818b01ee146c10c832302ee05b471d803724ce1a3c87782eb244e0b4419f83470b6e107c226919507320a7cba6829504fe1ed41b280690cae2a7c8b64069802e03ac0349224893728345088aaf14150e661a7919511410826582930d143906d60c58219073238ec24d9771053e06d40aa96eb262e5c2c11d8208836b126cbb8829f031614cc07b8cad266238ec1cc80970432005c507812b02ce3654a92951b031a375c2b881b4941f005c6aa98f91a89126e1cc82192c8e14dc24d8703853a47ea24dce3b031603dc1cc82192c8e54940c68167163636540958537002e1c0c14b8dc72bba00ec34790ef053a16ccc1a824502be283c52c965901aa4644662928706a6126c74b832f0efe30ca24dd6411a76126a507c01701d6595c6628a772a12183498191cc8e0738ec0c580f707320864b239525031a059c58d8a731b2a04fc0958097002e0a7c6aa868f053a1c0c0da85711bae03548c89195141e0a543da836484132c6c01a8544836b322453b8209036a208443a93288e071e6497d967c8733062c1cc834b24cd0e660b681770316025c28d85371c7614040c692670d1e0bac19f83472a32544414f8d55002e64bc1cc9195051e3b843818db10d2229dc9868ccc87330a7c6aa801711420e646448a77198a34d490a93e30412542ca3995531885546614f818b0d1e499c07b8dd72cae4654283829511421ed41b2890f28ce2a7aa88c57125f65932381c01701d61c0aa85c6052c75395672a82ca995732842508caa993b32742508ca2aa13560c58a418b8432040c06c80d7031658dc1d75503802e18aa671ccb319c6127467955019d2e5a9a711c2791d2d355e0b381172a4a388c6ab54f99d223b6c75d82391d5d3e2639c862a8aab15542244cffaac25c2c29b48a1802e371c450933e97b316cc67f45578ec6155a0c5c21903160d1c59549458cae01a6b3c946700d23e5a1adc08f023e0d6cb364685879e0fae27792ce83174feca7a83b5052e0d34191851b0432005c081818b01b208a48ec85b30d0a57f41f58c191bae086408180d70316005c075894514ee33143818d3524d20e343c98bd90c0a3e22a7ac21916555386047835b29f20b32a38c2db227148563ea9606a39b3aec87385cf15b50afe8e682be8a43172c330921523c50c9e1938520a8533bbca148e3ca81f5934956857087cf4da41f35179a2f21bba943c407080a3ad267bc027281e4c4a56dd313004e51c2290ca410a412a064198d1d05fe16dc67b4a59a50e2b6c540837d14b14a1e9438ba29cab576c72a51998cfe024c6aa4945802e53823adc75b128943e688690f91fae0434a9e475ba33256e43ad54e7a2623b541279044a68316fc2f74cada7120a5472c8cac8407080c74f52658b9e4992770d3411dc12f669a08bd8a9c3062c6a2516d9fce44e48569125022a54f27c4ccdd2c3229f27c1d16d1f1211ac7c1516d88de11b48b654dba26e4054171917297b33d8c89b8ed717b24452913ce3b31e143b625296c0857f0afc2e043e78b760f9a595cb2b020536c66d892269657036c14f4945958256e455947c1a32a1f02034c94500d12ac6b6184a91561126e58c849b165506860d090ec825307ec094901aa9a35b64b6d4c858d2e44fa553c6af128d29865308c85154d2bee1b7838915f5532e25c89c0a963118ca584c7586f60e4c63a5231a4620a7aa59d4b304e609e46919068a967348c795cf2b04ea3d1231dc63b1ec552c62328f64a94b00ac72b549d9dfa11ac77b4ff588d6115c7fa447188e2264a902c0c903964882601c5c9078529066018a4098ab0f649054a6b98aa29ac6924d61803e35840614e55a40a3952a4dcf9505b6409aa4bc2d905c63e425f4c0c9006a2fa2a42d2f5054551e604f863aa8d30d24154536d868e0aa231dce61049e3c72130c63b04c12a5e0ca81d2930326044c18993300a2642535d36d213921fe5298a6b152e4db443f5467acf2619432b4a11871a0dd450843dd8022006c1ee54659a361b0c25d43db8c2e0f6a3c2c7cb0f090906120936e902b083440a80f493cf125c25589e689c35be42704dfb83da07ec6fd8184936b12ac4da5101811a37ca793c41f2aae)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x86404a80db21ea040a02bc0952432015c0fe80950aaa476205bc151123d025605b80570316149404a98031a39025602b80b7012a058c10480db043201b4039818b313e35cc248849914c6354c5e982971066068403b964d00ae11e47ba90df197102561048525052e086405b806d01b601cc02b818b313e007403b8017030a50040ab91992a2e03f411c97e725021d3436f9475074e61cc8ab8357012a45dc23f8442874f17e413386d88473545c53182d1188e20cc11596cd0b6e4d24ba6823921f1082629283af027e02dc0b1818b00ee01cc02b8017106613f414e940b280e24343a685b30b6e08245e98085257e4e54048808f08f23dd445085931a0213442bc83a70806458a1d7c0b70432015c0c5818502ae01dc03683af14c6353c1f643af816e149410c80572802062c0c2815703f601dc0398017283e20cc115874d0b6e5d349f383a7961e333c621832f074d02562c780950b290e9e5878bdb047240e4621420986321c249d8418b816e015c0b4818b0a4a0cfc2ae80db074e06840db849914c5062e00b80b700ee14941a5833f068e05a42ae83a700e601b40d181a1036e166402b80db0932062ca67964d0646082462583af225516665cd8a79199a333c6218c8b199631ac65e92490fb60e7437a875d0cce506a0c5c16900ee08640c58d430b7a1abca9b455d8a4a15561a3829e8a5f0d3414f4525a48602da24cc077285e16cc03b9517285e16ec2de818b0a4902de02b81fd235202da104ca15161e596cb4f8208816f015c77782190aaa0d1c595852f002e060cc9f829f0306054c93c939b282e0d1c19f868f006e0bac24c9199016d155693380570432343a297c05708491466376878d0b3113862c08dc4816f02dca078a4889330bdcc5e430f861e64721f3d0ed223d0f8615e8bc48413082498684ad15f90ebe13d8ae71b610e860488555301d0e6691f8c430656322a1b0c07f2e6509ee7038a1514fe181453e4265a1a640543db917281f33bf41fc914680af015c07c82650a66015c03b807300da005c07e8e3b247248649218d1d0b6616d4ada94512ea6650c23c8d44847308e4b70426580ae01dc0bf816b0a6e099407c942100da243413d8249232a16f42fa818b0a3109eea108077043247ec05e811f20ee620a132c05702fe01dc67f817500e601b407c8e3b2472398c540924284735a546a641b7a4fe35520c5c219121a239205ed78123f502de6718ccd093232f2034d59f297a2d8202dc5750ae628ea02bc219002e03ac0c580f700ae021c6d783a1017a23ac0bb8a730a5e00ec22680b70a6614c4134815f00b6558492b95e321de0a5c2e18c470f8201a205bc219031603dc02b8daf017a14bca928a7302ee23ac0b380350742021c95082692c1e06dc29a83af2e160d6cbb8829f21ea64b4132937b2a364d6c2008571016d06de05e81670316015c6d780f7043223ac29782692c1e0b44a92818d14e6113401d817702560e8404392a1012e146c00b80eb0a6e0f84b0a841324ae0bc4af190ef06320a5c2e185b50b6e36e4a18870d06a24d6411c87430f9209ec22987f715ba0e641c381b7195509ee91b8e8f1d8e3afc7608ead0bbe1a2211cd591246e3be476494591dfa59ec29e40bd8316015c6d780f7043202f413d8157236a4bf411c834724cd08e6043823884f7062c02b80870f72062c02b8087254236bc07b8d590aba09ec1a182970e62585c489427b8316015c04380f71b5e35640b680bd0473005cc39960f006e007c0ce8970817b0e840c580571b5e146c10c801704f614cc0ab85310a1a141c97e81bf0472055c97e80f71b5e08648da8731002e021c95087430fd65d4407580bd053e09fc19186cb128a1e642b0923e84f7062c02b80870f72062c02b8087254236bc07b8d590aba09ec1a18297076a244cc3a934084f7062c02b8087254203dc6d78d590aba5d440b683a10a3608641f3841324ce0a7c13f836104f608e21b0d74d0b6e43ba13dc0bd0432472c0c68323079a36bc12b8097002e03ac36590ef0b6a16dc6dc8361033a17bc9e287c90fd61e642b0827b128a33e443f968f070e327213dd04104f6211442388b910f20eac9b28a4c87cf062c02b8087254203dc6d78d590aba14da1d0c18b00ae36bc07b82190f62059c475852f074209a4b0743a18432062c07b80571b5e1ec42979525022e29cc4758035010e283c1d0850702be4d641f382971b8e50ec0d2962087cf08640c580571b5e03dc3d88117010e00d45078177074255841f885332a0623ac0af801701aa595c1f88cc5191229dc196838716ce12745b643a1831603dc10c80571b5e1ec4297952514e605dc6d39771010e4a841d780f707e200d404b90f507ce595c877992d2a3616dc132937b28624d6c1d084e1081e382a1d7cdaf0e561cd41d78d7487cf021c1f389128f63062c02b80870f621ee601b968c8f630fc40c58057010e4a846d780f7002e06fc6ac8dd72ea2157401b92670d1e43bc17595e32cae0d1c2da85b71b720d84abb8e190a6e057c3d89679081e195a3d8c3f12bda29dc1c3968e8e870ebcc074731810e4a8414b83b530ea603a1d0c8a3074115766d787310e8657bc1d7c36122cd0e865df8b8b17725e2c5184239806e63c202bc18b21ea015a0dac8af103102de87090ab208a44d411c913080d333342508cbc80af) (q (ReplayFast.packedGroup 6 0x42c4963906b04ea2fac04490bb0d0e232c13f829e9437141c5d2480ba6aa33da3c1c7831d72202c50d90d507f2102c85b8a0d2195286e4058783081a3ae2405d1a92162286c405926694373f2440587831d72435c7a3846904f206b42e681ab2466002403f807d110242ec83591a11bca47649fc903121aa286613f824f1bb9202e17b8fc92162202c7a381ad21ae09e416887831d72173450890cb143210341fc90d5141a42da50cc5cd08d248cc445880f26e12846272840b25ad28362e985eb082653f2505c5cd08c6101c599480b8f063ae417b8fc9004a42c486b90f521de43542e1840d101603ac348846324aa491c4429031242615e483582752921202e87785c30b6643d486a87831d720bdc7e480252162435c2068347067e0aa414f868704fe2eac818824926c2523c835844d0c6e09d45994783a1ae37d401990b10f0609d413c8227045641ac7a385b5010e36e499080fd2e9e0664c08816927311e0e92190d7243243542e28033216237d417b8fc9101643bc07e85b3141620f44429213256e031c506878321a12836239931d21751e0e3c184eb1219282e22684572446022485d483d9f925e5cbe484e5060e0fdc8659453216d202e17b8fc9243243542e2803321623d1c23481ad101623e44068889015e5f2407583f107ee5b8c85b480b85ee3f2401990b11e8e06b490c90d51bea08ac02d85b520b236344058d690dc209ba405c63f20d502c603e883d1016484c94580b106fe35f24fec9fd1df6102477949fd881610348b4494d8f561fa478d4945878e48cca52491f805a00ac78b4917897a35d49b5490d8b9a101434896c691d73edc6318fda84e31a0413848e58426350a457c7ab3039228e3c7878d0dbe27bc31248a1ae064fca43fc78f0f1a1a9c7524879b21a092407f484f88c6341a423d5872225211625789dc9057005400d9493317120663b287968fd72f642ea92f88fb73fd4b9247d99bce0a8a3e0cb992bf11ee675b8eaf0efe3ae23d8c97d16ae0184555475dae5a3db2050c0a1174d1d0e01881848e63058c68c470d80ae1c2601996e28cb31a442028b32831724bc0c5447783224bfa1edc83303f90efe34380cd80ae0aa202dc057129a016c2588a3680b7005c4a684af145628bc33b8709145a033451883bf0ac2158c02d8a3529a262221dfca2b0a6a28e42988a330de61f54518851b0cee005c4a6820f145a5b2c46888cd12222304162988b1476392419183bf2392604c0f681fb01c210540c08beb08f10efe2138433146a1d5c9f242c58a364e042fd8617082610643928d830646091c07f40cd8cee005c4a6820f0e1228b406683bf0bf6188451c83db082e3b7c2468427086610d41628a34877f4e0433b841b07b2282c1df971714710efe5198017129a083c29196cb11b221f4bc18a290fd2305a162c677002e253410785fb0c42185c30e8a390b820f6c03a8417255e0efc2498d8314664c7c29182c52d96289c32c88cc87b71f5420e81fd07b20c8c5198523197d033633b80170ac211dc71d973d17d6479c9cd83db084a0794baa861d279210d42e087e10d4e033223bc5610e1a10cc23b470d946a158c5184709895212ac51b801712991bb625c8c8c8db31f64a7f426584ca12f2059cb4501662aaa12fc63704bd06ae01581ab27951b2e1d4829e8cb323042a345b18b96213c428884d242616c448086590d5f17f43664689a32e190a333c143027a007c9ec8d808117059c0a1813d0426190c00c808b1a32355a328c7830cc1190e137826d0b7235a22fcc9d7013e29fa11ac6a52e6e08d441545999ba6352a2c9c2db280515e6143826927f1157691f94671619155602b936c8a4b2e7c25889848a17005400d80788933012407443e387c6145a094c1f50251100e2d5845e875f0c4c12243a7964619421abccb1226d080ec95863b04ee080c83e43219db6103489c430d8b121e62132c64304d908e65dd86031779036e0439368817f02fc06d422f8f42572a10cd43f2abd068618694e10409062e166832081ef2d5c5d18b6505ca2dd206cc50b2e9902eeaa28362816b510c5ca400f8086003a04ad06f07dd01ce72e84691d6d01b639c807280af38ec02b90f500d9015e036921900ad01de9dd818480af005c036807700ae0864b1b8103270e27f406b8095037e31c203bc05700ee58dc9c389fd00ae01dc9c38a4a812b015c06b80d927764e6a039cb3d27d101b604a80fd012a01cc0368057043202d40b1813d0342361205ac09500e601b402b82191c99025602b8239028a025400b818b0472015c0a28c93068e53d405d80bf016a086407b98bd053e05b4280819b232a3da46a240f784720d1c02b814529ea062c05f80bb002e375cc5580f70a0235a49cc93d92c1e0be41a3834b028a08bc3cc8d7b325e0994c89875a8473499c02b82190206035c9c380d915fd082692792aa8343502c653418b80ae08640c58145028604f40d0934d0411062e04a80570432062c0a28165028604f40d08209a81636520d0c2191c11062e0c580f700ae02d405f80bb2d320c8c1f88219002e499c34790ef05d64d34c5e841f19260d1c2da85b7273214046b4851b079a465414f974d1b161e640cd9189036e37f45588c9f14d60e24c9794e72236194c681418b80ae036e10c9854812b015c10c903480af38ec04a921900ae) (ReplayFast.packedGroup 6 0x7361a5803d0426022cc0481cd09c2493a0e6c03d01165de40a8815327360d341a58213301206640e68c9904120dac3da978704924e7a104c11b039a1cdc1a6829f05161a620e6c34d00ae0aa401e94f682370d34066408b827a050c045834d02ca0bec6b4408b8746066408d8bd30116084c01e813d0286038c0419184823700f40fe40e391ae5952045c145027a00f40cc977101c6022c08d8209039a050c0a2813d03320e8c10985b904c629b4b2a420980ae0a9208dc19902360d8a071c143027a00f40cc83a30426015cb85918b1bfe01542dc901b2b264e5c940937c81171f940458367239e385a045d863250100f60cc83a30a66022c01e813d028a050ca9285b92036038c1048b87099624c42c587df27aa184433380512e163952071c08b00ae00f40cc83a32a4a059c5f4918481bb2aa4154403d8116037410980e304620fa42c5876f00ae14d4299803d126244149be43e98332161c9ea81cf2e3607fa118c0dd011614cc29a81990746084c118858b0fbe1d947a5423181c614cc109853500ae022c01e876f12625d74220892f232e00dc99640dd8426309201ec1990746132c927803d10561324954876f2ab24e2c2de946f220900f626583a301ba162c2a4836b092207fca37803d0b764c7c33f41ff891a0a4c24740e3811614cc29a821300ae038c2658209099606640e8882b291e13241f4876f2ab244149c540e38116015c0cc82132ee2074c5c389310b161844154408b8426015c04580e3125e504c6bf81ff02c20aa20ffc08b00ae084c071892f282635fc0ff8a81055107fe045821301c624bca098d7f053d038e02b80e301ce612402b81ff01c6039c118455d8332084cc088473265908c643182a483ff038c3f2886301ce30d2071c08b0332084c07181d282c31cb40ff40e384620a34109808b0332073c06082310b7207ec2998bc5099614d407183e92ee215840b0853500ae084c0458199039e03041d18afa82c314d428d8057064605fc0b042318426022c0cc81cf017214d4bb8856103f614cc28d83a300ae2d6c11898770932014c2658e01064605863a2873d1bae1572045c199074604f40a195252036022c2c281cd168a022c2c4814303320e8ca92813d0b7205140bb821326fa5dac3d4811b2e162cac0b04b45aa8a11e2045c14303320e8ca92813d0b72015c80d814502ce084c94a8d7130ee0144b85811b18c216fc0454b2baf0e4c6a57dcce71c0118463f283a3209a1e3436b86dd0e561842431c34d1b590d5e2e786d2843b08741dc431595f60f3c1508863110222149098b2b06ae18fc83a901d2102419410f86a106292cae7ac8f671ec63cec8a78f2e95f72bec4408887109a23f44008b2b04e63ecc84b81ad29652cae7958f371e2a3e341a98592900309d413c8f011e723caca5984ef0b261a844004afbafa65f2478a82751e01218ebe483ce9083068c26640a980fa00a408581ad1c2602a218ac5c92f9213bcc1d88870c9647f208fc11f062a463400f46d5849216f436a41e18cd2194c0f0433995f6535a133c5c10d02099a12ec0270b9a0ce412e8f791656203c4458a2c8b87174cc6c43398af2422c13a912684bb499c1688579211643bc87a915f0b8616cc12e8841107e46ec444886311e2034ca488eed0d0e4c2c07e8a3305520c044b290fd0752181419c425d8af2422c31b90ef21ea457c2e185b304ba2d147768b61a72a09fc8db8658968b1034c4e425d801200ec915825c9657517ca71908b1bca45224b3c01712ce028c5554b239d420a8a27fc51d096e158c27f931495ff1a7c6cc4add8fae0cdcaa84abd836212e2557c1cd02e12a063f2939093a327442558cb294f3278c4e1833712e529de0f6939294e7007400982631bcd29ae175926694d3478c17093a5110d294e2778dd0949b11bcb024a4b85d60c2ca3e46238ba2188a51dc1ad00b528e62f682470022174c9828ddf25c928de31592f701fd28d6170953c94670cfc95c4a31890253ea328c46b0ca128be20597ac945b101cbe94a2b809a209a513ce6923d905c60b88a269453015c09e8558944f015c9f8483d80ae0a8a3c1c695255d05060a0878324ce3d1a3c1c14123b220f43c190a121aa17245138eb904a210340799234944f0504921483d88de435a22dc3c70162221203cc05700f1050641e81411e8e116c75c90d70b9a34e241ec45b1d7205047a390d70086010485b90312aae09fc941826920d5116e90c90d502823d1c86b845b216209e43c190a102ea058c865874d0e3a2b041268bb7206247ec96a445b88b6486486a445b944e435c2e2845b006605047a384690f06428411585b3107a22048dd8a2920624e542bc827f23da41aa514c24d0d222afa513d0d70f0605047a390a104ee41ac13490310bbe09343488d7888b7435c0a08f4708b609e4858445b88b61e0c17f445b8f063a8468e85d30f06116c0ba874c88b734742e98783214238c43fb414180ae0502211c041287905060a08783028a0bfa0a0c141006e1e0c8508df50186537c04182a9234e43542118251049a3ae4818930b17a648e410d94008847050401b82a3018602242488df682831e0c17f803721ae1e0c8588141018e03242118d31011260dc3cc90d12ed642ec22d8abc828300dc3c18df5144e07040e381410172007c46b805501fd289e3c18ea121ae))) (q (ReplayFast.packedGroup 6 0x8de333900d0df63a2c205874b2032173423783c7075e3e84127823701d61bf21d7d0190af23ed431b86fb0cce1d2c2e681fd06460ebc80b87830e6f4064333900d0df63a2c20585cd1e2e09dc22d8fea8ccf199c80b88d72032118c37d8e8b11d23e842bc892e8ccf235c80c87c10e96495444091c50e6e3fec87a8667234e3c5c7f88011292a104c51848d7a0321cdc7fd863508c61d2c2e6865911ae405a3a5c0270e95235e39b8ffb2032118c3e085cd24323a2c919888b101e513446b47378846250439b9017082617acb544737a032118c2e687c10df63a2c919888524261a444748fa11bca3ed439b9490928340642e68ff10df63a2c0218941131243d469c8f1693131bec3e090190846405c20f8691173d250680c84630df63a2c333901711d23e846f2892f8e6e3ed2333d01908c617343e086fb1d1648cc445880f100e010c01385d321ea08a478b80f3118a09e40328fb523a209a433348e98082173420688e7849e5ce237ec40d0b921bf2431d21903f91d2e37d8e8a8dfb53cc00489408847108c7da874b0dfa3c5a3a5d0190c6e1bec74580270d0e09dc50546fda032108c7da86370b9a1bec74580270d0e43d480b8463081a1d2a211c6fb1d16108c80b840d2032173401386fd0d0e15e47d08bab2f8209fc23795e31e2d108e37e90190df63a2c87a85791e2e3e8407984228dfb218c80b90190df63a2c4738fdb21ea3c5c234824b1f421a1c2e687c10dfa15e47da48e790c6405c80c86fb1d161a1c87a8f1700463fac13c88e71f6a469c8ec801305a20bac2e687fd14161f0492a8141001a16a42d6939c91cf218c80b86fb1d1643d478b90191fd609e401186870c6e282a431c6fb1d1609441278fa12032171437d8e8b0d0e15e47da8027081a18dc6008f170f07499c23191d104ea19621d7d2191d160ebc13f82871f6a406494188d6875f406451c8feb0bda4e3c00d80190022555c7f883af1b521a1c4a3878311ae486474583fd1b5209e423480f31b6a64848098ffb0a9e218c22548d7a1ea3c5a431cc850c8120ae02680788f83101c2028e8b2432405a37dd219202e406434886fa88b7247c237845a8df700cc90c90170df60fc41fb8079009e3fc237dd2430df6486480b90190b8a015c15484630f82247c37e83c71f6a220c2bc91af1f4237ac12688628f8300cc80c805708c61bec151827f055234742d992432432405c6d4882b1f421f04431c3471fb520ae02697932f66086c10293d929bd1f06126942c8df7406423180332032486480b85c50d0e1bec1f88d1d0b6a36a43e08fb5264215e47d085df0fce3f6c12692bd1bd6247c47395e3234209fc8df47e78dc209bc038817902d238a23e0d0192432405c2e2868724861f0400187e71fb647441758275028252441a988f12376097a3f3c7c12032486480b85c50d0e005c1918feb04ea524447891bb238e09fc3eccb23053d1f0680c9219202e171434386fb07e218dc3a5cb330e6f09d47f546fd8c6e3c5c48f827716651bee37d844d2432405c01980172dc63fc42ee92971f4201e4025804923d2142c34383f71a3a490c2da86fd06be09bc32195391e2e55cc12691d1209a15c237ec01724860d1c14c8b228df700cc00b96e31fe247a42859219202e40641fb8d1d244616d478b846f25122e5c34482771f6919fe78c91d2846f22048d080270bbe010412797c10d0e5d0411b466784963e8230fc3ed092518464c384af172d1606257962a83a307d40f681d0863756549c4831a82e338ec2c081710c21186668e80fe8c2316045f5808324ce00d4a6f82f71c762f4c0fe4581828a499a270c5b3048d0fa61f4918322110fa68c184db21ed03de07b8ba0879747c4a9d43a3a15e1df48554381a7a64aec2cd436b86be36b4c1b87ad0fb10d7e154829f0cf20a5217dc1b1052313ac133c02d0272498c1e54231842606140c38231306108266dc9903039d0806109958f275241cc93c411b823601aa06fc38101be2fd20e6c21303a6075c93c8085032a00bc7be40df8ee60d7c1be838917d9022ebb882a880d7015c1098535030a055c0359809007a0aa415187e7036e1d3c37e94c480d701ac29a873b21ea60c2035c53500ae01acc28818680d701ac30c861f042614d4c04934f0116015c29a874b042601c403a989f2a2638ac37d82670545022e02b807500e24f64109816929060812035c05732120d34566821303ea080429a939b0f8e015c03a803d301264241a5834d0116007c0fd841700d61d0430c861f01d20a4436887670f81022e06f82a6807b084c02b83a3033200f404581cd0412060c6b481850f8e0d3439780cd0c4235dc33b867923d203a2104c1cd007a022c10481871e5a022c01e82090236061a104c03d01160bec0b4982302d2015cc18820926f90bee0e6808b007a06641d1821300ae1cec0c28187265a00bca0994d526fa63fc67341cd807a0734bf39749042600f404581cd250206149be8187046235fc066423180ae0826017941329a907360e6820902d235a41a6819904620d8a104c03d069a08242df85b70d5a63cc3f280cc854b2e3c25584971311082601e81cd02d235a41a682091eda4df4118c289053d0826109808b039a015c01e980906960b2c285834d11d23b0c0b48d6904125e1c918841a84130664927858103a6073c16585892925) (q (ReplayFast.packedGroup 6 0x3b6440888b109a203c15a800d021e07c408893cb01da03c45f9411585f20bdc11a833d022a15e47ca81cb1fce486487a8e7b1e0e01042e58d3883970bdc08a82f9046a0bac7dc86a10446364c19e82d1039639ec68e85b507560f3e2168db887570bdc08a82f9046a17ec2e58f07005611bc1d58651078d0eae17b811505a20be411a833d05d63ee411186a1039639ec2bc8f950bbe172c440888711b623f4325835702fe29220e5c5791f2a177c2e58027081a093c1e781cb1e0e028c1d586532f81072eaf1827f0d222eaa08ac33d0af238ec13c82f905ee08d42e582eb022a1a847818f912bc643d4877827f1f8a16d46dc842d1cee2a4c20688311756222432a80d2822b0cf42bc8e3b05f20bdc11a877f04f2172c17582d1022a3c0c7c895e321ea43bc10f827f1f8a16d46dc842d1cee10343248baa822b0cf42bc82f905ee08d43bf82790b960bac1688223022a009cc6283fd081a192421781cb1dfe093c5d5894b04fe5ea48c341cb8af238ec11a95e3006e43bc043827f051216d42db8bab1b723e6cbba8f971f3255dc26381cb233614048eb442f8da64c8c47a43fd85f20bdc11a82d1022a009cc62833d0af21dfc2e582eb06460ff487a90ef1f3a403c2da85b71b720d44bba842f0bca3fb432686d31202242442688891a7e55e480094551fed193632b97432f8d10be6dc8351010e08d42e5864d0cae515421786351fed0ff617c82f7046a0b4408a8027318a088c19e85791c7609e42e58f131dfe3c448d380410022004c00a92a10f4e138c28787111e1e50ac2a48f091e160ff42f284830c6a51aa3d3d1a700260bdc13c833d0af23bfc08a82f9046a1dfc2e582d10da6193448485e511123c248e18a0d1e1d1c462878d6d099a1a5c3a08b3c822b09e419e82f7022a1abc90c90f51cad1abe71d82f71d0e3c4c95b90ef085a27a208ac33d0af238ec17c82f7046a1dfc13c82d1022a395c77f8d1d0bbe16d42db86e1264238ec137864d0a1e55dc95a464d8446172c36989011212236c6c388890c9a00149394115867a15e471d82f905ee08d43bf85cb05d60b4487780870b6a16dc13783512eea10b473985df022a10bc31a864d1cfe5154742840509d21abc9918c02885f5e6c4164115846a59e474086d3022a361c480442dabc60a2407e95e703324ad21d5c40d004e192495e433d85ee0ecc04b82f9046a172c17582d1064643d48778a410b6616d42db842d044209d431b8d911f72364c35087a71cf630fcc628fe5085e23d4440888711b6177c2ee8f951fba198c383919527320cf447e85d90d42172c36994350ef21dd4388860111c2207c43981bd0756284a217c40d0c6e088411a85cb1492136c7f094551fbe020422b953b1102471446d944f085e177429c8481012a3f723d3cd93256e488c519844d1f2a177c3d38881080a05fc5248c028d5f172c274877d0da510b617b83b321de16d42d990f5148200dc17c82350b960bac6c48fa71f461dfc11186a10d5e39d407e92b7244628cc061844d1f1e5dac2ef89ab1f5618d446f9213085926ae19f922301fa11cc9d1981106be066c1da844b1e6206dc15146af85f20bdc11a82eb1f461a841118fa70efe0ecc87785b321ea290401b85cb05a2009c4d598c504fe3ebc53686498b96195432480d31102221c46d88fd0d5d29b6013840d1b122eac7c786630e0e4e649ad8fab0c6a213a4d5c2f7004e0ecc87a8a41081a0be411a82eb1f461a8411185cb14da093c2ef83cf01d60a8c34397c11bd619344d543cf8082093c013840d248e1954a7943b3879e09d413c8f0081af035c1d9829e94db0bdc7c7829f067a0a6a520cfe704ea3ec2174ce891d6e348c77e4103af8a0ad4352915e81af578c9fc8103270e0bac06b97d485cf0ba4173832315b1254e02b8952854b2ac400b82a494730b8c08586a1233d072e0e580d9273128c602b80c8945f38ec557456d8b9a516a23bc56d08ed282ec878a4087b725241ed470780a25e4a1f1c70707c523260ce88c88e1b105c38649898422015c774496583ea46e24a5c5c51c9d0e961d28c9a92831734599492f81d62a72474c46b2785235e2f58aac8a831d5c2b385408f7f5d945af84350f7e187413e47cd80ae2592335c2e10cd51f0627285cd2ce62b6a3c1c4211901144e6038c190946144a35ac2130d691d2e89e8ad08e6f252c02d920912c9110e22491010885125e25484971529025628380948dfb5a4414f435984b20dec1ac41e18f9a078237dc4051d0d199e3ea87dd191d19462028fe688471f9460b43afa07640f211bc4630cb108d6333900d2032108c37d8e8b08160ebc7d0823521ea405c1278425253108d680c8f17046a09e47f54235875e3e8437d8e8b0cce40343a5840b2032173478b846f078e222c4038a2f046e405c8ec91d1075e3e8437d8e8b0cce40343a5840b2032173478b846f078e222c4038a2f1fb608dc80b91d905d6050416891a700261cdc7da880f110208d42d485ad1b0e00349014235875e3e8437d8e8b0cce40343a5840b2032173478b846f078e222c4038a2f1fb608dc80b91d905d6050416891a70026174c39b8fb5110a484c4078881109a2224020821f0846485c32890130dfa08d4802878329c607c40578ffb06fe1914bd48549056a112c34d93310bd64ac23c1c0eb26d91bf620585cd2e71) (ReplayFast.packedGroup 6 0x23f490980b10d9a198438785a9079e072c74384070045072e17c82f7046a0b44076877f01e2000c1aa84db015a0bac2e98b3d0c4a18ac2f583f103e2072c7d48fad1cea010c1eb84f328c50f3e34882d105f20bdc11a80ed0efe03c4001835502fe08d427192191ee50d562e586d3264623fa001c0f100060be417b823501da1dfc08a85cb05a2118c1aa86d3121a24244828f131112484c1e185a507e21a1cb86435585ee000c17c8235022a03b4231877f0b96138c78783550b4a23e4444842d02fe395a1aac2f700060be411a84e31e1e02b4168811501da0bac781846307563c041aa847f0a1e15246b386870d223c4c2e987452b9a0ffc388435585d6043c05641f1a5265ea4bba9720804703cc0118807101e018c0049202821f53a4bba929281e3000c17c82f7046a03b43bf81150b960bac2d686a11e0611a433088f9111223fc2d6811505f20bdc11a85cb01da1dfc17580030d423c0c234866111f2222434f8fbf0d3602b40158d3309c60f1c7e18fc128c6141c7dd817f021d02b600182f905ee08d4076877f022a172c175918701e216b435086611e063ef447c807f234a00ac4068889015a127c1e3410f87f239da078c2f70006461c17c823501da1dfc08a85cb05a203c43698909120a222490986610c6a23fc78540f185ee000c8c382f9046a03b43bf81150b960bac16884e301e23c2c7de8ff307563eac08788811116221440792130cc216942d486911fee05fc8d38e7f002603cc0f88d86821f28b40bf8e7e81e30bdc17c823501da1dfc0019187022a172c1688635264e23e447b9213111223f4366870f021e05fc4a283f101e2064e21686fa821f4c9c47c8889101a08d427185cb1e1e5f4c8d2802b093e538a078c2eb05ee174c31492f70bae237c10f82231f21000e87a84630326043c2b080f105f20bdc11a80ed0efe04542e582eb05a20d541fe800307561792001cfa300063eaa1aac03705d643bc9fb8bad0b6a4ab46dc419381e200dc17c82f7046a03b408a82d1089a0f3c18685e507560d540c98fb086ab0b4417c82f7046a0454076844d01e2043c2f283ab079e0c342b0803700063eac0c9c05723ad000e35082230efe172c31a93270b62226447888f70bb2176c8e288fd0da61b3426d87130c0217f42ff894b0006001400384312f8a0e741aa89290325179617c82f7046a03b43bf81150b960bac7de8fc5121a18d432c84e3004e3f040bf8e7687571dfc2e586371afa23c48dd884d07550ff67e28ff71f620d4c72043cf889a03c404b82f905ee08d4076877f022a172c17582d1079e198447888f92376213444483fd1f8a0eac7d886af085b101c91943fd822a0be417b82350b9603b43bf866111e646bc16883fd0b56243434884050d7e182a1fec5cb0cc223dc47e893f11321b343008ac2879f18bc31a86371fee3eac3488087122636e45e68017272245f4ba743ab8d4252d20e5c4e91f5d043e08780f108e9043e17c80f105ee03b408a8799046a1dfc3ed8bac81e303c408780cb811200dc17b90ef018e032c2da91892f21043e08795e128a9044601b935a821f0bac078833d01125eac1b2810f006e0be417b823501da1dfc08a811106a643bc0658b830b6a161c8ee4111846a3eb423184db174d043e17b82f905d603c408a823501da1dfc19e8fa3011200dc11a85cb08c635f4478888d021e0c1c27484e31f863f04a2a8549235616ec31e92291f764abc240933107e6006c71382471f21043e2318ba681e30be423982f701e2043c87a8e02821f0be417b847301e22d54226823501da1dfc08a84e9200e1a442d288f91112034c0bf8e8481e30be4239879905ee08d4076877f022a2efa076c11505f20bdc11a82eb05a203b4078810f1fbe04440e58fe6867b19148748db883973ee43508c3f318a3f9423981cb0c5e18dc8ee8fa7046f5dd46dc41cb8b9608da088d0f501d9043e07880ed05f20bdc11a81150c6a00dc2e591a71fce30fc22b865881e303b401b82f905ee08d41758fb90d42088c08a85cb067e043c0788fdf234e4c2c7f38f950bbe236c478931c81e30bdc6c980ed01e2015c95b803700e2007c17b8d930222232495b833f006e15648d3822b261616d44d541118c8a36e4af3855d1a61043e07682f71b2618bc31b83cf1f4d03c6076803705f20bdc11a82eb022a01e401d80190036013c0268fdd1f2a17947ee8fb90d42088c2e5846307e603c446d88dd113251ac440888f0efa120c1e183d71fca3f7c26d84f319d23f82078c62f0c6a18dc7ef8fa72bc636e49988f4c81db0be417b823505d63ee435082231b26172c78380ed006600ac23780f100f200ec00c8049009e01347ee8f950bca0fccb3f83c71fbe22044468d5107aa18bc31b84811f4e474c5a992b481e30be417b82350b963c1c015846f07e20f1c440888d01da0cfc1758fb90d42088c0788fe7269e05fc3868f951fc629247ee88931aa2389cb3f8fe10c6e12047ef867f1f4d03c617c82f7046a172c783802b08de0fc41e38883235e03b408a86590d2216a4305871702fe3f8a076c2f71e0e03b47d38e7b05f208d408a807d0b961ff2076c2f71e0e39ec17c8235022a172c07692931fbe01fc3fe40ed86a20bdc7838e7b00460be411a82eb1f721a846c881150b960b4423798c501da034c47f89451fce29241fc8a0d1fb9)))) (q (q (ReplayFast.packedGroup 6 0x42c35094be8293015c4e6404b82fe067c0258033045616d419f930b00060bac17c8057068e05a40bc8e3b019a48840e6825302924c84370826f03b65dd46b4904d25123cfa0a4c0cd053e19e41af8de7077a05244648a5b16f652ec2738f7084a70d1c066829f0cf2015c0b4804b02f200cc71d9221045616d419f930b05f20bdc13080711c9a076c6f388c914ae1f8445d41db9c764c843f341cd80ae00cc90c83f1037f5b8c531419f85f20bac00192191c760bdc524804b006608ac2da9591067e4c2c1688057068e05a40bc80cd053e48840cf867925ae4b640d48105021616e46f38f3b0fce4a220cfc3f12dc65aca025c033045616d419f930b2432000c17582f905ee067c07e804b068e076c0bf817902d203f42db85b507e201c471d92b7037e479c6b0801f03520734a2a81050b0a131cbb28b5b0512094c52484ef2fb2139413a909084a75644a51404b833e03f402541db80f247a428580492a721a241af404b889a00cc11585b5067e4c2c90c82eb05f20bdc0ed82b10095076e0cf8097006608ac2db85b52432017417582f905ee0c8c1a3834b02d201c40bc8e3b256e06fc8f38d61019e4e8c18694550b0a131cbb280e9019a4c849c8976b0f922ebc4c08815237906fe95b8b8d0409067e1a382f705f20bac019833f261608ac2da844d037e0c54025951305ee00cc17c82eb067e4c2c11585b5089a06fc18a804b00e205e4726816908f211fc930829f1ae664540cf404b867e01741918079156624ec5b280190036012c02b8347130a2e141a5820d17421f5c1d8887710f621d441b8871120e094c12a85df04661d6c3028b490cf2379c321826f00b65dd48268b9d174615c42b781db305a4e1471a992e862b00cc90c8057062906fe01992190aaa005c0df831587e20ac6b71817f14c506fe17c82f724320bac2aa803304560cfc98582d108f211fc93081bf322a013c1a3816902f20a7c7268d73033f163cb69819f003d098600b8033045616d419f930b05f201e41a380491c764ad41af9903209a626a0dfc44d2b2211e40f88314832759647558d231d3504560d683931cba39c427784050d4201f2032c0651ecd01f6932985280cb1edc79d40479f023dbc5068f8a80070d2c023800305f20bdc11a82eb05a200147e38fe91b4a405474486a100fa00dc87785b30b6a16dc076901100ca3fe423981bf0396093c3318f9e80cb009c20785c7089e0f1c440888b2376468408a88070602064c7cf824f00825f04549921100c903b62e380ec83974fdc2809204837f3a240139015081e171c7f48fc7039606fc13083512eea47747fc844f078e3404440841f084a213469f97c520060414c8b42619b723ecc1a984a915e5072e01b8fe91f8e005cb6d8d31018e0d947d9808906a63fe42278af2837f00dc7f48fc7163e118422790111ff24fdc19e836328ee3eca0c9c579048a3ecc13f83530102098203ec00305ee3c5417c8235008e40542e380051d120bacbed805700fa09a47cf85df049e064c4a2957311021a1c8d094330545064e226810f22b901f617b8005008e000c74482f9046a40542e38fe91f6601f413987fc822b21348d0918f13b63e7c2bc8fb281e318144ea40ed8f0213a4217400582fe011c00182f905ee08d417582d120163f1c7f490152b221a8438b84092fb250d492e8901000a00ac42682b51e2a46b41a88fb3015b580c877404786960bdc00181151fde174c07892f71f3e011c31485d701da402c1fa82f9046a173c05697d3110222341eb84f30a55045607882f905ee08d400182eb1f8e1a84076900b0ba60b442f5870d0c523a24387840b022903c617c82f7046a000c1758fc70d423fa4076900b05a203c47f7870d1d12173cbec91c31102221c42688fd06ae064c18082b11a920df400690f50ffa3c520c9c70d1d1246547cf804121ea34e478a40f187e2000c17b82eb1f8e03b480582f9046a0b44078900309a613d444988ad1f3e0c0498440f1879a0be4078947f07e2000c17b8da305d63f1c076900b0bf608d42e797d90326017419f934f1f3e06fc1e1844d089e11847fc9449202106fe2e786a104460b441918881110e22346a888fd1c4e1ffca1a8357090a13cc27c87150eaa2384596883504a9064e076841c81e30d2c0784115afb25a02078c3f105ee000c1758fc701da402c2e982f9046a0b4459e92e527a218947cf85d70bd63fbc2e797d91126400c07883c32fa6113c2308f151ff2515480840f187e23f1c4499003008e08d43508fe91102221c44688fd1a3e0f5c3698ff909e61e04a31901081db0bdc00182f9141a02b40bf82350b9e3a247f780b1808634e2056d0f51e29000e17c82f7046a0b442e5811501da1dfc05680f1000611bc01598c506aa138c05885a511f223dc44488fd078e1b341f8870f0326174c314948d0bd217ac0df817f085a39f20c9c2f905ee08d42e5800308de00ac076877f022a02c42d288f911120f1c0e5817f0325072e17c82f7046a172c001846f005603b43bf81150162169447c8889078e0b44078835509c610147b941bf846a3ff48038549108d02c634382f905ee08d416880ed0efe03c4001835509c600ac23785cb0d2202c421683c707e20f3c74381bf1d0502c6348868705a20be417b823501da1dfc0788003005611bc08a85cb1102222c4438885111a) (q (ReplayFast.packedGroup 6 0x12c0378efb1dfa171476d800305d60504085806507e2113417b82d10646109420f851b005a5f244408883110a21348d79213022a067cc6a82912cf20eb477b827508e6064caf190ef092216cc2da85b7046e025208acefd0b8a5f244429213110646bc44388fd110221340168141021639c408a8279075a6352032c00307a2019422691e311162074277981a87a3000c17582f90282042c01682d100ca1134037959100964644be4834111150eb634886590b4a16a42d686310c661dec30582b505661bd4ae5839b1c89097e13c9370833b09d41a9808104bd035e8a881412bc643bc24885b30b6a16dc6dc83512eea0ad426380950b5613cc1e8914480cb01bc226804b00060bac17c82f705a20c8c0d4959100ca035c1d68141232244e48b9810b2f9206c4440888522de46ec426921308e64544a4490952bce43bcaf185b50b6e0a5c6dc940f06a25dd40ce84cd02050eb606b832305a20bdc17c82eb0006012c0378065005a56440d4844d09de478c443888511fa484c1d690ad1d6a434c0d8877f04a6101c866838704ea046423990670d0e579caf18491052e32221d6c10b2a79035e16882f905d6000c025806f2b22113406b819f880a5f24440888b110e213440e88fd033e3b6477e83991d6d067e20297c9110a484c44388fd110221340168691033e050476d810b0941067e3488405005a13bc08c87b70f71035e19182d105ee0be41758003009601bc032802d2b221134069840d1102222c443888d109a207447e80d709de0eb40d8819f282210bc17590cf08e642e48d990b5310640ba1d6c2f905ee0bac206992f0006035c34884ef081a0eb400b8ccc875b06a419182d105ee0be41758003009601bc032840d01ae13bc348974f0112020c6669755156d0dc6206837081af103419182d105ee0be41758003009601bc03281a901ae15840d8879908ea44ec04486912e9e005c92540d7889a034c440888d081a0c8c16882f705f20bac001804b00de019401680d7226a44ec2398691224246cc88c988320960dc612797c081af000c17582f90282042c22680d31102213444691bb081a0c8c16882f7009601bc032802d2b2206a4176917108e6454c8d9914706e20ad435183fd075a0e4c93a90972bce2e1414b80d687fb0be417581410006042c168844d01a62204426832305ee012c0378065081a0dc41578301234243bc8ca85b520c6093c5498b1915e209fcaeb437183520d441bd837106a6425caf3943b052e2e12176c0d3110a484c440884d081a134a032c02d2b22113417684052f9222044458887110a213440e88fd24260ff403281ad093e05047c6810b09a71a44250c4a1109e16942d6837b056912861c9837f2f9a196224fc405005a13bc0cf82bf085f1a443bf81198232213a032d591080a019422684052f92222c407802d01e610bc89d8691118a491c22dd0810af2412a217c0f3089a10142174431880a03cc217c4ef10150ff620281150f863b6a08ac02d035a04547378e7109de094a176d2e72b2210b4440888b110e213440e880f11fa0bb40d68f431f160e66277819e85db101c89c90ad226e3d8c17684ef0d42042c6e18593118a1bd41ab891b27821de4435434984f2016a1a0c81d02610afe85781ad1e8907de13c8252835f06bc0d8802d1ece3d94c668f3a817f02fc0d881af1ec502fe63d913080df07dc2e985eb017e18a41a0834900de005c87a8f2d08f24a4c8ca829f06be3554b0041b5836e0a7a05fc5d321de0b4417b82f905d6000c025844d03ee0fc450680bf14920ac4037947f08fe00b493c958f0b1e5b4c29c81b50f6e429a0dac10d036902fe1a381f705f201bc2f58a0d0ba6012c17582f721de51fc23f8479017e5dd415f92b129e2163a05fc47f28fe02fc6c69778817f2a7cb6993e680df07dc2f58a0d0ba61134025800305d60be417b82d10c4a189c387834911420fc41cc80eb017e43bc9c3806f22f60ff2037ca4900dd0ff65378a5709420ff49f38a9e87fb1d043978479243619043a3848916f101be405806e873307dc2e985eb28d218920fbc5d321de07da150d4ab0b4d07de23f83fd05420fc417b85d303ee0d2cac786290bd259ac1cc83ff8b065b4a1ccc3f1291a0ffc26642a185420ff417c82eb0ba615541a5842f0352146c00b85fb064611fc23c8561073251fc30b96d30b1e10e43b384330b821ae41a386f10416200cc2c8add31210e6628d8b0f068e0cfc1cc442f8542155423f82f705f2000c21781a908f25b4cc8a875f07fe5e82217c50f035a0faa150c3fd0a360bdc17c82eb000607dc2aa834b002e17ec1688347067e563c1508a6512aa29fc50a8a4f041a1bd456e42a1ab1e51fc23f84792da6163cbba929300b6295c15086850b9a4b5a1fec2f705f2012c2e9855506961074a4692f5068e38f420e86290bd25234191841d185e5e3c9cd894708fe11e4249854f0ac2391c00e90870a5648fa1e7c5cd08b50ef69989268862b397413c8eb68563050408583c483ef07dc048847883ef07d42e9804b03ee16f42df8b53092619dcbaf86250e8a10720fbc47f08f215440fb81f50ba6012c6f98b5324d238e42dd86410da218a420e833f0a6230da130c4ef16aa13ac8b24255836206b47c342538efe172cc6541db86aa16b429041cd835a00a408586a106a6493409c419f8b9e) (ReplayFast.packedGroup 6 0xbac17c8141000613bc01280730b960f2444388fd1102223400085fb05a20c8c6f190a300860484853966f15fe13ec3bc877529ca178424283d482430bac17c8141000613bc01280730b960f24445880f00be0b4407681af1e7642acb3f88c5214a4194081c54929d103b687a800081030bac17c8141000613bc03985cb05a24b5a039c0010bf60bac17c814100be012c00182f705a20c8c8578eb71bde009403990c9141a1d14c7d90b50b9e13bc1e480431102222c446881d01da0f5c2798081002a00dc7a282bf2666430c0818799219e075c3c0846d151d040e6f898a925522a9c59e40ed89de16ac2f185e12ca601f43e5877729c902068d3800080e70bac17c81410b9e000c02582eb1d6e00041688a1121ea0afa037c4ef0efe0c5472e807303b5000617582f90282017c025800305a200043cc806f0b964a1c04090cd04be42b2040c4ef005a172c1e4888711fa03b41d1808081db13bc01685cb0792221c47e842e80df434c8578eb7219e171c012840f0f0206c415590c308c203b465d4065ab9e622a000c2eb05f2050402f804b00060b440329287020600040a084ef00dd00069438a53110e23f44458807103a13bc01690d31d6e432438b9447000216ac98984b108bd040e00182eb05f20504025928700ca13bcac8802d00be0b44081810d0d3e2ec403e812103520afc8578393022242e42278b968243050434f810d09de56440168bb100fa06a43dc877f215a118c3488431196e3cec00b80c88207019417582f90282000c277805f009604848698eb721864a1c47a8cb311021194227888d1e8a42e408190ef0b6e518a090d28700df118c659406585d60be40a0800309de5644016805f05a20fc452988811116221c454881d11fa01bc03240818d220462037c10d2cde130c2d791e080cb000c17582f902820fc45298881111a012c20f842509de017c03290d31d6e430c081806f21722e94227902f049e2c72037cce9003a46aa032c00305d60be40a083f10096109420f802d00be0bdc03290ad1d5e118c34883710102409a032ca53110a484c44388fd09de00b4168877f264a1c3c23182d10efe0d5c34d85ad04a6345413a868700ca1a4486040658a0e3684954906702420f844b8405f85a20bac001844d00de01941f8805f05f256440cf804b0f6e097412f802d0efe13bcbe4888711fa0d5c2d68d15110a484c129827923de1a44212841f1e8643340c990c084bf13bc0d892d684bb000c025806f00ca0fc402f819f0f6e00b417590ad04ba16b434d869f04be1a44474425fa14e42ac212841f0a0e064ca31847884bb0bac1688003009601bc03283f100be0be4ac8819f0f6e3abc22690ad2f92221c47e8881115200b4c629447215642a420f869106e2409caab857904fe41949418f3b08e6064c5d290a7046f13cc477419f80ca0fc417c82eb05ee64bc226806507e201bc17c959100065f2444388fd1116207444088a9109a017c277804b05d60b441cc90d31d6e067c0d882bf219e5044239902f084a107c5d284f30a0e23bc861419f87e213bc96b410389e6141ca1c90b481db13bc1f898d5020a1e0407684ed0a721a6c266409586024652040c33f2329017e17c800300de0254ac8805f089a01941f897c9111602044078025020644ec7b381158d2223141b8845a82070b4417c800300de0bac0a0810b012a564402f844d00ca0fc4be4888b0102009402582f70646109428d80d7035a0d0206bd7c9110a484c44191af110e23f4440884d004a05040858f8d0d220bb41b898d51e520eb42bc88008103203c89c91731f1606b412f405f85f201bcac8800305d60504085806507e2113402582d1084a107c02f80812aae465418097c905f6220442682b32e6e1a6c08a91268103017c04082f900de5644001809505d60504085844d05a2009417d913900f7067c825405f85f201bcac8809500ca0fc4226805f110248ca02fc84d00ca01bc025841f084a00dc0018095004a0bac17c81410216088c168805f0fda01ec06b82372aae4654507830105660abcb9b869b06a225c408a912706a6422a06bc84d111a46ec040806f00ca012c21282f92b22000c175814102160fc422682f705a244e48b7847322a218d40ce909501ae5f2444292130216195c0818bb106fe0dec330423781020194037804b083e109417c95910006025401282eb02820fc422682f705a208dc0c9802502161a441b8904b1f2e0bb45d841938a0e064a11bd05d033f1a441b84193a1de38ec2db84c7255216142a681210a02156202fd1c5109a0204032806f0096107c21282f92b22000c04a802505d6050408583f1089a0bdc16880090082017c825905d20c211cc176905331aa5ccc7cb90ef0a72141cc3f405f80ca01bc025841f084a000c17582f90282042c168919506020accb9b805f22de457c2398a1a80bf1a6c032806f0096107caab8095089a0fc417c959100065f2444191af0102109402f81158a0e27b49bd84c680bf16ac12e805f27050206032806f0096107c21282f92b22025400182eb0282042c1f8844d05a245cc89d97c905f622048b888a908e60204020906317fa27b498c916109e61a942604081889a042c89d82fb22e211cc8a997c911162074440802504461fb40409097022a06a4af380eb29e6093c2bc9062822b0094a5b409585f2))) (q (ReplayFast.packedGroup 6 0x5a0c0234111930e2ad40308b97068e3c3415494d1322902b617c80ed1a0a01ec037811101da01ec037800105f20bdc2038275079e02b2088cf39211209e407984070b9a4142076c0570102017c01b8e3b018e02140418d588197042c12a81d7018a0d247c340ad815a3dda062c46b05f502b6a9d883b03390206001806f0002042c17c82f705a202048b597d908164b641e2959121ea3412040c06f080e1734001800102160b44a30832305ee0be4001804b00be0004037807b01021734012810b05a24b6413093e7018a45340819091015a220492a40ada3764b2405640c58006000408582d10b9a4b6419182f705f2012c02f806f00f60204012953b1116207409881ad015b43d48bf4081804a0b4404084e52f8e0984056914d2a76220444591bb100e0674848857920b601040f340ada7ce040c84886b306a610942318c6881031734969407b80060004085804b05f20bdc168808122761734056832100f6292496c407b81020be489d846301020be4056913900de017c0698881111a03147b390ef0b6a01ec88c94d9090247d48d9912080f7020417c913b00de02b489c8003004a01ec04082f900de02b489c80c51ece43bc2d9803701a622044268e1b0002017c16891950cc60c040e597370196286c89340c585f2020403780ad2272034c445880f2276000c0128114815b0be4040913b0b9a01bc02f800305d60bdc16880ad21ea3d9c23792331116203c0628a0d22322314b3f9081021e4482062ca49056102b617c808100de012c8ef840b141a44ba040c06f0002000c20387b680ff148cb65407d821611bca9e406f809601bc17c8edb00060b44000810b2a7a118c03e406f80fa118c02582f905ee000c02f800100fa01bc04082d102163aac175807f06a609d42e682672cf21acc5bb407f81020b440d68e7103523aac1a9810b00fe09d401b819281030b44350877f09de0d5c484888908c6478a037c07d00be000c000810b00960be417b82d100de01fc3bf8d13035204e4971407f9dee52742e682fa80df01f402f80030002042c02582f905ee0b4404085cd00de39c40d6846f04ce59e40818ee708de09e40d685cd00fe38940d58809101e471447d9495093a15b2037c04b05f2358c03e805f00de0bac05690ef1a6204e487a85b30b6a005c92792851af64e644fe954b0f89020603e800100060b4435085cb0efe020448084ef0da5020603e805f0002012c00182d1109a22a42c98351015a1dfc35084ef06ae0d54689890506f6484c9938e6529d2040c29c88571ccd01f602f80010096000c17c8efd1db20204754807d1a2620bc3c088170e663bd442688a9110e164c8f18351015a212ca7481030a72215c775408185f2012c77e800300be01bc27785cf00021a8476c82d106a607342c98e6f10a6213401b926b111224044178a5306ae50d40d483930e1e28e47728089018a005c31584051df101be000804b00060be41f8806f1dfa3b640768ea906a6164c040885281db012c0378ed907e2017c00182eb05f20bdc174807d835206b409c8e6e80df0be4025806f1db600041f887b7000501be1f8800100060b4403786a10efe00b4277807c80df03b41f880030002042c02f804b05d60be417b82d1024204441f885cd026e06a40d88ef702723aac23197c9110222148dd9213291201ba0c9d3f726b60d8c773845716ed04e601b86ce826f173401b8d6307e2042c1688bb109d6139477b8ef308c65f24440884d056a1a6c09b827527ee3aaca8281cb051207ac06c413787e25f24445886f05a22ddc1cb97750ee6162a090ce71035a09e41e78eab0b9a11bc14881ab1dee01fc0818ee681db0fc400180010216012c17582f905ee0b44b3d967901da04847388029035a54fc09c412180960be400180010216017c17582d102220ad442a888b02423aac19e8cc11dcd048608582b510a649ac13a86371b6e04da088c00100960be41a88353015a3aaa076c2f705f2012cb3c877f0b960be402582eb2cf60fc400182d10da62424040c88914a501ce2d4860a80df044477340018096000c17582f905a2000403980811d5e050487a806e8103101c001802505d60be40a080730b9600042e9805f00960b4419184ef0792221c45f808101da048450685eb2152284429681a90e1e1894314947f0fe6165485541219bc613bc01285cb0792220444685fb2146010c3ff83d3286e409c33685ab0bc6594c03e870f0ef21dd497b94e50a361072076c00305d60be40a084ef004a01cc2e583c9110202044429213110e23f4446800105a21dfc03e85ab01da50dc09090f51e79048623781f681db0b4400182eb05f20504039877f264a1c3c27780250b960f2444388fd0002174c2f5812081030bac17c8141000613bc01280730b960f2444388fd0002174c16880810bd603b43bf93250e1e04863128687023103b60008081141a0bac001807305a242a43e080ed01e63cea040c2eb05f2050400184ef004a01cc2e583c91116207400082d10102284448d9689020a04840c990f51e75064e001808105a201cc07987c0824313cc17582f90282000c277807305a21dfc0d6807d0d3603b49548f4081030bac17c8141000613bc012807300020b44191808102421dfc0d693250de61dfc03e869d0b960f2444388fd0bf60464349868b29ca43d46b741218102) (q (ReplayFast.packedGroup 6 0x2d2c2d387e900ae265c25584a317ba2f7c33b85a50bb20d1c0bf85b10bb6622c0c9947e8bb71b2c5eb834717a22f8c02b899717ca62143629267133917662d285a7107a1b2c5eb87e924b2172e2098009083203fa2d2c5a7107a2f8c3df8be10a4616942e580fb81f634740fe45cb8d962f5c2d3834723b24d122d8cbd1107a1b2c5eb87e9071e0e341ba8be5147e2f54c4585890ea2064c96d45af868e490a2d4cea110791696191883d0b4a3a845eb45a58b4a2f8a2d3cbdb00ae12bc4cb45a5866e2b122cfc3a916f60e1c52e459b983a365c69645938d8a44322c5c95b09462a422b7c989125915b68de89828aab1f840c9454f810602141ea453f9c720a52290d3d325761234262845a8a3338ec95a45019c761b52071ce3b01c5047e71d811e870338ec1c044fb9c763b7227cce3b0e0913d671d87ea89db38ec48b44d59c762392269ce3b10fd062e71d818a898738ec45141a19c76068217ace3b05e90d6e71d835a898338eca7040d99c76036225ece3b0a310d7671d835c894338ec26a449f9c76329a24ece3b1731125671d89fe890b38ec9cc447d9c7648821ddce3b077511b671d85ee859b38ec16644619c761fd222dce3b229510c671d974c885f38ec89f441d9c76372a207ce3b0f5d0ff671d8a7a87c338ec55043d59c7648e21e9ce3b266d015671d805487a338ec9e343cf9c761402164ce3b05910f2671d8d58876738ec9e743ad9c76350a1d2ce3b16350e8e71d8cea873338ec35343979c76339a1aace3b18350d4671d91b4869338ec5e943419c7627ba19ece3b128d0c5671d86b085f738ec3e342f99c761ef217bce3b0b35045e71d811685db38ec25e42059c760812175c95709462a0a174c1911b790b5671d87e10ec627ba161c2c3276a24ca161c4af12650afe0278826856b5234bb4415d82ba15a42ba857b1a550abe02b95e68527015c1d7429180020ee209cc4eb0271037606e83450e020abc8a186dd262e1ab4148867d2e165fc42999389074a5dc414f40dd81ba4c5c14982912a86005494742b3aee2033206ed771068a1c0402b80dd055f0a448ec4293855e5dc41a2870100ae0374b8597710e02015c9708292855f4c5c16182912e390aae018889e852735dc1544291aee238ec38095752e164c5c1a28057019a1f94b838291252e0bcc6498e01258a1d2498d8d8f0c365cb487a938909964bd43de913f092a14fc2c7847d13990a461789316816b295c02d8a03016909ee5ac8ae2848317d41204267a50e099616b82d90469097e02b89c084bb1b6c37185c084ab38ec382989e844338ec10991e483ff05546b241f78d76534a0edc02b00f5073631a9670839727e42588d2c8363138c2728234835f084c72641ab85c611bc3bf81da833f09e4928419d80020bfa09bc00126cd0456998829e80974cc4bd481fe801319dc9988f22800b3fa402581151fce00147838081110a484c31f85791f4d00160048e7b000a002473d92431c76002473d804b009a00bc7e5813702d605ec58d801f0d1e0bfc15c930a826f002473d81151fce3fa4348840508c63f8c38e868f046a2924921889b05a216ac29e4005800a499a08ac057001239ec025811507e24a5a08acfe9001239ec025939704fe01347298fa7020643d478341038b9a289a025c0091cf648640048e7b0066015c7f3804b07e20fdc08a404b9f2a3f9c2ef93af001239ec7f4869102063c1c8779243106616d4025823505fe3f2c38c824d102250b426d827f1fc2244c2cc41039fd21a447ca85df275e002473d9573049a3f2c00292428013101c0818fe90b9a0674783846f2466222c40780f30ffa23140048fa7287a15e47ca813700823fa42e6819d1e0e11bc473419d804e3fa492a8883235e43d47f38fe90d1e03b411a8fcb0e32094434885a282073fa42e681030af23e9c1d9822121ea1a3c07692671fce08d47e582d10e3209440ce8883235e168c30786530b5619220cecfe9004e4952081cf950206067c7f38003033a092c7e5419f804e3fa42318370833b3e540208fe921ea3c1c0798a4c820701047f485cd0d0e19549198881234206747e5950f04963f9cb0290f502050676020805700063f9c50c82a2832738ec436413989d208d209bc24b1fce000c7e541218a4a12b44c74115adc63f72088c6fd0545040e0798f06815b02b484b82731f1903c633b88d73025029e3ad827b013e197c07885f88143029c050805a81db000493340d79c760a4c13240cb8e3208d2054c6c70dea1c82040c5c9314501ee31b894080df141ca3a405f85aa50d2023c0012485000e8ec800180f6011c1688003000201bc012840709de173ca60404780f6000c03780010216017c17c82d1008e03b404091731f1a06b4ac880cb081a2ec465484dd22e24584081909704e6167a040c00300f60be402380ed1f1a02040378001141a451c02180d7212e09cc07980a881af011c17c805f010228348a3804b01f2000c03d80ed1f1a06b403780250002042c17582d1021e454c2bc834120c6225c68f40cb804a52ec1a0888b01a5011e076804705d6017c08782f900060004037808100ae341416882f700f617340658111015b09d413c8f38808f015c040851b00f6000c03780250002017c17582f905ee0b4419180ed1a0a02b42bc85cd0196044413c8f771e52101c92a80d71102) (ReplayFast.packedGroup 6 0x196e1b496ac8cab15648eb8de68ca314cc954464d92f2272419589b08c771724a3045a788f23dd411942ff8b4e06ba069c935292102c690e920f23d902067ec80d31cf2173404086911fae1a1c87a85d310c63c141e880b11f99034e04086910c7502060408f0501a63e9432690f51fad034e0408f050ca2034c73c8fd90b9a18dc32a865d11e246ec7ec86370b9a194487790f50b663f5c5b082fe81a7034c32acfd904ea3f2a069c0811e0a034c328c4631fb1034e87a8fd70b92034c442921329223f62040c6511cf2101c0408fa518023f62040c6511cf203cc20380811fae11942e9857903fa08a47c980ff00820f447e6804b114e3f3c9499545034a1dbcbbb82350b9e34e2328c0810c7748647eb408181022214909863b1fb218fc17f8fa51f96013413c931d1f9e024ca75463b8102222c4078465005639e431d80f31f2615e47d2945f04e63f2a17fc4630d2210142e4803305fe3c14be98885242636cc11a92071f950bfe231864d1a3a490c7d285d5046a3f2c17f877f04ea24342cc8fd08c9b3f6401b84630d22021c2bc8f930c7603f487791e70b6a4c849978db88c7739e495383708c47015c920457f8a624e322b8c2171849120e8d98483113a224222fc4970b29115692180c90ae24a247b18f5f0d0e07f419184550c463d642ee91a91292089cbef8f6700421c5c22f44558ae20a7c13f80c9251239847b1863b1e3a115457e8b1916162b4450a8bab0b8e15fa311c571251203248ca922d06023cec8d48949044e00147b3802112410f462f598a680b317dc02c83d08bff104c31145e5802e05c4933868f05fd16063c6878f05d9135e00880191d264eca1efc18f04b24ee21d8c7a305050bae40988288467160432883df04662a1c00b895705d6299c1d884a31506427443b88b9097258a414f8d83079a58d426b8a8485d7160400b87e90bca17ec92c82ea8bcb160414c8a3d002e03244ab86510faa0f7c50b83b104662a1c2578e0d14ea128c5288a830686179402e80f31fa6172c7a945e58ca21f5450b8233150e0f7c1d886f310721c921efc2330c9a2a1a1d8c5810762299c1918ea08763179432842338caa0f7c1d885810fd208cc10d847b0bfd195602b89568ca3195432880cc8cab5dc454646518ca22a0c00b8957151a62841ef4651802e128c4ab464d8a3a2a12324d389001116be09d903e87bf12bc53a43b194ce015c4ab81570762285c2518a8324a62a342288a848467285c038853107be19045468581053228f412385af2ffa294419782332c9640da320c21b02ae0d349298753159d0ec650b83b106460cdc54698270b010ec602b8957041a055c2518a8324a62d7c3ee8a8d0de20ec443b89110962167454587250bf609f22ffc531273614c402b895702ae128c9ba8a828bcb0cdc50b45819516015c258895688bb07a4c174367a20614a428e8cfa8693117498e42ab8f520d9a0b9c173032e4c2a0b9c04d055605cc2c0834882e701340ba817302c6015c6b28b2285570134018807902ea05cc0b1821b055619042f293d901060752155c1730556086c1dc87ab27624c2a155c2f1055516060b98057051a2c8a1a4c03128460d246e381a30b1d065e10d81551a2d052e01c85d505fa5f5c0cb814a8aab015c0ab91f924fa061402791e92e75144e21893e685431dfc150865a8817102c2048ef882df05bc12a450d85da1d9c22d44ed8ee6625a24fc53910ad125e99d858e88db0c9c9be80de87031604289431d805e17fa17bc419002e1ce46e7850b056a17a42f582d52fd659aa138c5550dd108fe04391e6842b1e6c15141c9892e37020e3c50d08d9070e02b9356832f1bac08dc03d0c9a1f7c36f86dd0dae606408d81c31b1a075c3c6905900ae084cac798b530620b340cb872b09da0c74138872906bd070e08d864d0dae1b743ef81c300ae050c0e3878d05da1a04a4241c7842660643ef879707021ad40ea8761320608fc14f41c38c9a1b743d987bb0e565c449e981c9038604f40a180e32fd2059424f411b8c9a046c0e381c13032085417d8731053d08560fe87390c91046e32a8215009a209c08d86211c6d085632698190cc2194432680170dae1b743ef811103fa1a0439582ed05ee1e3411f82148cab194432698190dae1b7432a8661002e0444340933e8cc3266c71b82a88cab194432680fd303219542c493a306bd195607e802f2446524c041836a8ca3193436b86dd0dbe1f7ca1d8db9010e1a042dd876109da0e040fe85892445193639d86499c6e0aca0b2c16502c6059c0fe46439032459a2a2c6db0dc636fa0c9d083032514962a28b4e82430484257852489931324a1284c68c83050c110405580aa092231ec155044104e65aa82610272401a318c9d1094a2112207d3a1081d0e760a7839d11a2233445c87f12b421be2313cfff002e34d2307d73d2445182e1c482c28c0317441cc85c08bff153c06345fd868218a22fac05702e117be01585cd2999179e668948d2ed217449f485e709a5179603a8071277646c22f1c5d10e7218922f0d37f01990db61b68bfb17e20dcc61045db841a2b72100d58f032e08022ecc02f038a0e5a2d3c14302c6088203bc21303f6012407080768a5f14bc2d345b1805e63f22d2c157042608843a191f88a5f20f42d287e50c4214d413e852f0e9d16963658bd7107a))))) (q (q (q (ReplayFast.packedGroup 6 0x12bc2558cbb0ae632ca06dc0db0aee12944ec40db93ca15cc4ee40d781b6005c06b84a5095a33f206dc0d7094a12bc4ef856313b9035e06b8cb50ac632ca06bc4ab095215944e9801719b103460688b070d6208b400b8b21095625e2068c19316860ab450f86af167e005c4bc8ac1013e0e4c8ac82991592034406b8af92b0a0f7c40f40d78436035c3578b3f002e25e42518b2909562c8414c867703065ea406d91c92e7a07d4bea41838d5e2cfc0c98b43055a287c00b89791582027c2518b290fd212ac59084af162e0a64564867707261f3c8ac9559167606446d593eb073e207c46081832c661da41d984f7166d035e3578b3f002e25e42518b290fd212ac59084af162e0a6433b831501ae036c0c1c67724b204043b6990481b75ea423c40d78d5e2cfc00b897909462ca433b87e9062a12bc58b82992e7a060c06d89132f52035c2da83b924b231541874183855a1abc59f801703262d0c50f89791582027c2518b290cee5cf48f3885d05322b241c987cf22b2543459d819127d60e7c28d814d030508b6156819322b22d0c50f822d0d662cea0c9c6b1002e25e41b7801712f21b14560801712f20ba41ba829915921f8492c8677002e25e41568a1f013e534430e82ed2f122cec17b835915f241340c986db09a61c7c21a8c550b2d0ba64bc82ad143e2b0404f8b07053e0ba49bd8b3a855b0ab41df8b3f002e25e425584af09462c8458b8b29270219dc1c48b430b121f84c45829f1032534419e861d0d7d0e261df8b3f002e25e42558b21055a0e2458343bf877e0ab602b91eb167e0ab4c1b4389966215cc1c486b8855b005c4bc82ad06df12ac59042ad86de0ab414f8323160e005c4bc8b3106ea1ad425397010d8b128c59446b58972128c2b0856316524de459d4375895e2c5a1b7c2ad15822c1c57c836f0d721b145a142ad855a0a6400b8979068e0d0c59898c31676158c35a42ad85321fa41a3834315f21bbc57582ad15820dd45648259002e25e42518b290cee517416490648d6b2b0414c86c51686083c598834706861bbcacf98c3071e2cec3ab86b518551b164a4830c8d732cc42b986b887131b145a1838915811b1635c87e1002e25e42578b1729a21e5c2c48a1f070e2b0235cc6b925951afe0db8d832046124235cc01712f21ad62518b29095e2c5c3df84a6845b06443ee801712f2083c1c5822d259630a42738b308d67005c4bc86b316860e2c96584af09462c5c5948677086612341ec84a68d67160c3b193ec8d632cfc357c4b100ae25e2353c4591dcd1a963f194d327de1e4a34ec7e31b5a5a440644643a7f6573a13dc27b15a518ee0eb823283271ecc0c988ae8be30aa43f193d32576075c9d186430529070607d84e50101038e05c91b10426070451480e28203185c08045c780665b9a2d8c6950c0113ee27d8b008813406c00f84092391145e35598e287bf212443483de89b3052400b85fb0c4229e4a5689e287e7015c4d0407b81fe17b400b868703fa3b2423184d91d3a18dc87a8e5f0056649403d948b07e20fcc6e78ebd30f237a226ccde52ea2394c75f8ebd2a7259fc72f407b9d3a00ac764992500f51046a0a840981220812200c9e716c50fd629a945686771ce4bb4422d8fa2249cc164203a7f208b49338003040501a603495288607555c2f8849285ef534492d42c780ae273a0dfd6693115062621a920a82270bdc7c44095a8da22f202fc7350f1e3722003cf630b8e3d2435d922f05a2001c00284e7005a102492e9853179218ec34d88871eba041445f946d0a59001e7b182d11e920bc402f8f3b1cc21a8420880071e3a138c7b1825108221aec91784d90226242c2ee88671eb2025419d405f9e920bf47b3871b05e23cec16885cf09c6017c48191af03123c7499e98d31ec60fd43868f588313138c38d82d102860fc4a2083012615050e02b9296814f06fc10d80a702860b1c0c4801905f607048d842c7837e209c05341bf814e015c0b881868313004c2d840a7814e3a84bb88057027a062431581be8313086c0c4920102a650a209ec0330072061a053c0a7027a60c20a1d7711d4207f405380570e1218ac53140a79d425dc402b80a7028603ec315912b052609341289043252e3b4a0a1c21b07721eacbb882c6814f07f402b97711d42050c10d83b90f56610452c80a700660e5a053c05723d2479c315845d034a051c200858f2dc630bc2958f7b014e458a0a1d77130820c0c10d83b90f563a84c20869d00ae050c28b469d981e290c1c98b568a2f145c1c88955096229f228bcb19066a335c07d430399c21bba163c52b0287055c2aa8516827b086c1dc87ab02861a7409e814500ae0c0c1638199072e07f2181d7711d4218ac10d83b90f56050c34e814530821ba4604917d0e9607f40a1805700f25b8c0268c2f0a56416c07d824d22d109161228299069d001e125871b06060cec4308865109a201400397ac8d47141ca8e854d2856014c878414b823a1aac0a5459f8b3e2dea340c5eb0d011a7e0eb92e304651a767e9882b12551a4e0aa94b88d17253c4d689992b3e230a344ce592c011a162588cdc85bf1ba4acf823485bb0b7c16e82348d03104caa5467d88665d92286c73f0e5a1432092c1252b6d19b602b89e08cc31294847459f8b3e317a32ec0e7054519364b489af0c990ce619c944529ad) (q (ReplayFast.packedGroup 6 0xf45e586f3064a2f1c2c29378829f2eec02b898f041e06545e0851d02422f34ac58c67192e24f40a78bc7086606e4bb98b7e83731f3c10781b90cdd048602b8c67192e0654090805b029e2f1c2c18433182a155ca7786ab2ab5053e5dd857500ae319c4c784a3095606545e0851d041e06441968bcb01ba2db40a7983d0f3a22d446692e8865b06440ca8bc1096e15d428e8c530de607748ea88d1119a0f3445c884911824cc4281854308ee2d340f187f90761048602b8c67192e04840ca8bc1177614744c7820f0426134c978883d0b122f1c99880e7096e0f341d691d522aa14d45e54325896e14742b986c083a75dc45e5908d177606545e08571081a2dfc0cd81dd178d06562508bbb032a016c2ba832d099e2e442608323064a2f2c29481d306664c445b68b5d2be62dfa192c0dd0a66367c5b6832516b9133e196821b099e2f2c29984f6899f12846e38b5d025e0cb42ba8057131e314c29486c711a222cc27884b52ec612bc5cf432d8aea1284378870b0dfe2db45e58c530a52234448881d31722371c5ae83290d8e1c820e9c32d0981065625081950b122ea402b84ab131d0656250883d211a015c4c780cd30321f8c1a181d3081a17c40ca84af232a1e54c0b8b9e89432f342508573177512865dd8bcd09c2133c02d87cf00ae263c29685531796314c29488d1119a233c25089111042241c1c88787095604bc3c581bd0f421e8c3d287551876027418c455382ae015c9298c6689432d741918057131e24f46528f7f11b22dfc43e9595248a2db45c8864109422f2a267c05b179a2eec29684cf172219042988bcb0a52568c07d834716b914b602b812089ef5cc4320834d0aa9138602b898f041e138419184c117220d341a18bcb16da553c5dd44e18426423402b8157030a14c409044d38ae6158c5e692f1178d133e2bd84c1897213045e0851d1775130625c84c1179614a45dd44c189721bfc5dd8527173e015c5af8c66897b1f7c36f8d8e89430cbc55f42dd85ba1c9a241c0ff1e4e647c8d3440fa48619c407f440da11a4fd20e9c217033642340e941bb8af63dfc04f81ba880b0cfc9b744038dde58b43779631195d0fee66892f717ed0dae09e8213280200040c3930b0463084c05b8a7700ae08c41b543df8a464eac975807e875709941b192671ecd0d8e13282db00090ce616b8235000a0b647e242d785ae42b4171814085af0b5ca3842b7899e03ea150c2d90755096e9ee941d01f5031620284632f81001e7b380071ebd009e0138833033a34742d9803305a217ec0df8687272a050c02692b90e0e0a641f882b705fe019405a922f1ece0014b29802d09de100a013c027018a17ecb33988a818b009c3f08773000203fc13482d10bf606fc343951b0f326454afb80c50ebe096c12880d10e325bfc79c80ad081a18dcc30844d29764964bd2425b9cde39c472d87190c6e09d415089cb09de4afc72b4027804e000475040c58bf648bc730825101a1009e00080ff04d207f416881bf0d0e0a7c13f80270baa36cc1799257002a0314128825b000a10342e496891eba3724355865084b70ce49628362818b39bc7308e5b1cba395c2e4863704ea0d4c08580c51196096c7358e65107e5e8c4288d091ccd009e0df8001053e03fc33c826905a217ec34383df0e32009c7378e611cb61dfc31b827505422f3c4e584ef0fca5cac2508e56804f1c642fd80ff0d0e094406887e52742316420791952c7a168c47688050076009c03343df8d0e39c47c68f671e7202b420680270c6e34144a043b384f228ea15fca711392027c5c941bf802e00dc07180c701065354a479267000206fcc1b90ef06be16cc31e824881eb60dc5fc40e3a1ea499c00090250766038c87785b70b66005c0b892670d1e067433c81bf01720004c1b90f5006e09f45fc96db0f9203d407f826926fa0afc6a082ce857f135c9b740f5a1de16d401b821301ea0e5c15f85d9077f066c4b240f5842600dc0b5805d0a3605c4347819d017211340d4800105a2025c1f880710a62007c9b7822109960414c0680cf0ac20efc326820f0b42467407a43bf81023f44c6a40e3837e499c000803701c50ece0df926700020e86c1b829e837f499c00090f5006e005c06485592a72030ca6f8375010606fc14c90ef0b66138407f91e907aa086c1cfc351298906fe93390f5037e00dc00b80c3010602242ac80c92a720dd422694df23ae499c00082d121ea05c434385e50d1e43bc14f835f0b6619e41248317056e229455480b5000a11d42b0839f305605ec1f88a49298a437c27983a1076644bc80f9652876714b445f88872f2d0e86895802d11790e7eb2b81fd2bfa146cb948b0d073e2d44871439f873e3aec86d906d090643621cfc2511d9a3b3c96583fa8713174c0018a3681775fdc05d43758cee10da03bc07715110dc6013837084c304ac1304145828a157216ec2dd11d50dbe21783a0827b000409e41138832044a1adc5eb0bfd0d6600188628637174c97242ad83ea0ab20f5c1f503d503660fd80d88633172432c4315856e0c6a187c4ef14d10bde2e884d285d312f49f442ad83d20d6a0f5c1e9098103660f580d8845b0adc18c4193894633920c1c43317f9036e9d386610aa5035e02b80d7029215845f3867701b61d8c3f08c0d087e43fc1cc976d0b820b54c4540db81b6) (ReplayFast.packedGroup 6 0x3e48318067049e092c8b98003221d07362e682791db6477c89081cd24650496056978482174b0c15440a38782028c0318ef72f621a9a075c4cb0a0e13bc07593cb08b203f627791532f6212ca075d6250a720b0473897e11f0e5ec47bb80aba5be0f2cb994027805a2074098800b001a04d40dd880f0ff602ac09584ef01d6132c2838027005a486407e810b04f244d488c97b12cfe4482085c4cb09e617347b78f871f160fdc2ee83d72f62223496f983e81fb1adc02d81252b1d03ae07e81bf02160aa2055c4ef09ba456c90c84ef004e137407591490562422c23180aa85631374277912704ea0ac4bac82c188de4f2a158c4732e8d03ae277812b2992009c26e84570156422c31a845709ba13bc016912704ea0c62055c4ef0256532426e80ab04fe15e482a80471c0a3772055c02d2bc65d6405580eb008e1f62140ceb1290e430212bc4dd09de00b4095814104ae5324a438eec84af00b426584f30a0e1f140338efb1dee3b8c2e497b10bba3b9c1eb888d1102113cbe441bb89d604d20a2c0a915aa195c28796791f2e259c1b840a9819a2cbc12b8b390ac6015c4bb820f2ee2034448c852911a224440a28b413082371c191834315ae02a45744145965e06ec50e82571672158c02b8977041e5dc40688919119e241c09086d90ee61d5c36197192c5e4a441d3837d09462b5c57b8b27068e051424885a884af015c0dd8a1d033610342c28dec83772cbc02b89771272081c12b8b350562034428f82c115ee15d448c88cf1042497c0dd828115ad0b0615880d1165e0b0456b86c7025e095c59a851f00ae25dc10381a90db215d448c957b07be2344582832911662ba42789843096a12dc1738b388583095c59a8b2f00ae25dc0d481c316824a7459c940d05825dca158c257166a2cbc28e977105622c12173c1a50ede156c49882c18b2a10ccbf742819682371c9888b0484af015c4bb8207165e15d412b8b4105022b5c18e82c101a21b6448c86c72af6234458289110fc6086cc2183b915d20c8ca9742c1863a0a0456b85330dfe0b0410d84f685832cbc2ba8b0507064b2a140c25716822cbc140852901a20d2c25e428184ae2d046e38b0505622cba12bc2e715ae0c7465288d910fa095c19183472ae22c1212bc05712ee0b9c18e8939040e3294467882103762bdc56b8b2f2b2a2ba412b84b52f760344aa7956b04360ee43d59763075d095eaca8ae9194a2334460884911a222cc597857500ae25dc103963316720694196821b2ee20d44068950d019e0b0436186f504ae0a243d184f1125a2b1c4bd802d018a0a02196cb2f0aea611c582431d965e055c02b85270a522c5419680d085cf2cbc0ab805705ce0344bdd84b5063a149c58a832da4a637da18ecca5116215f2173cb2f0d9204bc1c8857500ae25dc103984b12320ca44688ae910b21c2c17342c1819e543412b828905062b1a035d08d00d50ac69878abe84c72c7419b8cf4847f27e44e2833712e908d60c797f8842b015c10a82a9046a375c531817f204a08541f88dd714c6015c0bf95bb028609f449584af0c9908d69218dd6842b08d43f4821500ae298c6eb83f1006605ec8f48397045649642da8b53029108d602b93351c5908560df83f100ae375c531831d0a9e00bc061817b0a1628ac2ec839708ea06640cd9293054616e410a853e8463174403684c303a506b6be4888b101e06b4712800d1761058e2ef85dd209d042e01980470216347492185b705a20b041f88057054601c410d80b71bf6007c0b98163046a065c22e823106a2144c196823f0126098ca5d82cf05610cb602b82a31a3a16cc90c8e592989058e10d80470066058c12a905708f50c961378de685a73d5c13c90e68583011c053810b8216105402b82a32662490c90c804702ea01c40bd8dc705820b4c1ea828d1bee12ec70281b903390b4e68e85b70b6a00cc02b816b082a07d49ec81a3260e0cb4a6f82d2858305ec02382c085a734142c784751b1638ca085c0470066050c92180790092015c0ba817b07aa0a8c0ce83b90f561eb449582ad0529009e013803300f2013c8a38049243245cc0a190630216015c0ba817f02f608d4887824d24860b441928d1d054656442db827f07ee5a241698894864b1a1c013814320c648648b9810b02fe443c1268175046a015c0198079009e451c0df83f7005a5f047c6832512dd0cb61028f6b10810c960518ab282174864013814320c6011c08540278066089c90c9173004e0004887832d20c609340ba8324865b009c89d82f1028248648b9805702e23e34026857902ea13ec84b80ad22d6454c25f8e5085a713cc2189160821745cc12d874d221e093406840278066469c023910f046a00cc1f89591004e0504169810b2d124b648b097d909661054298817b228e08ac2d985b50b6e518c218915326421c1c84b8d3720c5009eac89173008e443c11a83f124860b44b44913b22c206e419297d9049a4b5c83181ad2616009c0cb9512864b096c3a680d085b302d4694832683a71ce479085e2837314c426541958d2e1cfc972414f8d420b643bf835682432eec02b898f032a2f04107851d192e04845e6958b119a2364460887d029e016c0dc8b7f0f3e4c045e38b910b0a074a0dcc14f00b62eec02b898f041e06545e0851d02422f34ac588cd1182234445c8c67192e))) (q (ReplayFast.packedGroup 6 0x270cbdc84d9028a26220efc0210e72146c35d85fb0ac208c42e580171d42278c53c81de839b1ce40e986170247527c08b40218042074c01085e30bd21ce459e93d10ba257342098057039900860bb84130e72146c35d86950d2e185c30081230ac2005c19185fb0042278c03481dfa9965ba44e140218d2a005c9988493091a10fc0f681fb0b1a416414f802108f9048e34a86170d2e18042e8812327a60be20e6c9e103934cc4153848d098a110a087c10f00f6044607f97b90289043e0fe8739167a0cec0fe873904624b442e892e51d1e18ac1f8835b1d7a2aec764811104fe043c34e80cc821f397c34f8d470206307c75f810f1d39070e2d78cd10fc2174408b82f715c217f416a84752662391a0ddc5eb002e0a7c344835e827704ec84141afafca4d7a0cbc38d024101fe03f818d194506568468200831b015cc1040b982ae494a03fc05713ee12ac082807f153606ec03f8a9b017230740c6908d00ae27dc2578ccd09765dc46968121095604141078d2f032e161469387570b360e3c61581950a4631e46908d7f08e65d9205cd08d00ae27dc2578ccd0956041425d821b2dba0d1c3d680b927522df403a93c4832f34bc0c6807f1536423402b89f7095e3334bb88d2d024212ac082857118f20df40ca8c1d068e02e40eb41959a5e1d6402b89f7041e365c1728c2b18a2146c0cb418d80fe2a6c846805713ee12ac0828561037634bc2b38d270336602a03fc07f0af615a469781af1a4d01fe090818d2ee234b40e4807e831b0e4c1c681c31a5d01fe02b89f7013e561463c84ab020a12ec1038d9d251a077c0c68d270ede06542198d210abe1bcc03f85232695072641088cf103e230402b89f7040e12ac25784bb020a3334bb88d2d2d9601fc28d8d2107b24efc0ca9765096a47dc69341c39b8e30720cac05713ee12ec257819483775edc0e19266835f015c4fb84ab020a015c0d78433097506be2c194ef0ec6015c4fb84af09463334685867d182a145caad40b980ae02e40609413160601c4110865d0975065633e8ccc828b42349594131a11a06ba091c73d07f9036e06d801707cd046e3b982de822f1a5c2d8408b81160c2408d8064821707d40f4811702460672082c0eb00ae18c2075c0eb192a015c08280eb192a086c41e87e900de0ee2082c2991c6503ae075805704c60ea42008105026212e2082c057080204140758cf513ba083413194a710ee22e41d4859d0fe633c4109819b053e5c0499880e719de0f3454c8204820b015c1d482a9020a31240758cf500ae27741068263294e21dc48884010752042c098c367024b5c0414f410b8cee6234adf410581d633d402b89dd041a098ca53887712221f5c2588cf3020a14c467784010de619dc162988a820b015c20087e119ea277410694a710ee2444b5b836719de12e46cd85610d7653443c840eb8752015c07580fd80ae100207cd08d178503aec5082a881b301c403a82fe815b4234b4c40a3851a37fc02a4069868e00841134051848601441814021808e0a641a180110486005403787e9068e0d343438057037e0e24114894923524fe42db82cb00d2028c01080ab824a02b47b340218dde005411485b705964fe48d489490022090c01080ab040664c405980d9327a182484940d984e60d4ca838f14816741a41398f44815707bcafb84cd0289028e11485b527f246a44a4838901560d8c05180d12b521b1caeb852f161e2bd4133825920c9028e4a491a906c64fe4101993105c63f1a034c015045216dc16593f90712004412180a3015601a41b195f7099a02cc0689467177902ce3638b9b15722da4304902c8157050413283ab22760c848408c011db5028e3778aab16ae02cc3d886091d2901be02387e9068e08a4113800324c2004479983e080bf1a144eb400d80be207409a84ef005a52dc00688330281019e298814280bf207409a84ef005a52dc00681410262041400584dd09ca06ec403806700be42f4758806f01460a0486082511292426a051c2310ba21ce42f692f70d0e0fc4861925508c622140ca86950b62484c1fe862f09d901be75890290852430486185cd1a7243d47a0405f900e00b440e94b7037604d427284dd0262002c082800d09de050403383db0baa5fac2a594750d56017c28482ed0ca21aac2ea92f51b7e37242c185870391019e01690c71d6642fc355947500de42cc1fc806711c6427c8fd824b1baa40ac98490cc804f0bbca57400d801a17541798228801b00b440e81310016003409a84e509de201c095802704c24f9cbd89625229a14e40518033234e5f647b984572e6647144409404814704ac27284ef005a3bcc0fe835914963dcc4fe81e720b5009e016881d0262002c006813509ba13bc0dd94b7101e201c0958027014602acbac80eb01b2292c001946681d713742778eed005a101c03340d9a1fa3bb41258f970af2422c893827308ca4f2a055c4dd09de3bb409590f524ce095ca64800104a243f2051c027005a2074098800b001a04d40dd880f100e1adc26580d90a0e028cb1284ef21ea499c00080eb025602aa075c12b1dee45047018dd5221102ae0df92670a9a0f3c08540a3ac4a14e4265850709de028c73897e11f0e5ec47bb80ab1f19028e26585072c4a14e4277802d01d6028c07c84272f6203f413c913481f304942bc81cd1dfa) (q (ReplayFast.packedGroup 6 0xa7c49581b6836b005c0258fff0cee01e4130849330d606d2130c01700963ffc07383a0836b03d4025872304c203ec0b580171ffe60dc6b481b484c3012c109908d01ea60dc13094010fed0986025801701ea60dc00d8079095e33fc8d141238a62423403882608097012c07a8079306e0b440d4908d055a048c226827d053e24ac15a8e59002e0ac432682bb89460e54080c101065e0cdc61c42b580ea01c49ec828907aa07fa158c04b07e20ac40404123855a012c03a801700e24f64109908d07e203d4c1b82d1035207fc0b5841507aa11f414f8d83051229e4838812305634b74006888b2f910ab6025841903fd048e00b812329025b320ffd08d06d503d63f28017243203d203cd837009a0a7c146807902d600cc1104079809a60dc14f81ff261501260ba817b028600cc02580171066490c03c83970092426400b82ad06be1fa492c8ffe855b0ab40ce404b9d42486402582412486409400d4297985e08c2025c1bf1eaa00cc90c82b1052e01e4188804b150209f478c8cc904610a5e00b829702910ac600b870882df45d40824031806205ba153d25902910a5e33b85c68483005c1f882408503000c2e986190bda4c2406e862884e711e40824271a7fe13d2120c709042908b6277881a83bb376c23f810482b30e1c09040e580ae2f9a06dc759090d01b600d80cc805f039c72c81eb1bfd006e191806d002e006c4df8c8f188e289413e8ae518b60a7c511802f322632443ac962f191501b62e983fa805f5bf4559401d8cee3b7c24980e500d9006e623832300ae28941388273005e4bb4255867719720074008801b2f3a03949578cd526760f3466d84ff199d007602b92ed0cee036c00a801d0a1604fc0ac82b9048238048fd861e81b7015c976867706ea051c06d81dd092614dc53b41dda7120fb42f9892a81b708b4637957502aa5584385818317fa336c2138ccf099a158c28a85470a3623044669314805f015c1398c47144a09c40aa866706460cdc70780db045a07748fd95612f3a0ae41ba814717fa109c0c18b1315e20a04017847f0ac2151c463887d2e2a2aca140c057028a061c50a96d70cbe14ea0eecb1103ba61b49c480fe83bb08b4578981308662c4c0ee8b0e845b05545729595045a192413e427380be0cdc1d7427192de0cdc4eb426fa11a56ca136d67901e6143a12cc2590485098eb9e948084c329dc2d242598c163ffa12bc0770b49092e59284a312e9090e71f8cc680a34cc4028423f84260f4c23042318a5614dc07d422f843a0994183421d87d60012102c2050cae19e414c96db311605fc143828d083e17dc9168663000205fcb3c83f11b1619e4343853106ca2ffc06f848108be0014c9784852eb2118c0799352840b19e414c817f2e92622c13e966b051a05f41e49195239607d4b2b9110836306c47b9420381ae4b2a100c279016507d6193819901bd07be2f792331cbd07b6a4c819c83cf180c30380d083bf0b44a7641d385fa1ba20d5c4ef035501f616d807c839b08bc24341c9a3b2070e90c80032ee20c6c2e990f52932469c0ce93d1167a5a9431280150bd2070c0e482a3043a4e1cb1b87a90cb5072615d8295059e07b4c19862c8387174cbb89219000607f48d3801307a24f44a4c90f504da09bc02582971afe534c9a38c6713c2256468d8f1f072612eca3292ce83130a2c1ae412396de0224b664117885e11e2089c0030042218a080cc4d06563282070c9b514b5008602b80210e72174409181c30826044c6e4804b1e32038423a85890b061564bf540e18246070c01080570e7217440898dc90826012c78c80870d56191495881010bd20382089c1c30826048c0108113046211d423f804b26b1044e0e18617022616fc08b41138386185c091811300ae008439c85d102024bd4958908508ea0ba437282f90b1209a496381c901fd04a60948df28247070c209805700421ce42e881890462178c0e985e908ea11fc04481228313008496887390d2a09c434b84950386008402b8617022e5d5c3b08647087a044c0e680ff0e0e0be41cc857f19265aac0ef8531093a371c378877305a2104c2e881890c5e0fc4226851b0d7617ec2b0847303de043c7aa81e7175d07be0f7823f0b3e37e4002810d078907be0f792cd259615bc15f41ef8ade2e020f3c081004a485c68841dfa1e204fc0d341cd8e721a5434b84950c2e045c17c839904e2044c0bb81c982fa472c2bf41c380421ce415a85e708ea11fc044811300421ce42e8862b1c9628dc03481c3053d048e07096d906790386ae693d105460aa499884c5089500860108dcf0e723c840708021029103860108dcf0b7a1ce46688ae10ba218ac90582d5088501b65808e008043104c0708123004207242ca858d0f1a1e3c2a4867b0682180412e867700d9072607081c90e72527c79081170461072620980e102464cc414f981900de08c2091c1230043008487a8f748247072409184448393038411880570042106439c80c91292120cb66829914f1048e07082310c2e1ce42c3812281c303840e9861701c21ce409140e181c25b649f640e180ae038402b8413054e4cc44f0402180ae077c0e68021083207240708299090503863f184130bc62784bad80e10a41072601081cd08261ce42e886bb03ce178cae693d1167a27842f481c883cf106428d85cb01fe) (ReplayFast.packedGroup 6 0x2c128804080fb2b9c082404980fa48640bf8049058e015c384933480fb490c02b8001014e0aa40009219014e015c03e8709048209f400d829680fb48640008057204a0aa2020c04101de044c0f691d880833b640778eaf0082252407691a91db6398403e800480833b6423180ef1d5e01046ad93fb000a378476d404183fa3aec76c84632cae002c0778eaf05a2010492b84fd1db653e42db86a10af214f474f84e909b63b547688a2f298650c47308ecf1d9a09dc1a440419db2118cb2b800b0b8a03bc0028c3f033a5f243478881110a398402b91bb242602c474f82691d22183402040ef853a03cc0058ed9021203bcb2b8c3f24aa221490992671cc218fc74f857903d63a449fc8041051209341e48eba81df042407981070d5a1754b06800b1db21a44212846300ce499c13e92f501de1604ba486e6820f03ccb068ed30212002c76c8691000a3b6c38b84e7020e109461f8463180a00b417080670bae3a4475d94f706160912084c0f31db20b441798edb00023aec0058719020f002c34880052cae30fc23196530b563012079c11321ea3b6c00284ef020e03cc7308ed908c63b6c8f188811152174c115800306b2004400981092b820434097827f02063a7c8048ed91db6118c8f1888111520d642e9822b00220424ae08e61025e09fc0818e9f024e3c64aa2849f1da104be00185d304520a7c24181c2824f0d6400185cb2662072414f410d946e392cbb8903f053e0ef4bd541098bd6104ca1583ed046e3b42083ced908c643d413940f39db23b5423390f501df11fc34f40d780ae30f2064c463063103169a185ee817f09fc41e409d80d23a8204cc24b1a1a62442ed8e20812f01a41a7409582aa005c0a2407788ea4dcc23f4067812a019c03f807700ae031464689cf012e337c3ef808b14fa2b9c28d851d19a6055c30983e31b1e41240d7409780ee0314646909d10ea241c43d88711046235402b8095139e2f9c4ea807f09561f74033857324de146c28e8cd32e620f9412b8a7d012e0264605812f0d921e1c0de95150c66027c04e894080ef0254033807f00ae02fc01e908d011631b466f8573018a32341b989cf2596146c28e807708ba0f4c66940c5aee2025205fc0952ee201fc53e857500ae27541078c8d0fba2f9c4e780972596464c28d851d10f6334c438809918160cc4054409980ce0254bdd8d5d096a12f448e8cdf03ca58cc66c4097991a056453e4095812a01fc66e809714fa14a404c80c51816371c66f86c3118631b438f80be818b337404c83350151026603380993082337a04cccdd00fe1b0c04b8a7d0a52082c72495a31186553c3788c0b18da2b94622409799ba019c03f8057211a084c4ea9647041e14a42518cc301320314c0c809719be553c62240c580fe1bb42b9856301ae337c9788cd88133337404c80bf988a0cbc054409980ce42341099647012f019c109908d02aa06140a18cfe80cf019c1a38095831a3232033c06714fa302c191807f00ae275410780cd2ee20d0c66e8c450d8e14a4aa786f519be1c843f1891523e62354b5a8cd880cf302c0cb8c0b00fe04bc8d4800480c709d415040418d220312016c6911881009602b8962801744dc01290e300ae1734231802d00823d8c031868704fa0904be988852426487483e87d90af22a0414c88332486006c13d913900e211e427d800a80c7118c01680411ec6173402b80630e12050c88a8215208e5f4c440888d1c4e12044e7406388c600b40208f630066009402b83f100c6106c027883d04fe040c83e8289055220cc10d913904aa0594005404180ae05c40204063805a118c0ba8041801620cc89c402d804a438cb2b802d20fa15e476b84630b9a411c3068b72805b17342318ed7085a222c4078057118a3d8c0b8800b0d1e44e2012c057000244dc0128f6302e2118c0059533227100968d48025129244e2012d13708d2002e002802d004a449427786bb00160b5c0da80988017595c76b91e31116207427785cf00ae385402090e3146a002c0848107026a202c69c81a9040e03bc7b180c91e9e55f417540419dae13bc02b8041000203cc4d1402d80c600140339131004a4494170832323c6221490986bb005a44dc3be809521be0c3a04ad1310d76015cc62877d0f3216b4c4b86871a3a0a8c2d99453266227c2033c0051bc242b419184ef00ae009404b91251ec60254b1281050996161403395e70b3102560028de1215a049c35b832309de1aec016912b21be48f404a4097804a449489b846f1bc242b4277809701330174095847f017e18ea02ec1052f6211e2012c0251dae44dc231805d00c7011c871405d821a28d2012c05d09be043401280412cae19ac871402588ca0092020c05d1ec6595c3db8a6b215900960868a3521c6478c440888b100e2074012805d09be1aeca9e813305ae292c823821f00821fb404c965700c5026604c8f63036b1aec17082d714d6438a091c53501e9005e00b924281eb188483f407999da128c4f2404b8ada2ecc5d78471294e21ec46a988e802f012c07a9837002e06d4038807502464f6403c81ff0a36106420a83d5282a5b6c13e937f053e0ad420287e11b064df43fb84710ada2ecc5d7821113021b0cb148b6b295101e60da8075042642340258079306e005c152867704c64cb41308419082e02dc957426184fa)))) (q (q (ReplayFast.packedGroup 6 0x3b1408786ab01aa0f1c440888d238a02fc27985071d7a1ffc2bc8e8e817f131ca31853906c23afa031ce5f00563a7413b863700c63b2c08780c91d8d018e74e8a21017e018c04040bf9cbe3a7431b8277144213bc8f1910711021a1c8dd80bf23d9018e14e8ead00c60102069ca211cbe01ee01585cd0af23a7413b8637243a034c4a088f103520fc48dd91ed04fe555c9f0807b0b85037606e80492e69037638180dd0a6e029a11fc25f047e090a12bc08d0a31090e12f84af190d08fec2b8007062103e684681d101b203e2116c66505090876ac080fe828f051c1224205a23a12e445b41f98276573c10281f905650816bb8813b27be1d843af875d019907e62d7988a82770acc36b86dd25ea04ecc4541f58faa0f7a0ebc40f1079071e16d822c81b70dfc06d40bbaeea02ea0d5c049071103c600380f083374234c5a410f8006043a0c5c6bb06c5061e846958e82f31f8c8f941198b9e0462069c27701a505760e382ec82af09e40d540e3a11a2c0a045c0d115be095caf58b0880c3055c03087e504264234045833b24320afcac782a7033647fa045c0610696055c045856100d20c8c071814906ae0b0c1218585070a0a8c0208757277a1b24203834081c71f94846985f0cee4964249874524f208fa030c001009f055c2b0908d00d20c8c109815d0b12161402780e3265a4164030836d08062fbc25782e708a249ec16140618ac20c8c93d806081c716142c4856108e6604c12c806186ae0dc416182a31ea2090a027c15d01c6025c0ab815d0b121ba484682132b1e4ea482c81570b12423403481f50b0a15841918179043a013c28d817f247e0b040308e42809f05548469279009e5ffc0c34179899a16dc114406180c201020aec06926c605740bc418784263b0c28883ed0b7a062a0bcd08d20b2563c0a481571de24234ac781490cee055c668988b29b905be133965682bb05240ab806930ba12120abd08d037e075a0a3c4b1024104966aa82c682071e241f4810481d74a8c0fc98ea81cf0eec29540cb864e2e82028d19500a101ae091806a816b1054998407381be0012037c33f012900d60658080805f001c1708f1f2ec5001e01a802f000e055c298812526ea5c240349908805f19dc04e988b053e360c2098358800f00d4c50867707ba01bc003807304fa5b6c799802f1c025d54bad80ff1bca5064109845f030e4b141f8829f049209fc9d8836905b206e400580050ab605748709133224641ec05885c5020613745658d5e805f000405a80731e660a7c07383c902fa0c8c33b869900de001c01a98a107e253b41a781f52b2200bc00281bf044e08a4a5880150b6e4aa410280eb25de11fc0d485610582357c6fc402f805e253205ac07300de001c212407380de001c0018035028d001e01a8047000e105cc84927a800f19dc023801700e601d401a83f12db63ccc14f827f1b06124420a8db3044e06740a880b52526001c896810320f10546a6382bd20e501be33b83dd063201d40b7843702a205e4037835530ba08821aac677063201cc977816e82f319dc00b807325dd05be18c98a10cee183c0b78367002e4d420b7c3190cee183c03a803507ba01bc0bc8169081261741aa82211ed616446ed816e8633146c1ac8424828f172c0c34073ae7a483201ac38d0fc2423401a885d25dd00d6c50838d0fc21fa401a908d0cee051cc7a8072828f42342ca4073a4ae19dc1ee838d0fc242346ed8233063262843f480350f562d7c240814700e50c6684687f2828f423452280e1027e3874a068105203643c4a8e84d080e7376c34383f11ec244d489986972b2200ac1e386a92656002c441809f21c20c648d7871900e500d68468035028e4bbc3f985950dd2376c6088a4522690e3633b94990d31015e02b86f106790e0e23c841116a50266252838080af015c04c407980ae01e2025c05700950e0602b861084b3015c12c424380ae090a125c0570495017e02b805e81c3015c070437580ae3d3a045c05701150dce02b8bae86e3015c976436b80ae1a2a1afc0570c710d7602b865486b7015c22a435780ae0e021a9c0571a190d2602b858a8683015c55b433b80ae1762050c0570141072e02b81ca8667015c39b42c380ae0b0a198c05714f10cb602b94ca8657015c1af432980ae1262193c0570bf10c8602b9464863b015c609431180ae271a187c057148d0c2602b89f4860f015c94f430380ae210a17fc057133d0be602b8bb485df015c6ec42eb80ae1932174c0571c1d0b9e02b896a85cb015c4f142e180ae25ca16fc0572a710b5e02b989085ab015c89442cf80ae2e3a162c05709750b0602b8e20857f015c8f442b580ae5d3a158c0571bed0ab602b98708553015ca6f42a380ae27aa150c0571c590a5e02b9346818f015c06340c380ae030a074c05701d109ee02b893684e7015c4d1426980ae2662131c0571359098602b89a484af015c4b6425580ae262a128c0571325091602b897c8483015c4c8423780ae25fa108c0571371081e02b89ba83db015c4de41e580ae26520e1c05713b106d602b8984835f015c4fd419780ae26da0c6c05713e5061602b89a882e3015c4c6415980ae26ca0a1c057141104d602b895e8267015c4a8412f80ae2582093c0571409043602b8a068213015c4ae410780ae2802079c057134d03be19380408163) (q (ReplayFast.packedGroup 6 0x189a022c02d003603fc8ca829b053215e400481bf1d4e01b47aa401b808a008c027806f005a33fc00d805d0842555cbbf8a2308bd01760168009004601bc118870b000a06fc9ed83ff0179013e00d802d0012001411891fb2ac21c2c3c1927d0306589200dc009003602743f09259015d006e0168095013a0174016804f30da002410a801a80bb013c01680091c5d013e022802d2ac2001402784212efe125a027c1bf2da64eda022c005037e11fa016c001004700240d5809d0046089c00a82290b6e16d49fd959100ca0114b6d827d009200b400481bf0d0e3c6c14f804f06f209fc07783030c5a002cb2b805d175605f478e904b20861c5c0654023a7f656440328d5b008a5b6c024802d060206fc52585790ce20d9413f829901be01cc0209657325e0144002844d037e10b40e3888b1ece02ac01140519e764a0c8324045adb6012400481bf01fe15e49fd81d700ca0a64236965700363d54022402d8012025c024947d01fd0026bb893ad0d2a0d6490c874501fe185430d903f0ece1cb46bb87450b5e06fc90c8009000a00b43b8926900325ee443c402d8e5a1f9400281bf022d002608a86770fca001492c81bf08f210d4b9683a300123cb494987450a2206ea004c1bf0fca001492c92190c36185433b802d0b5e40fc0b0876708f203fc21a800900a21dc434090c4805b1f9400292590226186cc60842b086a03c2002c08d000a146c048802d008e035c3f4829f084a12440a44061873209c40fc971c800b00b40df8f75011a00143f280c8800b02340348091064606fc002832d0ac20184137937f0fc20c22030c08d00d208fc191807c800b02341918069047e001400382e500c214c410694a710ea241c43b8911037e037403c819501aa08ca03ec07d046501860028007032602340348005000e018403c87e1013103763f080d7811a0326034809880c30234034823f064658a43618104800b00140468069047e0c8c03080c9046503561c581cd0209001600291a90119001606a80d7011a01a411f8233070e001206bc08d00d208fc19196d1211a023403081bf03a203e4137853109aa04144a48d8a81ab0234034829f005a12441674099a6fe0246001808d9d42026400b8989037e00b404885a7047e0234003812306620b94a53887b11aa314c07e4099811a07f400381230662023407f80070a624c6407e841f2f720084a4c81451faa1a5cc944091805a06fc7ba408d805a02345fe8148811b012407f402d811a001c0168381013212ac0da408d805a0a9203dc25720e501160df868720da3d24872992303b500b606a802d088a35ac03d8013003202340488db30456469c2d9827d008a012427d83d5298a49f407e8549027101160009025037e03fc1238299008901ee0168d6b0002111406a84470b7616d43b5822b09fa1864008813d049201ec010819d062e0cf203dc5bb0b6a08ac00880010c32091c14c81bf204a01161988f54805b03540df80070cee012401680011292000c92c974931161fa40308a0b0156595c604402d800e012433b80d503fa03fc02880dd01ae09f4b6d974931160a7c26b9331047a0fb4c3c954b23f649b414e810f023201ec022859101c200b208cd33130f22e249628c5c821f4cc402883150452089c2da80132581035e06981aa81ab474c88292932f5253a4003848b034a0a6402480d5050e03fa06ac007009219dc0008003311601841e48eef06b5034e2f691a70ba6004c28640c9957a080a062c35304960d2416b82ad0bb61bccc1c8d248117034404585292595030e8ca80fe80c7018c20f40af86e202bc17440bf81c6030a057c3370585024e04680e880f701840a240638a624c6202ec30b03420caa016c0410016438489a80051246448a015cec9005600b4765402b818a397c121805d1d8a13a4015402da4ae00b2015c0c51cbe00ac02e8ec52942222c407846b008202fc0d984af015d017601685f500c63afc31a845700ba397c06488ff1d962214909819f0081018e016805d01ae03247658e5f11fe221c47e829d01a63ab202ec05d1bd21a3c03d405d818a28840498ecb1cbe018c47f805d110e3ab447e80d3829e0102062c5f50059018e049811901263b2c27180fb005a173472f80631d7e18d4b3f8ebd0d46417ca188ec701aa3ab434d86910446031406990fa8127052c016407b9cbe28846f4810f1d8e1a4403d825880c7018c01685790072018c92b8de9023a024c0ab40bf80c615e401680390b9a28840f788852426018c72f92571d96067c31a8ebf012602fc6f484e9023a3b140abc01f19d2057c33f40bf8b9a28840f788852426397c01692571d9609e444388fd04a602061688d5a805b00b40408463043d02062bc8062805b02042e680ff02ae3b2c0878ec7005a397c51080bf019a01049fd83b304f20b44b8782390359055e020808102ae097c72f421f843e097e87a802c843f02043478ecb09de478c443888511fa484c02082e304a609d42bc8e9c82333b2c27784e909c602047628a2f01f500b601685f501021a3c2778eca805b3a3c76385df01fe087c2e680d508c61a4401683c3110e17d493388fd01024a9c347812105a23b2c08c864b0d79096607f8e5f0242090e13c80408193018c0878ec70af203fc348807e817f04ac0318e5f0056173451084ef09ba13ac0e08ecb1d82) (ReplayFast.packedGroup 6 0x11345189180808f182404a40338c0a164a018c83300ea4864023804d00ee00c451880eb014202d41994031808e013403a9219002e006c019822b0b6e490c12d80711bf6086c6e38173016e00c4a04845d06a2144c03f83730ca6030a03ac075009a011c90c874d01a202d600b801b2432011c026807102e600c40e081b1049a4ce2018d243008e086c05b8dfb00660594148803120ad01de02681ff248501d6026804724321d3406b404d80ee006c20a93311a3a16d405a80c108f2013423f85b7106605d40bf84190a62518c03a404d80660134146994307a90306019816b248620cc00b801b01820134985828d02f61c7c1ea8221074a068c08581a68183490c03b883302ea105400d933102fe10640ce81b900eb381403a407780ee01ca05ac07b00ef02d400d4007802e1f8c0bc8007061a22bcae7841d08b60f7400980890261001e00b8179042e001c92d92bb01ce5edc060908d00ee2a5c9e240e7a7a64aec0bc87e3042e512c1b781d4818701fc25881ae80d3030c03440e5800251f2033c0e10ca6019a070c0670962070a04ac1e701510186248801a800f001c6e38016800f044c030813b27fe160c3c78007012a09c424493cd1c3d025600d878f00c2160c00391c10f1a04ec9ff84250bc2025434183993086057204ac44b00320f82003d1c100c208542c484730f1a1e3c20f806702764ffc2ea86eb03b21ab4355966b03e2039c0038f2524762dd402d837716ad018608980e1027603949ff878f01d2111c03091c120420252074c44100f5039636d86e301c2152417e82f3012a01ec2a2843f0b020bdc12e85f3083e00cc09440e181c216343c780011b5a005a070c13b27fe36ec8ee81870b190016002814681bf00140924067800a019a06ec0050391017e002805e80ff001403f40a9800a02a206cc0050241035e00281ca81ab001418d40cd800a14b2065c0052d5103260028218818b00148bc40c3800a0c8205ec0050eb502be002831c815b0014187409d800a254a04cc00518ed025e0028306812b00140724093800a0bfa048c00505f102360028d3c81170014149407d800a0b5203dc0050cd901e600283f280eb00141624073800a0ac2037c005054101b600282c680d3001414b4065800a0842031c00514bd01760028c7e80af001463e4053800a0612027c0050269012e0028c22808b00140934035800a0432017c005186100b60028c2c805300145524027800a2a8a011c00518e500860028c82803b0014613401b800a20f200bc00501990026a6987e306860b22003c1f90baa001c17992fa800f49dc3754005803600143f0809d26fd001600b80690012005c14c8483000a002400d80170fd21a643398007037e00740f481f30705007600b8005001206fc23c801b0fd21a6433a8299000e086c038809307aa0e7a00bc005037e002423f8479002e163c2a8843b2da6007400d827d000e5d8c0118535004e0c8c010802f07aa0a3419440278012008c29a8017000a06fc23f96d3003609f4bb184790b1e154421d8989000e009c01783d506520a247aa804a804f002401185350a36005c00281bf08fe5b4c00d827d2ec611e42c7855108760074003817f079205dc20f805301d20a341f78f2128ce0d2406282ad06e6487ca3c4023802e00140df800908fe5b4c00d827d2ec600740038425083653140388aef0b66108c01081370012001c07d892f0319008600d827d064624ac010401d8046007400281bf001211fc23c801b04fa005c00396d30b1e092c013843b005210949f3807500e24cac5808525056d00a600b8005037e002423f96d3003609f4011801d2ec611e42c78551000e092c06883f1089a1a1c016802f02ea05ec20a82fb07aa195c2878fd1006a024c38c8029051a058c95e402f80360024003821c805b008c00e80270012001c002824b002e06fc23f96d3064605fc0bb826d05dd009e0028009037e11e400b847f0b1e10ec21c801b04fa00bc2534023800a06fc004847f08f2006c00b80070b1e154401197170cea009c07a8425298a056c03d40278a6a0022011c009000e00141258017037e11fc2c796d30d76006c13e8f212ec65314016802702aa008a016c6e91e42001400481bf08f2005c23f858f0876001c12586bb003609f4a6280270046636c19f831f05724c64839841e804f1ba400281bf001211e400d96db04fa2b94bba802702a2030c20f4023800a06fc23f8561002e243c04580d1002e114c57689430a52230a010c009000e0bac2518100803b002400d827d07e9006e00180090c4217ec00b8005000e06fc23c847f013a0d6428d94990a62008400d80230b06152400e4023813a0d6428d8009000a5264298802100361a5434b81bf08fe158431085fb002e001c2c7849d29a23f4402b401b8d2a1a5c00281bf001211fc23c86170c3a005c00d802328fe163a011c767087243aa00ecfd10189006e0048621000e0aec17540178036000c00b401b800a002400b81bf08f2001c23f85852a8a006c00e8425083e01a410980ad02da1044be78053065500760df800900ea01c4098401b800a002400b81bf08f2001c00d804d042603640b48411051a03a200dc009000e018c21240178012005c00d841f012a030a00dc017022100261408049003600b407f919500460024002829b0532007402287f727c2))) (q (ReplayFast.packedGroup 6 0x14d4c2081d2801f086c1dc87a9000e14d4c2086e9009a2952005c05901610026a8697752ee60624bd44007800e371c9fd8531000e007429a8009001e006a004cdc7000a00dc0bb95cf0042002407691d931be002c055818b00320d7c02886050935006e0038dc71ab6001c6e398df23b2086c3f18011009a38040c0815300360a543da83e0803b001c00e853100fe00866e380050fc66104ae795f702ee002424e822e803b371c9fd400f808e006a003c531006e013428d8535011a001c0078029006a01fc010809f06f608d2007c04d0a6214d4003808d07e2146c01184b104f6050c08381ed035e314c379837b031e2344bfc956f260622e4488809b014a0014095812d25865cd40a681590a0a010400e800e804700dc0124007806e146c003802300fa12c42b98133025e04241cd875906fa1b0c379868c8047194c1c9820b09620c1442d81970d86081a003c07f0ae6009c65288cf120e001c02280db00c9001e65288cf1042082c1c9809f09564a340de935d0132008c02e812b00ae10ccb9a8007005d009e0318027009e1d641be962e804b00c401240598022388c135405585a6443a01bc003006e015402683470335015601b8005042e4fec1148d5b0b6a16dc035905904120b3402a80aa806f00dc00d40038006006a023c0112e0900de01b801100b20d743da87ad05be000c023849121ea01241f0405981da0124008801724ce01e46d687ad10bd011e07680370092022405f4003802e000c02f870f0356011c030806700b2002e005800101da25248d480051e6a536a033c05f00060184024870f035603b4038406180be1c3c0d580610006004472c806e8007022c00b8075000600440368e5909224a4c6e393fc8007019c00180e080eb004403a8e5900d901d602f870f002e06ac030c0a700b301d41918059002e6104030405980ea0c8c024805f0e1e0214045801100b209e40418b46808f1c3c0234085801602c404a4083806e021c05f4075802e0124144807507920d1c0bb808f03d6001400b93fb0d4a05bc03380e1071e64ba03ac01700926104041806100f201d2041c01730820124030926700eb4a9403a4079851643bc043805312e200442da8225064901d6024965680e339b4b06827908166372009c2dd0025017e01e805f095a12bc022406b80a635fa001c0490005017e02f81f901c2019c00d806d01164cc4024800300c217ac06540038022000c0008005071e64aa030c04900ce022c02cc0111d2e319202ac18b00320804028d0af04ee419200cc18b1e760b8c78140118032004423c801117fa01ea00cc017043643bc2d9801b002e00dc2fa80110032028c0e282a8803311d40638a31010a602a008c011002e006c147828d0032022423985f5006e43bc1ba80610b6a085c02c83be8033006c0248de500a201543d5862301aa0064035829d276101ae024809080a3006c13f80491bca252452591a9000202ac002818b00a20b8c05982791e0501460208051215d015694d80168077044c06e4019a32a107c06f4013833a0012008c0131292006400b801327f617546d982f30022371c790949f3216092200cc0170c46004c92b80788027006c147801306b2034c06a40138026089c00080172536005c0098227000201d46f28f55015608ac2da85b300d6564400d828d0f560edc00c823b023e4ec200cc0170fc6188c1db8075009237948ca824900aa5ed401d80191b761124a868071046631d40589739008101c60388f830e322982009c01b051a005c0248de50022004c01c8083076e0244a3e8249033a16ec960850081235cd400b40838072005c03cc0492e6a086c07283b880ef02840648f8480eb022401b80c680d701240cd8017042e006c14780ed076a039418991a906de073a030d3f506e9014e877803724ce16cc38f805305be0abc15a82a904920da404187b5052a006a029d26701da1c7c87785b3006e012410b81991b5a01543d6801b14e6038a025c347000900c62588028805b0e44005401d8dea0cbc30287d2800f234445c86f7079a123c24680cf0f6a0e72002c017003601e40028053041e0274018933109225c0400e83cd00965dc437780c500c200b40039841015a0c8c1a1856903ea07dc0db406180a6083c8ed84b700fd00f6bb8801680634dec049402b809207f2006c031005500162588273000a1bbc00681f904c5003600680f3013a0014377809300f210cc01e925303f64dda01ec093001a03cc03c8433007a5dcc134403d801a03cc049807926f615cc0f281e10489003604e80050dde14e42b580790172098428e929d015a01ac01e8323069a0d141024005813a12c403b8061000a001c1314005800a01dc25882730e1e423408d400580c2109c03b81a9096201d40798273012e024c38780052f6e1ba4131959f012204ac48f9255001a222a048c7570ac61e1426e892510e21502002c06100ee12c4139807501e6158c04e80930e1e11cc00280070dd2098c32998d680c3018403c4077896209cc03a80f30ac614a40488079012e02740568c530416234446688b91092230403b842709220794334976504c21bcc25b91d50a060f340f1848d045a51ec14140778322158c03c809d24e2150c13084b507b2605a03ac4b104e614a403c809d01261c3c21984750b0a160c1b597652ee50126018804880e3) (q (ReplayFast.packedGroup 4 0x5400c81f900060b4484683431afe509c9fd80bd0671006600a80110006005c00082d10031005600b801b03f2004400183b500020b441a193fb1ab602f400a401b802e0d3400880e10002000c02d80bd005900661a1834d003203da008c04912920004212800900220b446ad801b003a06e4a3380ae803b0ce400e826502820b8ca4b824f1ced0076020824f2936412a00dc01700020b441a1947c800300040024019a11a01aa00ac0050672573ca6982c8802302a425887cc801f000c066400b87e2000c25680d88013005c003c00b0a6a086c0038053002201340048dc7068e3d541dc87a91b9a01540078167007204fc27c801f2c2a01a2007c00700a6002c0048347009a086c1dc87a91b9a01546e38535006e00642ca92ef00d1002629a80070a6200243f194d30eca610c32182f48013002c29a800700a614c401b94ed001e4bbc004806900a9002601b800700a614c400594ed001e4bbc1da83430452089c2d985b50b6e00542bf82cb001202ecae2400f8fe61654a0684c9020605dc6c580768017001c191821b00a6004402683b9001e002c00c816700360aac01c8e1d2c2a11fc03d401b8032004410d83b90f5624ac4124019802606e400380531b160772005c007064661040298037009a1654977803b001601ca007c323001e) (ReplayFast.packedGroup 3 0x5000262cc0014005802e001400780070055001600180090056005c00887cd01b2000c00282513032016c01e8241066a18144698254801362cc0004005802e0014026800301021dcc10d81df030222ac00985b70031001601e80d90006002c04581ab1742000419a803f0065000e00b804b000a000c004802a800b005c01d802b002e005406c803d001600443e68251048206d430280050a6208dc0b8832f0fde003488584a90086193c91b401189620362002c0170436012400297350f5611ea002c0492e6a0044002401985a21a4a002d8db000900566e3800480230bc400240018016005c008800101da)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41428 : (runProg 6 (evenMask 217) (s41428,get4 s41428 0) p41428).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1.H3 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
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
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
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
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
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
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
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
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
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
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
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
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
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
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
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
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4045 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4241 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4273 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4309 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [35, 38] [16] 0 0 (by decide))
  have Z4609 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4617 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4637 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6049 := (m.poolC false [5, 24] [30] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6161 := (m.poolC false [9, 53] [30] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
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
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6405 := (m.poolC false [24, 29] [30] 0 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6441 := (m.poolC false [24, 53] [30] 0 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6521 := (m.poolC false [29, 51] [30] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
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
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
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
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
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
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [18, 24, 45] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [24, 29, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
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
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h34 h40 h48 h76 h82 h84 h86 h88 h94 h104 h106 h118
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u24 := (R u88 Z1182 88)
  have u98 := (R u34 Z1712 34)
  have u112 := (R u48 Z2454 48)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have u33 := (R u49 (R u34 (R u1 Z1669 1) 34) 49)
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s41428 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3353,Z7160,(R u1 Z3 1)⟩,⟨(R u79 Z754 79),Z4893,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1828,Z5540,Z1828,Z1828⟩,⟨Z2656,Z6474,Z2656,Z2656⟩⟩,⟨⟨(R u1 Z213 1),Z3632,(R Z7443 u94 94),(R u1 Z213 1)⟩,⟨(R Z1150 u24 24),Z5156,(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z1977,Z5700,Z1977,Z1977⟩,⟨(R u127 Z2850 127),Z6742,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u88 Z396 88),Z3842,Z7679,(R u88 Z396 88)⟩,⟨Z1341,(R Z5260 u84 84),Z1341,Z1341⟩,⟨(R Z2211 u47 47),Z5814,(R Z2211 u47 47),(R Z2211 u47 47)⟩,⟨(R u127 Z3051 127),Z6886,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u76 Z612 76),(R Z4787 u86 86),(R u76 Z612 76),(R u76 Z612 76)⟩,⟨Z1511,(R Z5361 u86 86),Z1511,Z1511⟩,⟨Z2373,(R Z6096 u118 118),Z2373,Z2373⟩,⟨Z3196,Z7030,Z3196,Z3196⟩⟩⟩,⟨⟨⟨Z35,Z3452,Z7304,Z35⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z5072 u84 84),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1868 u98 98),(R Z5571 u106 106),(R Z1868 u98 98),(R Z1868 u98 98)⟩,⟨Z2690,Z6580,Z2690,Z2690⟩⟩,⟨⟨Z262,Z3686,Z7577,Z262⟩,⟨(R u88 (R (R Z1230 u84 84) u86 86) 88),Z5186,(R u88 (R (R Z1230 u84 84) u86 86) 88),(R u88 (R (R Z1230 u84 84) u86 86) 88)⟩,⟨(R u48 (R u40 Z2038 40) 48),Z5730,(R u48 (R u40 Z2038 40) 48),(R u48 (R u40 Z2038 40) 48)⟩,⟨(R u49 Z2921 49),Z6784,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u65 Z447 65),Z3875,(R Z7711 u94 94),(R u65 Z447 65)⟩,⟨Z1393,(R Z5283 u84 84),Z1393,Z1393⟩,⟨(R u48 Z2247 48),(R Z5840 u106 106),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3094,Z6924,Z3094,Z3094⟩⟩,⟨⟨(R u79 Z658 79),Z4818,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5380 u86 86),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u48 (R Z2477 u47 47) 48),Z6160,(R u48 (R Z2477 u47 47) 48),(R u48 (R Z2477 u47 47) 48)⟩,⟨(R u63 Z3237 63),Z7067,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3524,(R Z7345 u94 94),(R u1 Z91 1)⟩,⟨Z963,Z5104,Z963,Z963⟩,⟨Z1912,Z5608,Z1912,Z1912⟩,⟨(R u113 Z2743 113),Z6672,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨Z291,Z3733,Z7620,Z291⟩,⟨Z1273,(R (R Z5206 u84 84) u86 86),Z1273,Z1273⟩,⟨(R Z2107 u33 33),Z5763,(R Z2107 u33 33),(R Z2107 u33 33)⟩,⟨Z2976,Z6823,Z2976,Z2976⟩⟩,⟨⟨Z491,Z4416,Z7793,Z491⟩,⟨Z1424,(R Z5311 u84 84),Z1424,Z1424⟩,⟨(R Z2316 u47 47),Z5890,(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨Z3115,Z6965,Z3115,Z3115⟩⟩,⟨⟨Z702,Z4850,Z702,Z702⟩,⟨(R u34 Z1723 34),(R Z5405 u86 86),(R u34 Z1723 34),(R u34 Z1723 34)⟩,⟨(R u113 (R Z2540 u81 81) 113),Z6276,(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,⟨(R u127 Z3260 127),Z7102,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨Z160,Z3581,Z7396,Z160⟩,⟨Z1049,Z5136,Z1049,Z1049⟩,⟨(R u40 (R u34 Z1935 34) 40),Z5658,(R u40 (R u34 Z1935 34) 40),(R u40 (R u34 Z1935 34) 40)⟩,⟨Z2778,(R Z6720 u94 94),Z2778,Z2778⟩⟩,⟨⟨(R u79 Z341 79),Z3771,(R Z7639 u94 94),(R u79 Z341 79)⟩,⟨Z1304,(R Z5237 u84 84),Z1304,Z1304⟩,⟨(R u34 Z2147 34),Z5788,(R u34 Z2147 34),(R u34 Z2147 34)⟩,⟨Z3006,(R Z6854 u118 118),Z3006,Z3006⟩⟩,⟨⟨(R u79 Z557 79),Z4766,(R Z7842 u118 118),(R u79 Z557 79)⟩,⟨Z1493,(R Z5339 u86 86),Z1493,Z1493⟩,⟨Z2348,(R Z6024 u118 118),Z2348,Z2348⟩,⟨(R u127 Z3152 127),(R Z6988 u94 94),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z732 15),Z4873,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1801,(R Z5488 u106 106),Z1801,Z1801⟩,⟨(R u49 Z2606 49),Z6404,(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨(R u127 Z3292 127),(R Z7122 u94 94),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3372,Z7164,(R u1 Z8 1)⟩,⟨(R u15 Z761 15),Z4903,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u34 Z1832 34),(R Z5544 u106 106),(R u34 Z1832 34),(R u34 Z1832 34)⟩,⟨Z2667,Z6492,Z2667,Z2667⟩⟩,⟨⟨(R u65 Z227 65),Z3639,Z7467,(R u65 Z227 65)⟩,⟨(R u88 Z1158 88),Z5160,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2015,Z5709,Z2015,Z2015⟩,⟨Z2860,(R Z6746 u118 118),Z2860,Z2860⟩⟩,⟨⟨(R u1 Z411 1),Z3848,Z7684,(R u1 Z411 1)⟩,⟨Z1366,(R Z5267 u84 84),Z1366,Z1366⟩,⟨Z2218,(R Z5818 u106 106),Z2218,Z2218⟩,⟨(R u127 Z3062 127),Z6892,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u76 Z616 76),(R Z4791 u86 86),(R u76 Z616 76),(R u76 Z616 76)⟩,⟨Z1515,(R Z5365 u86 86),Z1515,Z1515⟩,⟨Z2394,Z6110,Z2394,Z2394⟩,⟨Z3201,(R Z7034 u118 118),Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3462,Z7326,(R u1 Z40 1)⟩,⟨(R (R (R u82 (R Z912 u81 81) 82) u84 84) u86 86),(R Z5077 u86 86),(R (R (R u82 (R Z912 u81 81) 82) u84 84) u86 86),(R (R (R u82 (R Z912 u81 81) 82) u84 84) u86 86)⟩,⟨Z1885,Z5579,Z1885,Z1885⟩,⟨(R Z2697 u84 84),(R Z6596 u118 118),(R Z2697 u84 84),(R Z2697 u84 84)⟩⟩,⟨⟨Z268,Z3697,(R Z7583 u94 94),Z268⟩,⟨(R u88 (R (R Z1234 u84 84) u86 86) 88),(R (R Z5193 u84 84) u86 86),(R u88 (R (R Z1234 u84 84) u86 86) 88),(R u88 (R (R Z1234 u84 84) u86 86) 88)⟩,⟨(R u48 (R u40 Z2044 40) 48),Z5746,(R u48 (R u40 Z2044 40) 48),(R u48 (R u40 Z2044 40) 48)⟩,⟨(R u113 Z2943 113),(R Z6791 u118 118),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z455,Z3880,(R Z7723 u94 94),Z455⟩,⟨Z1398,(R Z5290 u84 84),Z1398,Z1398⟩,⟨(R u48 Z2254 48),(R Z5845 u106 106),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3099,Z6931,Z3099,Z3099⟩⟩,⟨⟨Z671,Z4823,Z671,Z671⟩,⟨Z1606,(R Z5387 u86 86),Z1606,Z1606⟩,⟨(R u49 Z2514 49),Z6166,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3248 127),Z7073,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3536,(R (R Z7351 u94 94) u118 118),(R u65 Z115 65)⟩,⟨(R (R Z967 u81 81) u84 84),Z5113,(R (R Z967 u81 81) u84 84),(R (R Z967 u81 81) u84 84)⟩,⟨Z1922,(R Z5618 u106 106),Z1922,Z1922⟩,⟨Z2757,Z6688,Z2757,Z2757⟩⟩,⟨⟨(R Z297 u86 86),Z3745,(R Z7625 u118 118),(R Z297 u86 86)⟩,⟨(R Z1283 u81 81),(R Z5220 u84 84),(R Z1283 u81 81),(R Z1283 u81 81)⟩,⟨(R Z2131 u106 106),(R Z5768 u106 106),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z2984,(R Z6827 u118 118),Z2984,Z2984⟩⟩,⟨⟨Z502,Z4637,Z7807,Z502⟩,⟨Z1433,(R Z5317 u86 86),Z1433,Z1433⟩,⟨Z2326,Z5960,Z2326,Z2326⟩,⟨Z3119,(R Z6971 u94 94),Z3119,Z3119⟩⟩,⟨⟨Z710,Z4857,Z710,Z710⟩,⟨(R u34 (R Z1736 u33 33) 34),(R Z5411 u86 86),(R u34 (R Z1736 u33 33) 34),(R u34 (R Z1736 u33 33) 34)⟩,⟨(R u49 (R u34 Z2544 34) 49),(R Z6286 u118 118),(R u49 (R u34 Z2544 34) 49),(R u49 (R u34 Z2544 34) 49)⟩,⟨Z3264,Z7106,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z3589,(R Z7421 u118 118),(R Z166 u12 12)⟩,⟨(R (R Z1070 u81 81) u86 86),Z5140,(R (R Z1070 u81 81) u86 86),(R (R Z1070 u81 81) u86 86)⟩,⟨(R u40 Z1940 40),Z5663,(R u40 Z1940 40),(R u40 Z1940 40)⟩,⟨(R u63 Z2815 63),Z6726,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z349,Z3794,Z7655,Z349⟩,⟨(R Z1314 u18 18),(R Z5244 u84 84),(R Z1314 u18 18),(R Z1314 u18 18)⟩,⟨(R u34 Z2153 34),Z5793,(R u34 Z2153 34),(R u34 Z2153 34)⟩,⟨(R Z3014 u106 106),Z6870,(R Z3014 u106 106),(R Z3014 u106 106)⟩⟩,⟨⟨(R u76 Z599 76),(R Z4771 u84 84),Z7847,(R u76 Z599 76)⟩,⟨(R Z1497 u94 94),(R (R Z5345 u86 86) u106 106),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u48 Z2352 48),Z6032,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R u127 Z3163 127),Z7001,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z742 79),Z4877,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1813,Z5511,Z1813,Z1813⟩,⟨(R u113 Z2622 113),Z6428,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨(R u127 Z3299 127),(R (R Z7126 u94 94) u118 118),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3393,(R Z7168 u118 118),(R u65 Z19 65)⟩,⟨(R u48 (R u15 Z768 15) 48),(R Z5061 u84 84),(R u48 (R u15 Z768 15) 48),(R u48 (R u15 Z768 15) 48)⟩,⟨Z1838,(R Z5552 u106 106),Z1838,Z1838⟩,⟨Z2672,(R Z6518 u94 94),Z2672,Z2672⟩⟩,⟨⟨(R u65 Z238 65),Z3645,Z7482,(R u65 Z238 65)⟩,⟨(R u88 Z1165 88),(R Z5165 u106 106),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R Z2027 u104 104),Z5716,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u40 Z2871 40),(R Z6768 u94 94),(R u40 Z2871 40),(R u40 Z2871 40)⟩⟩,⟨⟨(R u1 Z423 1),Z3860,(R Z7697 u94 94),(R u1 Z423 1)⟩,⟨Z1375,(R Z5271 u84 84),Z1375,Z1375⟩,⟨Z2236,Z5823,Z2236,Z2236⟩,⟨Z3073,Z6897,Z3073,Z3073⟩⟩,⟨⟨(R u15 Z622 15),(R Z4797 u86 86),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1519,(R Z5370 u86 86),Z1519,Z1519⟩,⟨(R Z2398 u112 112),(R Z6125 u94 94),(R Z2398 u112 112),(R Z2398 u112 112)⟩,⟨(R Z3224 u118 118),Z7055,(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3505,Z7331,(R u65 Z63 65)⟩,⟨Z917,(R (R Z5081 u86 86) u106 106),Z917,Z917⟩,⟨(R Z1896 u33 33),Z5595,(R Z1896 u33 33),(R Z1896 u33 33)⟩,⟨(R u49 Z2701 49),Z6616,(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨Z272,Z3708,(R Z7587 u94 94),Z272⟩,⟨Z1257,(R (R Z5197 u84 84) u86 86),Z1257,Z1257⟩,⟨(R u48 (R u40 Z2050 40) 48),Z5753,(R u48 (R u40 Z2050 40) 48),(R u48 (R u40 Z2050 40) 48)⟩,⟨(R u113 Z2953 113),Z6812,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R Z480 u12 12),Z3885,(R Z7727 u94 94),(R Z480 u12 12)⟩,⟨Z1405,(R (R Z5296 u84 84) u106 106),Z1405,Z1405⟩,⟨(R u76 Z2277 76),(R Z5852 u106 106),(R u76 Z2277 76),(R u76 Z2277 76)⟩,⟨Z3107,Z6937,Z3107,Z3107⟩⟩,⟨⟨Z690,Z4836,Z690,Z690⟩,⟨(R Z1631 u24 24),(R Z5394 u86 86),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 (R Z2524 u33 33) 49),Z6244,(R u49 (R Z2524 u33 33) 49),(R u49 (R Z2524 u33 33) 49)⟩,⟨(R u127 Z3252 127),Z7079,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3559,(R Z7375 u118 118),(R u65 Z126 65)⟩,⟨Z990,Z5118,Z990,Z990⟩,⟨(R u40 Z1926 40),(R Z5635 u106 106),(R u40 Z1926 40),(R u40 Z1926 40)⟩,⟨Z2767,(R Z6704 u118 118),Z2767,Z2767⟩⟩,⟨⟨(R u15 Z308 15),Z3760,Z7629,(R u15 Z308 15)⟩,⟨Z1288,(R Z5225 u84 84),Z1288,Z1288⟩,⟨(R u34 Z2138 34),(R Z5773 u106 106),(R u34 Z2138 34),(R u34 Z2138 34)⟩,⟨Z2989,(R Z6833 u94 94),Z2989,Z2989⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4756,Z7816,(R u79 (R u76 Z539 76) 79)⟩,⟨Z1447,(R Z5327 u86 86),Z1447,Z1447⟩,⟨Z2330,Z5980,Z2330,Z2330⟩,⟨Z3123,Z6978,Z3123,Z3123⟩⟩,⟨⟨Z719,(R Z4861 u106 106),Z719,Z719⟩,⟨(R Z1786 u33 33),(R Z5424 u106 106),(R Z1786 u33 33),(R Z1786 u33 33)⟩,⟨(R u113 Z2569 113),Z6304,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u63 Z3268 63),Z7112,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u76 Z176 76),Z3613,Z7431,(R u76 Z176 76)⟩,⟨(R Z1075 u81 81),Z5146,(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨Z1944,Z5671,Z1944,Z1944⟩,⟨(R u63 Z2826 63),Z6730,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z364,Z3810,Z7663,Z364⟩,⟨(R u82 Z1322 82),(R Z5248 u84 84),(R u82 Z1322 82),(R u82 Z1322 82)⟩,⟨Z2159,(R Z5797 u106 106),Z2159,Z2159⟩,⟨Z3018,(R Z6876 u118 118),Z3018,Z3018⟩⟩,⟨⟨(R u76 Z604 76),(R Z4775 u84 84),(R Z7851 u118 118),(R u76 Z604 76)⟩,⟨Z1503,(R Z5351 u86 86),Z1503,Z1503⟩,⟨(R u48 Z2359 48),Z6052,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3175,Z7011,Z3175,Z3175⟩⟩,⟨⟨(R u79 Z746 79),Z4882,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1818,(R Z5525 u106 106),Z1818,Z1818⟩,⟨(R u113 Z2633 113),(R Z6442 u118 118),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3319,Z7144,Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3417,(R Z7172 u118 118),(R u65 Z24 65)⟩,⟨(R u79 (R u76 Z789 76) 79),(R Z5065 u84 84),(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨Z1864,Z5563,Z1864,Z1864⟩,⟨Z2681,(R (R Z6528 u94 94) u118 118),Z2681,Z2681⟩⟩,⟨⟨Z249,Z3661,(R Z7567 u94 94),Z249⟩,⟨(R u88 Z1217 88),(R Z5173 u106 106),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨(R u40 Z2033 40),Z5723,(R u40 Z2033 40),(R u40 Z2033 40)⟩,⟨(R (R Z2906 u104 104) u118 118),Z6778,(R (R Z2906 u104 104) u118 118),(R (R Z2906 u104 104) u118 118)⟩⟩,⟨⟨(R u65 Z437 65),Z3866,(R Z7704 u94 94),(R u65 Z437 65)⟩,⟨Z1388,(R Z5276 u84 84),Z1388,Z1388⟩,⟨Z2241,Z5835,Z2241,Z2241⟩,⟨Z3086,Z6917,Z3086,Z3086⟩⟩,⟨⟨(R u79 Z647 79),Z4814,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5374 u86 86),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6140,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R (R Z3228 u94 94) u118 118),Z7063,(R (R Z3228 u94 94) u118 118),(R (R Z3228 u94 94) u118 118)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3515,Z7340,(R u82 (R u65 Z69 65) 82)⟩,⟨Z941,(R Z5086 u86 86),Z941,Z941⟩,⟨Z1905,Z5600,Z1905,Z1905⟩,⟨(R u49 Z2712 49),Z6656,(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨Z282,Z3719,(R Z7610 u118 118),Z282⟩,⟨Z1264,(R (R (R Z5201 u84 84) u86 86) u106 106),Z1264,Z1264⟩,⟨Z2089,Z5759,Z2089,Z2089⟩,⟨Z2961,Z6817,Z2961,Z2961⟩⟩,⟨⟨Z484,(R Z4241 u84 84),(R Z7731 u94 94),Z484⟩,⟨(R Z1417 u12 12),(R Z5304 u84 84),(R Z1417 u12 12),(R Z1417 u12 12)⟩,⟨Z2295,Z5867,Z2295,Z2295⟩,⟨Z3111,Z6945,Z3111,Z3111⟩⟩,⟨⟨Z694,Z4846,Z694,Z694⟩,⟨(R Z1655 u94 94),(R (R Z5398 u86 86) u106 106),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u113 Z2528 113),(R Z6252 u94 94),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3256 127),(R Z7096 u94 94),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3566,(R Z7390 u118 118),(R u65 Z130 65)⟩,⟨Z1025,Z5128,Z1025,Z1025⟩,⟨(R u34 Z1931 34),Z5652,(R u34 Z1931 34),(R u34 Z1931 34)⟩,⟨Z2774,Z6715,Z2774,Z2774⟩⟩,⟨⟨(R u79 Z331 79),Z3764,(R Z7634 u94 94),(R u79 Z331 79)⟩,⟨Z1295,(R Z5233 u84 84),Z1295,Z1295⟩,⟨Z2143,Z5780,Z2143,Z2143⟩,⟨Z2995,(R (R Z6837 u94 94) u118 118),Z2995,Z2995⟩⟩,⟨⟨(R u79 Z550 79),Z4760,Z7837,(R u79 Z550 79)⟩,⟨Z1471,(R (R Z5333 u86 86) u106 106),Z1471,Z1471⟩,⟨Z2343,Z6008,Z2343,Z2343⟩,⟨(R u63 Z3128 63),(R Z6983 u94 94),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R Z723 u94 94),Z4867,(R Z723 u94 94),(R Z723 u94 94)⟩,⟨Z1796,Z5464,Z1796,Z1796⟩,⟨(R u49 Z2595 49),Z6332,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨(R u63 (R u48 Z3272 48) 63),(R Z7116 u118 118),(R u63 (R u48 Z3272 48) 63),(R u63 (R u48 Z3272 48) 63)⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3617,(R Z7439 u94 94),(R Z190 u84 84)⟩,⟨Z1096,(R Z5150 u106 106),Z1096,Z1096⟩,⟨(R (R (R Z1973 u98 98) u104 104) u118 118),(R Z5690 u106 106),(R (R (R Z1973 u98 98) u104 104) u118 118),(R (R (R Z1973 u98 98) u104 104) u118 118)⟩,⟨(R u127 Z2841 127),Z6736,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u88 Z385 88),Z3816,Z7675,(R u88 Z385 88)⟩,⟨(R u82 Z1329 82),(R Z5256 u84 84),(R u82 Z1329 82),(R u82 Z1329 82)⟩,⟨Z2197,Z5804,Z2197,Z2197⟩,⟨(R u63 Z3037 63),(R Z6881 u118 118),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u76 Z608 76),(R Z4782 u84 84),(R u76 Z608 76),(R u76 Z608 76)⟩,⟨Z1507,(R Z5355 u86 86),Z1507,Z1507⟩,⟨(R u48 Z2363 48),Z6080,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3188,Z7026,Z3188,Z3188⟩⟩,⟨⟨(R u79 Z750 79),(R Z4887 u106 106),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u34 Z1822 34),Z5533,(R u34 Z1822 34),(R u34 Z1822 34)⟩,⟨Z2645,(R Z6452 u94 94),Z2645,Z2645⟩,⟨Z3326,(R Z7150 u118 118),Z3326,Z3326⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3355,(R Z7161 u118 118),(R u1 Z4 1)⟩,⟨(R u79 Z755 79),Z4897,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u40 (R u34 Z1829 34) 40),Z5541,(R u40 (R u34 Z1829 34) 40),(R u40 (R u34 Z1829 34) 40)⟩,⟨Z2664,Z6476,Z2664,Z2664⟩⟩,⟨⟨(R u65 Z221 65),Z3633,Z7458,(R u65 Z221 65)⟩,⟨(R Z1153 u24 24),Z5157,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u40 Z1978 40),Z5706,(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R u127 Z2852 127),Z6743,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R Z401 u104 104),Z3843,(R Z7680 u118 118),(R Z401 u104 104)⟩,⟨Z1343,(R (R Z5261 u84 84) u106 106),Z1343,Z1343⟩,⟨(R Z2212 u47 47),Z5815,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u127 Z3056 127),Z6888,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u76 Z613 76),(R Z4788 u86 86),(R u76 Z613 76),(R u76 Z613 76)⟩,⟨Z1512,(R Z5362 u86 86),Z1512,Z1512⟩,⟨Z2382,Z6100,Z2382,Z2382⟩,⟨Z3197,Z7031,Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3456,(R Z7305 u118 118),(R u1 Z36 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z5074 u86 86),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1869 u104 104),Z5574,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨Z2694,Z6584,Z2694,Z2694⟩⟩,⟨⟨Z263,Z3689,(R Z7579 u94 94),Z263⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),Z5190,(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨(R u48 (R u40 Z2039 40) 48),(R Z5735 u106 106),(R u48 (R u40 Z2039 40) 48),(R u48 (R u40 Z2039 40) 48)⟩,⟨(R u49 Z2930 49),Z6785,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u65 Z449 65),Z3876,(R Z7719 u94 94),(R u65 Z449 65)⟩,⟨Z1394,(R Z5284 u84 84),Z1394,Z1394⟩,⟨(R u48 Z2248 48),(R Z5841 u106 106),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3095,Z6927,Z3095,Z3095⟩⟩,⟨⟨(R u79 Z659 79),(R Z4819 u106 106),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5381 u86 86),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2509 49),(R Z6161 u118 118),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3238 63),Z7069,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3528,(R Z7348 u94 94),(R u1 Z92 1)⟩,⟨(R (R Z964 u81 81) u84 84),Z5105,(R (R Z964 u81 81) u84 84),(R (R Z964 u81 81) u84 84)⟩,⟨Z1918,(R Z5610 u106 106),Z1918,Z1918⟩,⟨(R u113 Z2744 113),Z6676,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R Z294 u86 86),Z3735,(R Z7621 u118 118),(R Z294 u86 86)⟩,⟨Z1274,(R (R Z5207 u84 84) u86 86),Z1274,Z1274⟩,⟨(R Z2108 u33 33),Z5765,(R Z2108 u33 33),(R Z2108 u33 33)⟩,⟨Z2977,Z6824,Z2977,Z2977⟩⟩,⟨⟨(R u76 Z496 76),Z4557,(R Z7794 u118 118),(R u76 Z496 76)⟩,⟨(R u76 Z1426 76),(R Z5312 u84 84),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R Z2317 u47 47),Z5918,(R Z2317 u47 47),(R Z2317 u47 47)⟩,⟨Z3116,Z6968,Z3116,Z3116⟩⟩,⟨⟨Z704,Z4851,Z704,Z704⟩,⟨(R u34 (R Z1733 u33 33) 34),(R Z5406 u86 86),(R u34 (R Z1733 u33 33) 34),(R u34 (R Z1733 u33 33) 34)⟩,⟨Z2541,Z6280,Z2541,Z2541⟩,⟨(R u127 Z3261 127),Z7103,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3585,(R Z7397 u118 118),(R Z163 u12 12)⟩,⟨Z1063,Z5137,Z1063,Z1063⟩,⟨(R u40 (R u34 Z1936 34) 40),Z5660,(R u40 (R u34 Z1936 34) 40),(R u40 (R u34 Z1936 34) 40)⟩,⟨Z2779,Z6722,Z2779,Z2779⟩⟩,⟨⟨(R u79 Z343 79),Z3773,(R Z7640 u94 94),(R u79 Z343 79)⟩,⟨Z1307,(R Z5238 u84 84),Z1307,Z1307⟩,⟨(R u34 Z2150 34),(R Z5789 u106 106),(R u34 Z2150 34),(R u34 Z2150 34)⟩,⟨Z3009,Z6855,Z3009,Z3009⟩⟩,⟨⟨(R u76 Z593 76),Z4767,Z7843,(R u76 Z593 76)⟩,⟨(R Z1494 u94 94),(R Z5341 u86 86),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u48 Z2349 48),Z6026,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨(R u127 Z3153 127),(R Z6989 u94 94),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z735 15),Z4874,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1808,(R Z5492 u106 106),Z1808,Z1808⟩,⟨(R u49 Z2608 49),(R Z6405 u94 94),(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨(R u127 Z3294 127),(R Z7123 u94 94),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3375,(R Z7165 u118 118),(R u1 Z9 1)⟩,⟨(R u48 (R u15 Z762 15) 48),(R (R Z5057 u84 84) u86 86),(R u48 (R u15 Z762 15) 48),(R u48 (R u15 Z762 15) 48)⟩,⟨(R u34 Z1833 34),Z5548,(R u34 Z1833 34),(R u34 Z1833 34)⟩,⟨Z2668,(R Z6500 u94 94),Z2668,Z2668⟩⟩,⟨⟨(R u65 Z232 65),Z3641,Z7478,(R u65 Z232 65)⟩,⟨(R u88 Z1159 88),Z5162,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2016,(R Z5710 u106 106),Z2016,Z2016⟩,⟨(R u40 Z2862 40),Z6747,(R u40 Z2862 40),(R u40 Z2862 40)⟩⟩,⟨⟨(R u1 Z414 1),Z3849,(R Z7685 u118 118),(R u1 Z414 1)⟩,⟨Z1369,(R Z5268 u84 84),Z1369,Z1369⟩,⟨Z2219,(R Z5820 u106 106),Z2219,Z2219⟩,⟨(R u127 Z3063 127),Z6893,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u76 Z617 76),(R (R Z4792 u86 86) u106 106),(R u76 Z617 76),(R u76 Z617 76)⟩,⟨Z1516,(R (R Z5366 u86 86) u106 106),Z1516,Z1516⟩,⟨(R (R Z2395 u106 106) u112 112),Z6112,(R (R Z2395 u106 106) u112 112),(R (R Z2395 u106 106) u112 112)⟩,⟨Z3203,Z7035,Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),Z3463,Z7328,(R u34 (R u1 Z42 1) 34)⟩,⟨(R (R (R u82 (R Z913 u81 81) 82) u84 84) u86 86),(R Z5078 u86 86),(R (R (R u82 (R Z913 u81 81) 82) u84 84) u86 86),(R (R (R u82 (R Z913 u81 81) 82) u84 84) u86 86)⟩,⟨Z1886,Z5584,Z1886,Z1886⟩,⟨(R Z2698 u84 84),Z6600,(R Z2698 u84 84),(R Z2698 u84 84)⟩⟩,⟨⟨Z269,Z3703,(R Z7584 u94 94),Z269⟩,⟨Z1235,(R (R Z5194 u84 84) u86 86),Z1235,Z1235⟩,⟨(R u48 (R u40 Z2045 40) 48),Z5750,(R u48 (R u40 Z2045 40) 48),(R u48 (R u40 Z2045 40) 48)⟩,⟨(R u113 Z2946 113),Z6792,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z459,Z3881,(R Z7724 u94 94),Z459⟩,⟨Z1399,(R Z5291 u84 84),Z1399,Z1399⟩,⟨(R u48 Z2259 48),(R Z5846 u106 106),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3100,Z6933,Z3100,Z3100⟩⟩,⟨⟨Z686,Z4824,Z686,Z686⟩,⟨(R Z1628 u24 24),(R Z5388 u86 86),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u49 Z2515 49),Z6168,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3249 127),Z7074,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3539,(R Z7352 u94 94),(R u65 Z116 65)⟩,⟨Z978,Z5114,Z978,Z978⟩,⟨Z1923,Z5623,Z1923,Z1923⟩,⟨Z2762,Z6692,Z2762,Z2762⟩⟩,⟨⟨(R Z298 u86 86),Z3756,Z7626,(R Z298 u86 86)⟩,⟨(R Z1285 u81 81),(R Z5222 u84 84),(R Z1285 u81 81),(R Z1285 u81 81)⟩,⟨(R Z2133 u106 106),(R Z5769 u106 106),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z2986,Z6828,Z2986,Z2986⟩⟩,⟨⟨(R Z510 u106 106),(R Z4751 u84 84),(R Z7810 u118 118),(R Z510 u106 106)⟩,⟨(R u76 Z1436 76),(R (R Z5320 u86 86) u106 106),(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨Z2327,Z5966,Z2327,Z2327⟩,⟨Z3120,Z6973,Z3120,Z3120⟩⟩,⟨⟨Z712,Z4858,Z712,Z712⟩,⟨(R u34 (R Z1737 u33 33) 34),(R Z5415 u86 86),(R u34 (R Z1737 u33 33) 34),(R u34 (R Z1737 u33 33) 34)⟩,⟨(R u49 Z2546 49),(R Z6288 u118 118),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u63 Z3265 63),(R Z7107 u94 94),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R Z167 u12 12),Z3593,Z7422,(R Z167 u12 12)⟩,⟨(R (R Z1071 u81 81) u86 86),(R Z5141 u106 106),(R (R Z1071 u81 81) u86 86),(R (R Z1071 u81 81) u86 86)⟩,⟨(R u34 Z1941 34),(R Z5665 u106 106),(R u34 Z1941 34),(R u34 Z1941 34)⟩,⟨(R u63 Z2820 63),Z6727,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨Z353,Z3797,Z7657,Z353⟩,⟨(R u82 Z1316 82),(R Z5245 u84 84),(R u82 Z1316 82),(R u82 Z1316 82)⟩,⟨(R u34 Z2154 34),Z5794,(R u34 Z2154 34),(R u34 Z2154 34)⟩,⟨(R Z3015 u106 106),(R Z6872 u118 118),(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨(R u76 Z600 76),(R Z4772 u84 84),(R Z7848 u118 118),(R u76 Z600 76)⟩,⟨Z1499,(R Z5346 u86 86),Z1499,Z1499⟩,⟨Z2354,Z6038,Z2354,Z2354⟩,⟨(R u127 Z3164 127),Z7006,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z743 79),Z4878,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1814,Z5519,Z1814,Z1814⟩,⟨(R u113 Z2623 113),Z6436,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨(R Z3316 u112 112),(R Z7127 u94 94),(R Z3316 u112 112),(R Z3316 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3395,Z7169,(R u65 Z20 65)⟩,⟨(R u79 (R u76 Z785 76) 79),(R Z5062 u84 84),(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨Z1852,Z5556,Z1852,Z1852⟩,⟨Z2673,(R Z6520 u94 94),Z2673,Z2673⟩⟩,⟨⟨(R u65 Z239 65),Z3647,(R Z7486 u118 118),(R u65 Z239 65)⟩,⟨Z1171,Z5166,Z1171,Z1171⟩,⟨(R Z2028 u104 104),Z5717,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u40 Z2873 40),Z6774,(R u40 Z2873 40),(R u40 Z2873 40)⟩⟩,⟨⟨(R u1 Z424 1),Z3861,(R Z7701 u94 94),(R u1 Z424 1)⟩,⟨Z1376,(R Z5272 u84 84),Z1376,Z1376⟩,⟨Z2237,Z5825,Z2237,Z2237⟩,⟨Z3082,Z6898,Z3082,Z3082⟩⟩,⟨⟨(R u15 Z634 15),(R Z4798 u86 86),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1520,(R Z5371 u86 86),Z1520,Z1520⟩,⟨(R Z2399 u106 106),(R Z6126 u94 94),(R Z2399 u106 106),(R Z2399 u106 106)⟩,⟨(R (R Z3225 u94 94) u118 118),Z7056,(R (R Z3225 u94 94) u118 118),(R (R Z3225 u94 94) u118 118)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3506,(R Z7332 u94 94),(R u82 (R u65 Z64 65) 82)⟩,⟨Z922,(R Z5082 u86 86),Z922,Z922⟩,⟨Z1899,Z5597,Z1899,Z1899⟩,⟨(R u49 Z2705 49),Z6620,(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨Z273,Z3710,Z7601,Z273⟩,⟨Z1259,(R (R Z5198 u84 84) u86 86),Z1259,Z1259⟩,⟨(R u40 Z2053 40),(R Z5754 u106 106),(R u40 Z2053 40),(R u40 Z2053 40)⟩,⟨(R u113 Z2955 113),Z6814,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R Z481 u12 12),Z3886,(R (R Z7728 u94 94) u118 118),(R Z481 u12 12)⟩,⟨Z1407,(R (R Z5297 u84 84) u106 106),Z1407,Z1407⟩,⟨(R u76 Z2278 76),Z5854,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨Z3108,Z6941,Z3108,Z3108⟩⟩,⟨⟨Z691,Z4837,Z691,Z691⟩,⟨(R u88 Z1649 88),(R Z5395 u86 86),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u113 Z2525 113),Z6246,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3253 127),(R Z7080 u118 118),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3560,Z7376,(R u65 Z127 65)⟩,⟨(R (R Z991 u18 18) u24 24),(R Z5120 u106 106),(R (R Z991 u18 18) u24 24),(R (R Z991 u18 18) u24 24)⟩,⟨(R u40 Z1927 40),(R Z5636 u106 106),(R u40 Z1927 40),(R u40 Z1927 40)⟩,⟨Z2768,Z6708,Z2768,Z2768⟩⟩,⟨⟨(R u15 Z315 15),Z3761,(R Z7630 u118 118),(R u15 Z315 15)⟩,⟨Z1291,(R Z5226 u84 84),Z1291,Z1291⟩,⟨Z2139,Z5776,Z2139,Z2139⟩,⟨Z2990,(R Z6834 u94 94),Z2990,Z2990⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4757,(R Z7817 u118 118),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1452,(R Z5328 u86 86),Z1452,Z1452⟩,⟨Z2339,(R Z5988 u94 94),Z2339,Z2339⟩,⟨Z3124,Z6979,Z3124,Z3124⟩⟩,⟨⟨(R Z720 u94 94),Z4863,(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R Z1787 u33 33),Z5429,(R Z1787 u33 33),(R Z1787 u33 33)⟩,⟨(R u113 (R u82 Z2571 82) 113),(R Z6308 u94 94),(R u113 (R u82 Z2571 82) 113),(R u113 (R u82 Z2571 82) 113)⟩,⟨(R u63 Z3269 63),Z7113,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3614,(R Z7432 u118 118),(R u76 Z178 76)⟩,⟨Z1084,Z5147,Z1084,Z1084⟩,⟨Z1959,Z5677,Z1959,Z1959⟩,⟨(R u127 Z2834 127),Z6732,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u40 Z366 40),Z3811,(R Z7665 u118 118),(R u40 Z366 40)⟩,⟨(R u82 Z1323 82),(R Z5249 u84 84),(R u82 Z1323 82),(R u82 Z1323 82)⟩,⟨Z2189,(R Z5799 u106 106),Z2189,Z2189⟩,⟨(R u63 Z3024 63),Z6877,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u76 Z605 76),(R Z4776 u84 84),(R Z7852 u118 118),(R u76 Z605 76)⟩,⟨Z1504,(R Z5352 u86 86),Z1504,Z1504⟩,⟨(R u48 Z2360 48),Z6056,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3177,Z7013,Z3177,Z3177⟩⟩,⟨⟨(R u79 Z747 79),(R Z4883 u106 106),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u40 (R u34 Z1819 34) 40),Z5530,(R u40 (R u34 Z1819 34) 40),(R u40 (R u34 Z1819 34) 40)⟩,⟨(R u113 Z2634 113),(R Z6444 u118 118),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3320,Z7147,Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3418,Z7295,(R u65 Z25 65)⟩,⟨(R u79 (R u76 Z790 76) 79),(R (R Z5066 u84 84) u106 106),(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨(R (R Z1865 u98 98) u104 104),Z5564,(R (R Z1865 u98 98) u104 104),(R (R Z1865 u98 98) u104 104)⟩,⟨Z2684,(R Z6530 u94 94),Z2684,Z2684⟩⟩,⟨⟨Z255,Z3663,Z7572,Z255⟩,⟨(R u88 Z1218 88),(R Z5175 u106 106),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R u48 (R u40 Z2035 40) 48),Z5724,(R u48 (R u40 Z2035 40) 48),(R u48 (R u40 Z2035 40) 48)⟩,⟨Z2912,Z6780,Z2912,Z2912⟩⟩,⟨⟨(R u65 Z440 65),Z3868,(R Z7708 u94 94),(R u65 Z440 65)⟩,⟨Z1389,(R Z5277 u84 84),Z1389,Z1389⟩,⟨Z2242,Z5836,Z2242,Z2242⟩,⟨Z3087,Z6920,Z3087,Z3087⟩⟩,⟨⟨(R u79 Z648 79),Z4815,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5375 u86 86) u106 106),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6148,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R (R Z3229 u94 94) u118 118),Z7064,(R (R Z3229 u94 94) u118 118),(R (R Z3229 u94 94) u118 118)⟩⟩⟩,⟨⟨⟨Z88,Z3517,(R Z7341 u118 118),Z88⟩,⟨Z960,(R Z5087 u86 86),Z960,Z960⟩,⟨Z1906,(R Z5601 u106 106),Z1906,Z1906⟩,⟨(R u49 Z2719 49),Z6660,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨Z284,Z3722,Z7611,Z284⟩,⟨Z1265,(R (R Z5202 u84 84) u86 86),Z1265,Z1265⟩,⟨Z2095,Z5760,Z2095,Z2095⟩,⟨Z2965,(R Z6818 u94 94),Z2965,Z2965⟩⟩,⟨⟨(R Z485 u12 12),(R Z4273 u86 86),(R (R Z7732 u94 94) u118 118),(R Z485 u12 12)⟩,⟨(R Z1418 u12 12),(R Z5305 u84 84),(R Z1418 u12 12),(R Z1418 u12 12)⟩,⟨Z2300,Z5868,Z2300,Z2300⟩,⟨Z3112,(R Z6960 u94 94),Z3112,Z3112⟩⟩,⟨⟨Z695,Z4847,Z695,Z695⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5400 u86 86) u106 106),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2530 113),Z6260,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3257 127),Z7098,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨Z139,Z3572,Z7391,Z139⟩,⟨Z1045,Z5129,Z1045,Z1045⟩,⟨Z1932,Z5653,Z1932,Z1932⟩,⟨Z2775,Z6716,Z2775,Z2775⟩⟩,⟨⟨(R u79 Z334 79),Z3765,(R Z7635 u94 94),(R u79 Z334 79)⟩,⟨Z1298,(R Z5234 u84 84),Z1298,Z1298⟩,⟨(R u34 Z2144 34),Z5781,(R u34 Z2144 34),(R u34 Z2144 34)⟩,⟨Z2998,(R Z6838 u94 94),Z2998,Z2998⟩⟩,⟨⟨(R u79 Z551 79),(R Z4761 u106 106),Z7839,(R u79 Z551 79)⟩,⟨Z1490,(R Z5334 u86 86),Z1490,Z1490⟩,⟨Z2344,Z6012,Z2344,Z2344⟩,⟨(R u63 Z3138 63),(R Z6984 u94 94),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u15 Z726 15),Z4868,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1797,(R Z5466 u106 106),Z1797,Z1797⟩,⟨(R u49 Z2596 49),Z6336,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨(R u63 Z3273 63),Z7117,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨Z194,Z3618,(R Z7440 u94 94),Z194⟩,⟨(R (R Z1097 u18 18) u24 24),Z5152,(R (R Z1097 u18 18) u24 24),(R (R Z1097 u18 18) u24 24)⟩,⟨(R (R Z1974 u104 104) u118 118),(R Z5692 u106 106),(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨(R u127 Z2846 127),(R Z6737 u94 94),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z390,Z3817,(R Z7676 u118 118),Z390⟩,⟨Z1330,(R Z5257 u84 84),Z1330,Z1330⟩,⟨Z2203,Z5805,Z2203,Z2203⟩,⟨(R u127 Z3045 127),Z6882,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u76 Z609 76),(R Z4783 u84 84),(R u76 Z609 76),(R u76 Z609 76)⟩,⟨Z1508,(R (R Z5356 u86 86) u106 106),Z1508,Z1508⟩,⟨(R u48 Z2364 48),Z6084,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3192,Z7027,Z3192,Z3192⟩⟩,⟨⟨(R u79 Z751 79),(R Z4888 u106 106),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u40 Z1824 40),(R Z5535 u106 106),(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨Z2647,Z6460,Z2647,Z2647⟩,⟨Z3328,Z7151,Z3328,Z3328⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3357,Z7162,(R u1 Z5 1)⟩,⟨(R u79 Z757 79),Z4901,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u40 (R u34 Z1830 34) 40),Z5542,(R u40 (R u34 Z1830 34) 40),(R u40 (R u34 Z1830 34) 40)⟩,⟨Z2665,Z6480,Z2665,Z2665⟩⟩,⟨⟨(R u65 Z225 65),Z3635,(R Z7459 u118 118),(R u65 Z225 65)⟩,⟨(R Z1154 u24 24),(R Z5158 u106 106),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u40 Z1983 40),Z5707,(R u40 Z1983 40),(R u40 Z1983 40)⟩,⟨Z2855,Z6744,Z2855,Z2855⟩⟩,⟨⟨Z406,Z3845,Z7681,Z406⟩,⟨Z1363,(R Z5265 u84 84),Z1363,Z1363⟩,⟨(R Z2214 u47 47),Z5816,(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨(R u127 Z3057 127),Z6889,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u76 Z614 76),(R Z4789 u86 86),(R u76 Z614 76),(R u76 Z614 76)⟩,⟨Z1513,(R Z5363 u86 86),Z1513,Z1513⟩,⟨Z2383,Z6106,Z2383,Z2383⟩,⟨Z3198,(R Z7032 u118 118),Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3458,Z7306,(R u1 Z37 1)⟩,⟨(R u82 Z910 82),(R Z5075 u86 86),(R u82 Z910 82),(R u82 Z910 82)⟩,⟨(R (R Z1870 u98 98) u104 104),Z5575,(R (R Z1870 u98 98) u104 104),(R (R Z1870 u98 98) u104 104)⟩,⟨(R Z2695 u84 84),Z6588,(R Z2695 u84 84),(R Z2695 u84 84)⟩⟩,⟨⟨Z264,Z3690,(R Z7580 u94 94),Z264⟩,⟨(R u88 (R Z1232 u86 86) 88),Z5191,(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨(R u48 (R u40 Z2041 40) 48),(R Z5736 u106 106),(R u48 (R u40 Z2041 40) 48),(R u48 (R u40 Z2041 40) 48)⟩,⟨(R u49 Z2932 49),Z6788,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z450 65),Z3878,(R Z7720 u94 94),(R u65 Z450 65)⟩,⟨Z1395,(R (R Z5285 u84 84) u106 106),Z1395,Z1395⟩,⟨Z2250,(R Z5842 u106 106),Z2250,Z2250⟩,⟨Z3096,Z6929,Z3096,Z3096⟩⟩,⟨⟨(R u79 Z660 79),Z4820,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5382 u86 86),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2510 49),(R Z6162 u118 118),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3240 63),Z7070,(R u63 Z3240 63),(R u63 Z3240 63)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3530,(R Z7349 u94 94),(R u1 Z103 1)⟩,⟨(R (R Z965 u81 81) u84 84),Z5106,(R (R Z965 u81 81) u84 84),(R (R Z965 u81 81) u84 84)⟩,⟨Z1919,Z5614,Z1919,Z1919⟩,⟨(R u113 Z2745 113),Z6680,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z295,Z3739,Z7622,Z295⟩,⟨Z1280,(R (R Z5215 u84 84) u106 106),Z1280,Z1280⟩,⟨Z2122,Z5766,Z2122,Z2122⟩,⟨Z2978,Z6825,Z2978,Z2978⟩⟩,⟨⟨(R u76 Z497 76),Z4609,Z7795,(R u76 Z497 76)⟩,⟨(R u76 Z1430 76),(R Z5313 u86 86),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R Z2318 u47 47),Z5922,(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨Z3117,(R Z6969 u118 118),Z3117,Z3117⟩⟩,⟨⟨Z706,(R Z4852 u106 106),Z706,Z706⟩,⟨(R u34 (R Z1734 u33 33) 34),(R Z5407 u86 86),(R u34 (R Z1734 u33 33) 34),(R u34 (R Z1734 u33 33) 34)⟩,⟨(R u49 Z2542 49),Z6282,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3262 127),Z7104,(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩⟩,⟨⟨⟨Z164,Z3586,(R Z7412 u94 94),Z164⟩,⟨Z1064,Z5138,Z1064,Z1064⟩,⟨(R u40 (R u34 Z1937 34) 40),Z5661,(R u40 (R u34 Z1937 34) 40),(R u40 (R u34 Z1937 34) 40)⟩,⟨Z2806,Z6723,Z2806,Z2806⟩⟩,⟨⟨(R u79 Z344 79),Z3774,(R (R Z7641 u94 94) u118 118),(R u79 Z344 79)⟩,⟨(R Z1310 u18 18),(R Z5239 u84 84),(R Z1310 u18 18),(R Z1310 u18 18)⟩,⟨(R u34 Z2151 34),Z5790,(R u34 Z2151 34),(R u34 Z2151 34)⟩,⟨(R Z3012 u106 106),(R Z6861 u118 118),(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u76 Z594 76),(R (R Z4768 u84 84) u86 86),Z7845,(R u76 Z594 76)⟩,⟨(R Z1495 u94 94),(R Z5342 u86 86),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u48 Z2350 48),Z6028,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨(R u127 Z3154 127),(R (R Z6990 u94 94) u118 118),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z738 15),Z4875,(R u15 Z738 15),(R u15 Z738 15)⟩,⟨Z1809,(R Z5493 u106 106),Z1809,Z1809⟩,⟨(R u49 Z2610 49),(R Z6408 u94 94),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨(R u127 Z3295 127),(R Z7124 u94 94),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3378,Z7166,(R u1 Z12 1)⟩,⟨(R u15 Z766 15),(R Z5059 u84 84),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u34 Z1834 34),Z5549,(R u34 Z1834 34),(R u34 Z1834 34)⟩,⟨Z2670,(R Z6504 u94 94),Z2670,Z2670⟩⟩,⟨⟨(R u65 Z233 65),Z3642,Z7480,(R u65 Z233 65)⟩,⟨(R u88 Z1161 88),Z5163,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R Z2024 u104 104),Z5714,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u40 Z2865 40),Z6764,(R u40 Z2865 40),(R u40 Z2865 40)⟩⟩,⟨⟨(R u1 Z415 1),Z3854,Z7686,(R u1 Z415 1)⟩,⟨Z1370,(R Z5269 u84 84),Z1370,Z1370⟩,⟨Z2223,(R Z5821 u106 106),Z2223,Z2223⟩,⟨Z3068,Z6895,Z3068,Z3068⟩⟩,⟨⟨Z618,(R Z4793 u86 86),Z618,Z618⟩,⟨Z1517,(R Z5367 u86 86),Z1517,Z1517⟩,⟨(R (R Z2396 u106 106) u112 112),Z6120,(R (R Z2396 u106 106) u112 112),(R (R Z2396 u106 106) u112 112)⟩,⟨Z3209,(R Z7036 u118 118),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),Z3465,Z7329,(R u34 (R u1 Z44 1) 34)⟩,⟨(R (R u82 (R Z914 u81 81) 82) u84 84),(R Z5079 u86 86),(R (R u82 (R Z914 u81 81) 82) u84 84),(R (R u82 (R Z914 u81 81) 82) u84 84)⟩,⟨(R Z1893 u33 33),Z5585,(R Z1893 u33 33),(R Z1893 u33 33)⟩,⟨(R Z2699 u84 84),Z6608,(R Z2699 u84 84),(R Z2699 u84 84)⟩⟩,⟨⟨Z270,Z3704,(R Z7585 u94 94),Z270⟩,⟨Z1236,(R (R Z5195 u84 84) u86 86),Z1236,Z1236⟩,⟨(R u48 (R u40 Z2047 40) 48),Z5751,(R u48 (R u40 Z2047 40) 48),(R u48 (R u40 Z2047 40) 48)⟩,⟨(R u113 Z2947 113),Z6806,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z466,Z3882,(R (R Z7725 u94 94) u118 118),Z466⟩,⟨Z1401,(R (R Z5292 u84 84) u106 106),Z1401,Z1401⟩,⟨(R Z2266 u12 12),(R Z5850 u106 106),(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨Z3105,Z6934,Z3105,Z3105⟩⟩,⟨⟨Z688,Z4825,Z688,Z688⟩,⟨Z1629,(R Z5389 u86 86),Z1629,Z1629⟩,⟨(R u49 Z2518 49),Z6236,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3250 127),Z7076,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3553,(R Z7368 u118 118),(R u65 Z117 65)⟩,⟨Z979,Z5116,Z979,Z979⟩,⟨Z1924,Z5630,Z1924,Z1924⟩,⟨Z2763,(R Z6696 u118 118),Z2763,Z2763⟩⟩,⟨⟨(R Z299 u86 86),Z3758,Z7627,(R Z299 u86 86)⟩,⟨(R Z1286 u81 81),(R Z5223 u84 84),(R Z1286 u81 81),(R Z1286 u81 81)⟩,⟨(R Z2134 u106 106),(R Z5771 u106 106),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z2987,(R Z6830 u94 94),Z2987,Z2987⟩⟩,⟨⟨Z512,(R Z4752 u86 86),Z7811,Z512⟩,⟨(R u76 Z1439 76),(R Z5324 u86 86),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2328,Z5968,Z2328,Z2328⟩,⟨Z3121,Z6974,Z3121,Z3121⟩⟩,⟨⟨Z715,Z4859,Z715,Z715⟩,⟨Z1765,(R Z5416 u86 86),Z1765,Z1765⟩,⟨(R u49 (R u34 Z2547 34) 49),Z6290,(R u49 (R u34 Z2547 34) 49),(R u49 (R u34 Z2547 34) 49)⟩,⟨(R u63 Z3266 63),Z7109,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3595,(R Z7423 u94 94),(R u76 Z172 76)⟩,⟨(R (R Z1072 u81 81) u86 86),Z5142,(R (R Z1072 u81 81) u86 86),(R (R Z1072 u81 81) u86 86)⟩,⟨(R u34 Z1942 34),Z5669,(R u34 Z1942 34),(R u34 Z1942 34)⟩,⟨(R u63 Z2823 63),Z6728,(R u63 Z2823 63),(R u63 Z2823 63)⟩⟩,⟨⟨Z354,Z3799,(R Z7658 u118 118),Z354⟩,⟨Z1317,(R Z5246 u84 84),Z1317,Z1317⟩,⟨Z2155,Z5795,Z2155,Z2155⟩,⟨(R Z3016 u106 106),Z6873,(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨(R u76 Z601 76),(R Z4773 u84 84),(R Z7849 u118 118),(R u76 Z601 76)⟩,⟨Z1501,(R Z5349 u86 86),Z1501,Z1501⟩,⟨Z2355,Z6040,Z2355,Z2355⟩,⟨(R u127 Z3165 127),(R Z7007 u118 118),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z744 79),Z4880,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1815,Z5521,Z1815,Z1815⟩,⟨(R u113 Z2624 113),Z6440,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3317,Z7142,Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3397,(R Z7170 u118 118),(R u65 Z21 65)⟩,⟨(R u79 Z786 79),(R Z5063 u84 84),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1853,Z5557,Z1853,Z1853⟩,⟨Z2678,(R Z6521 u94 94),Z2678,Z2678⟩⟩,⟨⟨Z244,Z3649,Z7487,Z244⟩,⟨Z1181,Z5169,Z1181,Z1181⟩,⟨Z2029,(R Z5718 u106 106),Z2029,Z2029⟩,⟨(R u88 Z2892 88),Z6776,(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R u1 Z426 1),Z3863,(R Z7702 u94 94),(R u1 Z426 1)⟩,⟨Z1381,(R Z5274 u84 84),Z1381,Z1381⟩,⟨Z2238,Z5826,Z2238,Z2238⟩,⟨Z3083,(R Z6899 u118 118),Z3083,Z3083⟩⟩,⟨⟨(R u79 Z645 79),Z4799,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1522,(R Z5372 u86 86),Z1522,Z1522⟩,⟨(R (R Z2400 u106 106) u112 112),(R Z6128 u94 94),(R (R Z2400 u106 106) u112 112),(R (R Z2400 u106 106) u112 112)⟩,⟨(R Z3226 u94 94),(R Z7057 u94 94),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3508,Z7334,(R u65 Z66 65)⟩,⟨Z926,(R Z5083 u86 86),Z926,Z926⟩,⟨Z1900,Z5598,Z1900,Z1900⟩,⟨(R u49 Z2706 49),(R Z6624 u118 118),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨Z275,Z3716,(R Z7603 u118 118),Z275⟩,⟨Z1260,(R (R Z5199 u84 84) u86 86),Z1260,Z1260⟩,⟨Z2083,Z5756,Z2083,Z2083⟩,⟨(R u113 Z2956 113),Z6815,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R Z482 u12 12),Z4009,(R Z7729 u94 94),(R Z482 u12 12)⟩,⟨Z1409,(R Z5300 u84 84),Z1409,Z1409⟩,⟨(R u76 Z2288 76),Z5860,(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3109,Z6943,Z3109,Z3109⟩⟩,⟨⟨Z692,Z4838,Z692,Z692⟩,⟨(R u88 Z1650 88),(R Z5396 u86 86),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u113 Z2526 113),Z6248,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3254 127),Z7081,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3561,Z7387,(R u65 Z128 65)⟩,⟨(R (R Z996 u18 18) u24 24),Z5125,(R (R Z996 u18 18) u24 24),(R (R Z996 u18 18) u24 24)⟩,⟨(R u34 Z1929 34),(R Z5637 u106 106),(R u34 Z1929 34),(R u34 Z1929 34)⟩,⟨Z2769,(R Z6712 u118 118),Z2769,Z2769⟩⟩,⟨⟨(R u15 Z320 15),Z3762,Z7631,(R u15 Z320 15)⟩,⟨Z1292,(R (R Z5228 u84 84) u106 106),Z1292,Z1292⟩,⟨(R u34 Z2141 34),Z5777,(R u34 Z2141 34),(R u34 Z2141 34)⟩,⟨Z2991,(R Z6835 u94 94),Z2991,Z2991⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4758,Z7833,(R u79 (R u76 Z544 76) 79)⟩,⟨Z1454,(R Z5329 u86 86),Z1454,Z1454⟩,⟨Z2341,Z5996,Z2341,Z2341⟩,⟨(R u63 Z3126 63),(R Z6980 u118 118),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R Z721 u94 94),Z4865,(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R Z1788 u33 33),(R Z5447 u106 106),(R Z1788 u33 33),(R Z1788 u33 33)⟩,⟨(R u113 (R u82 Z2576 82) 113),Z6316,(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩,⟨(R u63 (R u48 Z3270 48) 63),Z7114,(R u63 (R u48 Z3270 48) 63),(R u63 (R u48 Z3270 48) 63)⟩⟩⟩,⟨⟨⟨(R u76 Z182 76),Z3615,(R Z7435 u94 94),(R u76 Z182 76)⟩,⟨Z1085,Z5148,Z1085,Z1085⟩,⟨(R (R (R Z1971 u98 98) u104 104) u118 118),Z5679,(R (R (R Z1971 u98 98) u104 104) u118 118),(R (R (R Z1971 u98 98) u104 104) u118 118)⟩,⟨(R u127 Z2837 127),Z6733,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R Z374 u24 24),Z3813,Z7673,(R Z374 u24 24)⟩,⟨Z1324,(R (R Z5251 u84 84) u106 106),Z1324,Z1324⟩,⟨Z2191,(R Z5800 u106 106),Z2191,Z2191⟩,⟨(R u63 Z3025 63),(R Z6879 u118 118),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u76 Z606 76),(R (R Z4777 u84 84) u106 106),(R u76 Z606 76),(R u76 Z606 76)⟩,⟨Z1505,(R Z5353 u86 86),Z1505,Z1505⟩,⟨(R u48 Z2361 48),(R Z6060 u94 94),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3182,(R Z7014 u118 118),Z3182,Z3182⟩⟩,⟨⟨(R u79 Z748 79),(R Z4884 u106 106),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u34 Z1820 34),Z5531,(R u34 Z1820 34),(R u34 Z1820 34)⟩,⟨(R u113 Z2635 113),Z6446,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3322,Z7148,Z3322,Z3322⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3420,(R Z7296 u94 94),(R u65 Z28 65)⟩,⟨(R u79 Z792 79),(R Z5070 u84 84),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R (R Z1866 u98 98) u104 104),(R Z5569 u106 106),(R (R Z1866 u98 98) u104 104),(R (R Z1866 u98 98) u104 104)⟩,⟨Z2685,(R Z6532 u94 94),Z2685,Z2685⟩⟩,⟨⟨Z258,Z3665,Z7573,Z258⟩,⟨(R u88 Z1228 88),(R Z5176 u106 106),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R u40 Z2036 40),(R Z5725 u106 106),(R u40 Z2036 40),(R u40 Z2036 40)⟩,⟨(R u49 Z2917 49),Z6781,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u65 Z441 65),Z3873,(R Z7709 u94 94),(R u65 Z441 65)⟩,⟨Z1390,(R (R Z5278 u84 84) u106 106),Z1390,Z1390⟩,⟨(R u48 Z2243 48),Z5837,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3091,(R Z6921 u94 94),Z3091,Z3091⟩⟩,⟨⟨(R u79 Z656 79),Z4816,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5377 u86 86),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u48 (R u40 Z2465 40) 48),Z6152,(R u48 (R u40 Z2465 40) 48),(R u48 (R u40 Z2465 40) 48)⟩,⟨(R u63 Z3232 63),Z7065,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3521,Z7342,(R u1 Z89 1)⟩,⟨Z961,Z5093,Z961,Z961⟩,⟨Z1907,Z5606,Z1907,Z1907⟩,⟨(R u113 Z2738 113),Z6664,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨Z286,Z3726,Z7618,Z286⟩,⟨Z1267,(R (R Z5203 u84 84) u86 86),Z1267,Z1267⟩,⟨Z2096,(R Z5761 u106 106),Z2096,Z2096⟩,⟨Z2966,Z6820,Z2966,Z2966⟩⟩,⟨⟨(R u76 Z486 76),(R Z4301 u86 86),Z7788,(R u76 Z486 76)⟩,⟨Z1421,(R Z5306 u84 84),Z1421,Z1421⟩,⟨Z2302,Z5872,Z2302,Z2302⟩,⟨Z3113,Z6962,Z3113,Z3113⟩⟩,⟨⟨Z696,Z4848,Z696,Z696⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5401 u86 86) u106 106),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2531 113),Z6264,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3258 127),Z7099,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨Z141,Z3575,Z7394,Z141⟩,⟨Z1046,(R Z5131 u106 106),Z1046,Z1046⟩,⟨Z1933,Z5654,Z1933,Z1933⟩,⟨Z2776,Z6718,Z2776,Z2776⟩⟩,⟨⟨(R u79 Z335 79),Z3767,(R Z7637 u94 94),(R u79 Z335 79)⟩,⟨Z1300,(R Z5235 u84 84),Z1300,Z1300⟩,⟨(R u34 Z2145 34),Z5786,(R u34 Z2145 34),(R u34 Z2145 34)⟩,⟨Z3002,Z6851,Z3002,Z3002⟩⟩,⟨⟨(R u79 Z555 79),Z4762,(R Z7840 u118 118),(R u79 Z555 79)⟩,⟨Z1491,(R Z5337 u86 86),Z1491,Z1491⟩,⟨Z2345,Z6016,Z2345,Z2345⟩,⟨(R u63 Z3140 63),(R Z6986 u94 94),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z727 15),(R Z4869 u106 106),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1798,(R Z5474 u106 106),Z1798,Z1798⟩,⟨(R u49 Z2597 49),Z6340,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨(R u63 (R u48 Z3274 48) 63),(R Z7119 u94 94),(R u63 (R u48 Z3274 48) 63),(R u63 (R u48 Z3274 48) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3619,(R Z7441 u94 94),(R u1 Z200 1)⟩,⟨(R (R Z1102 u18 18) u24 24),Z5154,(R (R Z1102 u18 18) u24 24),(R (R Z1102 u18 18) u24 24)⟩,⟨(R (R Z1975 u98 98) u118 118),Z5695,(R (R Z1975 u98 98) u118 118),(R (R Z1975 u98 98) u118 118)⟩,⟨(R u127 Z2847 127),Z6739,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u88 Z391 88),Z3823,Z7677,(R u88 Z391 88)⟩,⟨(R u82 Z1334 82),(R Z5258 u84 84),(R u82 Z1334 82),(R u82 Z1334 82)⟩,⟨Z2204,Z5808,Z2204,Z2204⟩,⟨(R u127 Z3049 127),(R Z6883 u118 118),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u76 Z610 76),(R Z4785 u86 86),(R u76 Z610 76),(R u76 Z610 76)⟩,⟨Z1509,(R Z5358 u86 86),Z1509,Z1509⟩,⟨Z2367,Z6088,Z2367,Z2367⟩,⟨Z3194,Z7028,Z3194,Z3194⟩⟩,⟨⟨(R u79 Z752 79),Z4891,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u40 Z1825 40),Z5536,(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨Z2652,Z6464,Z2652,Z2652⟩,⟨Z3351,Z7158,Z3351,Z3351⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3359,Z7163,(R u1 Z6 1)⟩,⟨(R u15 Z760 15),Z4902,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u40 (R u34 Z1831 34) 40),Z5543,(R u40 (R u34 Z1831 34) 40),(R u40 (R u34 Z1831 34) 40)⟩,⟨Z2666,(R Z6488 u118 118),Z2666,Z2666⟩⟩,⟨⟨(R u65 Z226 65),Z3637,Z7465,(R u65 Z226 65)⟩,⟨(R u88 Z1156 88),Z5159,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R Z2003 u47 47),Z5708,(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨Z2859,Z6745,Z2859,Z2859⟩⟩,⟨⟨(R u1 Z408 1),Z3847,(R Z7683 u118 118),(R u1 Z408 1)⟩,⟨Z1364,(R Z5266 u84 84),Z1364,Z1364⟩,⟨Z2217,(R Z5817 u106 106),Z2217,Z2217⟩,⟨(R u127 Z3061 127),(R Z6890 u94 94),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u76 Z615 76),(R Z4790 u86 86),(R u76 Z615 76),(R u76 Z615 76)⟩,⟨Z1514,(R Z5364 u86 86),Z1514,Z1514⟩,⟨Z2384,Z6108,Z2384,Z2384⟩,⟨Z3200,Z7033,Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z39 1) 34),Z3460,(R Z7321 u94 94),(R u34 (R u1 Z39 1) 34)⟩,⟨(R (R (R u82 (R Z911 u81 81) 82) u84 84) u86 86),(R Z5076 u86 86),(R (R (R u82 (R Z911 u81 81) 82) u84 84) u86 86),(R (R (R u82 (R Z911 u81 81) 82) u84 84) u86 86)⟩,⟨Z1871,Z5578,Z1871,Z1871⟩,⟨(R Z2696 u84 84),Z6592,(R Z2696 u84 84),(R Z2696 u84 84)⟩⟩,⟨⟨Z267,Z3691,(R Z7582 u94 94),Z267⟩,⟨(R u88 (R Z1233 u84 84) 88),Z5192,(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨(R u40 Z2042 40),(R Z5737 u106 106),(R u40 Z2042 40),(R u40 Z2042 40)⟩,⟨(R u113 Z2940 113),Z6790,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u65 Z452 65),Z3879,(R Z7722 u94 94),(R u65 Z452 65)⟩,⟨Z1396,(R Z5289 u84 84),Z1396,Z1396⟩,⟨(R u48 Z2253 48),(R Z5844 u106 106),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3097,(R Z6930 u118 118),Z3097,Z3097⟩⟩,⟨⟨Z669,Z4821,Z669,Z669⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5383 u86 86) u106 106),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2511 49),(R Z6164 u118 118),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 (R Z3247 u47 47) 63),(R Z7071 u94 94),(R u63 (R Z3247 u47 47) 63),(R u63 (R Z3247 u47 47) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3531,(R Z7350 u94 94),(R u1 Z104 1)⟩,⟨(R (R Z966 u81 81) u84 84),Z5112,(R (R Z966 u81 81) u84 84),(R (R Z966 u81 81) u84 84)⟩,⟨Z1920,Z5615,Z1920,Z1920⟩,⟨(R Z2750 u118 118),(R Z6684 u118 118),(R Z2750 u118 118),(R Z2750 u118 118)⟩⟩,⟨⟨(R Z296 u86 86),Z3741,Z7623,(R Z296 u86 86)⟩,⟨(R Z1282 u81 81),(R Z5219 u84 84),(R Z1282 u81 81),(R Z1282 u81 81)⟩,⟨(R Z2130 u106 106),Z5767,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z2981,Z6826,Z2981,Z2981⟩⟩,⟨⟨(R u76 Z499 76),Z4617,(R Z7796 u118 118),(R u76 Z499 76)⟩,⟨(R u76 Z1432 76),(R Z5316 u86 86),(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨(R Z2319 u47 47),Z5956,(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨Z3118,Z6970,Z3118,Z3118⟩⟩,⟨⟨Z708,Z4856,Z708,Z708⟩,⟨(R u34 (R Z1735 u33 33) 34),(R Z5409 u86 86),(R u34 (R Z1735 u33 33) 34),(R u34 (R Z1735 u33 33) 34)⟩,⟨(R u49 Z2543 49),Z6284,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3263 127),(R Z7105 u118 118),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3587,Z7420,(R Z165 u12 12)⟩,⟨Z1065,Z5139,Z1065,Z1065⟩,⟨(R u40 Z1938 40),Z5662,(R u40 Z1938 40),(R u40 Z1938 40)⟩,⟨(R u63 Z2814 63),Z6725,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u79 Z346 79),Z3793,(R Z7642 u94 94),(R u79 Z346 79)⟩,⟨(R Z1313 u18 18),(R (R Z5240 u84 84) u106 106),(R Z1313 u18 18),(R Z1313 u18 18)⟩,⟨Z2152,Z5791,Z2152,Z2152⟩,⟨Z3013,Z6862,Z3013,Z3013⟩⟩,⟨⟨(R u76 Z595 76),(R Z4770 u84 84),(R Z7846 u118 118),(R u76 Z595 76)⟩,⟨(R Z1496 u94 94),(R Z5344 u86 86),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u48 Z2351 48),Z6030,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R u127 Z3162 127),(R Z6991 u94 94),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R (R u15 Z741 15) u47 47),(R Z4876 u106 106),(R (R u15 Z741 15) u47 47),(R (R u15 Z741 15) u47 47)⟩,⟨Z1812,Z5510,Z1812,Z1812⟩,⟨(R u113 Z2621 113),Z6416,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨(R u127 Z3297 127),(R Z7125 u94 94),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),Z3380,Z7167,(R (R u1 Z18 1) u33 33)⟩,⟨(R u48 (R u15 Z767 15) 48),(R Z5060 u84 84),(R u48 (R u15 Z767 15) 48),(R u48 (R u15 Z767 15) 48)⟩,⟨(R u40 Z1837 40),Z5550,(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨Z2671,(R Z6512 u94 94),Z2671,Z2671⟩⟩,⟨⟨(R u65 Z237 65),Z3644,(R Z7481 u118 118),(R u65 Z237 65)⟩,⟨(R u88 Z1162 88),Z5164,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R Z2025 u104 104),Z5715,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z2870,Z6767,Z2870,Z2870⟩⟩,⟨⟨(R u1 Z420 1),Z3858,(R Z7687 u118 118),(R u1 Z420 1)⟩,⟨Z1371,(R (R Z5270 u84 84) u106 106),Z1371,Z1371⟩,⟨Z2224,(R Z5822 u106 106),Z2224,Z2224⟩,⟨Z3071,Z6896,Z3071,Z3071⟩⟩,⟨⟨(R u15 Z621 15),(R Z4796 u86 86),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1518,(R Z5368 u86 86),Z1518,Z1518⟩,⟨(R (R Z2397 u106 106) u112 112),Z6124,(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,⟨Z3215,Z7053,Z3215,Z3215⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3498,(R Z7330 u118 118),(R u65 Z62 65)⟩,⟨(R (R u82 (R Z915 u81 81) 82) u86 86),(R Z5080 u86 86),(R (R u82 (R Z915 u81 81) 82) u86 86),(R (R u82 (R Z915 u81 81) 82) u86 86)⟩,⟨(R Z1894 u33 33),Z5586,(R Z1894 u33 33),(R Z1894 u33 33)⟩,⟨Z2700,Z6612,Z2700,Z2700⟩⟩,⟨⟨Z271,Z3706,(R (R Z7586 u94 94) u118 118),Z271⟩,⟨Z1256,(R (R Z5196 u84 84) u86 86),Z1256,Z1256⟩,⟨(R u48 (R u40 Z2048 40) 48),Z5752,(R u48 (R u40 Z2048 40) 48),(R u48 (R u40 Z2048 40) 48)⟩,⟨(R u113 Z2952 113),(R Z6807 u94 94),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z478,Z3883,(R Z7726 u94 94),Z478⟩,⟨Z1403,(R (R Z5295 u84 84) u106 106),Z1403,Z1403⟩,⟨Z2276,(R Z5851 u106 106),Z2276,Z2276⟩,⟨Z3106,(R Z6935 u94 94),Z3106,Z3106⟩⟩,⟨⟨Z689,Z4827,Z689,Z689⟩,⟨(R Z1630 u24 24),(R (R Z5390 u86 86) u106 106),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2522 49),Z6242,(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨(R u127 Z3251 127),Z7078,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3557,Z7369,(R u65 Z118 65)⟩,⟨Z980,Z5117,Z980,Z980⟩,⟨(R u40 (R u34 Z1925 34) 40),Z5631,(R u40 (R u34 Z1925 34) 40),(R u40 (R u34 Z1925 34) 40)⟩,⟨Z2764,Z6700,Z2764,Z2764⟩⟩,⟨⟨Z300,Z3759,(R Z7628 u118 118),Z300⟩,⟨(R Z1287 u81 81),(R Z5224 u84 84),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2135,(R Z5772 u106 106),Z2135,Z2135⟩,⟨Z2988,(R Z6831 u94 94),Z2988,Z2988⟩⟩,⟨⟨(R u15 Z531 15),Z4754,(R Z7815 u118 118),(R u15 Z531 15)⟩,⟨(R Z1442 u84 84),(R Z5325 u86 86),(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨Z2329,Z5972,Z2329,Z2329⟩,⟨Z3122,Z6977,Z3122,Z3122⟩⟩,⟨⟨(R Z718 u94 94),Z4860,(R Z718 u94 94),(R Z718 u94 94)⟩,⟨Z1770,(R Z5417 u86 86),Z1770,Z1770⟩,⟨(R u49 (R u34 Z2549 34) 49),Z6292,(R u49 (R u34 Z2549 34) 49),(R u49 (R u34 Z2549 34) 49)⟩,⟨(R u63 (R u48 Z3267 48) 63),Z7110,(R u63 (R u48 Z3267 48) 63),(R u63 (R u48 Z3267 48) 63)⟩⟩⟩,⟨⟨⟨Z174,Z3604,Z7429,Z174⟩,⟨(R (R Z1074 u81 81) u86 86),Z5145,(R (R Z1074 u81 81) u86 86),(R (R Z1074 u81 81) u86 86)⟩,⟨(R u34 Z1943 34),Z5670,(R u34 Z1943 34),(R u34 Z1943 34)⟩,⟨(R u63 Z2824 63),(R Z6729 u118 118),(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u40 Z360 40),Z3800,Z7662,(R u40 Z360 40)⟩,⟨Z1318,(R Z5247 u84 84),Z1318,Z1318⟩,⟨(R u34 Z2156 34),(R Z5796 u106 106),(R u34 Z2156 34),(R u34 Z2156 34)⟩,⟨(R Z3017 u106 106),Z6875,(R Z3017 u106 106),(R Z3017 u106 106)⟩⟩,⟨⟨(R u76 Z602 76),(R Z4774 u84 84),Z7850,(R u76 Z602 76)⟩,⟨Z1502,(R Z5350 u86 86),Z1502,Z1502⟩,⟨Z2358,Z6049,Z2358,Z2358⟩,⟨(R u127 Z3166 127),Z7008,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z745 79),Z4881,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1817,Z5522,Z1817,Z1817⟩,⟨(R u113 Z2632 113),(R Z6441 u118 118),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3318,(R Z7143 u118 118),Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3412,Z7171,(R u65 Z23 65)⟩,⟨(R u79 Z787 79),(R Z5064 u84 84),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1854,Z5558,Z1854,Z1854⟩,⟨Z2679,(R Z6524 u94 94),Z2679,Z2679⟩⟩,⟨⟨Z247,Z3651,(R Z7488 u118 118),Z247⟩,⟨(R u88 Z1216 88),(R Z5172 u106 106),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨(R u48 (R u40 Z2032 40) 48),Z5722,(R u48 (R u40 Z2032 40) 48),(R u48 (R u40 Z2032 40) 48)⟩,⟨(R u88 Z2903 88),(R Z6777 u118 118),(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R u65 Z434 65),Z3864,(R (R Z7703 u94 94) u118 118),(R u65 Z434 65)⟩,⟨Z1382,(R Z5275 u84 84),Z1382,Z1382⟩,⟨Z2240,Z5831,Z2240,Z2240⟩,⟨Z3085,Z6900,Z3085,Z3085⟩⟩,⟨⟨(R u79 Z646 79),(R Z4806 u106 106),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1525,(R Z5373 u86 86),Z1525,Z1525⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6136,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R (R Z3227 u94 94) u118 118),Z7062,(R (R Z3227 u94 94) u118 118),(R (R Z3227 u94 94) u118 118)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3510,Z7338,(R u82 (R u65 Z67 65) 82)⟩,⟨Z940,(R Z5085 u86 86),Z940,Z940⟩,⟨Z1901,Z5599,Z1901,Z1901⟩,⟨(R u49 Z2707 49),Z6628,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨Z277,Z3718,Z7604,Z277⟩,⟨Z1262,(R (R Z5200 u84 84) u86 86),Z1262,Z1262⟩,⟨Z2084,Z5758,Z2084,Z2084⟩,⟨(R u113 Z2958 113),(R Z6816 u118 118),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R Z483 u12 12),Z4045,(R (R Z7730 u94 94) u118 118),(R Z483 u12 12)⟩,⟨Z1412,(R Z5301 u84 84),Z1412,Z1412⟩,⟨(R (R Z2289 u106 106) u112 112),Z5866,(R (R Z2289 u106 106) u112 112),(R (R Z2289 u106 106) u112 112)⟩,⟨Z3110,(R Z6944 u118 118),Z3110,Z3110⟩⟩,⟨⟨Z693,(R Z4842 u106 106),Z693,Z693⟩,⟨(R u88 Z1652 88),(R (R Z5397 u86 86) u106 106),(R u88 Z1652 88),(R u88 Z1652 88)⟩,⟨(R u113 Z2527 113),(R Z6250 u94 94),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3255 127),Z7095,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3563,Z7389,(R u65 Z129 65)⟩,⟨Z1023,Z5127,Z1023,Z1023⟩,⟨(R u34 Z1930 34),Z5651,(R u34 Z1930 34),(R u34 Z1930 34)⟩,⟨Z2773,Z6713,Z2773,Z2773⟩⟩,⟨⟨(R u79 Z328 79),Z3763,(R Z7632 u118 118),(R u79 Z328 79)⟩,⟨Z1294,(R Z5232 u84 84),Z1294,Z1294⟩,⟨Z2142,Z5778,Z2142,Z2142⟩,⟨Z2992,(R Z6836 u94 94),Z2992,Z2992⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4759,Z7836,(R u79 (R u76 Z545 76) 79)⟩,⟨Z1470,(R Z5330 u86 86),Z1470,Z1470⟩,⟨Z2342,Z6000,Z2342,Z2342⟩,⟨(R u63 Z3127 63),Z6981,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R Z722 u94 94),Z4866,(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R Z1789 u33 33),(R Z5457 u106 106),(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨Z2594,Z6328,Z2594,Z2594⟩,⟨(R u63 Z3271 63),Z7115,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u76 Z185 76),Z3616,(R Z7436 u94 94),(R u76 Z185 76)⟩,⟨Z1086,Z5149,Z1086,Z1086⟩,⟨(R (R Z1972 u98 98) u104 104),Z5684,(R (R Z1972 u98 98) u104 104),(R (R Z1972 u98 98) u104 104)⟩,⟨(R u127 Z2840 127),Z6735,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u88 Z382 88),Z3814,Z7674,(R u88 Z382 88)⟩,⟨(R u82 Z1328 82),(R Z5255 u84 84),(R u82 Z1328 82),(R u82 Z1328 82)⟩,⟨Z2193,(R Z5801 u106 106),Z2193,Z2193⟩,⟨(R u63 Z3036 63),Z6880,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u76 Z607 76),(R Z4781 u84 84),(R u76 Z607 76),(R u76 Z607 76)⟩,⟨Z1506,(R Z5354 u86 86),Z1506,Z1506⟩,⟨(R u48 Z2362 48),Z6068,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3184,Z7015,Z3184,Z3184⟩⟩,⟨⟨(R u79 Z749 79),(R Z4886 u106 106),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u34 Z1821 34),Z5532,(R u34 Z1821 34),(R u34 Z1821 34)⟩,⟨(R u113 Z2636 113),Z6448,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3324,Z7149,Z3324,Z3324⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3451,Z7298,(R (R u65 Z34 65) u81 81)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z5071 u84 84),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R (R Z1867 u98 98) u104 104),(R Z5570 u106 106),(R (R Z1867 u98 98) u104 104),(R (R Z1867 u98 98) u104 104)⟩,⟨Z2687,Z6572,Z2687,Z2687⟩⟩,⟨⟨Z261,Z3668,Z7574,Z261⟩,⟨(R u88 (R (R Z1229 u84 84) u86 86) 88),(R Z5177 u106 106),(R u88 (R (R Z1229 u84 84) u86 86) 88),(R u88 (R (R Z1229 u84 84) u86 86) 88)⟩,⟨(R u40 Z2037 40),Z5729,(R u40 Z2037 40),(R u40 Z2037 40)⟩,⟨(R u49 Z2920 49),(R Z6782 u94 94),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u65 Z446 65),Z3874,(R (R Z7710 u94 94) u118 118),(R u65 Z446 65)⟩,⟨Z1392,(R Z5282 u84 84),Z1392,Z1392⟩,⟨Z2245,(R Z5838 u106 106),Z2245,Z2245⟩,⟨Z3092,Z6923,Z3092,Z3092⟩⟩,⟨⟨(R u79 Z657 79),Z4817,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5379 u86 86),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u48 (R u40 Z2469 40) 48),Z6156,(R u48 (R u40 Z2469 40) 48),(R u48 (R u40 Z2469 40) 48)⟩,⟨(R u63 Z3233 63),(R Z7066 u118 118),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3522,(R Z7344 u94 94),(R u1 Z90 1)⟩,⟨Z962,(R Z5095 u106 106),Z962,Z962⟩,⟨Z1911,Z5607,Z1911,Z1911⟩,⟨(R u113 Z2739 113),(R Z6668 u118 118),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨Z288,Z3729,Z7619,Z288⟩,⟨Z1268,(R (R Z5205 u84 84) u86 86),Z1268,Z1268⟩,⟨(R Z2104 u33 33),Z5762,(R Z2104 u33 33),(R Z2104 u33 33)⟩,⟨Z2968,Z6821,Z2968,Z2968⟩⟩,⟨⟨(R u76 Z488 76),(R Z4309 u86 86),(R Z7789 u118 118),(R u76 Z488 76)⟩,⟨(R u76 Z1423 76),(R Z5310 u84 84),(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨Z2303,Z5882,Z2303,Z2303⟩,⟨Z3114,Z6963,Z3114,Z3114⟩⟩,⟨⟨Z697,Z4849,Z697,Z697⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5402 u86 86) u106 106),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2534 113),Z6272,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3259 127),Z7101,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨Z147,Z3578,(R Z7395 u118 118),Z147⟩,⟨Z1048,Z5135,Z1048,Z1048⟩,⟨Z1934,(R Z5656 u106 106),Z1934,Z1934⟩,⟨Z2777,Z6719,Z2777,Z2777⟩⟩,⟨⟨(R u79 Z340 79),Z3769,(R Z7638 u94 94),(R u79 Z340 79)⟩,⟨Z1301,(R Z5236 u84 84),Z1301,Z1301⟩,⟨Z2146,Z5787,Z2146,Z2146⟩,⟨Z3004,Z6853,Z3004,Z3004⟩⟩,⟨⟨(R u79 Z556 79),Z4765,Z7841,(R u79 Z556 79)⟩,⟨Z1492,(R Z5338 u86 86),Z1492,Z1492⟩,⟨Z2347,Z6020,Z2347,Z2347⟩,⟨(R u127 Z3151 127),(R Z6987 u94 94),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z731 15),Z4871,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1799,(R Z5481 u106 106),Z1799,Z1799⟩,⟨(R u49 Z2598 49),Z6348,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨(R u127 Z3291 127),(R Z7120 u94 94),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3620,(R (R Z7442 u94 94) u118 118),(R u1 Z201 1)⟩,⟨Z1129,Z5155,Z1129,Z1129⟩,⟨(R (R (R Z1976 u98 98) u104 104) u118 118),Z5699,(R (R (R Z1976 u98 98) u104 104) u118 118),(R (R (R Z1976 u98 98) u104 104) u118 118)⟩,⟨(R u127 Z2849 127),Z6740,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u88 Z393 88),Z3830,Z7678,(R u88 Z393 88)⟩,⟨(R Z1337 u94 94),(R Z5259 u84 84),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R Z2210 u47 47),Z5810,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u127 Z3050 127),Z6885,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u76 Z611 76),(R Z4786 u86 86),(R u76 Z611 76),(R u76 Z611 76)⟩,⟨Z1510,(R Z5360 u86 86),Z1510,Z1510⟩,⟨Z2368,Z6092,Z2368,Z2368⟩,⟨Z3195,(R Z7029 u118 118),Z3195,Z3195⟩⟩,⟨⟨(R u79 Z753 79),Z4892,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1826,Z5537,Z1826,Z1826⟩,⟨Z2655,Z6472,Z2655,Z2655⟩,⟨Z3352,Z7159,Z3352,Z3352⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41428 ok41428)
