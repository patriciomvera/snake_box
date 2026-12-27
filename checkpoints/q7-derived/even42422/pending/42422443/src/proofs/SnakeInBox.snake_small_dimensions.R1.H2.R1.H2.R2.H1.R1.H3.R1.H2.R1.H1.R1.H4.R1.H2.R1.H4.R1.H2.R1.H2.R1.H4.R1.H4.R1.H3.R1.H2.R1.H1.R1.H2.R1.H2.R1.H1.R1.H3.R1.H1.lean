import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1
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
private def s37147 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 17249018097) (lf 846767993437683750) (lf 57349)) (node (lf 127005875298439) (lf 117659019165736) (lf 127005875298439) (lf 127005875298439)) (node (lf 1035945575865442498) (lf 1135024762163740748) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 1990851) (lf 9127100424) (lf 1990851) (lf 1990851))) (node (node (lf 2885787659) (lf 3391803) (lf 909834881834975280) (lf 2885787659)) (node (lf 96218744414351) (lf 16912449612) (lf 96218744414351) (lf 96218744414351)) (node (lf 114912858267791) (lf 891817738975625228) (lf 114912858267791) (lf 114912858267791)) (node (lf 16040943819) (lf 127552476479496) (lf 16040943819) (lf 16040943819))) (node (node (lf 5838921751) (lf 3440993) (lf 909828287046959160) (lf 5838921751)) (node (lf 35737953558569) (lf 8265123215508996046876) (lf 35737953558569) (lf 35737953558569)) (node (lf 64327135043605) (lf 105015306240048) (lf 64327135043605) (lf 64327135043605)) (node (lf 13724918087124272316500) (lf 127552744914956) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 8117414157133615939724) (lf 16107724912) (lf 120959835799626) (lf 8117414157133615939724)) (node (lf 1548445) (lf 1116992771199696950) (lf 1548445) (lf 1548445)) (node (lf 53332555702301) (lf 13556768842) (lf 53332555702301) (lf 53332555702301)) (node (lf 16846315707) (lf 11140382756) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 1597575) (lf 3293449) (lf 8560172046994641551398) (lf 1597575)) (node (lf 57727112241161) (lf 131953073193006) (lf 57727112241161) (lf 57727112241161)) (node (lf 1663051) (lf 9298140914424935563348) (lf 1663051) (lf 1663051)) (node (lf 16443547845) (lf 909801896485978120) (lf 16443547845) (lf 16443547845))) (node (node (lf 9887797112474035109892) (lf 3260741) (lf 1098989367538040880) (lf 9887797112474035109892)) (node (lf 11289668611578869858322) (lf 131956025983066) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 62127843434569) (lf 891817739512496148) (lf 62127843434569) (lf 62127843434569)) (node (lf 7584211047) (lf 8117234002149041668108) (lf 7584211047) (lf 7584211047))) (node (node (lf 12416458889) (lf 3178861) (lf 7674737350748855124028) (lf 12416458889)) (node (lf 1581241) (lf 9150422822457658785832) (lf 1581241) (lf 1581241)) (node (lf 1098999269653250196) (lf 882810542271004722) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 16443547861) (lf 747678905225494548) (lf 16443547861) (lf 16443547861))) (node (node (lf 1269903) (lf 1008911880586788928) (lf 1098992666073202768) (lf 1269903)) (node (lf 70922862534705) (lf 1080969471201968192) (lf 70922862534705) (lf 70922862534705)) (node (lf 123709890928797) (lf 1098993770618060882) (lf 123709890928797) (lf 123709890928797)) (node (lf 114852675792886373586534460) (lf 7248150564) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))) (node (node (node (lf 9463472261) (lf 3522847) (lf 909820588183650346) (lf 9463472261)) (node (lf 101166412513416) (lf 12482871354) (lf 101166412513416) (lf 101166412513416)) (node (lf 981897982089117834) (lf 105013293342740) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 15503777959) (lf 101164197019656) (lf 15503777959) (lf 15503777959))) (node (node (lf 5570224147) (lf 3408207) (lf 120953527566384) (lf 5570224147)) (node (lf 16443138197) (lf 8855193845887406506012) (lf 16443138197) (lf 16443138197)) (node (lf 50033618231379) (lf 12818186276) (lf 50033618231379) (lf 50033618231379)) (node (lf 62129722499121) (lf 909804095509233676) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 14698111123) (lf 3408249) (lf 7674755369545411149892) (lf 14698111123)) (node (lf 94905178124558541550600218) (lf 981877083783921704) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 104576584825608357357961290) (lf 105015709368376) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 16577650871) (lf 101165002326036) (lf 16577650871) (lf 16577650871))) (node (node (lf 15101075617) (lf 963883583041880142) (lf 15101075617) (lf 15101075617)) (node (lf 1630403) (lf 113254932774984) (lf 1630403) (lf 1630403)) (node (lf 1827023) (lf 630578717038575624) (lf 1827023) (lf 1827023)) (node (lf 1007735) (lf 103361341259812) (lf 1007735) (lf 1007735)))) (node (node (node (lf 13355835527) (lf 3359023) (lf 945853783786012720) (lf 13355835527)) (node (lf 15771984011) (lf 622664) (lf 15771984011) (lf 15771984011)) (node (lf 59929625501773) (lf 945830694914506760) (lf 59929625501773) (lf 59929625501773)) (node (lf 136905372803301) (lf 108860778528776) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 1243039678052057092) (lf 3424599) (lf 7674692312553558081592) (lf 1243039678052057092)) (node (lf 93696104730989123407855638) (lf 963856087936204828) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 133605361344659) (lf 7248535588) (lf 133605361344659) (lf 133605361344659)) (node (lf 7718199347) (lf 107761535320076) (lf 7718199347) (lf 7718199347))) (node (node (lf 103914386186381) (lf 3506559) (lf 1098986069003436100) (lf 103914386186381)) (node (lf 68723570860061) (lf 7822239238048180518958) (lf 68723570860061) (lf 68723570860061)) (node (lf 9224371956933029609626) (lf 1044942872669577284) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 136905641238713) (lf 8117504222524730900500) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 56628540153895) (lf 10469572636) (lf 56628540153895) (lf 56628540153895)) (node (lf 1026937276495052932) (lf 981902372551442504) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 942181) (lf 7453151213295266594824) (lf 942181) (lf 942181)) (node (lf 9445859000902036996286) (lf 13959299108) (lf 9445859000902036996286) (lf 9445859000902036996286))))) (node (node (node (node (lf 90119) (lf 17248952513) (lf 990883183661023270) (lf 90119)) (node (lf 8486322021408760414342) (lf 136350717116456) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 8486466157489704943750) (lf 1117015860944044108) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7315726437) (lf 1098953083654012936) (lf 7315726437) (lf 7315726437))) (node (node (lf 10403029131) (lf 3277117) (lf 990899676335603760) (lf 10403029131)) (node (lf 1071961176664260750) (lf 138552290541646) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 131405532717199) (lf 9396019212) (lf 131405532717199) (lf 131405532717199)) (node (lf 15772246187) (lf 990866692060708872) (lf 15772246187) (lf 15772246187))) (node (node (lf 1761431) (lf 3539297) (lf 115461069619256) (lf 1761431)) (node (lf 1405158271937331240) (lf 783718699239850024) (lf 1405158271937331240) (lf 1405158271937331240)) (node (lf 121510330785941) (lf 111063492804656) (lf 121510330785941) (lf 121510330785941)) (node (lf 16712114419) (lf 990868891083964428) (lf 16712114419) (lf 16712114419))) (node (node (lf 778273) (lf 837759151358033948) (lf 1044946171472969802) (lf 778273)) (node (lf 1564735) (lf 8265105215404137693238) (lf 1564735) (lf 1564735)) (node (lf 68725718556701) (lf 111063493083210) (lf 68725718556701) (lf 68725718556701)) (node (lf 9298289549712696230074) (lf 93461709930532) (lf 9298289549712696230074) (lf 9298289549712696230074)))) (node (node (node (lf 7158066364012550996100) (lf 3293453) (lf 9002920926362240368678) (lf 7158066364012550996100)) (node (lf 31338833158153) (lf 105565330604086) (lf 31338833158153) (lf 31338833158153)) (node (lf 50032947060747) (lf 8265123247394833252438) (lf 50032947060747) (lf 50032947060747)) (node (lf 7047274535) (lf 990866690986606600) (lf 7047274535) (lf 7047274535))) (node (node (lf 85771370446980) (lf 3211591) (lf 1044949469739221040) (lf 85771370446980)) (node (lf 12550856883) (lf 136354475212896) (lf 12550856883) (lf 12550856883)) (node (lf 62128917192777) (lf 945860935041040404) (lf 62128917192777) (lf 62128917192777)) (node (lf 16175194343) (lf 882782497342259212) (lf 16175194343) (lf 16175194343))) (node (node (lf 101165137297544) (lf 3309933) (lf 909830486070214716) (lf 101165137297544)) (node (lf 2039993) (lf 7822284270745919422504) (lf 2039993) (lf 2039993)) (node (lf 12618104422856248573974) (lf 11946156082) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 8121147495) (lf 91269397528596) (lf 8121147495) (lf 8121147495))) (node (node (lf 1564823) (lf 123158389325896) (lf 134154512400466) (lf 1564823)) (node (lf 96718788228421268019740704) (lf 981890277923455040) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 1008927827197329564) (lf 15570108511) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 141304224719069) (lf 11945787428) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 13221601413) (lf 3260709) (lf 1098971775351783466) (lf 13221601413)) (node (lf 1044936279962468488) (lf 136351925076026) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 44535388921925) (lf 860264503768612872) (lf 44535388921925) (lf 44535388921925)) (node (lf 66527500755017) (lf 7305757404690416893960) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 10403094675) (lf 3178833) (lf 134148204101680) (lf 10403094675)) (node (lf 16443220117) (lf 7822203199355556839452) (lf 16443220117) (lf 16443220117)) (node (lf 63227623530515) (lf 108864469516324) (lf 63227623530515) (lf 63227623530515)) (node (lf 111225898279995991730552880) (lf 1044912086343614476) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 8043618171440365453450) (lf 3539321) (lf 8117504248913009967172) (lf 8043618171440365453450)) (node (lf 138001394393259) (lf 1134999473396219944) (lf 138001394393259) (lf 138001394393259)) (node (lf 121510733439179) (lf 945860937725395004) (lf 121510733439179) (lf 121510733439179)) (node (lf 66528306077753) (lf 107762072190996) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 417827) (lf 1008922877850550356) (lf 417827) (lf 417827)) (node (lf 46734412161093) (lf 123151745384520) (lf 46734412161093) (lf 46734412161093)) (node (lf 12987084341976450695200) (lf 7674476113383164837896) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 115457138689183988937637950) (lf 13153894436) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 7305658333200028598407) (lf 3162419) (lf 846777889042399280) (lf 7305658333200028598407)) (node (lf 12617859212) (lf 14630469704) (lf 12617859212) (lf 12617859212)) (node (lf 51132458639373) (lf 990866691188293640) (lf 51132458639373) (lf 51132458639373)) (node (lf 1117024664621465828) (lf 111059801817096) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 1220755) (lf 3391835) (lf 7674728341350577111096) (lf 1220755)) (node (lf 101717107957911) (lf 1134992876326420508) (lf 101717107957911) (lf 101717107957911)) (node (lf 8929206032956583854226) (lf 11140849702) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16443662515) (lf 9002893890470824935436) (lf 16443662515) (lf 16443662515))) (node (node (lf 103914654638229) (lf 12215148598) (lf 9002947965552190685254) (lf 103914654638229)) (node (lf 139101174472891) (lf 8855301942174068244526) (lf 139101174472891) (lf 139101174472891)) (node (lf 68725987057755) (lf 909835989198389318) (lf 68725987057755) (lf 68725987057755)) (node (lf 1153058410315284664) (lf 115458653700116) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 88858040197222780681601030) (lf 123155772080156) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 56630151028807) (lf 1080987063388209224) (lf 56630151028807) (lf 56630151028807)) (node (lf 106994141370981130044981282) (lf 8117233999950018412552) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 8658067553) (lf 1098992666072973348) (lf 8658067553) (lf 8658067553))))) (node (node (node (node (lf 1106053) (lf 3187075) (lf 7231952430489609371686) (lf 1106053)) (node (lf 31338833174565) (lf 105564793733166) (lf 31338833174565) (lf 31338833174565)) (node (lf 57729796874311) (lf 7896161339924160348238) (lf 57729796874311) (lf 57729796874311)) (node (lf 7852630117) (lf 91268592222216) (lf 7852630117) (lf 7852630117))) (node (node (lf 13624270987) (lf 3440961) (lf 13288128560) (lf 13624270987)) (node (lf 62126769446959) (lf 136353669906516) (lf 62126769446959) (lf 62126769446959)) (node (lf 8781650092566125297806) (lf 105013292859412) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 68727060930661) (lf 666609713080860684) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 14429642887) (lf 3309923) (lf 134152767569976) (lf 14429642887)) (node (lf 12416639145) (lf 819747495990444072) (lf 12416639145) (lf 12416639145)) (node (lf 134705007206597) (lf 1564720) (lf 134705007206597) (lf 134705007206597)) (node (lf 139104933028069) (lf 81367081975828) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 778263) (lf 107213658587176) (lf 9002956978249003581520) (lf 778263)) (node (lf 516143) (lf 1116994970222919738) (lf 516143) (lf 516143)) (node (lf 105181121531399715726983196) (lf 14094426194) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 68727329366077) (lf 103358119936036) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 2483101701) (lf 3293461) (lf 9002956955159259398182) (lf 2483101701)) (node (lf 57728186064937) (lf 116560447045686) (lf 57728186064937) (lf 57728186064937)) (node (lf 99740291179273090748661770) (lf 9150593984532266614870) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16040927463) (lf 7674647250169005228040) (lf 16040927463) (lf 16040927463))) (node (node (lf 13892706443) (lf 3457353) (lf 990907372917112880) (lf 13892706443)) (node (lf 16308986035) (lf 138555109113976) (lf 16308986035) (lf 16308986035)) (node (lf 12396716473473078771788) (lf 990896931314827284) (lf 12396716473473078771788) (lf 12396716473473078771788)) (node (lf 16040943791) (lf 990868890009763852) (lf 16040943791) (lf 16040943791))) (node (node (lf 3959660571) (lf 3482023) (lf 120958896275516) (lf 3959660571)) (node (lf 16711622825) (lf 9298023796645367906344) (lf 16711622825) (lf 16711622825)) (node (lf 135804116066455) (lf 882810542673657912) (lf 135804116066455) (lf 135804116066455)) (node (lf 16712130803) (lf 909808493555744788) (lf 16712130803) (lf 16712130803))) (node (node (lf 4362346525) (lf 119859854393420) (lf 15570141288) (lf 4362346525)) (node (lf 1153027620231151776) (lf 7896134310629814681664) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 1826911) (lf 16375513183) (lf 1826911) (lf 1826911)) (node (lf 1153060609606975676) (lf 936849882931986468) (lf 1153060609606975676) (lf 1153060609606975676)))) (node (node (node (lf 2617319431) (lf 3211559) (lf 114360618450986) (lf 2617319431)) (node (lf 10994736881380318601250) (lf 113262583201856) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 59928551710789) (lf 860280996443275272) (lf 59928551710789) (lf 59928551710789)) (node (lf 66527500509225) (lf 7453367386077380771848) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 14161207443) (lf 3342673) (lf 107764085456946) (lf 14161207443)) (node (lf 134153036513428) (lf 7084387479601361141788) (lf 134153036513428) (lf 134153036513428)) (node (lf 102158438020455122562727954) (lf 115455096930340) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 140753663541480) (lf 101164465455116) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 51131384569877) (lf 3391869) (lf 120959433146436) (lf 51131384569877)) (node (lf 7010609527555859234970) (lf 9298113868637915480104) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 121510733373595) (lf 1098983325056270396) (lf 121510733373595) (lf 121510733373595)) (node (lf 13872496543863466164280) (lf 891794097328144404) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 1315073083908046852) (lf 1080987066810892384) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 97926681115943860034904130) (lf 954876376337989704) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 123709890896033) (lf 630578721870413832) (lf 123709890896033) (lf 123709890896033)) (node (lf 2105535) (lf 1098986069003108388) (lf 2105535) (lf 2105535)))) (node (node (node (lf 9740205152082650513412) (lf 3309875) (lf 12348489776) (lf 9740205152082650513412)) (node (lf 12617859212) (lf 16912449608) (lf 12617859212) (lf 12617859212)) (node (lf 1695823) (lf 1098983321566609416) (lf 1695823) (lf 1695823)) (node (lf 1117024664621465768) (lf 114358336749576) (lf 1117024664621465768) (lf 1117024664621465768))) (node (node (lf 1286293) (lf 3195229) (lf 882806689282687032) (lf 1286293)) (node (lf 100617327796375) (lf 1008892084881031196) (lf 100617327796375) (lf 100617327796375)) (node (lf 64327672045651) (lf 891817740988891178) (lf 64327672045651) (lf 64327672045651)) (node (lf 16846315699) (lf 8117477196528920117260) (lf 16846315699) (lf 16846315699))) (node (node (lf 121508719763613) (lf 13087801408) (lf 13288439878) (lf 121508719763613)) (node (lf 12685107357) (lf 837769591081353270) (lf 12685107357) (lf 12685107357)) (node (lf 51133398294557) (lf 13288333382) (lf 51133398294557) (lf 51133398294557)) (node (lf 8389615707) (lf 134150351650836) (lf 8389615707) (lf 8389615707))) (node (node (lf 100617059377319) (lf 95668786282536) (lf 100617059377319) (lf 100617059377319)) (node (lf 98531217821735768226848834) (lf 1135043453861691464) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1876163) (lf 747672307484622856) (lf 1876163) (lf 1876163)) (node (lf 8658034753) (lf 884772) (lf 8658034753) (lf 8658034753))))) (node (node (node (node (lf 1597573) (lf 3293443) (lf 103365233573926) (lf 1597573)) (node (lf 26940786663433) (lf 116559910174766) (lf 26940786663433) (lf 26940786663433)) (node (lf 44535120437257) (lf 8265123242996786741326) (lf 44535120437257) (lf 44535120437257)) (node (lf 7852564517) (lf 93467615510536) (lf 7852564517) (lf 7852564517))) (node (node (lf 7453250302387237781643) (lf 3547567) (lf 13556596784) (lf 7453250302387237781643)) (node (lf 1369155863667154984) (lf 131955757547606) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 44535523156041) (lf 81370236190740) (lf 44535523156041) (lf 44535523156041)) (node (lf 13429788193594314408012) (lf 7305577262904345001996) (lf 13429788193594314408012) (lf 13429788193594314408012))) (node (node (lf 12416376969) (lf 3228009) (lf 7453367414664683094076) (lf 12416376969)) (node (lf 12416639145) (lf 9297978760649094119464) (lf 12416639145) (lf 12416639145)) (node (lf 1098999269653364932) (lf 12818677808) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16712114389) (lf 990873288056274964) (lf 16712114389) (lf 16712114389))) (node (node (lf 1319055) (lf 963877534855512118) (lf 134154378182736) (lf 1319055)) (node (lf 1564847) (lf 8265123232001670463546) (lf 1564847) (lf 1564847)) (node (lf 139103053766869) (lf 1044950575089516626) (lf 139103053766869) (lf 139103053766869)) (node (lf 114852675792889672658419772) (lf 114354578391076) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 4630618117) (lf 3490077) (lf 134151559610406) (lf 4630618117)) (node (lf 101716168335497) (lf 136351656640566) (lf 101716168335497) (lf 101716168335497)) (node (lf 120410416439435) (lf 9298167939321234718810) (lf 120410416439435) (lf 120410416439435)) (node (lf 16040911047) (lf 7231952413996934955016) (lf 16040911047) (lf 16040911047))) (node (node (lf 927837190347636870) (lf 3293515) (lf 15570108464) (lf 927837190347636870)) (node (lf 12416606357) (lf 756690504137375772) (lf 12416606357) (lf 12416606357)) (node (lf 16107839694) (lf 81371108990996) (lf 16107839694) (lf 16107839694)) (node (lf 8855513644349823500462) (lf 7674593209172499939340) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 10537361547) (lf 3309941) (lf 7453376426261984362564) (lf 10537361547)) (node (lf 67623924949035) (lf 1080956277062434856) (lf 67623924949035) (lf 67623924949035)) (node (lf 1108007568553853078) (lf 12348809272) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16577880279) (lf 990873288056373268) (lf 16577880279) (lf 16577880279))) (node (node (lf 12953329821) (lf 131948912148547) (lf 9003056064037875679324) (lf 12953329821)) (node (lf 581699) (lf 8265123235300205346880) (lf 581699) (lf 581699)) (node (lf 778319) (lf 127556167499880) (lf 778319) (lf 778319)) (node (lf 1153060609204125884) (lf 882808885621522468) (lf 1153060609204125884) (lf 1153060609204125884)))) (node (node (node (lf 10134560903) (lf 3195179) (lf 127554758180906) (lf 10134560903)) (node (lf 11745452171) (lf 123158187999296) (lf 11745452171) (lf 11745452171)) (node (lf 59928551710733) (lf 891817738707189768) (lf 59928551710733) (lf 59928551710733)) (node (lf 108807751488355205353373736) (lf 8117450172732132589576) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 7748434236364146507923) (lf 3277139) (lf 115460666966066) (lf 7748434236364146507923)) (node (lf 65424767508531) (lf 864776895194464284) (lf 65424767508531) (lf 65424767508531)) (node (lf 118211795902611) (lf 120952655151140) (lf 118211795902611) (lf 118211795902611)) (node (lf 140753663492304) (lf 103363488743436) (lf 140753663492304) (lf 140753663492304))) (node (node (lf 85837127663781805736230924) (lf 3383707) (lf 8560280149878373056580) (lf 85837127663781805736230924)) (node (lf 9224227823600260169882) (lf 9150593959243499175976) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 138003407790235) (lf 13154902084) (lf 138003407790235) (lf 138003407790235)) (node (lf 136905775554745) (lf 909808495837659156) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 1315106069256880132) (lf 95667980976156) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 125908377182341) (lf 1135020364117164104) (lf 125908377182341) (lf 125908377182341)) (node (lf 1153045214564941984) (lf 6789068426640514777096) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 2023663) (lf 936859778536783908) (lf 2023663) (lf 2023663)))) (node (node (node (lf 11342520455) (lf 3506487) (lf 12616958000) (lf 11342520455)) (node (lf 61026184060971) (lf 14630469708) (lf 61026184060971) (lf 61026184060971)) (node (lf 114912858300615) (lf 105012756086796) (lf 114912858300615) (lf 114912858300615)) (node (lf 7315742763) (lf 9002947931467330224136) (lf 7315742763) (lf 7315742763))) (node (node (lf 1745045) (lf 3342685) (lf 891813888537444408) (lf 1745045)) (node (lf 9076653869361651925142) (lf 8043735265026314502172) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 64327135158293) (lf 11409285162) (lf 64327135158293) (lf 64327135158293)) (node (lf 66528306159701) (lf 936825695555420172) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 121508719730829) (lf 14362894422) (lf 8117504252211544850506) (lf 121508719730829)) (node (lf 12953559197) (lf 1008906378532159542) (lf 12953559197) (lf 12953559197)) (node (lf 53332555767885) (lf 1098987173548294214) (lf 53332555767885) (lf 53332555767885)) (node (lf 16980599019) (lf 91262686642212) (lf 16980599019) (lf 16980599019))) (node (node (lf 127005875314855) (lf 11274879016) (lf 127005875314855) (lf 127005875314855)) (node (lf 98531217821735768159698950) (lf 981901273039798348) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1892547) (lf 882780298319003656) (lf 1892547) (lf 1892547)) (node (lf 17249050873) (lf 127550597431332) (lf 17249050873) (lf 17249050873)))))) (node (node (node (node (node (lf 90117) (lf 17249018081) (lf 882796790993518630) (lf 90117)) (node (lf 6715398561535624495238) (lf 119858042454056) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 963883583311200390) (lf 1008926169741606988) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1990819) (lf 990866690986508296) (lf 1990819) (lf 1990819))) (node (node (lf 5033271307) (lf 3440955) (lf 936856480001851440) (lf 5033271307)) (node (lf 131403384971431) (lf 119860592590926) (lf 131403384971431) (lf 131403384971431)) (node (lf 131405666967695) (lf 909832137485139980) (lf 131405666967695) (lf 131405666967695)) (node (lf 16040943787) (lf 9127690248) (lf 16040943787) (lf 16040943787))) (node (node (lf 1237139) (lf 3473761) (lf 114361557975096) (lf 1237139)) (node (lf 66524816023607) (lf 9298140883638609985564) (lf 66524816023607) (lf 66524816023607)) (node (lf 12544308438262509879364) (lf 105015708942384) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 13724936101522781798484) (lf 9396125708) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 8117414155484147122316) (lf 16644333688) (lf 127556905664586) (lf 8117414155484147122316)) (node (lf 2072765) (lf 1135007169977614390) (lf 2072765) (lf 2072765)) (node (lf 68725987057693) (lf 990902975072010314) (lf 68725987057693) (lf 68725987057693)) (node (lf 16846250203) (lf 990883183660941348) (lf 16846250203) (lf 16846250203)))) (node (node (node (lf 1204363) (lf 3178765) (lf 882796793678037030) (lf 1204363)) (node (lf 31339370061861) (lf 136351119769646) (lf 31339370061861) (lf 31339370061861)) (node (lf 50033081294923) (lf 8855446078252865290324) (lf 50033081294923) (lf 50033081294923)) (node (lf 134155989721284) (lf 936823494652854280) (lf 134155989721284) (lf 134155989721284))) (node (node (lf 1207006483456303108) (lf 3293509) (lf 945870276460675120) (lf 1207006483456303108)) (node (lf 11289920815357227327522) (lf 136354072559706) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 53331750395977) (lf 909832138022010900) (lf 53331750395977) (lf 53331750395977)) (node (lf 7584210991) (lf 666609717912698892) (lf 7584210991) (lf 7584210991))) (node (node (lf 828750302433935496) (lf 3195245) (lf 108864268189756) (lf 828750302433935496)) (node (lf 16711688377) (lf 9297996775047603634216) (lf 16711688377) (lf 16711688377)) (node (lf 1761367) (lf 891817741525762098) (lf 1761367) (lf 1761367)) (node (lf 9298276040563618513108) (lf 7231871355800711905300) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 1564827) (lf 13086851144) (lf 120960372670546) (lf 1564827)) (node (lf 96716463925156082222497824) (lf 1116998268757803072) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 139103322218653) (lf 14765514844) (lf 139103322218653) (lf 139103322218653)) (node (lf 139105067245789) (lf 134148203610148) (lf 139105067245789) (lf 139105067245789)))) (node (node (node (lf 10000343173) (lf 3178789) (lf 11408900138) (lf 10000343173)) (node (lf 127555698237606) (lf 113262180548666) (lf 127555698237606) (lf 127555698237606)) (node (lf 1053955576127045770) (lf 107764958093380) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 9076870068535266164902) (lf 8560117987306438590472) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 5570256915) (lf 3440975) (lf 1098999263142838320) (lf 5570256915)) (node (lf 12685090965) (lf 9150341751067296202780) (lf 12685090965) (lf 12685090965)) (node (lf 63227757764691) (lf 6375735332) (lf 63227757764691) (lf 63227757764691)) (node (lf 62129454063665) (lf 936825693676109836) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 12550627467) (lf 3424633) (lf 111063828348996) (lf 12550627467)) (node (lf 94905178124557991190806554) (lf 1008898681950797864) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 104575551798932480008470554) (lf 1098983324787834936) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 9150697582724241866934) (lf 8117396136133673811988) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 303139) (lf 1008919579315667022) (lf 303139) (lf 303139)) (node (lf 1663171) (lf 116553870311496) (lf 1663171) (lf 1663171)) (node (lf 1843297) (lf 7231754255613330292744) (lf 1843297) (lf 1843297)) (node (lf 1007727) (lf 891820483057057828) (lf 1007727) (lf 1007727)))) (node (node (node (lf 11208417415) (lf 3408175) (lf 11945787440) (lf 11208417415)) (node (lf 102816082649227) (lf 13825065032) (lf 102816082649227) (lf 102816082649227)) (node (lf 51132727140365) (lf 12818907144) (lf 51132727140365) (lf 51132727140365)) (node (lf 132506789388457) (lf 8117459179931387346952) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 10182981046450943836164) (lf 3490135) (lf 103366441533496) (lf 10182981046450943836164)) (node (lf 93696104730989123407757334) (lf 981870486714122268) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 8929206034056162730178) (lf 134153237332004) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16577896691) (lf 8117450174931155845132) (lf 16577896691) (lf 16577896691))) (node (node (lf 121506572230797) (lf 3539327) (lf 111063962566726) (lf 121506572230797)) (node (lf 68723839311901) (lf 7822257252446690033710) (lf 68723839311901) (lf 68723839311901)) (node (lf 9224371956382669815962) (lf 107764958199876) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 141303956185273) (lf 8560226080294565445652) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 30239724199943) (lf 10469605404) (lf 30239724199943) (lf 30239724199943)) (node (lf 1026937276495052932) (lf 1008923970718318664) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 876647) (lf 7674512142180183867400) (lf 876647) (lf 876647)) (node (lf 2105473) (lf 990906273405468708) (lf 2105473) (lf 2105473))))) (node (node (node (node (lf 155655) (lf 17248821441) (lf 91266713255974) (lf 155655)) (node (lf 8486322024707295297670) (lf 138549740404776) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 44535120453701) (lf 1135030259721961548) (lf 44535120453701) (lf 44535120453701)) (node (lf 7852597349) (lf 6936723444023752441864) (lf 7852597349) (lf 7852597349))) (node (node (lf 11476770955) (lf 3350935) (lf 1044942872669356080) (lf 11476770955)) (node (lf 1071961176664227982) (lf 117661971955796) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 131405532684431) (lf 1044940126306500620) (lf 131405532684431) (lf 131405532684431)) (node (lf 1126030764498567338) (lf 1044909887589253128) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 12282159251) (lf 3162467) (lf 120958627840056) (lf 12282159251)) (node (lf 11511308769138242404392) (lf 8264925063722461151272) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 134704470319301) (lf 111057050353712) (lf 134704470319301) (lf 134704470319301)) (node (lf 139104664576213) (lf 1044912086612508684) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 221207) (lf 107212853313564) (lf 115462680232016) (lf 221207)) (node (lf 532543) (lf 8265123229802647207990) (lf 532543) (lf 532543)) (node (lf 68725718491165) (lf 111057922941002) (lf 68725718491165) (lf 68725718491165)) (node (lf 2072701) (lf 936842186350477348) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1089541) (lf 3326221) (lf 114360350015526) (lf 1089541)) (node (lf 57728185999397) (lf 12214403126) (lf 57728185999397) (lf 57728185999397)) (node (lf 58829979607051) (lf 9150566962934502342742) (lf 58829979607051) (lf 58829979607051)) (node (lf 7449927719) (lf 1044909887320358920) (lf 7449927719) (lf 7449927719))) (node (node (lf 1171471) (lf 3227975) (lf 114356457701424) (lf 1171471)) (node (lf 12282388627) (lf 138553498501216) (lf 12282388627) (lf 12282388627)) (node (lf 101553901350691461298487368) (lf 945837291984273428) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 16175194319) (lf 909804095509135372) (lf 16175194319) (lf 16175194319))) (node (node (lf 101165808402568) (lf 3342701) (lf 114361826410556) (lf 101165808402568)) (node (lf 12953526441) (lf 8265006128515753967656) (lf 12953526441) (lf 12953526441)) (node (lf 135804116164807) (lf 990896933328093234) (lf 135804116164807) (lf 135804116164807)) (node (lf 8121147479) (lf 9002758786880050085908) (lf 8121147479) (lf 8121147479))) (node (node (lf 1564815) (lf 113262784528460) (lf 127558113624156) (lf 1564815)) (node (lf 869299194305118368) (lf 1008911876090331200) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1135030266232520860) (lf 1564780) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 141304224522429) (lf 846777889042399268) (lf 141304224522429) (lf 141304224522429)))) (node (node (node (lf 13221666949) (lf 3309861) (lf 101166478721066) (lf 13221666949)) (node (lf 127555698237576) (lf 138550948364346) (lf 127555698237576) (lf 127555698237576)) (node (lf 59928820162635) (lf 666607518017028104) (lf 59928820162635) (lf 59928820162635)) (node (lf 66528037642313) (lf 7674692286165279014920) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 12013707411) (lf 3211601) (lf 101167015591986) (lf 12013707411)) (node (lf 103366442500244) (lf 6863008536317934354460) (lf 103366442500244) (lf 103366442500244)) (node (lf 102158438020456222141603906) (lf 111063492804644) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 132507192074449) (lf 76973062094860) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1286173) (lf 3187075) (lf 936856481880997956) (lf 1286173)) (node (lf 102816351084699) (lf 8265096200508301541416) (lf 102816351084699) (lf 102816351084699)) (node (lf 138003542139091) (lf 12819333180) (lf 138003542139091) (lf 138003542139091)) (node (lf 13872528070710259515496) (lf 8560172037099036901396) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 1368227) (lf 1135023667417153620) (lf 1368227) (lf 1368227)) (node (lf 42336097181701) (lf 131948912148552) (lf 42336097181701) (lf 42336097181701)) (node (lf 106390194929471084095471648) (lf 76974940848136) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 2105595) (lf 990899676335603748) (lf 2105595) (lf 2105595)))) (node (node (node (lf 1122313) (lf 3195187) (lf 882806686598234160) (lf 1122313)) (node (lf 1540266) (lf 15033172040) (lf 1540266) (lf 1540266)) (node (lf 59928551661581) (lf 1044940126038065160) (lf 59928551661581) (lf 59928551661581)) (node (lf 9150666052579048063144) (lf 8560199052099731406856) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 14295408787) (lf 3490139) (lf 107764488110136) (lf 14295408787)) (node (lf 135802102669491) (lf 954848888547278876) (lf 135802102669491) (lf 135802102669491)) (node (lf 8929206034056095482002) (lf 105014769352746) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16577880275) (lf 108861046964236) (lf 16577880275) (lf 16577880275))) (node (node (lf 121506840682645) (lf 13087719478) (lf 115462009143366) (lf 121506840682645)) (node (lf 1548475) (lf 9298023799943902789678) (lf 1548475) (lf 1548475)) (node (lf 53332555816989) (lf 945864786217418822) (lf 53332555816989) (lf 53332555816989)) (node (lf 1121531563521933496) (lf 120956211920916) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 88859811120685952419553314) (lf 131951865233436) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 56630687899719) (lf 1117015860944044104) (lf 56630687899719) (lf 56630687899719)) (node (lf 1892581) (lf 8559955857719852957704) (lf 1892581) (lf 1892581)) (node (lf 8658067521) (lf 14093533220) (lf 8658067521) (lf 8658067521))))) (node (node (node (node (lf 1138821) (lf 3219847) (lf 101166210285606) (lf 1138821)) (node (lf 22542605918217) (lf 11677532206) (lf 22542605918217) (lf 22542605918217)) (node (lf 44535120453641) (lf 8855392031758801862734) (lf 44535120453641) (lf 44535120453641)) (node (lf 7315693637) (lf 8117315064743311228936) (lf 7315693637) (lf 7315693637))) (node (node (lf 11476885643) (lf 3473729) (lf 990900775847247920) (lf 11476885643)) (node (lf 62126769446953) (lf 138552693194836) (lf 62126769446953) (lf 62126769446953)) (node (lf 8781650092566125265038) (lf 81370236092436) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 68727060930637) (lf 6272559594774731063308) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 14429905047) (lf 3342691) (lf 990893080339775544) (lf 14429905047)) (node (lf 1515703) (lf 819747496258879528) (lf 1515703) (lf 1515703)) (node (lf 121510330671253) (lf 778288) (lf 121510330671253) (lf 121510330671253)) (node (lf 16980582645) (lf 882786895388770324) (lf 16980582645) (lf 16980582645))) (node (node (lf 86441664369572614215221262) (lf 107213658619944) (lf 120960238452816) (lf 86441664369572614215221262)) (node (lf 1581247) (lf 1135009369000837178) (lf 1581247) (lf 1581247)) (node (lf 123709890978005) (lf 14093639762) (lf 123709890978005) (lf 123709890978005)) (node (lf 68727329235005) (lf 107756703318052) (lf 68727329235005) (lf 68727329235005)))) (node (node (node (lf 4630585349) (lf 3326229) (lf 120957419880486) (lf 4630585349)) (node (lf 57727649128457) (lf 119858981978166) (lf 57727649128457) (lf 57727649128457)) (node (lf 99740291233316286277107722) (lf 9298167937122211463254) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16577798375) (lf 97865662087176) (lf 16577798375) (lf 16577798375))) (node (node (lf 11745222791) (lf 3162443) (lf 115455969345584) (lf 11745222791)) (node (lf 16308920467) (lf 6715371533333206204444) (lf 16308920467) (lf 16308920467)) (node (lf 12396716473473078771784) (lf 990873288258060308) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 16040911055) (lf 1044912086343516172) (lf 16040911055) (lf 16040911055))) (node (node (lf 6107144219) (lf 3539313) (lf 127555966140476) (lf 6107144219)) (node (lf 1531963) (lf 92364077596712) (lf 1531963) (lf 1531963)) (node (lf 1108007568553951430) (lf 909832140437930040) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16712130791) (lf 936830091722620948) (lf 16712130791) (lf 16712130791))) (node (node (lf 6509830173) (lf 123156241842252) (lf 134155988795496) (lf 6509830173)) (node (lf 1153027620231119008) (lf 8265096213702441074752) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 794719) (lf 1044956072647655516) (lf 794719) (lf 794719)) (node (lf 9445872513900345000124) (lf 12348489764) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 4764803079) (lf 3260711) (lf 936842188229836842) (lf 4764803079)) (node (lf 10994736874783047434250) (lf 116561118134336) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 42336231399437) (lf 860285394489851912) (lf 42336231399437) (lf 42336231399437)) (node (lf 108807751488355205487820840) (lf 7674728314962298044424) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 12013756563) (lf 3162451) (lf 108863597101106) (lf 12013756563)) (node (lf 134153036562580) (lf 837755297430192156) (lf 134153036562580) (lf 134153036562580)) (node (lf 102158438020456222074355730) (lf 1564708) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 132507124957392) (lf 828739304498331660) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 85837127663781805736280084) (lf 3416479) (lf 127556503011396) (lf 85837127663781805736280084)) (node (lf 9224227824150620029098) (lf 9298122875837170237480) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 138003542139035) (lf 891820491177246788) (lf 138003542139035) (lf 138003542139035)) (node (lf 13872528070710259417144) (lf 9002902902068126203924) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 1315106069458231330) (lf 1117015863829921888) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 97926681079912863791333380) (lf 981897974504865864) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 141302345474209) (lf 666607514057605128) (lf 141302345474209) (lf 141302345474209)) (node (lf 2056439) (lf 936857579513495588) (lf 2056439) (lf 2056439)))) (node (node (node (lf 9740205152082650513412) (lf 3326259) (lf 1044936275599491120) (lf 9740205152082650513412)) (node (lf 1540236) (lf 13825065036) (lf 1540236) (lf 1540236)) (node (lf 44535523139655) (lf 860268902083624972) (lf 44535523139655) (lf 44535523139655)) (node (lf 1117024664621449384) (lf 8117504215927661133832) (lf 1117024664621449384) (lf 1117024664621449384))) (node (node (lf 14295474325) (lf 3244381) (lf 7674737348549831868472) (lf 14295474325)) (node (lf 135801968418983) (lf 1116978477548535836) (lf 135801968418983) (lf 135801968418983)) (node (lf 51132995624981) (lf 909832139498405930) (lf 51132995624981) (lf 51132995624981)) (node (lf 16309182643) (lf 909804097791148044) (lf 16309182643) (lf 16309182643))) (node (node (lf 103914386137229) (lf 1597512) (lf 134153707094086) (lf 103914386137229)) (node (lf 16980091067) (lf 837769591349788726) (lf 16980091067) (lf 16980091067)) (node (lf 68725718605901) (lf 1044943978019749958) (lf 68725718605901) (lf 68725718605901)) (node (lf 8389615675) (lf 8560280123490093989908) (lf 8389615675) (lf 8389615675))) (node (node (lf 96218610196615) (lf 100066832859176) (lf 96218610196615) (lf 96218610196615)) (node (lf 98530627489893313900199942) (lf 954876376337989708) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1876131) (lf 74770012209160) (lf 1876131) (lf 1876131)) (node (lf 8657969249) (lf 16375513124) (lf 8657969249) (lf 8657969249))))) (node (node (node (node (lf 1138823) (lf 3318163) (lf 8560136018197622521894) (lf 1138823)) (node (lf 57727649128487) (lf 117659421818926) (lf 57727649128487) (lf 57727649128487)) (node (lf 57729259970569) (lf 9298167932724164952142) (lf 57729259970569) (lf 57729259970569)) (node (lf 6778560549) (lf 801715503818473480) (lf 6778560549) (lf 6778560549))) (node (node (lf 1155085) (lf 3178821) (lf 990902974870536240) (lf 1155085)) (node (lf 1466419) (lf 136353804124246) (lf 1466419) (lf 1466419)) (node (lf 53331750412365) (lf 860285395295158292) (lf 53331750412365) (lf 53331750412365)) (node (lf 13429788191944845590604) (lf 7453151215494289850380) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 10805747849) (lf 3260777) (lf 7674728343549600366652) (lf 10805747849)) (node (lf 136901614297257) (lf 7084387486198430908456) (lf 136901614297257) (lf 136901614297257)) (node (lf 990909030104334484) (lf 7248535600) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 139104664461525) (lf 1044916484390027284) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1564833) (lf 1008906383028650038) (lf 990906274479308880) (lf 1564833)) (node (lf 1581121) (lf 9298167921729048674362) (lf 1581121) (lf 1581121)) (node (lf 121510733455517) (lf 1044950569250971730) (lf 121510733455517) (lf 121510733455517)) (node (lf 114852675792889672658288700) (lf 393252) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 2483200005) (lf 3522845) (lf 1044926380263669798) (lf 2483200005)) (node (lf 128105521160359) (lf 138550679928886) (lf 128105521160359) (lf 128105521160359)) (node (lf 129206509461643) (lf 9150666044325327929434) (lf 129206509461643) (lf 129206509461643)) (node (lf 16040911015) (lf 7305739390291907379208) (lf 16040911015) (lf 16040911015))) (node (node (lf 1204243) (lf 3342667) (lf 884784) (lf 1204243)) (node (lf 16443187379) (lf 756690504405811228) (lf 16443187379) (lf 16443187379)) (node (lf 131956429430990) (lf 1098983322371915796) (lf 131956429430990) (lf 131956429430990)) (node (lf 1974385) (lf 747674511205515276) (lf 1974385) (lf 1974385))) (node (node (lf 12550643867) (lf 3342709) (lf 108864805060676) (lf 12550643867)) (node (lf 94902964506261946789871642) (lf 1116985074618269736) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 9076798001593970114710) (lf 14966784056) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16577880247) (lf 1044916484390125588) (lf 16577880247) (lf 16577880247))) (node (node (lf 15100813469) (lf 136352529055820) (lf 1099005860212736104) (lf 15100813469)) (node (lf 614467) (lf 9298140903429819285568) (lf 614467) (lf 614467)) (node (lf 1843423) (lf 127550597431391) (lf 1843423) (lf 1843423)) (node (lf 1056891) (lf 936852081955274788) (lf 1056891) (lf 1056891)))) (node (node (node (lf 11208302727) (lf 3244331) (lf 11409391658) (lf 11208302727)) (node (lf 15772016811) (lf 131954281152576) (lf 15772016811) (lf 15772016811)) (node (lf 51132727140421) (lf 909832137216704520) (lf 51132727140421) (lf 51132727140421)) (node (lf 136905372803303) (lf 8560172030501967134728) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 1220629) (lf 3293523) (lf 120958225186866) (lf 1220629)) (node (lf 30239992635415) (lf 864776895462899740) (lf 30239992635415) (lf 30239992635415)) (node (lf 120410819158163) (lf 127556167467044) (lf 120410819158163) (lf 120410819158163)) (node (lf 1990771) (lf 846753703007846412) (lf 1990771) (lf 1990771))) (node (node (lf 86322065875085) (lf 3408255) (lf 990899677409542212) (lf 86322065875085)) (node (lf 1548349) (lf 9298167911833444024360) (lf 1548349) (lf 1548349)) (node (lf 9224371956933029675210) (lf 13154115652) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 136905775456441) (lf 9002920916466635718676) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1368103) (lf 100066027552796) (lf 1368103) (lf 1368103)) (node (lf 125358554259650) (lf 1008922871206674504) (lf 125358554259650) (lf 125358554259650)) (node (lf 1153045214564843680) (lf 6936642379230459625480) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 2023615) (lf 13556596772) (lf 2023615) (lf 2023615)))) (node (node (node (lf 11342520453) (lf 3277113) (lf 990895278289027120) (lf 11342520453)) (node (lf 26941189316623) (lf 15033172044) (lf 26941189316623) (lf 26941189316623)) (node (lf 131405666967755) (lf 860285394758287372) (lf 131405666967755) (lf 131405666967755)) (node (lf 7449960523) (lf 115457848393736) (lf 7449960523) (lf 7449960523))) (node (node (lf 10537312389) (lf 3318163) (lf 7674755362948341383224) (lf 10537312389)) (node (lf 9076653869361651826838) (lf 8265096193911231774748) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 64327672045637) (lf 990896932791222314) (lf 64327672045637) (lf 64327672045637)) (node (lf 68727597867109) (lf 9002947933666353479692) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 6936696433977169445004) (lf 14631067738) (lf 936859780415881290) (lf 6936696433977169445004)) (node (lf 16980123837) (lf 1116992771199664182) (lf 16980123837) (lf 16980123837)) (node (lf 68725987057749) (lf 945866985240674378) (lf 68725987057749) (lf 68725987057749)) (node (lf 16980599003) (lf 846767993437601828) (lf 16980599003) (lf 16980599003))) (node (node (lf 100617059360903) (lf 11274911784) (lf 100617059360903) (lf 100617059360903)) (node (lf 127008023109831) (lf 1008922871206674508) (lf 127008023109831) (lf 127008023109831)) (node (lf 1892515) (lf 891787497707962376) (lf 1892515) (lf 1892515)) (node (lf 17249050865) (lf 1099005860212703268) (lf 17249050865) (lf 17249050865)))))) (node (node (node (node (node (lf 155653) (lf 17249018049) (lf 945847186716229670) (lf 155653)) (node (lf 8486322024707362447522) (lf 123156577386536) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1035941177349128326) (lf 1117012562409111628) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 8929278100447367282850) (lf 1044909887320260616) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 5033517067) (lf 3506491) (lf 945863679390810160) (lf 5033517067)) (node (lf 855780147877691534) (lf 123159127523406) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 131405532717255) (lf 945860934504169484) (lf 131405532717255) (lf 131405532717255)) (node (lf 16846250187) (lf 134149546344456) (lf 16846250187) (lf 16846250187))) (node (node (lf 1237127) (lf 3490145) (lf 8560226100085774745656) (lf 1237127)) (node (lf 66524279136297) (lf 9150593952646429409308) (lf 66524279136297) (lf 66524279136297)) (node (lf 121510330785989) (lf 107764957872176) (lf 121510330785989) (lf 121510330785989)) (node (lf 139104933028083) (lf 134149814779916) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 8117414157133615890572) (lf 16644595832) (lf 13556875338) (lf 8117414157133615890572)) (node (lf 16980091037) (lf 7896134305132256542774) (lf 16980091037) (lf 16980091037)) (node (lf 68725718556749) (lf 1044946177043005514) (lf 68725718556749) (lf 68725718556749)) (node (lf 16846250171) (lf 1044926379994693668) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 1335435) (lf 3244301) (lf 9002893904764476096550) (lf 1335435)) (node (lf 26940786647049) (lf 138550143057966) (lf 26940786647049) (lf 26940786647049)) (node (lf 58829174317131) (lf 9298167936022699835476) (lf 58829174317131) (lf 58829174317131)) (node (lf 1892455) (lf 945830694041813000) (lf 1892455) (lf 1892455))) (node (node (lf 10537246859) (lf 3342661) (lf 13959299120) (lf 10537246859)) (node (lf 11289920813158002606098) (lf 138553095848026) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 62127843418185) (lf 909808494965243924) (lf 62127843418185) (lf 62127843418185)) (node (lf 7449731119) (lf 9002677717688710758412) (lf 7449731119) (lf 7449731119))) (node (node (lf 87970997764232) (lf 3244397) (lf 7674755365147364638780) (lf 87970997764232)) (node (lf 1515689) (lf 864783492264230952) (lf 1515689) (lf 1515689)) (node (lf 12618104422856248672326) (lf 909832140035276850) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 2023543) (lf 7674593213570546450452) (lf 2023543) (lf 2023543))) (node (node (lf 1826971) (lf 113262784528456) (lf 127557442535506) (lf 1826971)) (node (lf 96718788228421268288241696) (lf 1135012667535720512) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 139103053717661) (lf 14764728412) (lf 139103053717661) (lf 139103053717661)) (node (lf 139105067245757) (lf 882803388063301668) (lf 139105067245757) (lf 139105067245757)))) (node (node (node (lf 13221568645) (lf 3195173) (lf 990885382684278826) (lf 13221568645)) (node (lf 127554691580040) (lf 123157785346106) (lf 127554691580040) (lf 127554691580040)) (node (lf 1053962173196812426) (lf 1564767) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 1908841) (lf 828737105475076104) (lf 1908841) (lf 1908841))) (node (node (lf 5570453523) (lf 3457359) (lf 127550597431344) (lf 5570453523)) (node (lf 16443220153) (lf 9297915703657241051164) (lf 16443220153) (lf 16443220153)) (node (lf 63228026200147) (lf 105015306240036) (lf 63228026200147) (lf 63228026200147)) (node (lf 111225898279995991999184944) (lf 9395634188) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 14698111115) (lf 3449251) (lf 909834884116725828) (lf 14698111115)) (node (lf 103916399648939) (lf 1080956277062467624) (lf 103916399648939) (lf 103916399648939)) (node (lf 104576584825608357357961242) (lf 882810542942093372) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2039929) (lf 103364025614356) (lf 2039929) (lf 2039929))) (node (node (lf 319523) (lf 981901280086278228) (lf 319523) (lf 319523)) (node (lf 1728707) (lf 117653516157000) (lf 1728707) (lf 1728707)) (node (lf 12987084341976450695248) (lf 7305541231908302716936) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 1007711) (lf 909834881834975268) (lf 1007711) (lf 1007711)))) (node (node (node (lf 13355901063) (lf 3211569) (lf 990889780730806320) (lf 13355901063)) (node (lf 8633913991695749628042) (lf 14227767368) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 59928820162573) (lf 9127583752) (lf 59928820162573) (lf 59928820162573)) (node (lf 136904835899561) (lf 9002902895471056437256) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 1243039678521843716) (lf 3539287) (lf 7305793459875714990136) (lf 1243039678521843716)) (node (lf 93696104730988573316399126) (lf 1008892084880998428) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 8043744303020015894674) (lf 882796792805621798) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16846332147) (lf 8560172032700990390284) (lf 16846332147) (lf 16846332147))) (node (node (lf 121508719730843) (lf 13087604776) (lf 114362497499206) (lf 121508719730843)) (node (lf 1423205656064114716) (lf 9297996778346138517550) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 1810525) (lf 107759388057668) (lf 1810525) (lf 1810525)) (node (lf 1153058410315284712) (lf 936830093601931284) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 56628540203047) (lf 113260167282716) (lf 56628540203047) (lf 56628540203047)) (node (lf 1630279) (lf 1008926169741606984) (lf 1630279) (lf 1630279)) (node (lf 942183) (lf 7748299118475156291592) (lf 942183) (lf 942183)) (node (lf 8658067577) (lf 1044949469739221028) (lf 8658067577) (lf 8658067577))))) (node (node (node (node (lf 155659) (lf 9482761497348356702400) (lf 1098969576328527910) (lf 155659)) (node (lf 1384489) (lf 100067235512366) (lf 1384489) (lf 1384489)) (node (lf 57729259987013) (lf 1117024657037197388) (lf 57729259987013) (lf 57729259987013)) (node (lf 7047258181) (lf 7231871349203642138632) (lf 7047258181) (lf 7047258181))) (node (node (lf 13624254603) (lf 3375425) (lf 107759387836464) (lf 13624254603)) (node (lf 35737416622121) (lf 123159530176596) (lf 35737416622121) (lf 35737416622121)) (node (lf 8781650092566125297862) (lf 76973062479884) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 62129722712141) (lf 9003056017858387312648) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 14429642899) (lf 3195235) (lf 127555697705016) (lf 14429642899)) (node (lf 1405189058262908968) (lf 9297942731852075089960) (lf 1405189058262908968) (lf 1405189058262908968)) (node (lf 117112149942421) (lf 115461539381296) (lf 117112149942421) (lf 117112149942421)) (node (lf 16980549875) (lf 1098955282677858316) (lf 16980549875) (lf 16980549875))) (node (node (lf 221199) (lf 954870333855924252) (lf 8117513262709334491216) (lf 221199)) (node (lf 516155) (lf 864793387868880954) (lf 516155) (lf 516155)) (node (lf 105181121531399715726983244) (lf 13959422032) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 70926889558125) (lf 97859890708516) (lf 70926889558125) (lf 70926889558125)))) (node (node (node (lf 872488965) (lf 3178773) (lf 936839989206581286) (lf 872488965)) (node (lf 57727112224777) (lf 12214435894) (lf 57727112224777) (lf 57727112224777)) (node (lf 99740291233317385855918146) (lf 9298140915524447191126) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 7986798631) (lf 74774038839304) (lf 7986798631) (lf 7986798631))) (node (node (lf 5301985295) (lf 3260743) (lf 1098992666072973360) (lf 5301985295)) (node (lf 16308953267) (lf 136355548954736) (lf 16308953267) (lf 16308953267)) (node (lf 12396644407632502292552) (lf 12819005460) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 16175194287) (lf 936825693676011532) (lf 16175194287) (lf 16175194287))) (node (node (lf 101165808386184) (lf 3285391) (lf 936852083834486844) (lf 101165808386184)) (node (lf 136902151184553) (lf 8855301938875533361192) (lf 136902151184553) (lf 136902151184553)) (node (lf 118211661586583) (lf 1044940128856637490) (lf 118211661586583) (lf 118211661586583)) (node (lf 8121147447) (lf 93468420816916) (lf 8121147447) (lf 8121147447))) (node (node (lf 8191210140627507527822) (lf 116561319460940) (lf 14764834908) (lf 8191210140627507527822)) (node (lf 1153027620231151800) (lf 1116998268757835840) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1135028616763703452) (lf 884831) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 139104664395965) (lf 882806686598234148) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 882786900221427845) (lf 3326245) (lf 107763548586026) (lf 882786900221427845)) (node (lf 1400875) (lf 12885491776) (lf 1400875) (lf 1400875)) (node (lf 44535388921869) (lf 105012487553032) (lf 44535388921869) (lf 44535388921869)) (node (lf 66528037642281) (lf 103363220307976) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 14161191059) (lf 3244369) (lf 103366038880306) (lf 14161191059)) (node (lf 134153036562610) (lf 819740898920677404) (lf 134153036562610) (lf 134153036562610)) (node (lf 102157552558725185994768402) (lf 111057050353700) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 141303419314385) (lf 7231952416195958210572) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 33537050976269) (lf 3219847) (lf 9002947964452679057476) (lf 33537050976269)) (node (lf 138001260109995) (lf 8855392010868080934952) (lf 138001260109995) (lf 138001260109995)) (node (lf 121510733439131) (lf 12617244732) (lf 121510733439131) (lf 121510733439131)) (node (lf 113643749955258445950943288) (lf 7674737328758622568468) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 1400995) (lf 1008926174237950042) (lf 1400995) (lf 1400995)) (node (lf 55531042054213) (lf 136347495530568) (lf 55531042054213) (lf 55531042054213)) (node (lf 12987084341976450596896) (lf 8117197971152999383048) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 2105591) (lf 1044942872669356068) (lf 2105591) (lf 2105591)))) (node (node (node (lf 1188972292462395396) (lf 3227955) (lf 936849882931986480) (lf 1188972292462395396)) (node (lf 1392780) (lf 16107044936) (lf 1392780) (lf 1392780)) (node (lf 59929625468941) (lf 105012488142856) (lf 59929625468941) (lf 59929625468941)) (node (lf 1080992019110461608) (lf 909801898767892488) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 10537312403) (lf 3539291) (lf 8117450199120411656248) (lf 10537312403)) (node (lf 101717107859607) (lf 963856087936237596) (lf 101717107859607) (lf 101717107859607)) (node (lf 1744981) (lf 860285396771553322) (lf 1744981) (lf 1744981)) (node (lf 16577880243) (lf 7674755338759085572108) (lf 16577880243) (lf 16577880243))) (node (node (lf 103914654638221) (lf 12886237248) (lf 120959567364166) (lf 103914654638221)) (node (lf 12685107357) (lf 1008901980485681198) (lf 12685107357) (lf 12685107357)) (node (lf 51133398294605) (lf 945864779774967878) (lf 51133398294605) (lf 51133398294605)) (node (lf 1153058410315186360) (lf 127553281785876) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 88859811084653856798556166) (lf 136349911810076) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 47833655336967) (lf 1135030259721961544) (lf 47833655336967) (lf 47833655336967)) (node (lf 1925349) (lf 666607518889443336) (lf 1925349) (lf 1925349)) (node (lf 8658034801) (lf 14764703780) (lf 8658034801) (lf 8658034801))))) (node (node (node (node (lf 1204357) (lf 3252619) (lf 8117396146029278461990) (lf 1204357)) (node (lf 57727112241189) (lf 11677564974) (lf 57727112241189) (lf 57727112241189)) (node (lf 57729259986953) (lf 9150548944137946316878) (lf 57729259986953) (lf 57729259986953)) (node (lf 7315693605) (lf 8560036922513145774088) (lf 7315693605) (lf 7315693605))) (node (node (lf 13624369291) (lf 3506497) (lf 108858899480624) (lf 13624369291)) (node (lf 11216124835161333678120) (lf 119861129461846) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 8781650092016033906830) (lf 860280997248581652) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 13429788193594314408036) (lf 6567707499954620760076) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 10134659209) (lf 3178857) (lf 9003002001051137835064) (lf 10134659209)) (node (lf 16711622839) (lf 8264961092519480180776) (lf 16711622839) (lf 16711622839)) (node (lf 134705007206549) (lf 120959097602096) (lf 134705007206549) (lf 134705007206549)) (node (lf 136905641205973) (lf 936830091722522644) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 1319067) (lf 927848736896958504) (lf 127557308317776) (lf 1319067)) (node (lf 1564859) (lf 8043744288718243676218) (lf 1564859) (lf 1564859)) (node (lf 139103322218715) (lf 990907379560972370) (lf 139103322218715) (lf 139103322218715)) (node (lf 68726792364093) (lf 108856349163556) (lf 68726792364093) (lf 68726792364093)))) (node (node (node (lf 1409392645) (lf 3375389) (lf 127554489745446) (lf 1409392645)) (node (lf 57728185999369) (lf 123157516910646) (lf 57728185999369) (lf 57728185999369)) (node (lf 99740291233317385788735498) (lf 8855446081551400173658) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 15638257863) (lf 8560090965708674318344) (lf 15638257863) (lf 15638257863))) (node (node (lf 13892706439) (lf 3195211) (lf 1098993765584617520) (lf 13892706439)) (node (lf 8929061901273685835922) (lf 6862945485923151052828) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 132506252353743) (lf 1044940126843371540) (lf 132506252353743) (lf 132506252353743)) (node (lf 16040911023) (lf 76973061996556) (lf 16040911023) (lf 16040911023))) (node (node (lf 6107389979) (lf 3178869) (lf 12617351228) (lf 6107389979)) (node (lf 33539064487979) (lf 954855485617012776) (lf 33539064487979) (lf 33539064487979)) (node (lf 999917328870719638) (lf 945860937456959544) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16712130775) (lf 945837291111579668) (lf 16712130775) (lf 16712130775))) (node (node (lf 6510092321) (lf 123158389325900) (lf 16375513196) (lf 6510092321)) (node (lf 1597507) (lf 8043744292016778559552) (lf 1597507) (lf 1597507)) (node (lf 778331) (lf 120959097733212) (lf 778331) (lf 778331)) (node (lf 1153060609606779068) (lf 990893079265738788) (lf 1153060609606779068) (lf 1153060609606779068)))) (node (node (node (lf 4765048839) (lf 3424553) (lf 9002947950159027896362) (lf 4765048839)) (node (lf 10994736881380117200906) (lf 117660629778496) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 59929625469003) (lf 860288693024784392) (lf 59929625469003) (lf 59929625469003)) (node (lf 108807456308923179341512744) (lf 7748515291257270468616) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 14161240211) (lf 3195219) (lf 9002920932959310135346) (lf 14161240211)) (node (lf 1499191) (lf 8264979100320919928860) (lf 1499191) (lf 1499191)) (node (lf 120410953392339) (lf 778276) (lf 120410953392339) (lf 120410953392339)) (node (lf 140753663541456) (lf 7231970430594467725324) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 85837127663781805736280076) (lf 3539325) (lf 13154222148) (lf 85837127663781805736280076)) (node (lf 9224227824150620029082) (lf 8265123222106065813544) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 138003407855819) (lf 909834883244310596) (lf 138003407855819) (lf 138003407855819)) (node (lf 13872528070710125199416) (lf 7674755343157132083220) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 10773348921001831055364) (lf 1135030262339436640) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 97926681115941660810297348) (lf 1008919572671742024) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1153045214564942032) (lf 666607514862911496) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 2056431) (lf 13288128548) (lf 2056431) (lf 2056431)))) (node (node (node (lf 1188989886728839174) (lf 3359031) (lf 101162317971504) (lf 1188989886728839174)) (node (lf 1433647) (lf 14227767372) (lf 1433647) (lf 1433647)) (node (lf 100949364644900102929465358) (lf 105012755988492) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1925227) (lf 8560226073697495678984) (lf 1925227) (lf 1925227))) (node (node (lf 1220741) (lf 3277149) (lf 108863999754296) (lf 1220741)) (node (lf 7010591510958326464662) (lf 1134992876326453276) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 64327135158341) (lf 945860936517435434) (lf 64327135158341) (lf 64327135158341)) (node (lf 9224480056519836713138) (lf 114358605185036) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 121506572181645) (lf 1335372) (lf 8560280150977884684358) (lf 121506572181645)) (node (lf 139100906021021) (lf 864791188845625398) (lf 139100906021021) (lf 139100906021021)) (node (lf 51133398229021) (lf 108864469827654) (lf 51133398229021) (lf 51133398229021)) (node (lf 8255135803) (lf 9003056024455457079316) (lf 8255135803) (lf 8255135803))) (node (node (lf 127005338443943) (lf 102265856147496) (lf 127005338443943) (lf 127005338443943)) (node (lf 98531217785703672605851654) (lf 1008919572671742028) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1925351) (lf 828737101985251336) (lf 1925351) (lf 1925351)) (node (lf 8657969217) (lf 120953527566372) (lf 8657969217) (lf 8657969217))))) (node (node (node (node (lf 1204359) (lf 3350935) (lf 7748515307749944885286) (lf 1204359)) (node (lf 31338833174537) (lf 119858445107246) (lf 31338833174537) (lf 31338833174537)) (node (lf 57729796874249) (lf 8265105231896812109908) (lf 57729796874249) (lf 57729796874249)) (node (lf 16443580645) (lf 828737101985349640) (lf 16443580645) (lf 16443580645))) (node (node (lf 1207006482449645572) (lf 3195205) (lf 1044946171204288560) (lf 1207006482449645572)) (node (lf 63225610002451) (lf 138552827412566) (lf 63225610002451) (lf 63225610002451)) (node (lf 62127843434573) (lf 860288693830090772) (lf 62127843434573) (lf 62127843434573)) (node (lf 13429788193594314358860) (lf 7674512144379207122956) (lf 13429788193594314358860) (lf 13429788193594314358860))) (node (node (lf 12416458901) (lf 3309929) (lf 107764756545596) (lf 12416458901)) (node (lf 16711622839) (lf 837761894499958824) (lf 16711622839) (lf 16711622839)) (node (lf 1098999269653364884) (lf 134153237332016) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16980549861) (lf 81371108507668) (lf 16980549861) (lf 16980549861))) (node (node (lf 1826977) (lf 107214866579514) (lf 9003002014245277368400) (lf 1826977)) (node (lf 35738222010417) (lf 105558217130048) (lf 35738222010417) (lf 35738222010417)) (node (lf 139103053766813) (lf 115461539594322) (lf 139103053766813) (lf 139103053766813)) (node (lf 114852675792889672121417788) (lf 120952453464100) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 4630683653) (lf 3359007) (lf 1098969576329019430) (lf 4630683653)) (node (lf 128104447402121) (lf 105565599039546) (lf 128104447402121) (lf 128104447402121)) (node (lf 129207314768011) (lf 9298240000213807661152) (lf 129207314768011) (lf 129207314768011)) (node (lf 16577781959) (lf 7453313342881852227592) (lf 16577781959) (lf 16577781959))) (node (node (lf 3422724115) (lf 3391821) (lf 16375513136) (lf 3422724115)) (node (lf 12685041813) (lf 7822176177757792567324) (lf 12685041813) (lf 12685041813)) (node (lf 16107962577) (lf 105014769303588) (lf 16107962577) (lf 16107962577)) (node (lf 62129722695761) (lf 828739301008605196) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 14698127515) (lf 3252619) (lf 8117459212916736180292) (lf 14698127515)) (node (lf 94905178124558541550665770) (lf 1134999473396187176) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1794139) (lf 990896933730746424) (lf 1794139) (lf 1794139)) (node (lf 16577781975) (lf 81371108605972) (lf 16577781975) (lf 16577781975))) (node (node (lf 1581217) (lf 138546787221571) (lf 1581217) (lf 1581217)) (node (lf 680003) (lf 8855446067257749012544) (lf 680003) (lf 680003)) (node (lf 1827035) (lf 1099005865245966440) (lf 1827035) (lf 1827035)) (node (lf 1056887) (lf 12616957988) (lf 1056887) (lf 1056887)))) (node (node (node (lf 13355786375) (lf 3260715) (lf 1098971775352274986) (lf 13355786375)) (node (lf 12550758539) (lf 136352327729216) (lf 12550758539) (lf 12550758539)) (node (lf 59928820162629) (lf 909801897895477256) (lf 59928820162629) (lf 59928820162629)) (node (lf 132506789404841) (lf 882780301003620360) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 1243008891726479364) (lf 3342675) (lf 11946262578) (lf 1243008891726479364)) (node (lf 65424633258023) (lf 85767007830044) (lf 65424633258023) (lf 65424633258023)) (node (lf 133605361377491) (lf 127550328922148) (lf 133605361377491) (lf 133605361377491)) (node (lf 7852679251) (lf 7453367388276404027404) (lf 7852679251) (lf 7852679251))) (node (node (lf 103914386186389) (lf 3441023) (lf 1044942872938086468) (lf 103914386186389)) (node (lf 35738222026781) (lf 9298239969427482083368) (lf 35738222026781) (lf 35738222026781)) (node (lf 8191345281055680184474) (lf 990899676537126980) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 141303956283625) (lf 7748569341049868779540) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 30239724216359) (lf 102265050841116) (lf 30239724216359) (lf 30239724216359)) (node (lf 116561454579844) (lf 1080980466318344264) (lf 116561454579844) (lf 116561454579844)) (node (lf 843877) (lf 7231790284410349322248) (lf 843877) (lf 843877)) (node (lf 1958111) (lf 990902974870536228) (lf 1958111) (lf 1958111)))) (node (node (node (lf 92368171745412) (lf 3326265) (lf 103361341259824) (lf 92368171745412)) (node (lf 91277957943850287122169870) (lf 16107044940) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 114912858300559) (lf 860288693293219852) (lf 114912858300559) (lf 114912858300559)) (node (lf 8255266891) (lf 9002956938666584981512) (lf 8255266891) (lf 8255266891))) (node (node (lf 14295474325) (lf 3375457) (lf 111063023042616) (lf 14295474325)) (node (lf 9076653868811560468630) (lf 9298113862040845713436) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 51132995510293) (lf 105014769844266) (lf 51132995510293) (lf 51132995510293)) (node (lf 68727597867093) (lf 115458116829196) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 8117288054694580748428) (lf 15033720928) (lf 9002947967751213940810) (lf 8117288054694580748428)) (node (lf 16980123837) (lf 1135007169977581622) (lf 16980123837) (lf 16980123837)) (node (lf 53332555767837) (lf 945866978798223434) (lf 53332555767837) (lf 53332555767837)) (node (lf 16980598971) (lf 882796790993436708) (lf 16980598971) (lf 16980598971))) (node (node (lf 127005875364007) (lf 113260972589096) (lf 127005875364007) (lf 127005875364007)) (node (lf 118211393151111) (lf 1135023662652096588) (lf 118211393151111) (lf 118211393151111)) (node (lf 1990891) (lf 909801896485879816) (lf 1990891) (lf 1990891)) (node (lf 17249050849) (lf 134148204101668) (lf 17249050849) (lf 17249050849)))))) (node (node (node (node (node (lf 286725) (lf 17248952545) (lf 11140464678) (lf 286725)) (node (lf 8486285992611741450374) (lf 131952670539816) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1035945575395639430) (lf 1135026961187029068) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1876069) (lf 74774038741000) (lf 1876069) (lf 1876069))) (node (node (lf 9597722763) (lf 3522875) (lf 13153894448) (lf 9597722763)) (node (lf 1071961176664260774) (lf 131955220676686) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 113813078204559) (lf 12818939916) (lf 113813078204559) (lf 113813078204559)) (node (lf 16846250155) (lf 8560280116893024223240) (lf 16846250155) (lf 16846250155))) (node (node (lf 1499287) (lf 3514795) (lf 936849884811231288) (lf 1499287)) (node (lf 66524816023593) (lf 9298167905236374257692) (lf 66524816023593) (lf 66524816023593)) (node (lf 134705007206611) (lf 108864469516336) (lf 134705007206611) (lf 134705007206611)) (node (lf 136905641320661) (lf 8560280119092047478796) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 270359) (lf 16913031292) (lf 134153975529546) (lf 270359)) (node (lf 16980091037) (lf 8043744286519220420662) (lf 16980091037) (lf 16980091037)) (node (lf 51132995575837) (lf 1044946171204460618) (lf 51132995575837) (lf 51132995575837)) (node (lf 16846119099) (lf 91266713174052) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 1597579) (lf 3260685) (lf 108862791794726) (lf 1597579)) (node (lf 57727649128485) (lf 102266795671606) (lf 57727649128485) (lf 57727649128485)) (node (lf 58829979623499) (lf 9150666041026793046100) (lf 58829979623499) (lf 58829979623499)) (node (lf 7047274567) (lf 9127198728) (lf 7047274567) (lf 7047274567))) (node (node (lf 10537246853) (lf 3162439) (lf 990906273405468720) (lf 10537246853)) (node (lf 11289920815357025861650) (lf 131956428636256) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 62128917192781) (lf 936853735786283028) (lf 62128917192781) (lf 62128917192781)) (node (lf 16175194347) (lf 76969035464716) (lf 16175194347) (lf 16175194347))) (node (node (lf 101165808402580) (lf 3260781) (lf 111063291478076) (lf 101165808402580)) (node (lf 16711622825) (lf 864783492532666408) (lf 16711622825) (lf 16711622825)) (node (lf 12618104422856248672278) (lf 12819251250) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 8121147507) (lf 7748380189865518874644) (lf 8121147507) (lf 8121147507))) (node (node (lf 1237135) (lf 123156241842248) (lf 14093746258) (lf 1237135)) (node (lf 96718788228421268288176160) (lf 963875879145537600) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 1135030266232520916) (lf 15570821224) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 139105067049149) (lf 936846584397053988) (lf 139105067049149) (lf 139105067049149)))) (node (node (node (lf 10000375941) (lf 3227941) (lf 93465736511530) (lf 10000375941)) (node (lf 1044936279962468488) (lf 131953878499386) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 8634058124478159274122) (lf 12818677855) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 62129454243913) (lf 7231970428395444469768) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 10134659219) (lf 3490127) (lf 1099005860212703280) (lf 10134659219)) (node (lf 16443187349) (lf 6862972507520915324956) (lf 16443187349) (lf 16443187349)) (node (lf 50033483997203) (lf 107764957872164) (lf 50033483997203) (lf 50033483997203)) (node (lf 111225898279995991998988336) (lf 990868890009862156) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 14698373275) (lf 3506553) (lf 114362363281476) (lf 14698373275)) (node (lf 103916399583387) (lf 1116985074618302504) (lf 103916399583387) (lf 103916399583387)) (node (lf 104576584825608357357895706) (lf 882808887433527356) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 66528440393785) (lf 7674728321559367811092) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 352291) (lf 1008922875703066708) (lf 352291) (lf 352291)) (node (lf 1613893) (lf 119852807848008) (lf 1613893) (lf 1613893)) (node (lf 12986944728738600452128) (lf 7453115184498247565320) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 974943) (lf 936856480001851428) (lf 974943) (lf 974943)))) (node (node (node (lf 13356032135) (lf 3244337) (lf 1044932977064558640) (lf 13356032135)) (node (lf 12684976269) (lf 14362001480) (lf 12684976269) (lf 12684976269)) (node (lf 59929625468997) (lf 990896930509520904) (lf 59929625468997) (lf 59929625468997)) (node (lf 136905372803241) (lf 7674755336560062316552) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 10537312403) (lf 3359067) (lf 7453367412465659838520) (lf 10537312403)) (node (lf 101717107957927) (lf 1116978477548503068) (lf 101717107957927) (lf 101717107957927)) (node (lf 8929188018558074372242) (lf 12819152934) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16443662547) (lf 882782500026875916) (lf 16443662547) (lf 16443662547))) (node (node (lf 88521223348365) (lf 13087653934) (lf 936857581392625734) (lf 88521223348365)) (node (lf 106115557187741) (lf 7822284274044454305838) (lf 106115557187741) (lf 106115557187741)) (node (lf 53332555817037) (lf 1098986074036666436) (lf 53332555817037) (lf 53332555817037)) (node (lf 9445854497302812360888) (lf 9002947938064399990804) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 56628540137479) (lf 117658213859356) (lf 56628540137479) (lf 56628540137479)) (node (lf 47834058006599) (lf 1117012562409111624) (lf 47834058006599) (lf 47834058006599)) (node (lf 942187) (lf 81372987424776) (lf 942187) (lf 942187)) (node (lf 8658067569) (lf 114356457701412) (lf 8658067569) (lf 8658067569))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162371) (lf 7231925408891845099558) (lf 77978150488493595035746308)) (node (lf 26940786663461) (lf 102266258800686) (lf 26940786663461) (lf 26940786663461)) (node (lf 40136939708425) (lf 1135043453861691468) (lf 40136939708425) (lf 40136939708425)) (node (lf 7047258149) (lf 7748380183268449107976) (lf 7047258149) (lf 7047258149))) (node (node (lf 11476787339) (lf 3408193) (lf 1098986069003108400) (lf 11476787339)) (node (lf 62125695688745) (lf 131955623329876) (lf 62125695688745) (lf 62125695688745)) (node (lf 8191291231262545068174) (lf 1098983321835044876) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 68726792478797) (lf 1098953083654602760) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 12282159239) (lf 3260771) (lf 12348915768) (lf 12282159239)) (node (lf 12953526455) (lf 6863008542915004121128) (lf 12953526455) (lf 12953526455)) (node (lf 134704470319253) (lf 115455096930352) (lf 134704470319253) (lf 134704470319253)) (node (lf 16443662549) (lf 747678904554389524) (lf 16443662549) (lf 16443662549))) (node (node (lf 188431) (lf 1008913529384468508) (lf 945870278205522000) (lf 188431)) (node (lf 516151) (lf 864793388137316410) (lf 516151) (lf 516151)) (node (lf 105180088500219139439820828) (lf 14966980688) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 68727329366109) (lf 101158828245028) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 1409359877) (lf 3277077) (lf 115459861659686) (lf 1409359877)) (node (lf 31339370061833) (lf 113261912113206) (lf 31339370061833) (lf 31339370061833)) (node (lf 99739700883462732043010058) (lf 8855446079352376918102) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 6912794663) (lf 1098953083654111240) (lf 6912794663) (lf 6912794663))) (node (node (lf 11745222795) (lf 3342663) (lf 14093533232) (lf 11745222795)) (node (lf 12550824083) (lf 138554572243056) (lf 12550824083) (lf 12550824083)) (node (lf 12396716465226540220488) (lf 9932890132) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 16040943823) (lf 9395535884) (lf 16040943823) (lf 16040943823))) (node (node (lf 1269787) (lf 3457393) (lf 115461338054716) (lf 1269787)) (node (lf 16711688377) (lf 9150449844055423057960) (lf 16711688377) (lf 16711688377)) (node (lf 135804116164759) (lf 105015306715186) (lf 135804116164759) (lf 135804116164759)) (node (lf 7986667575) (lf 882786895388868628) (lf 7986667575) (lf 7986667575))) (node (node (lf 1318945) (lf 117660831105100) (lf 134155183489116) (lf 1318945)) (node (lf 9445602264933595545760) (lf 1135012667535753280) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1135030266232471708) (lf 16376127604) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 1153060609606975708) (lf 891813885987192868) (lf 1153060609606975708) (lf 1153060609606975708)))) (node (node (node (lf 1105927) (lf 3162407) (lf 7674755355251759988778) (lf 1105927)) (node (lf 10994520702000933650442) (lf 12885524544) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 51132458688581) (lf 74773166325768) (lf 51132458688581) (lf 51132458688581)) (node (lf 62129453998121) (lf 8560136001704948105224) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 12013723795) (lf 3293521) (lf 7748515314347014651954) (lf 12013723795)) (node (lf 134152768077972) (lf 819740899189112860) (lf 134152768077972) (lf 134152768077972)) (node (lf 102158438002440724053245970) (lf 115461539381284) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 1153054011731804368) (lf 7674674273965792755724) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 51129237020685) (lf 3375485) (lf 115461874925636) (lf 51129237020685)) (node (lf 138001260044443) (lf 9150539916047970631720) (lf 138001260044443) (lf 138001260044443)) (node (lf 138003542139083) (lf 1044940129527726140) (lf 138003542139083) (lf 138003542139083)) (node (lf 13872528070710259515448) (lf 108861583835156) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 1466531) (lf 1008926176385433690) (lf 1466531) (lf 1466531)) (node (lf 46734143692805) (lf 138546787221576) (lf 46734143692805) (lf 46734143692805)) (node (lf 141302345474257) (lf 8559919828922833928200) (lf 141302345474257) (lf 141302345474257)) (node (lf 2105583) (lf 107759387836452) (lf 2105583) (lf 2105583)))) (node (node (node (lf 1188989884648439812) (lf 3277107) (lf 945857082320945200) (lf 1188989884648439812)) (node (lf 12617859212) (lf 16643981384) (lf 12617859212) (lf 12617859212)) (node (lf 100344237589254090412032012) (lf 74774039224328) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1117020816129425576) (lf 7748569334452799012872) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 10537312389) (lf 3178845) (lf 8560172056890246201400) (lf 10537312389)) (node (lf 135802102669479) (lf 981870486714155036) (lf 135802102669479) (lf 135802102669479)) (node (lf 51132995625029) (lf 882798991828877354) (lf 51132995625029) (lf 51132995625029)) (node (lf 16846315731) (lf 111060070252556) (lf 16846315731) (lf 16846315731))) (node (node (lf 121506840682637) (lf 12885450816) (lf 127556637229126) (lf 121506840682637)) (node (lf 16980091067) (lf 9298167915131978907694) (lf 16980091067) (lf 16980091067)) (node (lf 68725718605909) (lf 13289119814) (lf 68725718605909) (lf 68725718605909)) (node (lf 1153058410180968632) (lf 9932996628) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 88859811120682653817520134) (lf 138548935098396) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 56630687883271) (lf 1117024657037197384) (lf 56630687883271) (lf 56630687883271)) (node (lf 1990885) (lf 9002677715489687502856) (lf 1990885) (lf 1990885)) (node (lf 8658034785) (lf 15570108452) (lf 8658034785) (lf 8658034785))))) (node (node (node (node (lf 1335429) (lf 3285391) (lf 7305757421183091310630) (lf 1335429)) (node (lf 31339370061863) (lf 113261375242286) (lf 31339370061863) (lf 31339370061863)) (node (lf 57729796874309) (lf 9298122896727891165262) (lf 57729796874309) (lf 57729796874309)) (node (lf 7852564549) (lf 747672312182259720) (lf 7852564549) (lf 7852564549))) (node (node (lf 13624500363) (lf 3522881) (lf 936859778536783920) (lf 13624500363)) (node (lf 1369155862660497448) (lf 123159664394326) (lf 1369155862660497448) (lf 1369155862660497448)) (node (lf 1712209) (lf 105013292957716) (lf 1712209) (lf 1712209)) (node (lf 13429734148749317144652) (lf 6936642381429482881036) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 12416376981) (lf 3211625) (lf 7305793462074738245692) (lf 12416376981)) (node (lf 12953526455) (lf 8855256902879259574312) (lf 12953526455) (lf 12953526455)) (node (lf 134704470204565) (lf 127556167467056) (lf 134704470204565) (lf 134704470204565)) (node (lf 16712114405) (lf 9932406804) (lf 16712114405) (lf 16712114405))) (node (node (lf 1319063) (lf 963877533915988008) (lf 13959528528) (lf 1319063)) (node (lf 1564855) (lf 8265105217603160948794) (lf 1564855) (lf 1564855)) (node (lf 123709890977949) (lf 990907373118521426) (lf 123709890977949) (lf 123709890977949)) (node (lf 114852675792889672658419804) (lf 111055640854564) (lf 114852675792889672658419804) (lf 114852675792889672658419804)))) (node (node (node (lf 2483134469) (lf 3391773) (lf 11140956198) (lf 2483134469)) (node (lf 89464347826477860678582280) (lf 131953610063926) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 129207314800843) (lf 9150593986731289870426) (lf 129207314800843) (lf 129207314800843)) (node (lf 15638257831) (lf 6936804508817045258248) (lf 15638257831) (lf 15638257831))) (node (node (lf 13892968591) (lf 3244363) (lf 14764703792) (lf 13892968591)) (node (lf 12685090995) (lf 7084306414808068325404) (lf 12685090995) (lf 12685090995)) (node (lf 15034097870) (lf 105013293449236) (lf 15034097870) (lf 15034097870)) (node (lf 16040714415) (lf 7231871351402665394188) (lf 16040714415) (lf 16040714415))) (node (node (lf 10537361555) (lf 3277173) (lf 134153036005436) (lf 10537361555)) (node (lf 32439015923739) (lf 1008898681950765096) (lf 32439015923739) (lf 32439015923739)) (node (lf 1108007568553951382) (lf 12819300408) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16712130743) (lf 9932505108) (lf 16712130743) (lf 16712130743))) (node (node (lf 1319069) (lf 131952334995532) (lf 1044956067077619804) (lf 1319069)) (node (lf 565315) (lf 8265105220901695832128) (lf 565315) (lf 565315)) (node (lf 778327) (lf 120953527591004) (lf 778327) (lf 778327)) (node (lf 1139548161054572732) (lf 1044936275599491108) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 9597689991) (lf 3162411) (lf 120957688315946) (lf 9597689991)) (node (lf 12550791339) (lf 119859653066816) (lf 12550791339) (lf 12550791339)) (node (lf 51132458688525) (lf 882810539452432392) (lf 51132458688525) (lf 51132458688525)) (node (lf 108807751456828358694338600) (lf 107761266884616) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 14161436819) (lf 3227987) (lf 114361155321906) (lf 14161436819)) (node (lf 31339772796967) (lf 9150422815860589019164) (lf 31339772796967) (lf 31339772796967)) (node (lf 133605092925651) (lf 120959097602084) (lf 133605092925651) (lf 133605092925651)) (node (lf 1153054011731804368) (lf 7674692288364302270476) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 85837127663780156267462668) (lf 3359103) (lf 134153572876356) (lf 85837127663780156267462668)) (node (lf 9224227824150619963546) (lf 9298140890235679752232) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 120410684874907) (lf 945863686705791044) (lf 120410684874907) (lf 120410684874907)) (node (lf 136905775554793) (lf 111060607123476) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 10773348921001831055364) (lf 92369446043676) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 97926681115943859833552900) (lf 1117005965339246664) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1013431976714698912) (lf 6567707497755597504520) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 2056383) (lf 1044943972181000228) (lf 2056383) (lf 2056383)))) (node (node (node (lf 1188989886728839172) (lf 3424567) (lf 882808885621522480) (lf 1188989886728839172)) (node (lf 26941189349415) (lf 14362001484) (lf 26941189349415) (lf 26941189349415)) (node (lf 100949364644900102929432590) (lf 860280996711710732) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7315742795) (lf 936823496532164616) (lf 7315742795) (lf 7315742795))) (node (node (lf 14295408773) (lf 3293533) (lf 8560181064089500958776) (lf 14295408773)) (node (lf 9076653869361651925158) (lf 7896134290838605381660) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 46734814781461) (lf 12819185706) (lf 46734814781461) (lf 46734814781461)) (node (lf 2007157) (lf 8117504218126684389388) (lf 2007157) (lf 2007157))) (node (node (lf 121508719730837) (lf 13826023502) (lf 114362765934666) (lf 121508719730837)) (node (lf 1581245) (lf 864791189114060854) (lf 1581245) (lf 1581245)) (node (lf 68725718605853) (lf 108858899685446) (lf 68725718605853) (lf 68725718605853)) (node (lf 16980599027) (lf 1098959680724369428) (lf 16980599027) (lf 16980599027))) (node (node (lf 100616656707719) (lf 105564391079976) (lf 100616656707719) (lf 100616656707719)) (node (lf 98531217821732469624815622) (lf 1135020364117164108) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1990887) (lf 846751500763168776) (lf 1990887) (lf 1990887)) (node (lf 8657838145) (lf 1098999263142838308) (lf 8657838145) (lf 8657838145))))) (node (node (node (node (lf 1335431) (lf 3211529) (lf 107763280150566) (lf 1335431)) (node (lf 57728185999399) (lf 123156980039726) (lf 57728185999399) (lf 57728185999399)) (node (lf 12101532530700077023240) (lf 8265123246295321624660) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 15638241477) (lf 882780298319101960) (lf 15638241477) (lf 15638241477))) (node (node (lf 1207006483456303114) (lf 3227973) (lf 111057922768944) (lf 1207006483456303114)) (node (lf 63225878437907) (lf 123159932829786) (lf 63225878437907) (lf 63225878437907)) (node (lf 53331750412361) (lf 882810540257738772) (lf 53331750412361) (lf 53331750412361)) (node (lf 1957999) (lf 81373255860236) (lf 1957999) (lf 1957999))) (node (node (lf 12416360585) (lf 3342697) (lf 882808888305942588) (lf 12416360585)) (node (lf 12953526441) (lf 837761894768394280) (lf 12953526441) (lf 12953526441)) (node (lf 1098995421161226388) (lf 860288695843356722) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16980549845) (lf 1098959680723779604) (lf 16980549845) (lf 16980549845))) (node (node (lf 1269911) (lf 1135009369000796218) (lf 1044949470007853136) (lf 1269911)) (node (lf 35737953509409) (lf 1008911876090298432) (lf 35737953509409) (lf 35737953509409)) (node (lf 139103322218709) (lf 115455969452114) (lf 139103322218709) (lf 139103322218709)) (node (lf 114852565098911132447113276) (lf 127550328537124) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 4630814725) (lf 3490079) (lf 882798990016774186) (lf 4630814725)) (node (lf 128105521160329) (lf 12482838586) (lf 128105521160329) (lf 128105521160329)) (node (lf 1053962173398212802) (lf 9298276037806919712880) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16577781927) (lf 7674674271766769500168) (lf 16577781927) (lf 16577781927))) (node (node (lf 5570207763) (lf 3359055) (lf 1044956066809086000) (lf 5570207763)) (node (lf 16443220147) (lf 8264898035527627112476) (lf 16443220147) (lf 16443220147)) (node (lf 1728595) (lf 93464864047140) (lf 1728595) (lf 1728595)) (node (lf 62129722695729) (lf 882782497342357516) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 12550627475) (lf 3375481) (lf 9002902928456405270596) (lf 12550627475)) (node (lf 94905178124558541550665754) (lf 954855485617045544) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 51133398278219) (lf 1044940129259290680) (lf 51133398278219) (lf 51133398278219)) (node (lf 16577781943) (lf 1098959680723877908) (lf 16577781943) (lf 16577781943))) (node (node (lf 1843361) (lf 138551552344140) (lf 1843361) (lf 1843361)) (node (lf 1614019) (lf 9150666030031676768320) (lf 1614019) (lf 1614019)) (node (lf 1827031) (lf 5460866824533992112136) (lf 1827031) (lf 1827031)) (node (lf 1056863) (lf 1044938474622779428) (lf 1056863) (lf 1056863)))) (node (node (node (lf 11208351879) (lf 3326251) (lf 882803388063301680) (lf 11208351879)) (node (lf 15772115115) (lf 138551351017536) (lf 15772115115) (lf 15772115115)) (node (lf 44535388872717) (lf 945860934235734024) (lf 44535388872717) (lf 44535388872717)) (node (lf 136904835915945) (lf 9002893888271801679880) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 1243039678521843730) (lf 3375445) (lf 134152364916786) (lf 1243039678521843730)) (node (lf 93696104730989123407855654) (lf 927827290380369948) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 120410953375891) (lf 12818677796) (lf 120410953375891) (lf 120410953375891)) (node (lf 7852679219) (lf 7674728317161321299980) (lf 7852679219) (lf 7852679219))) (node (node (lf 121506572230805) (lf 3473791) (lf 9003056050843736145988) (lf 121506572230805)) (node (lf 68723839311931) (lf 9298275998224501112872) (lf 68723839311931) (lf 68723839311931)) (node (lf 9224371956933029675162) (lf 1044942878508122180) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 141303956283577) (lf 114359142055956) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 30239321546759) (lf 105563585773596) (lf 30239321546759) (lf 30239321546759)) (node (lf 125357547602052) (lf 1117009263874179144) (lf 125357547602052) (lf 125357547602052)) (node (lf 876645) (lf 7305577260705321746440) (lf 876645) (lf 876645)) (node (lf 1958079) (lf 111057922768932) (lf 1958079) (lf 1958079)))) (node (node (node (lf 1138699) (lf 3359035) (lf 891820483057057840) (lf 1138699)) (node (lf 91277957943849737030778894) (lf 16643981388) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 131405666967751) (lf 882810539720867852) (lf 131405666967751) (lf 131405666967751)) (node (lf 7181262891) (lf 120955406614536) (lf 7181262891) (lf 7181262891))) (node (node (lf 14295408773) (lf 3408225) (lf 8117477220718175928376) (lf 14295408773)) (node (lf 1515577) (lf 8043744272225569259548) (lf 1515577) (lf 1515577)) (node (lf 64327672045589) (lf 1098983323848310826) (lf 64327672045589) (lf 64327672045589)) (node (lf 112434676557187077582389332) (lf 120955675049996) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 8117414157133615939732) (lf 15033983072) (lf 115462277578826) (lf 8117414157133615939732)) (node (lf 139101174472861) (lf 1008906378532192310) (lf 139101174472861) (lf 139101174472861)) (node (lf 68725987057741) (lf 13557555274) (lf 68725987057741) (lf 68725987057741)) (node (lf 16846315739) (lf 936839987327189028) (lf 16846315739) (lf 16846315739))) (node (node (lf 127005338427527) (lf 116559507521576) (lf 127005338427527) (lf 127005338427527)) (node (lf 127007486173319) (lf 1008923970718318668) (lf 127007486173319) (lf 127007486173319)) (node (lf 1925315) (lf 936823494652755976) (lf 1925315) (lf 1925315)) (node (lf 17249050817) (lf 828753594659766310) (lf 17249050817) (lf 17249050817)))))))
set_option maxRecDepth 524288 in
private def p37147 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x444430385f11a6e34ec92c85e90cee43f42228147035a046c46c8f40a4d71e44381525980b2015c8888d371a761b7c865834506960b4c08d81aca477181c310910f1f6643ac1db803f247649ac936884510964964409881b0bc6245c45183d30d1a499432a526d9f6618848759267807e181c933526ba4763ecc31090eb007e070c88786070be217ac20b840d0836440c87a8e4100ba101423c90fd0cee4964934d26503ad48ee7d9862121d600fc1db910f0c0e498c934923b07a549a67d9862121d600fc30388a31036212c933d1cf24cb089c838526388a211ac92dd0fd011a3b4292cc84b1036228c7d9862121d600fc1db860724b23d0492d83d308ce11ac8858ed124c305d492fc04701514976238847921ea189c02983f4a4b71884875861d221a17cc2f885eb1a6e34ec20b840d0836440c87a8e4100ba101402184810052046c06352599096206c4518843102222cc7d9862121d600fc1db861d221a181c2f885ef0bd634dc69d925921fa11441eb83d309da13dc20b840d0836442488190f51c82017420284070a5a11c42408431085a020c29e8ed109d2010406a80a9036e06b292cc62121d617c42f6925b24b2111292dcfb30c4243ac01f83b70c3a443430385f10bd60f5c1ea845d081a106c88190f51c8211e402e8404a4b313dc27e925691b3236427f84f924af442c2a4910891b3236449b922d0e061e3c885524f9f6600dc88881c30c0e076423583b70c0e17c42f788431096204440d88b311460f5c91a84ed09f613d47a0910b22120334274853d0a9243f40418677086548fe3a0811305f148ee91d90fd249e227c40a8825011a3b4491f807f013948ee91f86072476228c40d884b24ad48fe01f8fb2a4770edc30385eb00fe009c00d923b22221874887910d1f6619dc20690f5080a11c421888b31022210c49091cf0c9e1a5a91dc3b70c0e0f5c27685ef004e008c69b8d3b246a13d47a0910909d2051492c90f5081e48fc91d5259804e17bc01184e90a7a0edc30385eb00fe006c2028471085e22cc408884324af3ecc92ac1c303b148fe207923f1c81493e1db86070bde009c011808d1da200e41eb84ed249e43d4206910d0c3a444427d84f52216494e88492518a9213a2927c4ed0bde17ac01380230036101423c8439220613a420b9109221a13d430e9110a49b22cc4a5889aa4971aec25c5249a1ea11e420252459f66479e01b81d883ab443c7d9807f004e004c9228f4103aa3b4422c83dd221e19dc1dd86212222181c289850d221644243c7853f2422479c21941d59f6649147a0910f0cee0eec0e1861f221a181c03f8027002634dc69d8089247239041ee8031045a144c28681d52216442442184550a7e20444598432a48b443c31091110c3e4434303801303860efc01d83dd09da48c44238849102a205c492882f248a115488585052212491e05f80e0a48b19dc34b92418d7e41c291fc1450a7a006c009807d041a01fc69b8d3b023604540d68091011e43f482583bb038e19fc91f90eb2482181c8878fb308b200dc21981d5248722cc4a58842a483009c00983dea47f19fc1dd820d08a610cc459881110863ecc01c81c70c36075291ec3b7246a3d0469b8d3b07a600e4019923b9da2390491cc087246f046c08a81aca46b185c01e850107ad48ce27c80bf01c548c630c81d8a45f1d040898536a45b14f42a49109077a1b7405f84d0a457038c914c849244f24b44175225806e070c276814f2216141488480bf03b2488e4248817105e0382910c7570eba1f8290fc04907bd48760a7846d0145486e35586d4a43306640cb828b0fb20bea90bc6ad051548563a9921390ea256449f419d833a065c29b87e109ae1a1c302520f8b76176a36cc3c3241d1a7631b823b05da018c10446998d3a177c34c46d38da61f3c36c52118cee115434d520f8d12025c221520d8f0a0d4a905c5e30ca9031e06480c703594826434894b126947fe8ff884e89231adc248520787320a228e2c5c10d6e12523dcc15b02ce02940d680c723891ede3db87cb0f7147160e580a90052056c0b391c4a40b041c1898122a40717042485201929622ca8f5c811114d001e003800523d547fe4a589148a2f0efc28b51fd9296215a8fdc8a9116947e600380030cf2094a8fbc455211147d608481ac90fb207443e51f3902e23628f8c62707e947be4098916a3db187c8f151eb866a1b7c153486f902e21ba454c81311512146428894d10d53ace0198031005a00ac75991e31d5147a634d91e79166252c490485990b207b28f2c94d10a1478e1df83de8a2f188428b83e2850b0e6414248b9903622e242cc851129a21627dccf131f5a0b0c7dc4eb39d52187c759486d9296213a42dc86d127a216a8f0c10d022200a28efc10f021600a28eec105020600a21d8c3930761476e033820886cf0d9c0dc83b0a3b321fc4ac894e874f0e2c1d351d78fa21f3c12c8288a3ab43ac2779108a3a704e409e8444a3a3103420d8e60a39f070c0ea49b1936213044d751c98fa21f2c09d8354930325c48e48980a3970a445074bf5a39e472c53084a909422fd28e7ca7d14da473625184991509472e25284a7093a2f528e4c29112cd471e02f91c580c606b28e1c2911445470602483e29b8300bc01a803b1b8146fe8df8f0308d246b28dfc46b08ce3bfa8dec1b50749) (ReplayFast.packedGroup 6 0x11a477c492588ce11b476f49179dee466c2359148920b16cc0da88570b9622ce44a88a7920e241242bc1b5075120be02380c7005120961ca8785103f1a9c3f043df8b7616842ec418580960f7a0c1c183032a06120ebc60f03ad206e1098817a39e20560388813908a20464a6881e80df1ab436a40078c0e001c886861f1f6643ac0e1803f03b2001c886861f21d61874887924f1da2212c40d88a31026438c0378007221a1874888884b1036228c40990e310862044459861f21d6443c9278ed1076e3ecc01f86070be217bc1eb926d09da13d4912910921fa13a433b853d0866021442b48139096206c4518849102e24dc4238815124a001c886861f21d60edc7d9803f0c3a444488786070f22204c1eb869b244a19dc87e4813800e443430e91110c3e43ac88786070be217b4228926308ce43f48859225088a49ac2a486dd221101be228846721fa442c0bc9263000e443430f90eb0c3a443c9278ed100de39040eac041015101be003910d0c3e43ac1db8fb3007e187488885f10bda48f4207841921ea440c23c8442800f001c7208fb3045a075403790fd0c0e443c33b91cf108e2054492881324821a52409c0071c823ecc11681d50c0e491488791cf1092205c4178847102a20944218811116601bc87e923b222217c44538ed10092204c1ee48a78f1e442c3c586770776020c22c88130866028429e881d829616b2409c4ed0f1e442c28285132212491c7a0476f8386210c0eb476b8ede1f343b541d580623eca037c1d5247644442f885ed00de0ee41de90f52212443c22284430a92155423c910b22061e3c23086bd137a26e432cc7fb0f5d01be0ea80071c82181c2f885ed00de43ac7d9910f045a110c92b8ed10092473c421884d1022207446e88a70cb2492488146598d7a001c720841d0be217b40ea84450a7a48ec88886070be621144238813102a245c49286550cb2178c2f286270c5243d48098067005202ec34b84612216152488484d10dfa1a5292bc471045a473c42188451022204c45388cb2492440c257c41d08ca12ba924d25d08f2105487a4859a4de211a037c1d50be217b4222806f221648ec888922503aa001c720841b247a226c40888a7078e17c42f685eb08864974881845b1786146426a9249009e014c42c5249800e48ec88881d51c82106c91e889b1022229c238889d1026207c8f880071c8217c42f590f5080e019c809822100e501be91d9111244a07540038e41083648f444e8813103e226c40888d3249214f42a491090dba1344005806ea4a305d4054524983aa17c42f68444895f1af425752258a0213ec27a8f41221644240669224a47b181c2f885ed07aa13ec27a9257088907560038e41247644443038023011a3b44016924921d60edc20d925103aa0f5491e9225221549460038e41011a3b4401686071146206c4258fb3045a473a924c0071c820234768802d012e412c0e3807f0046006c91d91110c0e17c42f58fb3221e08b433c91cf1086211c408881512162094492925b22064994885925122120ef436e85e90c4e4922928c5f10bde141492852658f1e11b434d525b805a119404e5253a3d6226a922d23b0c8a188a003c007221d48f6234844f24b548962f885ef09da13d492950cb844e473a003c0071f6507561db83d300723b44044923c800f001c91d86450c46075400390fd011a3b4401b8097209619e4322923b0c46070c00986070be249144238849102a205c8388925105e1afc34b846d22160f7427685050a2644247a080bf244a038a003cfb324ca001a46cc78f09fe1c0a003c0071f66236487590cb1e8200ec0e1860703ae212440b882f0be617c40228029017601141ee84ed01c1432e7d9923b2222001c2f985f111b243ac02280290196432c36f80bb0c0e443c93481d3019a442493384ed07b9074e0e181d2a4d349947d951e78386479a933c3bd10862124408881711a624dc268870324d614f43c5878f21c6442c28981770b5948b633b869691b349a491d91110be217b493388431022234c46c804100863b447a0845308d2140487e910b245a111246cd2671092205c4178fb3007e001c91d91110be617c401480bb11b23d0428080e091b302ec425881b1146210c40888d3076e48ec88886070196033486591090dbe13d426783d50a462362933d2671f6549a67d9803f076e070c91d91110c0e49dc0218f4124d248d293bcfb3007e070c003923b2222181c2f985f1005249b4934c8a31036212c93452758296038a936c3b7246a0f5c7a084f5019a442292cc6790d2d47e63c8869891b317c42f5840d10b3101c87a484f836e049a003d259221e001c8718fb3006e3b44427885784ce412a427d2591f66016c8098215221e071402e90f50c4e013c838827710b247e2003c04f00b6404c02e90f50c4e007492c88d920963ecc33c8003038a48ec88886070be617bc10a81d310862044427885710d207bc12a800705aa0ccc15a90ca91b3016c80981c50c0e3ecc10a910f11b2074a92cd25924da3eca939c3d30d3649c644f926f927a2492936c05b20260714303821503ad49667d9804f00ba43d44218811109e016c80981c50c4e08540f69259209609dc8385259a21e23662f685f300ba43d4313805b2026210c408884f009e071410a81ed04ea0994424881712160ee402c80572476)) (q (ReplayFast.packedGroup 6 0x20664ac881891cf256447348bf92b222fa43fc95910fd21d64ac8874925b24b449b48f5925a23d2444c92d111121ee496887a91e724f447948cd927a233245bc93d116d219e49e8866919725344654865929a2192485c94b1215203e4a5880e91a7252c46947c992be1f224adc9630f91255e4ad87c8922725843e4491192ba1f22487c9570f9117a648785e8921b24342f4490b921617a2420c9130bd120fe48885e8832720fc0c9483d9082064a40cc83d0325003e40c800e901f203c00741d9838618440ec53278096144c1f14343871a0d0a19dc38d06750cfe1c6833e86830e341a045458b6a1512292c5b70a49149e2db85268a5316dc29444778b7211da217c3bb085d10ce1dd8432885b0eec21644d1877a1342992c5b30b9117162d985c48b8f16cc2e35309836a4c2297dc39525f50f861df83e0876707041d952d98b764b62966c1cb259947061df91c0a55b16fc95652df839a4b7a962c39525894b4e1e292d2a6470c841d753218c3e3f3a93cc64124f1215e3fb8856a54b19fc9525269878649a293ec6f324f948961e19224a46b0edc91a51e78c2a479a1efc1bb07bd48f61e1923c830b0efc0c2521f877e487a90bc399242d48361ca920c850f0e6414344958b82125298fc3c32381156e2de855a87bb0efc1ee43e3877e0f8a1edc3bf07b5111e1e1844688830f0c220443f878610fa247c5c1091d12362e0848c8927170424942f7872e0bda17dc39705f50bf61cb82fc89c70f142714359872a0d621a9c39506a50d461ca83508413072c104420583960812105c1cb041513ae1e284ea89cb0f1427242038396080a203c3c1080d14ee2df853a8a7316fc29c45378b7e14da17ac39705e90be61cb82f8a3af02bc8eb4367872a0d9a15ac1cf056909960e6826488130f04204440587821012200c3c10801100e1e0840288870f0c221444587861112274c3c509d114ce2df85328a6b16fc29a43ad87260eb21d5c393075517662dd85d88ac716f42b1455f8b7a157a2aec5bd0ab915862de8560a3a70f0c8e945d78b76175a2eac5bb0ba94c7618e930a86ff06e41bf522f8b7e48ba91fc397247d4c6e02491ec8d3b072c34e45178096145a144c203041218ec1445319807a0f5242ac94510a9238e48388e290ef251443b531780be06b298ac6ad0da14ba645189389e5702f49744f279e4e3caa989c83112714c460e7877d0eee0ad2987c0b3015e00a21eac3b707a94c362fc8021040d4c2e1cb8737020e0be2984c5b30fee1722983c59f0bb14c1698284f909ea3d22982cf690a02453a80ed01f0a023ca2793d3051e4e140480e530589f213d479153038afa4b82980c1b106ba4bfe09881529077226441d52e1836a4b8297ec1350eea13042a252fb8efa0d4a2e6c5b30b990f8602283e0a5f318dc33752f7a2a63db427e91aaa5eb1aa43538604a5e70e5c08382f4a5e324044a1c94512854bbe2d981b30afa1722976c6370cd54bae3e687d30f5d4ba61db803d01c24a741ea52e7878a0efc28f5031827202940bd50258ff61ec2795cf2b206213dc81252e5a11e3cfc27b90b4a5c706fc09352e18b661fdc2e488b3074d4b7e1e186890c094b762dd81bf0ffa17621aac39506a94b6e0ca819f02454b660df85d890bf19e404085e904a6244c445885ea5af4b1c96ac1b7033e05fa969c0cd09d14b4696592cca59f3fac2778fc8a59b016c10452cb8c7e18ec3f052c984ae0d4a152c1c905494b1e0db812289cf0f1406684e6a58b1df41aa481f8ff6207a961c3c509cd4b0648e882191f6208295fc1cb0c6e08121d7c393037a0dec1d74357872a0d5a0c0c13b03014af62d184bc85170e6414552bb872606e41d546578c1a195a95cc287256f1ad43588604a5674acc8a9841522754ace20d840f22dd0ece40583b29de33bc49598ee308a23c22959cef12566113c77352b5883618341ea52b388aa3bc67798ef108ce3b72958c7d30f961db2957c7e70f354ab60848536a557115c229915aa55300e495152a7832a067c09252a5838e021412a52a38c260f5a451c8fb11454a860ca819f02554a7e05f803b09f2488c918483191f620c294ec8a51067222c419529b88ce11a46e852998bea17dc3c451db8c82476a94bc393101607041d752958ffe1ed2949c80b03820ec21bfc37f25231ffc1d8528f8fd60e923dcc0a50f72017c014528d876e117430983d2a51747f442145db9016176a944c75b0ec61f82943c08504a521a64a58868851f0a3c1498a108bb716ec0e085daa50b4a1430c861522c14a167e786111fa14a0e11282191ef94a067c98213200504b6096914b0c2e4682096c6110c264532094c129032e04b293fc0f90a4149f606b84ea85c30e3c17048119022227242bc38b10ad49ee01983d2a4f30b9c8ed5277a28e119c8c9526da28e11ac77a5269811a1102430c95910c1499e78882131e41498e47f883792a620da92ec1090255495e3bc87770c09081e0e58206a47b023422151db8396476a8a0d0ab08a2425a77cceed229648f48a04eed9dda114c2288ef89ddb45ec2358eeca49f084c7f34e539ca639dc2288e66a4930e4c1d952458ef616743da52418266151a91ec45908a23b7a91dc6a3051e1b22248c5c1016e1242912c08d088945262ce8dc9870e1eda4dece531cee11ac6e449b98d0a1812492c9252296) (q (ReplayFast.packedGroup 6 0x205aa26c813239d512e0a387870abd4b463f492d0a893200c3b454478b42200c99e433f82621dcc19f543d8e5e0404171432d865a50f2a22c58302a94dc62c59370a88721344205441a18a3a2c1128ff8a87f08a47cf543d900a49229b8c36126e13edea1e943f1f6e0894839543f846608b47c7543d9c3a390c1138df4a8774a1c9925439a3be00a415582f8a86f478429c482f811607344175347836604cc2b591bfa68e4c928dec5070ac53bc677891bd237e450aa1ac1130a75035606a80d1035950ce26d85aaa8634614781845322a950be15f8520a85b15fc2c08567160550ae26a8532a853135428f54278d2646c2a12d1bf22a1508e9bb8107057a049aa10cb49163e4e8c55d541f8afe16042bc8afca83b04ec1b6817aa83706ec2d085d6a8330e5409d81aca82f1f2c36a536d81e604929a5c6b7016e124a440c881111d1dd60da934a8ce71dd49b645a38936128c53141818b4606ec0c046718ce217ac3395415816607ec14540eb81d603dc014541389aa14daa08c4b928071adca01540f901617629fad3f502a52c16a068b050b163022a06c5830afe2bcaa05c8c5120550260898538a5a34c94968879aa5fb1fa497e5407a61e0a2aa02c3c507861572a01c0b70515500609d817ea5734ae4095812901ee477295cc07900f6477495c8028a7274e4c46153ff828206b29fec7cb0f9e4fee2b093f98342480a9fbd36f02a94fd641c888490c72204431537182621dcc9b88154a7e7096490353f1834215829f7c1a705f54fb626a922ea66f02dc99b53eba3de22729f4c7d70f694efe1ca93bea7cf010c95a8028a7cb4b4499253e3808a0f729f0c63d080d4d160da9344a7bf051c1aa5141a282420a9eec3a727b705549ecc83911294f5e9c583d4a7ab201c90753d38ff601ba9a6c7fd26990d060988340a7a304dc09c8028a79f042429c434186c20d029e6c8e911814f2e3e687d30f694f26415892aa78f1ff43be87b4a78b114c84653c38e721f829e0c42308eb1a9423a53bf8f020d549dec6ed0fc106e60dc880907614eee8f78844a773474c24a53b7912a229c2e653b58d0e09929d9c78506ad4ec60db812aa75f1dec2ca87b4a75b04c41ae8154a7570d8c3f583a6a753160c3f485caa74f095c3e587cf06ae06849b953a5a6e61f541ab53a382620d063b98340a74318841f151f58b7e47d29cfc7eb074e4e763ce939b926e223a458c8b112054e6607780e700514e5e0f882fb034e485a9cac07b02514e4e4708528a723202c9be538f89aa4ab2491d1ef12454e3602483dca71721344525389834e048a9c3c5950bb1151e3ba84230a8d4e1612d868aa707477c17d5381815a11da9bfc7870ac54df60de832b24914dee2b1856109aa16ba9bcc3e70e5e04042945377820e0be29bad25f04d94dce12b9206a6e31e749b7c83b12a94db609a8546a6d7099413653698332069c0925367820e0bea9b2c05b040d4bf697e85caa6c718dc10353618376483a9afc13d0ac14d763208406a6b71dc42a35359a3ce4d5e42c869aa6ab06dc079817ca6a7051c3c38560a6a306c49a7c7f5074d4d362d1933ca6971fdc1d35349829e3cea9a3d26302a94d163fb83a7268722cc2e55341820e049a364c92f0d914cfe22e8ebe9267225c499533d8376176299dd2b500f94ce63569206a66f1adc90353358c6e4b32999c6350cdd4cc6126932f813609b2972d30525c94cb630f83daa65747cc45053298ee21512983c1a702554bf63ce92d1926e23fa1d9c39307654b26451883ea57303ac09352b580ae01640d652ab801e20fa954c1bd2491252e3b8894aa5471fa42c19324a53f02bc142528f8d5a0a1a943c88712114a0e3cd86110f3906760e6819c8f73011c3dc52818c2e1dba42fc1c710bd49ce1db92728513072c144527b87324ae2932c1cb25a1206e018881aa473022491c5241a5064a022e4c7ef0b91487601a921c91b3184446c52318c3249aa492c61124c924161c58904922f249448b52198b764c1a8f8c5b525f946f622c92aaa19711ac954496380664ad240fc779103d25861cc92c892bf0e2c947495d83864a7a4acc3b72545254e1db927a92a319fc943494d90121b524a5c5b5248125160cd9218927b0ee48f84931807648c2483c61924a9075e0e181d691f7010403e48eb8c1e432a150c1c9054107460e181d087530e2c1d4427d872209f2128c1c704a109560e3825484a7071c1294435877610d22e5c5b30b950fc61dc83f087ef0ee41fb42e3871e0b8a0f7c1c503dd07ae0e281ea83db07140f641e9838a07a2218c3bb08610b961c782e485bf0e3c16f433d871a0cf213fc39104fd093e0e3824e854f072415342a383920a8a44cc38b23790e961c583a487470e2c1d143d3876e0f4a1e8c3b707a10f5e1db83d6899f0ef426743f387720fca1fac3b907e90fe61dc83f889970ef426544d3877a134a266c3bd0999150e2da85428a8f16d42a344758b7211d22a0c5b50a8120f644c883c912f226444b48879132221a0c9c907032520e64838838918f241c463488b920e23aa426c88b109920ae445882a90e7222c439400f91f6003a47bc8fb11ed233e47d88ce905323ec41448db91f6236a497c931125d231649888c4916324c445848e1928a238249bc95312a123a64a988e8917b254c45e488192a62202487c959121d) (ReplayFast.packedGroup 6 0x19e496483d48df310341db8395072e0e64027801b003a016c15a8c4d0bfa258c132889b197a071ca6d468d872a0e5c1cc8203040a0074a6543f1807e070c2068627076e473c940884b108a228c8f783d507a6520c32a86f90d1a242a14ed4c3072a0e5c1cc829d18ce33ac62983f1003a016c15a85f70dd208146b38d7918e2338c10680331a0d0fc662983970732080c105820d0c4a0fc46638d6303a6246642291ef0caa130e35f8d0487e30e541cb8399041617dc15a80cb04060834a4e94c312320fc46648d6b0986328248cccdf1b3a32dc261c03f03ae13dc9eb43f1872a0e5c1cc820b0bee0ad406580230c4a17d4101820d293a0fc46678c9109ee00f41ea889d23de195435f8cc087e30edc0e1803f03ae210c4258845102a47ac45191ef12320f541e9865518b61a342218c49121611c426183f098a7530c1cb83991a42348c6628d2f007e314c101820d03ae0834313884523de195435f8d0098a700fc02d8c53045a341e40a91ce99d70e541cb839919d6359c69086e9056a0afc011801d041617d4678c26504d533aea61840d083633246918d791aea246415f8c5b19af538c1354c67872a0e5c6af8cdb1b7a34b401f949d0dd20ad41608d99017632d427b94a2853b0a746d34c598116099214fc17904d50a7614e829f1ab236ac01f8ccb2986246462d94e318b219e4628947119d61afc678840d041a535492a4c599232316c48686db0dc2316262dc03f1996530c62d8d6928e210341068d0898b300fca618397073231241068203040a51c466b801b0bea316462f91eb088a103444d854907a6119c6334c49807e530c1cb83991a0e316462f840d239e212c45183d307aa119c23584ed18ce53ac6244d07807e332ca6183970732016c10585f5239e212c42288a323de539c35f8d071a1a10341e9846708d63454a558c78a9cf19542068d6e921b246401f83b71996072448688411152213466b820d03ad335ea6183970732080c1029471009e006c2fa8c5918b6110c20684711279332ea61839707321894313820b00b6316248cc67708a200fca6192551096211c451926f07a61a5c20694e6853f0a74a6183970732331c6268cc919c6337c206947100b6189c1068cc104161afc2fb8655122a2464937829f199631d6228922c853f0edc0e494e3197a19e4485829f0d2d0a760e494c3072a0e5c1cc8cd7041a08b41018205198e33246718cdf009e006c2fa85f70c4a0edc019841b04ca32f433c829d1996110c238893d23d622a444d890d12a60a7e3708c75199d0a7633c83b703920e541cb8451010a0f4c44d890b101e0a7c14e8b7299af335ca6354e78d7e341a66bd4e719a531d61cb839908ce11ac66b8c750a0e53ae2a4808d09d2111400e94e98bea082a40ac033102931de0188c76a9cf00c40eb8815882a014c40a54e58062210c0eb54e3872a0e64a70c689012e0992684d1cf108a34248f794df8d7e195263bcc771149537664184cea9b7189c1dc94dca9b3112c34b400f99ce530c00786070c3e18841cc83970bd60814106820b00b60e542f6801b04ca17bc00e82b529b2013c6d38d6f072a0e641328cf719a610540188daf038e189c1dc94db03ae210ca6ed1eb121624f433f867908e2110c6c454db8dbe349aa6ccc7118da31646358c4d18a2314c33c83b90c4e070c36f890b29af210c0e954d5a7761952a69c6791215003e007947918c5003e0078ce698ef21340eb400f80d6530c1ca83970732061490f91e30022004c00a802b0406082c10685f50bee18dc13282b518ee369c6b78cd3195a33dc69383b900a6070c3078081017a003aa68ca4f142a0a4453e54cf8bea110aa66c22d03ad532e2fb82b4a99347cc45654c7a98635baa45c03103ad492e05e948a990311c49254c77872a0e641328c8b1902312463a8c77082a014c22181d708e2210c8f5893c801f003c8e74c8391b6212a63bcc8b18e6320463d8c83189231d463b83b9039202f4029808503ae003e007884a8b47168c8e68a6aa98b0ad416754c3872e0e64a60c64100ce082aa5fcd371b5e1d246d354bd872e0e6421f84410bea006c10554bb8c2a495442c9210a973187c0c254b7803602a2a5ac84b10520272a59d3d902a552c630f9326a95f11e436c54ad8c4e0fc2a55c549244952a602e8406a94f021433f8432a94b020c05054a3a4464952a4fc621293d52863738722a93f14448e0549d872a0e5ca4dc0d70de60ad2a4cc61f2381055e41a8156a92f49bc34a54958006001412a885b054d524e2a485ac90e31b7c05e9493054a21c441880e0a9270c0ca48c0e126261c02a47c609291b1afc34b548b81c248a40eb43f7882a189c02983f6a91318841f05487807652160709229239d520e20686270cad520631a8406a8ff1f443ed8768a8fb4954380947b925a2122a3cc04523c551de30f83e0a8eb1b9c9695473865203e40935471872e0e64a37c05b04054f5625a93d4871b0e343b9890ea8db4e2c8e7546b839a072c143546990124df2a33c8010cce1b429dec6f1277951963b9879ca8c70acc06c86e7059d4fce014930f27e5518601d81d0a8bf188490f545da40e0a2c12d81f50c09516e0df81090bb21f3429c54598e561d2aa2bc19f0ac511d60568474a8ab042409254538fde1d3aa28c7cd0fb21b421d5c1bd0755513e01882290c32)))) (q (q (ReplayFast.packedGroup 6 0x32a605e94a298ff31fc5b0cd2f001e0e5c1cc8d1904ee2d8416282d71a8131fe30d803f18fe326c64788431096234c45183d708ce32c40bc87ad0b5a14f42a48ca90caf031432b4c8f8c3600fc92a4c7f8c3600fc16292551086212c46988a307ae119c63e800f072e0e646958d3d05ae2d8413b8d1498fb05e43d685ad0a7a15246c880bf1a4e195e37084d0849f352c1278c8684a3114433b869a83c7003c0e28395073207940f18841101e19d403f8264849f334c0398d5905960b44693803f0c364954423926f108621a48fe8c7f049e3254a718657194632dc33a85ed0bfa325c228869b291a1e2c65a87610e45093e19a8c7d04a2093c2f3800d054d31f663e800e98ff00fc30d9255108621a48fe800f017a31fc19a82a70bce0944642c2771a2131fe01f861b24aa211c9378cf729c6195c33a85ed0bfa36ac63f878b0e461d846888d7f19be369a63fc69b08a235fa63ec277192d31e692a84511096228c1eb4c6d912e2522633c2a710e62102261c5ed0bfa1c8a212c1eb0bca0a92039c07319a507a643681ec80e701cc30d8d5880e752740078073084a356401f81e9190a31cc05f84f70986323c15d8d0118f9130e6ac842500e607a4639949d190a00fc636800f041e31e20f4d49d001e32b40f48d990986319c1078d1698cf00fc63644c3a93a366427b80bf007e003c6de82bb1a0234fa0f4c00f03d21d1463f8c67041e130c15d8d1c98cf52746828c67007e0e541cb91cf109620c4071814b19c60ad43748dae98ff00fca4e8395072e140463f91cf10962124418892d0e021b6c15a80bb24ea338a63fc03f001e07141078c7f126107a601f949d001e07a427684f709fa14046d08d950c3a1ba415d87231a6a1e2c3d68211239e3674423926f19ae1a6c33a86790cae33d266bcd9d08a2335c6bd41e9807e07a42618d090dee473c42588a3246a343468fc38105a53436a4e800f03b60e541cb8ce3056a17dc2f7866f04820104054808d12ba35ec2288d9c9a13130c01f8c672909338e00a80230151130e261800e98bf0f5c938869683d3338c01f949d072a0e5c0f486db0dba0ad400a80bb003a317c106948498bf00fc00780e1244e01f44248c5f1a0f084c8e741e9807e527400781e9056e341c107895d1a19341e1ca8393239e31b442588491a9220c449680e50e060d841b18b1a83d300fca4e820d239e31b4424892d1b3a48c415b8d48801300240f44d0589ee3642680c2112909319e05d8c6699c70aec6d74c6d98da473a63fcd0d18db13e405f922296cf13e436e926a884b01cc62985fd057a109463f865704d5109615c800f007e109449d884d239e130e10782111a05109664382bd0572314c2f785fd0bee0b04a4e829b084a130c3a2865718da33dc6a586db0e06011c01f800f038a241c3c9884323fa344413b8b6712a234f46998c9f82ea31c604680a896cf003c1cc8393073a09dc07c8b6698db00fc0078dbd18da354467f8211239e211c43386690d7634741ce82770529195e1ca839918b1130ea4e82c1084a314c36d87011b5d10966d784f51b2101cea4e800f042a130c01f8c9f0582314c36d82b903ae212c4248845104224b48f78657084a014420d80728caf003c314864519c6195a212cc5f18e21094675c4f50e01338e2068645001e076c1218ce299cf1d243804ce3808601f402e8d6e993f32b464f84c299bf1144a464c9f807e003c10a81d7293a36444258831017e13dc07044c3801e08540e98849108a24b48f78d630986358c0078629042a19140ed87df0fa20e4c3298c9f1ace0afc15d8d451a621b446828243073a2cb264fd49d1aae1d2436e8d31056e0ae46a28c9f09f248c266dc6791249333e29f84329997074c664c8590d2d331e0388cc5a5821952660c6c30ca932f63138654992347ec2184c8b8dce4b0a63bc795297531b66a182c11a3d316e8e7938b07a5003e6738c5b001d31ae0ba8da298cf02fc1ca8397293a0ad43748da098b70e5c1cc92bf047608f414ec1a9033604aa007c00f053a316c307860d198d316e6af861b19b50a76673800f0539195ea5f865698af2294426925498ab21340e94c53872a0e5c628c0cb056924660a585ae921b152427146f98a023caa346c05300e51096638874918a90fc637380cd0a1e4b0a14ec29d29860fc46a98d5f198e358c313842518ae105411680311232473a212d4c31aa6189ca388239041a341469886bf0e92074c9dd865287e30a7434694c71b4e0fc466f803f084a31b4a388239041a35048e78749108a47bca414425807e103431386df03920edc029822d29ca31dc8f5890b07aa0f4c1fa84fb09ea11c42128db51b3a36242a494bc87e3369c66986df072a0e5c1cc83f1041a08b4101820528e2243400d85f50cf20994628468d876e0a74a6186f91ae6336c6dc8d2d007e52743468d99041a1b7427a91cf10962124451892d07aa25648659231081e119c2288c8b1a9e31ac6d98d8500820234626c17901511be61db94c30df233246918d75038600fca4e868d1ad6083436e84f5239e210c4258849114624b44b189590e06332c347c68f12151be62068c53293a1a3410686f919be367401f84f518934f5c8e746f98d1a0834a4e840d0c4e0edc1ca839707320fc466786dd09ea1be410585f50bee0ad401180cb04ca324465e803d038e) (q (ReplayFast.packedGroup 6 0x181c8e788431096211c8f58829119e219c2574c818cee11642188c810d2d31f63c58698895f13e42f68c7d088611c465a84af0bda325c85686bf052e09d463fc26d04e60dac1324c7d9936461a2b7cf6d1bce17b430385eb1d3e15bc63e8c7f1e3e3d6c1168443239e11c4421884b23d6233c65a8f5308f212bc7b34c7f8bda181c2f58f1718fe3d5a64ac5a70b5e04f42b14c7f888a110c11691cf108647ac2388cb50a7a234c36e8c7f09a6148c2038f4e98ff08b48e7884323d611c465a800d1e9e08b48e7884b1052496c23c8f5e98fb3ddc78e8f590dba08b440e84450886210c425853d08e247ac4698821196a3d4420384790a463d94269841d1787002c038456f8ade3dba40ec22d291515be78b84590cee020c11691cf1086212c4239201105249bc218843324b6028434b869b08e214f42b7814b0d761e2c25c85ad1ec1191e33b86bd29b117a62f785ed0c0e17ac0158015002600441de84bf18fa17a440e86471d463a4475281c30dba5334421884923fa47ac469892d24623a5c63f8e9b0cee242c3138e99080e148c5e18e95192a3a4c952922f06660ad264ac5ef002a0d1491782b498ff1114221853d08e2132c65a8523080e3a62323c6471edd2f0e11686dd018a5374a4546478bda181c2f58f1718fe08b48e7884323d6191c7b38bc31eb6110c23c8471196a3d4a5e1c22d239e24f642588291935191e11691cf108e49bc42181c3077a1b7449e8f570cee116448586970c8e2f0a49ec6dd045a473c42188d323d61114221853d08e21344265800b0a46101c49e8f4e8863020c33b8430903b17b43038ded1ba637bc6df86dd23ce210c425884911a620a449687030e0248c43c5878f0e92376c6f48dd9056e375c32b853d088a16b46f0814b0106116405045e98bda181c2f5802b0026004464a8ca11c021b7405f83bd038632c46e88c7b099e1344291853d080e11146e28dc70c4e19dc29f85e91b9a24b4913870324661e2c40e4cb19d061b7405f91e71086212c42488d3106224b426892330e06236429e814b0f1616b473f4ca18dba02fc2f68607194232c411691cf1086212c42488d3106220a449684d124661c0c29e814b029e1e2c22285ad235a326c8c04cb18bda17ac6584cb58c4e105402983f49963491c41688d30dba02fc26784d10a4614f420384451fe23f6c7ea8459082a2f0a654c41522e1328636e80bf1d5e08b48e78843109621244698831125a134491987030a7a052c3c585771941329e173820899471df43d84ca18b5a3bfa64acc951e09327620e86bd0ca932568da8e850c0e00ac63f8ff3045a473c4258829193632548cc4c9b8106116404e4c95805608b430391cf1096208442185ef0bd6325420a9187192f2d848b94c9591a602fc116802b002a004425f807100a2014c8b98405080e11e423f84810a4648bc81484cf04161b849b982b521a931fe232841d178510c622c8430927b105449e4c7d9eda46cc05f860700561b748d88fef038631ec49884d11096212429e8831125a48cc38188d902961e2c2d691aa98f7070c46e884d126131e691191e698e72374419c83301c131063e987cd16d71c743d84b638e8250d25b0c5ed0bd611e42028ac98036110a1bac0830cee11648f4843083030dd40c0485d806e00c46e1478d84ba050c1a841eb818a0a9c0f5925482af1e342f081d3108647f443481568f1b0a8ca4a886f10920742212c03b066a02f412a885d23fa21bc42182a70bc2495219cc20f239d0a868f2884483c71524969415785460a842f3800d04a90026669807302ae356400482d11a9600fc30d9255109620c4421884d1a4e32b41db84ed017a038c0a88da30e3e21a41cc83930a0e364437082a7054a0cd41b0835d19ee078c5b541e1824a08fc09340099ab2334c0398339059e321c13381e11936002464a41e184ce349c01f800f1a6e0b5c10880bd001e07840078c8519ed0ce66698d5902ae13b4039842518f60ce4639442599a635640ab8073084918b6636874e884b099c30d803f076e13b400781c503521f6c16284251936325465b8cbb0cf21b7c92a88431096242c45186250c5e0f5c650845d08a2329c651808d08f21104a098400884b186c01f84ed1952349a0abc1571ab10e2630c86df239e093e15281eb90d2210a0f0c1e11086473c2f085dd054a21440f541e190da21a42124157849e334c0398157190d077e0e281df03c24aaa0abc157071213f4656438982ae32b46d185010712186c01f862d239e210c8fe8daf02f2003c0e287ad1a2209dc4a88d05292635fa316c00f041e084468e82c51a05002630d803f001e0b1492a8c9d196e325c42182d7042219e413b91fd10da0024129462b83624f721c4c26719ed055e133803f001e055c6768c950712099c67680bd0c3600fc1ad800f24aa33f4421884b109221a44698831114624b407183d708a2119c6798cfb0c5631f467f462b8dbe0a9415387030e020b5c16e93a30f1a1d4c4a1888282af055c6934389842a492a0abcb6102ae0ce605e861b007e528a19bc0bd2445055e30d803f076e0d6c00781c5072a0e241cc8c4119761b7c92a8cb7192e212c424884d0cf209dc451892d10822d8c1c083d70e0618b4315833706722b24233878d121e055a5b0cc7f16c2186c01f8c7898af315c1eb4c7f98fe186c01f8d251946) (ReplayFast.packedGroup 6 0x3a0c65491b085430a848e754f782260beaa7ac03f239d535e43694d683d307a442154f3a2aa10348b854f18e3a188aa4bc6fd0ea9316e01f8c5aa2cf525c423514ba296103c8b34cfd8c5e33f2a1ec64b2329485690a943ca1e743a471f840f21e553be8c48f0b08a64572432c865108a473aa76c1b106c6257aa75d1b11e0211ac8a954e791d2223aa72ce8329bf45542079170a9bb125c9074b6b8faa1f3c5b554db87ca14e20acc58324fa498c0ac54d98a02315aa6ac40501660a12a69d4c300ce1adc75154cd80020f4aa65c345059d532603182089fbf3f3c75a84531fbd4eb69d68fcf08be3ad29ffc7ef27fd531e7008fe108323f22051c0a31fbe3f3c2278ff4a987019c1034df19be2086c702546d9c0208647c051ff815e51b232ac62903da47fc32a4fd39bfe3f4c7e354358faa1f3ca1a51d19d02474472b4f75a32a1afc8cb4f4b9e9637b47ba54bf857e188a698c3a51a622242a5ec7cf0fb21db27d7cfef04363e026facfad1f5e37d2a4ac45112a5524e43b943ca91b12e4a45c1bf241d52167008fc9081e3f527e9c40f1fa53ebe2078faea9071f3c3ec87170cca1d9a458c8b10b990b8e0178df8830f24fc4a48875112e0b8c0c383a4a8eb06d49ff547183664ffaa36c08b050951761f38528a53f11ec36c929ea89b06d4a1f5445a61222cc44c543f8fee4edc44c54358b3e1ebaa11c7492369505e06a84eaa81f1f3c3ec8764a81303e416953ff9a8a17329f9c1f11a054fae39687528147028c7e584551f89028e22884671fb9027e0518003013d01c6019807090230174676407180e220444a953dda5e217329e0c13b06a93aae7558fc508b23aa2755c46b08a23aaa9d6c45d08ca3aa294fc6b9253e110a9d5c47b24794ea602e84049a0334041e952738cee49ca9d1c0e3001a02829b6c0bd1b39329e2f785eb05ce329c00e82b4a6bb04dc06c47b983961ee2665c615199507ae37081ea98f300dc63c5347a8d64fca991d2b728b94c4e3ea9416a4e7184c9394ce78c16339a6a7c6131a9d1bfe30886fe993b182464e4d0d8fca343268cc4511a3133fe3048cfea59306cca2252c18626508a932d47124c9315e30d8c56a55700dc8e7528b8076473a6a0c0391a8136663068d9884a3184c12846478c12191a2a3c0ad278104d609a85468b9316cc2e4524b8c36492a749c10f1d25340e0838d0290bb00fc42e433f86c20cfa940c1b1275549f60d993a8a4eb06fc92e50cb8ffa48624b1c3b7219525461db8962838f071c4a848998fee2262935c50f28e9496e3ff9322a49700fc1e9498986be0d8c4c45247802e006497a522b8c3613f462b4d2d89f234b2911cfb7044608c470251fb8a9211122f2c60d007e17928f4c7412811473631886330fc1435630f94789ee7166c7b942e18e5a0b8268ec2571a3940a60458087240d3dde2e5940b08ed3dce26a8f5a9ecf008c00a816f01513d6e09e855e9eb306ec2eb4f53836e4db27a8c7d90faa1bd497a4f2b8bf217c43344f1f80ca100a78ecf1d0832104c89d4f1d9cc2102c72b4ea5833e065c0be4ea38c72101274dc7df0fb216fc08885391d3301840d64e97a39a29ec24f8a729d2b3a5425484a314f93a5655384a514f53a4e0fb82fa9d2308bc11a943e9bdb13ec2808f729bd351340364de191e6235a6edc689012e16742224dd98d5e18126ebc7d5240524163fb89049b8f0704a074dc58dd21c8a6dfc0950aa2111262bc03f18ad16f62de93fe865f20141974dbd8e321daa6dcc329024d36d60d981529b6706cc0aa4da183624eb2696c03b1a59367636f82a49b33103498c4d95862e049a6c4c6e709d536160a7803b2456473a679c7ef268d333e29f8cf3199d24c60e18931251625426bdc621238135e600883e298cf48a46334d758ca21c026b9c0411adf022c0544d6ba8f6473a633c03b01c1179611591ce8bbb17742f28ce68edf070c633890b000a1dba624c03f189135a60e3827712a132de277844f196d330630782271981359e0e3860929a520ee41d895a8dff1e3c37f4d638dba1c0240dc051103523ae01b88ea87eb11cc1fa4d5f90d20a8a6abd201086107b63148051044207b26a9c1b50fee0ea445993089aa316ec2e084b69a9f1e541284d498e96250c488482d905a038a1fac0550c5e0fd2696c6dd1a5a48ca6a2d2f10ea534d60a58d348d1b51343464d438b7e17046904d4188a60f5a69fc5fd09d520ce41988a49a7b025c34484469a6b1e2c2d54d33870a1ec2698c9430ea534be01f946d07ad34b69898702912703f40bf46c98d92224a695c0110bd6478a692c0cd09c9348e1e2927c9a4301742014d1d8f0e051c1ab4d198cee317e3098c5e865f06f419792489a2f072c1214d1580ce4d72686c5b30af61bf42e492f10e9d34261b792c49a0b20043b64d0386320bea680d3eb0ca933fe11994de99fb01540f64cfb8cda19bc355928899eb18dc6534ccf8106115c6674cf38bce1342676c6350809337e913882699af53242654cbb8ef6156a65bc53f17f132c60e189308bd31a24222456f909a479a257c049008a012c0158013002218841ec861f0bd215bc27c8e850022004c015856f09f212bc7824ca1870e09ca257c011002600ac2b784f9095e3fca64bc2331f4512be0088013005615bc25784f9236912be0088013005615bc27c91b3045a))) (q (ReplayFast.packedGroup 6 0x1cb418194749307026c3ea87cf130a260c94a92f513da56d40d88aa315621fac1b1948b24c62aa235cc3250fb21ae4357960b1a064ddcacc823d18b209ac15e8128ac170c94ae086310cd21ae4b0485ef0fbe1f744d58ce30416090402080a90162022c044826b246e53161b594c4ac130e0407882d2ab331f543ec836b055256641aa52958faa4a52affc72d060634c2551c13302622a8aadec38316d50fe602a83f8a52b0e04ade93c0946f28a4aff8a369eef1fa47bb437d86fa4a52a3ac7f128e9581e0d895151a621cb451a560593561012b01c97d12fe4bd2b00c7f10fda296aaffc29114194f061c093c104d557f65128291155d4f060e68c5927821812afdc40f22e557e613b893095472924af88aa2abaf2934aeb8a6cabeb57d450d55f7894e293aabbd577154d57d652a82911531575e1488a12a387470c5565539836a54e2abbca1f052229628e1d1c314b90ec613583b101160654aeb54b7a28e465c2289176804b005c01280a8a81b3bac20a8f0093570044a5b49a98faa1f3cabb49a595525034558449b9352126c4d284a3135554ce3ea87d92a6557ce33186d28b8f04c42e355f186d64f7aaf7c38304e557b678b80371d3d57ae01b8faeabd343d4886840d21d54f962c193e4abcf0dac154878c9cd71f7c3ee80cf1cd557961c08272abc71fd41d255e185f208e417e48b1812653fa20fc8b1083d577e01f803b1e9157763f883a495a70d7c56955db8c721022aecd5d90ac54bf634992fc977b1fbc3f88bbc9a631fc469855d98ac2136c2d755d78faa099c1aa94feabab09dc67e55d380a6205e0188816aba3018cace55cf80a6014481355cdab9a573c20e84111cc1573e740841322dd57367389165082a46527bacf750d861b048d855cb9d2650e2ae4c5af0b5614142b155c7a0ae09dc81955c5a266447420d8e4ca9ff1a0c1324f1d9e3a53fc73855c39ce2451c20d9194ab831874ab455bf8c721002adec68304d556ee7aa8f6508a23d1aadccfd51c0210547f755b7a2da46ac20a8e7eab6b0e0c3869024a86f5534a1b55958dd256524e1c1cd04d9268e3f887f517dd05660d981588d731f7c3ea87dd0f9e4734ab485ed0d71126e24f849b134526a64da89c3093226a2ad9c58b0aee300aad8c61300e156be396895eab571f7c3ea87dd0f9e56aaacec7df0faa1f743e7959cab5b1a042215175a2ea103c8ac55ab8496091418c959cab531f7c3ee95a78112021c0d655a3ab4627f2ad2c04b0a1a0f8aad1c49b13f55686502849f13f9567e0308404831f1cac1f3818f0a515676965820aab074774ac18028ab371aa435587d9064a5562ab6c72b2ad94b5e0db80f1064a4b5c0bf807b00f204dc09c8029039e0b2aaccc19f05f1565e340923cab2b552c28f55938e9246baac8d1d928c9218e0ed829b04fe218c19d52638b06498c964558f86da4f0615893c0ab1b0f247a3558b8fb23a4c91f81131d46552c29d540b893e0f9ca0585ccab1318c4336540ba8164e02ac3c0ad093e11da909d21327d5561619083b2ab0703a4091558186265512ab1c2251c21257e0d8836312be31b4ab153df85624f7aabfc2f905ee043c10344d789ae14daa98c5892a6155f61929552aaf703c409455798e261da2abbc70b0f5d55d62c985d8aae704ec1b6957185520d52ab7c1cb039e0bda978d2f10ea134ce3ea87cf1a6555b61c6877306c2253c3cd556b8b120cfc1b0813127e955a63188668aacf1c643b44dd98d663762ab2c2b106a9558e3f286fd0e9d5586aa68604aabf3d247a7840f1bcd55761938709289107060e0832caab71afc8aa5559a79e4ea493a545d82025172aabc13b1a11555688790eb08d63b42a88c64b2a21554e07c8128aaa31f3c3ec83270e121d9aaa7c5370a660444202554d878a0f04299554b839e0f143798604875f0c7c1d7554986264dda156c2ad05f1551e1948768aa8b0ab49bb5035a21a089c7d94fd79fae103c7e64faf8c2a473a3decfaf044e083c81a475589ae4ab23a8c7550f7a1d42911d223045e3edaaa1c3311a09550609e817caa7f0c94125553d8dfa1e6aa6dc10929b554ee05c81acaa7306cc4ef54718f9e546a6d9c7ef28e1171e6d985c6983711b47704bf797ee2fb460d849918152fdea9c84a3093e2fdaa9ccbcf09362f62a9bd195228e10348b25535826a4f369e68546aa67158c0cf853a88ef040423b55318f364dbe9b78152867b1dcc19e53e5a7ca519223bc3e70e5e11da70ac227041e3852a97c749232954b61128feeaa5708cc10c82251f0950d638d9434a9070c9ca4155298b3a4d7aa93c4b70da55496011801d0171548e15489f4aa430aa491f551f88b23a0a78dc2251e3554761bc81b8aa370c849545263a4c64c926d9d2631b6554663f4857b2649545e15482d0a72706542af4477a72611daa8ac58306c65112a89c31105a5544618193eaaa1f3d247a7840d1ed954360f883110485542e1548d08aa133f341128e5a9ceb39d411982271bfd3f9614d82e09ceb3f941128e74aa0f0e3452353438fee4d0c44c52b38fe617320c7c18f08ed474695991d0aa0b106c20a8fc2a297452c73b55038e42188a735c0d30359373e7458e6b08b2373aa80d5011cda114c6e8550188a239a2a7fd165081e451a1fcc62f07f153f62288958a9f744ec67e901ea9f3051c09f84e89953) (q (ReplayFast.packedGroup 6 0x492ac8d0911c4e105485c558b9c4e42e41109006aac3183c116881681af035c16855459c4e3e6c11690b8aa5f39047d982132025502e38e940a96d71f543e787b116d6502e38692f493a30d74a0549b793a2128c25489b693a326cc25289d0a8bb39c47f0821320553a6e2008ea326fa51742a68e9a981b19443278c0caa0f389c20c9086a98b45548da84f5234d33ce0e78cf2a8bb3a8c9be801d09d125ae379896aa87f00ec6ee543d8c264a1284ad08d212a103c716543ba122421c20690b8a86b112c22e90808d931fd43649350a81704c431544e581aa13929dbc72b1a614df63ec86392a9e56fa6dac1330ad636d262dc61b18b50b7e39682dea6df1c4c16946c78fea1b1a98bd0b7210e426465b90ae90af4edc42b48b3a0e242e43a490bc8eeb06d43fb85cd11661dd2362c7f50d8a24cc9a75295a26e1d248995287857a0132292c72b0a49491e12b813b06e20d5a681c7730262340a922c25706e609aa6b7c771026615dc2a24d03a6de1e72542c25706d609aa522c2830481290e1c187d50f9e1ec4ade870d256d289e93e928706812776a0985aa934b0504aec48b1a98a0b4a431c07b0495206622990fa8fbb0e1c92247558eaa55823a3c97714bd11d62078ee085b71a0423d843e84ff1f7c3ee868304ca22c404781ac849309243ef87dd0f9e0c94139826d06d61a0c13288b10046023c13f81bf035a041cae88d6f048248dc90786cb2b8255a416785ef056909fe124826d049a09cc1b5835b2bde0c94af287cf26fa491c35582db04fe277c52c8a3d03660d042c187e9287509fe12495e5064a57bc139835b06d609b412692470d560b6c3e7937d10321aac3e7937d0d3e168c13f84750e8e45a44f447478b0615fc4f144758fd61d1c4f48a1f150a0d04442887f1072231c4a78da108ea519422c8a7a8e8f1dcc3f585b32a72172c47e88ff12120e3449b88970f361d1c44c427f8d3e1f644ee8a451486283c93e80ad11fa2424430889704fe22640ed83031a06289a40cc7eb155227b44d28a492a7250ec1a042db8f9e4df434f87d913de2ac45558a5f144a2a2452581b3026216cc1c580ad05b6223444c83031476340c431937685b71a7c3ec886110fe206413f833b03b60b6c6818a3aa48f0924af787cf26fa39ac139836b12fe1dccaf295772a720d6ca68857f248e296c4ed92fca4c71bf42bd92d092ff25fc5235247849257bc3e7937d1cd655dc8e1826d04e60dac45894e12bca15fc92385ab0f9e4df4aeb84bd1d2a464a923d5771cd615fc2d996010faa1a7c9bd85612bea57243959309286223f43499506a3973c1422c91869d27165c99e4d1780aa07ba51ad4e104d925fe8e58a3c92ef4a544ef83611479126eac8834084931f743ec92630d4e1aac12480a5036e126c18c81071d2602e498b941902c23164135449b8492498c24d897712fe35ba4bbd2630936092405281b71ade09ac4bb813b29fd25fe0db80a502c225da124c49b146a06fc931824912fd28d624d9247004e345a4bfc97f14694f062b99534a6bf165c9af4c218b1615d42c38c20a62f1f7c3ee95a92a7526a62cf943513524bd294ac35f06c62772923c9ab248e02a2931c49b0f9e4df44c082492aee06fc68b524780f656aa68bc7d9064a54fc68b8d6f0082041cad495caa2d3162c53d4a339466294a882d1032a5e4662519ca8f052228624c2c36b06ad09263e7937d049125de18c86ab0d521f7c3ee8a33048a01e408c953a8493092435585c30b460c94124898509361fbc2e18a3512ee25c47bbc1b50b9925de47e88bf1202238435586a90d4e1a7c51a8d6f0be225dc4b9958b031e25e22e3c24d04d5092624d83251a2e1f3c9be89810b8e029c05281b723ba092403c9399024d09260538d17014a47743ef87dd0491171e2e191051eee1f3c9be9539064a261404d916914b627ac181839d146e56645238a7d0b02171a8b4c9850b86126c3e7937d2bae12f4a1e4f778b863ddc882c7cf26fa3a54aeb4f778f9e4df4a9c832509363ddc52d89eb287e0d746b79599148d3dde4c2849b064a170c3e7937d2bae12f432591049cd757f452f4d6f8496090c02d959c93b757dc52d424993b64b1c124801d0f7133ce73580289547092c12180790415261624d85c30f9e4df48e18985146b1f64192953f0486345c03c959d2a8a1aac97a84b72be528ce3ef87dd2ba24c5c1054a2f8faa56d4ade92f493cb477409549db814a4e649634983852227624b6ca4f149a1264528496b81ae13a23d7c5950f5d25a68a69169081e39e22d1c5a31d2e298224dc7cf26fa126a35cc1072ba1126e19287d90d72198c353849b2a8a55bcacc924725ea3164013826b070202a224fcd6f04d5126e35c86cb0cc618c43ea87cf09362974508896d12e24a5497a89df2b6a297ca4587e50d5629440568a4d0d3e1f6452c81b3093e502c2c18f7729b6295224dc6b90d561b2c33186310c8a1f543e789830fe2126cada8383204a1ed413586f70aca073497a897712d625cc396874b128e229c471930928ba580cacd897889371b2c33187cf29161aac35386310c8a026c3ea960b12d2276c9e0896b09362a8c4bf49db93c227a44f2926313b525a635587d503620d8cb03830312d225ac5178a2b146a4bd424f858319e6171c51995f1144d582e5388aab14762a24931c49f1547) (ReplayFast.packedGroup 6 0x378620b8da89aeb35d40eb458d8b6a16dc36e84f10b1a3784265458d8b6a16cc3c784f10b195a6e0468028ad2b5a546ad5699811600a2b4ac5f30be217bc30385b10832102cb498dad18ca35c46228cd51022017401f89591b265a541eb923509da13ec65792d31b4a010c066854d005202c491b569580ba31142f985f10b62226c4529201109a5a3c6c08487196232bc02180cd0052025491b49598b6a16dc27a86dd2d2a2562b4bc78f0b195a5699584caad2711746d65691810e0234901568f8b7216d433b842ca95b16e42db94acad1b020c217568ba6561332b44c4ed07b95a1e42491cf2d0b083403e5683829e163a266c5b50b6e02fc2665681885e23be90088eeacff0334014567d8e6a4ab25e0cbcb1782590c5e4567b8b7216cc925889f095912ce25988cd919a211aacfc5b90b66567ab3cc6e1054959de08d93e68673186c19c567588f259aab39c84d103959c640192d89abf1fcc2e5415784220b5c0e881571086179c6af5343836a4d0ab37c3970e6e1f82b36c1db051517a604b85e8acd7019cb3555d9837e175aa82c6610cb618128e3d1c704153f5eaec95051fad59ae3208404abb338146fc840d1bf51ef63de95d8acd31cf429c56678bea17b4337547d8c3251f29fac13127ea0d02b30c6d92cc2110ab32c6ef0dd61f82b31c4fb0a023c62b30c0af240d567e925889f0955219667686352b3e019c90b429590ca0a52b2fc637041147663f28773068247643cd489f919a227ab2ec6e50dc61f82b2dc23b25f1596691287850d120d5a07dc0ed01f64c3a6dac80100dd2e5e619835f172d34ee1b18db49a6f34ec69b81acacaf1ccc3988604acab442488884f521d5594e08381bf0e6e4c7418e812705825122b28c741279e2e041898cfaac9f0ca41928670ac9b0c749b3459f8b3e1752b25c7350ec959261988242ac8f1cdc9f95645896a590e35588070dad590621c8494ac7f003c66982151b4d58f6296807780ca101a03ac7350a71000603b800100e958ee30f83e2ac73389c85c841b210d58de1488a06969f2d3c59a5635880256fcb19c63d0fc15896b128670abf7455cafd8e84852327dc14889f0ac63345414586b72b7d58be40185d8ac5b03bc0738399261e06b409c9398ac5751ac014930f00b60a2ab14c017003e01f26c4c5211b12146a914c38101e2060a06ed22901b9518e300860328c600a2b13c6e709c5589612086370cd1588e2fb8668ac43192c3a9561f8bee567a79fcf3f2112430c2808f38ac3b01f402b805d0925586e02e807cac33422420d8e28969f2d3c3258b4cac2f422485884f71e71585602583dcac271a1421f56118b4a1edab07ce2908aa3882b06c7d50f961b42b05c3830f6d581e3f88857836a215ab01c6610cb6495ab00c65d0cc6495aadec1bf2b6b200c90748138c3613dc05f948681cb204c03640df81ca001406f558f8c6a19b2ac0c2252bd5331e02986bf0c1208cc3138415198d54ae8d9841522e54d261af8ab49d934d247644ed387823b4aa94cb1d15720d7459254f7956e2cc41b08b1aa9a7140464754c397da2e7c1b18ae49a5b18646964b678c222d9a12ec25d2a553dee30d8f7a89af1ce426b4bbd8fda2ef23bbc7772b690ebe3ff83ae855b1cec15653df8f0e4f7a90cc1bf24314e063529380a7571cecac051458f02563a77cc77b2a5133ee3a094f697031904a614b7b8d024eaa0cec19b03392dde2e08cfa96eb1f543e7863116ea1ec2589cb1316f62ddc5d64b7b86020c1c5c04b77860a2dda5bac71d2b792c465888b7b060a0c1c5ba463b8c76534a5bdcb7b06022e8a779c47f1d453b7680f82111f913b4e31c86049d9f3be4779845d08ca112c76e4ecd9da63b3c22e84651d993b3e767846b21d13b4e88390f108be3b4a839c44b21cd3ffe8398f8f1ffe451483555fda10e4294205909090ab18c430f866c846f08dc42a8890a28b085462d4ef39de6113422f91449de73b9c2248ef296732ce459b84a7166557de049834b01a60522af9c05d1d4557c608c81acabb33e6c85c8215200d574602d8e54ab17067c2af552b8286261279fd52b1e7e13ec797552b89fe13f484753d78706409270ac63b040937c67f68e15045a46aa59dcdf12b152c465928b3b06062c4280ed01d20714d3e5928905166d2c4e5a38b2706062c4a927ce2d045a3e8263cc0bd18f140ee816924f1ced3e1e593890516853a2e232844b1ddd385e70b903b1ff2084c7454e179f0e381c10a8e169f0f08b47c34b2ba206390420e910c8d8f1b1c9a74b1596562c541818b589c3b41cc835841b1c39309e27d83d6926719443278c268d8f24cc3634e159c26380c10a8e869be354ac70a8df09027204c0e84c8f991e186c01f93d6a7174c147f94f879f0e08847fc501b991e4e2c9254fbf85a60b9c1684f858c324322736c235043a08a47c24e539ca6112422e8e6c9ef7184c3068ff89cfb183c30a861b22b9395631d82069bdf3f9c2288fd89bcb39546ee8de509ea37ba72ace550a0213dc73e4e559cbe13e472a4f318dbe1c0a727d087217a140479b4e2b9c5608ac6f94cb79e623ce47978cb71e69382e36e87029bef3dec7278df7042a382a7bdd01b1f7e08847bd501b842608b480d55c989ea3462adec7130cdd56ae71390072b53084c7cd559ba122421c2078e26aa0f541c8525599858e))))) (q (q (q (ReplayFast.packedGroup 6 0x247624b948a8b3f31144bd81e31b6216e42db84972d1a167c37e891d0baa483c2ca8199182e279c901491d9b62167c62285b70ffa24724f3d6872ce5167e622897b0b6e125c54585930b3e17547ac880714ee16dc54e8a9913ce1a4c2c58db6951716dc545568d988a25ec6d885b7092e1f3c2ea85950b262a2c48ec74512395a1e27683e3009623ac6d28549195e13e46c94141828200a2b3dc8eb1b4959ce6ad84f509f6364c2a48da4ac970ca409455478ff2551a622c1e30b7216cc6228bd52c9655a4a3c8d710826319226ec4dd2cf5592eb39964aacf71ce4aa7567387b25a1ab25c5b30b7231145ea81e3080a4ea4b3d4c458b66311453553f99bb212342498437034e59a43024c45a7f225ec49a84d503c631141ed95699ab6102c6b84c45a7f225ec49a84dd09aa0f140f185b307f6311421b83db0c0a59cc4d94c45926a4fe44bd84d503c60f6c4dc8497092224d41fd93f90a5625ec1e281e30b6216cc6228d5b08323194ab4920303325a34b49866f047e08f467d897d0efe592c3f056939002199c3f096290efd5a362d986690cda344c1969576aad31f3c35595892ad208fc3b453f9a7f224d2b43c6351b5159ee00891e328af356c20c8c649baf067c0d38dd70ac54fe64bd849727b24fe43ec87d5090a515c29b5673938e0f246ad53f982124fe2b25c3d903c636c40c485b30cd21fec404953318162eac5bf8dad0f2257fc6045533ad26356a9fcc49727b225ec29b87d327e2480c4dc849727b2078c29b897b086e0f042d9897d09554fc60d084870ac54f6629a8533034e1f642494c198b6a16cc2dc8c190d5655a46d4497b998225ec9cec5b50b6e2a524bdc97b27b24ab21d2d39d07494f6624b87cd29154dfe9ec83a4a657125c541c7fd2915167e3fe859e92f733042da897b100e2a824dcc3d91b5125ee660937f092e078c2da920f1542066c54186ab2406124c2d89665078a16d42db897b152a14ac1fd89b90fc12a0e2dc85b515052a86534932b15414dfe24b8199241e4b4e40385b525a629a42da932b894a29e2969c5b5154135d61ed8d5a998316cc2da8a9e997306842b14c8d891a123c3ea93f098df156c2ae87d527f1308e0f183da97b3051c9bf4bd797ae1bf45ec4bc1aa6612323bfc77f0f0618125b3c61909e21e4c7054a9780960f8a4dbc617265524d62db85b3152d247654e86fd153523c65f288cd9806129461a458d8fb2121429d44b1936e269a255c6330e7218121eccdb11b5a24742588d5b07b23694230858d1b250f6625881e3095610741ec44ab9b5a1af40f18db10b7216cc4668d931b024c9c65784f92d3e235446988cb126a12ac5b384651a9a32240bc88d1809231c2258cdad123a078c6ad84b108c211946d28c890a0a4702258cdb11b5a24746ad86bd03c616e42d988d118ca0f8427685051b4a367c47888cb096123466d6841d11a2335248ec6bd082e1174acf8cd4913b16e42da889c91d713fc65744b38b7216d4042867f08690f66a3c8c6483c736c40f184b31b5a187c6d48607083a0f644758c231b2613b42828d811b4a112c477d68f11de367a1ecc41d0822181c48e8bc119aa308c1ec8c651ae2364c02e84ed0a0a369464484611b3e00dc47a968698474f8c6324bc18c0e23ae25786dd07ba13b44758cd4923b10742088607271a13b466a8bc10dba23aeb4f88eb11ba234c289884d126a24746574bc18bd617b4912938d1b26135463294a91ae123ae4758da4923b00ec6ba48eb88c21632468c6bd0b7216cc255967311a123362dc85b308965a3c25588cb116912ce0f18db109662332464c8032c9512ce30385ed0c3e12cc6d68d130d7a012424b86d319aa089c46485b90b6612ac230844b1b4a36040469225295602a42cd8d930b2e05d461184f9195d12ce2598cd4919f16e42d98bc0896732242598d1b0b7216cc35e8465095615bc46848cd83c6187c6d446c38b2e3d62259c5b90b661b0c25988ea919323340e941e383c6356a216c5b90b6a16cc36184ab1192233c900891d085a178c6604c4f88b636da44fc5b90b66117435e84aa913b22ac8f588b7113610bc00183d2895b16e42da968c83c736c4b4a85ef03c6323444d88a5113e480442684ad18de313c22e968f007e256462e8c610a920f446588c4a895b227446586070b7216cc019932b197211742564c8d8c0e4b4c019895326564a3464652d398de313c01f928c913f228447a889f18de31a422e84fb1b3d227e44f8cc389f6369244fc6071986117444f4cc38c0e00cc9958cb999c23234b3d41e39b625a540f143d18a124b4a0f1ccb908ba078c44d924b19a9078e46981e309ea5a7a0f1ccb908ba4804b4785ef0c0e330c0f183d12d2e22820f1c4ed09f636946c981e31b015a5e47a8d9f1b4a364c6c08d778a12078a661ccb908ba16e42d98d77192648d444e88cb09561b046614d9f8b6a16ccb4b4d7799721174acf86c1249622944268cb1193132e63038ce1007e4cac646924b11362294900884d23d6367c6bb96a1196232e2b50cc470be617c42dc85b50b62010c066802900fe10bc6c58095012248da6bbc5b90b6e013c02e83f31aed323622d8c8ca65713d49954c8d88be1124646532b87aa4cacb4f4c8d8bda36dc6468d8b2956367ab4fc5b50b6e1b74265489f8b7216cc256889f07a15a56b4a969d9ab6) (ReplayFast.packedGroup 6 0x2c48fa419180ee10b43e6849703220bfc17086cf273910ee11e867085c3064417f85b50b6e16cc614843b05c22e2c91f896b245d10ee2d985b5092e10b4242819117ca16344e689cf0b6e30a417f87450f9e1f340f18109279e4ab41fd83fd24d6142c26c8755024e04a4b4e9667033201ec901843b00510b862d985b5090a06445f28303116a2ee20c8c5b50b6612245f28489090a10b42da85b30f32064461c87ff0ff62ee43908c34832312143e38949112e24fc43a8489085a1f2c2da8189032216cc45a8bb905c2577245ac42d0b6a16cc40488cc8f3312143e38489085a078c37b87c50b6a06443df85b3119a1fec4048c390f322ee23e3c1e30dee1f1c3df874e8f331f2c49f894110ea24dc3cc82e186b60d8c1af8b0117324724ab9829b05c22e2a390c1e30dee1f1c0c487bf0d7a1b045f94489a5a610b2242c077085a125c390848909091c8621685b50b6630dc40088f089130bfc24487cd0d9f04240df95d9024e0f4495644898b6a16dc2d98c29100630aa242c485085a078c2da85b3186e1d7c69c4485885a16d440188071876233c5f34077885a122440587fd100601dc0f186e90f9a1bdc3e285b503121efc2db8497090a30b45da8c2b2bb2159436785f305fe0c0c9bb8b868d9f16d42db835b06c60d7c57f91c9172917ce3cd939b2bb91226660807783c61b9c21687cf0f96125c2cf807709122f5c2f9842d0f96078c37380770abe067c3e685b70b6614dc5ff45f3885a125c3e581e30dce01dc2e9c55f032a175a244c70f03c501de0f1870f085a078c3d487c503121efc2db85b3090a01dc2d784891866307437b8801101230c45db9145172e22d44aa88972bba0c0c9d58b888b3f12349f89202891316dc2d98c2f188630ca03bc485085a078c3d485650b6e125c403880b0b2e01dc9a595f5153a2a640f186f70f8a06243df85b718462bb45d38363074e4e6c9574077885a078c2e984850dce17dc3e887cf0f9616c424b93f12406154403b81ac890b10b40f186e70f9a4ab2216c1e3092e10b448e8c05091217cc37386e3090a167c6eb85368b3f078c2f785b50b6216cc60f8be50a221c1c2cf969d0c8a3062242c1e30be61b9c60285b1092e167c24293d88be7078c2f9858d123a10b42d9872117b517ce24b8c050be6248448e85b10b6625f43674921878a0f0c1e08bc08d9f37644f393f90efe181421b9203035624843f0458d83c618842c64489891217ce48e8cc08913301448e842d03c616cc24b848918de32341e286e709aa14ac1fd89c717b617cc36792028be7078c3578ed31516163630e969c8913301448e842d03c616c42d9858d034206ac24484872cba1b3c3e9855f09aa271c5e88bfa8b1b10dc602891d03c616cc24b89750b1a1f4c3ea86e512fa0f0c0f185b30c0a188430e8aa118d916362d881e3180a163424b8975086e0f0c48e842d0b6617cc3028621189e2a6c5fd45f3923a10b42d980170be6271c8f18c4e8b1b1b9c2af819f03461634b2e4c4f980a24740f185b10b6613542af819f03461634b2e8c4f0c3a2a6c636d69d1791313e602849712ea10dc1e1891d0b6625f43024c478efe181421b8560866f518401d833692bf0c0c4af489f913e36b2187c30f252d311637286e71eb5310e5ff8c238d2636b2609c1470f0e0d52216c42d180b247449a48b58f3616145ff448b8c6a52a2216c48b198210b40cc94dc891710b40cc8497241e10b40d585b103c6122cb2e85b3092e1b3c490848d078625f445a93f897e70ea4636874c97a30f0c0f1849717a24fe25ebc1e31b4a116c2318d5b1912188498f49218fa614ac9f846cf8356069c2d884970fc224841e083fb090e078c2d9849712fa1dfc30e83d90d9e3a545e449218a761554246453992424962245c42d034e1f64245853897a3188454d46038be6180c3914a9b95362f42550c5b115362a843f0854f17a3357422e8db69543310c22e8c469537116c2308d64951718841f180170c0926ce30e872292eb1acc1fd8492919f1294602442d885a16d424b921b1541232e31083da885b10b46d6459facba1b9c4d9442d885a22d42cf845d1195167e24b849307f6480c21b83c303c616c42d988cf12ea18142cf89b38dc606a429b497b837e4f52467c3c30dce152430285d51365232e2768d74916b078c31087399ab6078c6d6861d092e11746f088cf0d7a36a2216c1e30b66125c355897b0e72188430e842d0a9212142ea956917d22f2444f8c4f1ac9227e22e86bd1ac11ce60f1849712f61b9c3ec954d0d5e1acc39c8604885b078c310861d07b210b46ad8de1113e5a3c6c38ccd0d7a567a44fd201113622d4465889f24963372216c3d903c618743108d8b1aca36ec6708417085a346a1ecc1e30c420f646c584491ac925ee3ec93d90a6e12146eb47398fb213b424b801712ea0f8c39c9361241e00940cb8539090a3b3a39cc6ab0b6612c22cfc77f0fc2480c39c84370c09078e622849703c6522a1ecc44b08ba35520f1c49712f631142cf87cd1372078c3fe880710060f646d885b915162a6c5eb8da92ad22044a2b4a9b97a2304c2528bf29517125c4bd8c450b3e1f3461189b98b26504c0cb85d683c7125c0f1897b0b3e1f34aa689e7188a201c40189b893cf17dc2fd83fb27f126e633489b88b3f31142db859f13ce200c54d49e7988a)) (q (ReplayFast.packedGroup 6 0x321c0418459119e0284656407f99a6003c0cd81a3035206ac03f82c31a6e084416b82c91b5e18640398d5903a6210c43688691b3a002c06281ef1b2218a42868da728ee04aa03fc07f190e334c656803b1b56479c30a884304da003c1ca839929c222d46bf8daf077619dc04181e680ff334c656803b00e635640078267009233dc1c08d111b56083c13b8faf0cf2210c8fe825300fe02a2039c0731b55053692a884310d247f4040833504aa07ac95285e71b2235fc15386e70a0e152405d84e880e70f1c0f28daf029a349ca4e80730582334c6c8846b195a13dc62b41ed84ee07b20a6c14d1046026c1e3800903ca36bc164826a9047053467b8c8719a6020401c846b16c905360f28daf0c260f1c1ca819b03460e64a708d7f08a22bdc6a58823029a24ac643882702f524ae1cc839529c235fc04d8cd3001231dc6354823807e334a0a6caf71a960e641ca94e11afe11440f28daf0c2605344118c87104f334c050c0830cee479c9ac8843109648044148433014214f41b0926b03d63642411c399072a53846bf84510cee07946d78613001e076c62c8cd30bea17b492a8d11108e083c9378ccb291e1aec6d386690cda1d846b98240829b2bdc6a58399072a53846bf83c7195a02f40a6809b001105362288677190e020c0a680a11046209c4159201244e24ac21980e304a2353c29e84ed0f1616b46d14af783ca36bc45ac267190e0e641ca94e11afe003c0d481ab0336068c1628cd31a6e084445a41e5872a0e64669803f03ca352c57b8cf729c2099c6bf8c8708a2020c5b2d4b523cd2bde0f28d4b19a600fc5db8501195a13d46c8949d1a4e184c007867924aa210c8fe886915ee36740068c8504a52bde00781a90356066c0d182d7058634da0f2ccd3007e2edc27a8d91293a349c36f86f70c260edc00781c50fae0e543e8839906b61e440ec87b11086211c434926f04a235fca718cf70cf20cd457b890b03ca2d920f3c869038a1b7c05e890b101e079c6ce4bb797722edc235845108ce321c6bf8da31783011c64f4bb9977211ac5db4bb9878e00225dbcc5719a516fe2df93c2976b17dc2f7866e97634ef415a426986d609a25d3c52123f6147a5ccc6dd017e52425cbc51127412e561b58d1c9717010cb3f47978cee112c34d46918df61a443cb4b89833e0d52315c7eb026615dc3154b8788a247da5c2c80907592bfe3c0956495ef1b7c19a82a295db1c4c3b54aeb8e6e1db255ac54b09c52a2e5458f0d1dd2117477d446388c611847734aa1818a59e254dc60f03a52a2e545845f08d64682545d16108ca45324f3c65f0cca18124eac7d306a9206640c90e9089a439a40cc45f103121d622e887493a7117c2358fe6939f43ac88484f71e812736936846508ba3b824e3c9c71d1645dc22c8ef4938f465c781844d23091b3e367913a937317ac20349a18bea17b4334499ba3d22e0467d49898732201c35687e092fb1cdc17c497585560bd24aac61f266524fe9e8817a92434bd4368491d801e0e541cb8ab503ba2b2a478c4791021233e01a814d0141233630a8cc92bd522d6af580371279227e40086d490eb0f1c48b845f08b63c223e3cf6f22aa13dc8d347c586264d9a3dfc7132a8d1e6633c869a8e732bac5fe858317f5038666f80e08e43052c27680e28e2b18646b58e0a8e0f129c6af46cfa2e613d48b546c3817e13e4301c6dd09a1174e02480a88b630864ad441e983d2473a2cfc8090da1165e5c080b72cd516362c181b325a1137e09e81bb0b2e05fa26cc7150e0e1812258c3990d6a1f82244c2c9058a049a216c1b3237d0f6615f923e83c718d4200407780ee078c21681898a22232a03bc0770b7216d41ec818917a510b624b95d90859062639c8497085a078c0c485f70911062624b842d0d8612c42ed807703c61f142dc81890f7e16dc26c86e50dce137c5d88af70b1a164c2e9458d982e304437b858906c656f460a93ab0be60c0c5c244df80ee137226cc497085a12240f144b18ffa16542ea4489837e483c2eb95b50f52164c3914141828a0502242c0412d3510b62d980770b723a5c5ea43d980ee515cb4e88112ad10d66048844285c306dc0924191a7ee1e6a03bc1e3092e01dc30e86d300ee16340f1861d0c420b842d98be9113e2f2203bc2e10b6601dc74a8a6a80ef122424b842d0f9a0f64aa6819113ce0b8403b87cf0f96078c0c485b31002202424284d51ee64fb4a09859f033e10dc96f855f0c0a14440e789d31342269c4cd969d06b2262432295fe8913125c21687cd07b255340c889e705c201dc3e787cb03c616cc24487fb090a275426a8605086e167a244c497085a1f341ec954d0322279c170807703c616cc2588605086e4ff43d48e9517d9121640087fb0e450f6649a82e1832210b43fe880300ee078c2db82e107b212142c987230b1a2f12242c4972bb10f660c8842d0f96078c24b83d90b26175c0ca855f0a162a6a1ecc42d0ffa200c03b81e30e461884a9942e1832210b43fe8807100601dc3e681e3092e26e4391858d05c22fbc5e68c2317e10b8617081e300ee10b43fe8803092e06443e689b90e46163440586f70f8a06243df95d9255a15942cb854907b22b745ce8bcf06c617ca170c1e3085a1ff4401849703221f344dc86032a9a1f442d882ff021206fcaec9275255a049c26f854d2cee) (q (ReplayFast.packedGroup 6 0x6760ab819d1a86017469084052cd63a8c31e8cad050e06840cc80af08123014223440986261022223c3992676010c0228041002a095c6a585f5021214dc09382ff1582504c22384b12bde4a62223c4472bde2034139848924fe173c68d4ac18bee095c15a85eb09d22ddcaf78c33101a1c8c16883811a9e173c56089f90c964bdc4ff4ac1965a2c5c5478ac12b5e2d726a7d5d90a92346e76789fa96ef17dc274839909622ddc2a58d1a9a9704246dc4cd7802a004c0b2814896733a5459c4cada8063a8c1454b778fc2155469349dd93ba16ba0cec7bd1a2a476c0898d010a6e055cb3593370c82165c0e583991a8601741e0819d02424ddc12d8b772a95305638b876a96ef08c4003419d835a024c5c58313024d055e0ab819d180a30420cec157170206743de41a9982a293a0cec05d00fa01040ce96671959067603981a90c6a52a40848cc100ba01f40218041002a350c1e08cd30cc259f440096932cca13a4093819d04d906a6039805d00fa18d44088041002609cc136834916ee17b466b415780ba01f402180410026350c0ab8cd3065e58dc4008cc104e609b41a487e1033606a46dc4d379012546a693d66509d1055e02e807d0082328c02e807d008a01040ab826d29c2346e77889fa82af301402e807d1a36349cb1b8cc102ae34dc2fa87cd0ff652a42d5938f0b5d34de0ab96670da1346e60296372c520f040df88071a3617ac2fb86351241349e02e807d0082579268ec8072679346e9ea93a89a23545455c4d018c7a1d04a544cf78afa10b2670d147233214047af4cdf86be519220fc651083d3376049826c99af0dac0ab4cd38c7a1cd4a5443498d0e0d241324cc78afe15e45a84cc18d5657ca656c15719470dac13945bd80e616f264fc57b16913236a8a89d6990f569ca9d4409a80633ecaed8409051618f49f7426984ae09a2642c29314a5126e3f48583093531de38b862298d7500cad68c6a98e70a4c53e4c6f87020b42636c45121f531ae36c828698c7096c1354c559f923fac27b8f16821b043456a4c538dce13a2388ce7d1ef63f3c3048fcc8e0b1c143888604989f0ddc1394c499fde1d247f94c43a84646c261dc0e9024d30de3e68536986730cc5044c35836e58b40934c33955a0a4c52e4c318332049a617d4030db11ffe3ff8ca2985b3dbc28091b498573bf427a8f049853073402e83c100825a62611c5490b5530161908c04983f28641468a52983b16bc2d58c198a92147a60bd4330b5d0276041809c8df3185c37c499f8bfa267a608c28f1822288260ac28d142930461468a5a980b0ddc1d54bf3855648fa5f7cdc505952fa61bc92ba97cf440c22e910e97b7404c13b904a97af00e430686291a012d861e081cb0c822d848ed4bd38ff61b5a5e8cc5b1f652f16356824897730ddc5c24bb793ee0c0c4f94b9b84e6022c1354b67808209ca5b2cff31f7a0b2478b4b61855a181257bc61b189108c611882231fdd2b5e40187350ed912be1ee84af07b52b5639a853695a318dc5634acb8ff64c52563c1072991267e12d927a9273335c1fb492b835a048417c491d805a331a483c6850a9e1112467c6612cad22d62f4933708812226048847d0881209e2fb85ef0cd1208e2a796128faf082495f805f240d1e4e08f823d266a4c2c337476f8a265852316cb6108f2478c0088013299e1012212c6dd28f90e4e23c840486cb31cc30142dd8a9213a212ac1f10515094e39b964c83cf0aa498e41e58e5658820e2c13106c205520abc01300824daa040c081141502868d586bf235902061498a5e80ff113c22a915480e7003c0d481ab0336068c03f8d27293a36440398da30102352c0508cad05720b046698d371b5e08445b38619029b315449d40a199a601fc693949d1b2201cc6d184f30102352c0a880bf001e06a40d5819b034600ec07192271062212449c8b671b5e0aec69b821128c102060d1807f1a4e52740398da30336364400781a903560afc15e82b719a636bc6568d370c3213c4040407380fe349ca4e8d91001e06a40d5819b034602846d780731a960af415b8cd3195a34dc30c84f9010302fc108948680e702846d7807f1a4e52746c880731ab236ac3c8814d195a334c36e84f90101053662985ef264d028603f8d2700e635641ca83970dd20ad400a8b968103186401d870328f6495203fccd300fe352c14d80731ab2028467b8157038a32b4168803b293e321c040814d0bbe10920e2cd4b19ee0cd40398d59001e1f5c1ca87d10a2636ac13891c10c2a19e4a4f861f0f6236bc6d3963f0dbe1e44314899f0edd055e0ab8da303361f442ec807f1a96028467b83350536003c1ca81a3072e0e641c98cad05a20b2c0bf81510dee0bfc5688acb15aa2b1c48e82dd036a1fdc13b8327075218b456b415780e6356428b81570062318c03f829b023e0b320abcda303361f442ec807f1a96028467b8335001e06a43eb83950356068c0ab8d37058e36bc3d986df120e18643c98849173624b444487030afa0d92050c07f1a9601cc6ac800f072a0e64a708d7f014200ec01b8cad190e31646d585ed1a22185410781d3108e49bc9938da30f2a4842050c399072a53846bf8dab0cee0eec03f8d4b053601cc6ac800f038a185463b92551b46212c4268829014236bc16886df108218a4a588da6814318540398d59293e) (ReplayFast.packedGroup 6 0x2e242078e111a2e21b4421833897130c2c1df83c11bc25212185c68d077e0f048e885f10bf20f0c1e2830b0476596c33687610d7653945c4840f22c61b3c68c4b8987860f1473d8e692b923a12185c3bf0782521430d868d19fa47442d885f10bf20f0c1e28b891cf639a47208223239e210c424884710d224b443d926f154238cc18587450cd21aec63a94e486170f1473d85b106160e7472682bd057e35d46b18e8497130efc1e094850c361a3467e91d10b620f0c207822522c643d45c491cf1e5621243a2887b061933f616a83c1077e47442d880210bf20f0c1e28e7d290a1a3430d8cfd081e08948b1916b21a637845c491cf0dc2082479588490476353c3a2892d21ea0e7489188131e9e0b24367870122e533f61df83c1290a186c3468e7d05aa47442d880210bf20f1473d8e330dc233f4104820d0476353c8e78e41073a0c0c4248e4d102624b46f382c919d63a1267ec3c51cf6031437083c31cd20f0473081c30b6217fc1da8dbb1c22473c02a8843101e21b44348085010633f41538e191b9609d41998c589cfb0efc1e09485078639f42078e69078a0f041df8e8b05760ae46f28c5708a25392745c03f0c360f1473e840f1cf60f041df85b11c82088c8e78849125a3a2c16082bd1d0a393427a86dd24625392745c5b11cfa103c7208223078a39ec4098de69cfb0f041df91d10b6217c42fc83c3078a39848b1916b290a08945c48de10cda08ec87a8d4f073a448c40982bd1e9d37862d883c11cc2409c10c83c322c60efc8e885f10bf22e243368f2b064e09025c4c6bb22e219dc2288cca93230aa417b82f50fa62e22346c033007e38022d8cf9b1c4e0efc1e0959b0b62083484380332122186c34645b1804217c42fc89911f3616c41168229200e42e48388209062a4be26ebc613292936eea36820f2ac536e672b8e6908a23a0a6d7c61b239d36ae8438c5b1f35369e392872b2a9a26ba6d1c3bf07860f148a184f522fd364684384512131361e3e987cb0ed135fe3fc95789a2f18bc68b4d75877e0f146b5d30522ae3dc427b91a89acb1f4c3d84d618e3e1eda6acc595131d0de61bc83212575353e60289709977026c0e249c9877e0f148d591a509de454a4c7c3c3078a32ea4c6c98d0b12160c4e4498d931a15ec4c74d4b90024c526a1c4b700dd346e15482cc99e30d84a324cd78d6e0f041e180b70929259e39b8d0492cb25941468966995b1cd4aa64c29a346454427a91ae97670f041e28b77821214d2582c0b719e12b06355848c929b04f4a02492b882a44f2406c0b723891b060db80f102fd165e2f585f70cb6248224dc13701da05fa223d1db2805107ea6582d2881306dca0c419d9d563f7a0abc05d02ae126c1ad8b6700f9055e204844702ae2b048ed880d033a59ac360805d00d601f418b8041008a107c77884790da6245c97c83131d9a2ecc11184611255107e1f2841f08f24f4c540441f8922125c25a8a7b14fe298452787f1036a107a24dc409088e067466081571582476cb35880d0d76350c02e83c10936125cb3a84b500fa00ac0208043008a09cc778831714f6165c4a682ff289a293a4a6c11328d630d22cbc3130b2e48fca178b76862f06f440483172491165e189923f057e165c1118fdd1f963fdc7fa96631a31165e88a90ed1e8653647da449b8812111c0ab819d1582165c99c825b23b62034660849b2cd61b0402e86d524062534369880712aa4be430e807d0082010c2228b6106262e9c5828bb31852088c88a90ed29b23d0a614cfcb1fee598c53a4bb3922e3b3443a82231f952c165828b771d9a15fc2c2830717652dde3c58a7b0af61ce25b0c1b72a812a9e2c48af092574c844e98eb48813055c0ce8ac10b2e476c680966b19824dcc406839900ba01f4020827308121b5490193d3100e24ac8fa855119ad24ae08981b713b9102602e807d008209cc02285972672096c40691db0226340466093732cd61b041cc8d43096a2a9c98a87fb16c206b4495812108112d860b289dc954f2ed43668aa70fc1111e0ab819d1582165c99c825b23b634044068cc102264dcc36083991a86017422386d50fc259d403e8041008a4c541398bb513f63bc4553c7a7154e1e22223c05d02ae0674660946b1582165c40691db1a024ce403e8641088e096c3aa8045093659aca81804500861b3430e8ba72405111e02e8157033a33045608597101a01f402280410ff6202440393730d82111c97c86cd04e618741ad8b6114162ddc58f8b27168e2cfc3b981b524c52dde5058a8b14121bf44ff4b6196b22d6c5a58b430dfa2a2a223cac123b60c4c02e8157033a2b042cb880d23b64ce403e80450082044c2234b1786be498a560c19d02ae500c4089315100e549a440c341110253b2553c54b0a6d203668a94031a411b0602e807d008633041cc8d43100259f4b3286c10332352a360d46b0782485c99c864123b6096c18e9505182a181224dc0132c3506760ab819d10224cdca0193350c6a52a43388315247e0aac6149521049a09ccaf295ef06b60ddcb29849b140e02044fc89f513ae28142548a2689374cdc126849b155e2a9c99b824d14da27ac5238e95144d126e1498081147a277c52c849b0d82289a223c409247d06760ab805d033a500c99b864123b62b1c680831326ee01f402080450813096c5b094bf04e5)))) (q (q (ReplayFast.packedGroup 6 0x353c1f583ce875b000c1118813007e177c8e7884311a60bfc002807f12e601b41d68c5707d206fc08d81b71aea262c7a243e9800625cc01f85df0446473c42188d3075a315c27684f500fe212443d83091a9e07041d082ff000a18042f883cf0e4a55341f483ed061a1d14395872313324b0489b43ed8e5e25e21f5c7252a9a26bc6d3872f06190fa63928da70f7e26ea1e7c67b0cfa19dc2b28957122624dc453879d2612261c4da8d59176626c21d6c3c9084e13421d0c2ff0fc60e849548970861316dc2da84d283830e3c1c58308800b0d6c4ca400383820f141df914f000613141d68fc903860f0c8a1897300da0ed41e09155022a047c30a86770a6a43ac1e7890b1086214a001c3ad077e3f240e081c3078a453c1e19143078244ec4b9806d076a455430a8677000a0fac00181150a6a0f3c1f4883f11b622e426983e708690fa636e86e107d10fae1df89731f92455430a83ad076a0f041e19143078a453c03692551086045429a83cf079a265c36e83e9a1a20b048ab40058cee18540068005099249541e6884307d2480421a43ad877e45540e08d75077e3f24aef807f09da0f0c8a186010be2009c00c86150cee4954423926f075a1c8c3c5869b0f2e1a5418591470d764af405443ad92e60efc1e19143078a453c7e481c12bbe35d41da8cad079e0f3437090d105760afc4e783ad22390f3e1df83c1227601b41f483eb0c5e189c4e0901f22a6335c4c941c1877e3f244c683c5077e453c0e080c50dc23f240e183c322860f0489d8973076a0f3caef92551086234c32b84cf07d60fb4215890a879f0efc2ff9157078a453c0e086e105363f240e183c322860f0489d806d0be20ed42fc853f21d60f3c3c991530c4e08ac0e9894d10850f3e7e4901f1dba535c1e745ff878a0efc8a781c105363f241e19143078244ec4b9806d0be20ed42fc86190bfe3d2429f90eb0e02074c1158edd0f26454a380c3c5077e453c370829b00da17c42fc8843109221a44968aa119ce0b5c8a98793203d14fe08f806c83830efc1da8973078244ec1e19143078a453c7e490d10a7e455c2ff8f49078a0efc8a786dd0c320af415c90eb03821c0449d884d10a72e240e941c1877e1d143a4915303823caa2ffc6dd0c32070c01d8cb1017e210c42688d3099e13441f583ed108210ae215880e8a7f0efc7e482c12bbe3d2429f83bf078a453c05f94a28a7f0efc4c641c18382421a1d6c3ad210d0f360e186150cee510c92a407f92e601b401083bf00320f0c1e285ff00fa08341e69143229e3f2429f898f078a0efc8a783c122760064010806d00fa083427884f322ae3d2408f91d50582434403f860f22a608f480f83cf05ae214c4378aa080ff0f141df914f00420064036807d09e2455c2798f4905824344062811f23aa08344e28003078a0efc8a783c3228614fc1e0913b0dc2074c421920111a6134c1f3807f085d2716010801900da0efc1e0913b00fa08348e7884310da0f3c80f823d1392189c16090d1132f070c1e283bf229e0f0c8a183b50dc22536485867722a90f3e02a862f03de0b5c16090d0879b00644b9802100da01f410685ff077e0f041e2894d259e13bc27d84fd079a0f3c8b591a91ed2265c8e7840d10864694436823d205e015431781ef05ae0b0486c494d80320084036807d041a17fc1e183c5129a45fc7f5844f137d253600c802100da01f410685ff078625347ed861b007e473c42588a307ae119c8c2494d929a17fa4dfc61b1a5d253629f894d078a0efc4df498f929a146428d82c121a2195c46e884d03a6263630a9154929b0f0c1e289c5131e50144a6855b139606543e585d913192e261119086937f03e428d45ff92e60efc1e08fed22a245b420691ab077e454401f861b078245b40368021004e17fc00c807d041a08fc11e91cf221642dc819884300aa18bc0f4886d04ea571c0f7826505ae436c1a28995226126765f390ea861750c4185914308b23b824c5c9b50dee262c1ad83c3078a1eb44df85ab0b1a2f643b9899c932f01b41e29109023e3da24cac39d075625c24c9c23d26192606013801924a125963098ff0900b460422891ac8b630f0c1e2917f09ee3d5a185c4511009070617f83bf171244720dcc0310c2a33248e7406d86160efc7e481b9041a0efc1858e57006207444258821078244ec029806c83730efc1858e570b6206e41128fc88373264c1df83c30616450c1e0913b0b6217c42fc897323a20704a7284591dc206e43378cad12ca0f041df89730616395c2d88225290925960138019132e0f9c4ca8cd701522594a8e897083730c2c1df83c322860f044b981c129ca11647708027003208346b1911d130206e40544d6386160efc1e19143078225cca7284591dc2395c89d8053078a453c1da8267290a41340e180310c2a02148e78843101e031405f90d1057a3d224c0c97107820efc4b991d1041a0f0c185914329ca19dc72b913b078a453c2d883b5073a43ac11d9485203e070c01886150c5e473c421890b0dba1b848ab82bb21a107061e083bf12e6474478e85b10be217e43368f2b097a12e40e08cd7130133f631781e8985713dc61582c91d3d0c2e185897298eb3ef41128e4c900b11ac77743ad86b60e744b8880507592e265c2839d12e11a363098c74861733f41e083bf0b625214346830b1b76) (q (ReplayFast.packedGroup 6 0x352622e8c5a927b00c449e9580829b1864115814d19cd134605f84d09a5f3a0c8aa8419232d340e33085e30efe0522679cff11a323f6a675c77b0f61337e28484e699af164c2ec8197282532b61c38182990b18dc0e5861d0eba4884b2e86870c0930d631c96328007000c61a470580061c122cbc0030b2d31ce00194069487000c52148cf8006233a4cfc003133d2e2e0018b8a93cf000c4f344d980061362242c0030909311e0018c468eff000c3bf44ab800612aa490c003124105060018140927f000c49f4c55800658aa626c00327a130ae001960097cf000cb014bb38006595a07dc00301f52e26001938296d7000ca8249e58006279258bc00319e52ad6001940a951f000c5b549a9800626a2517c003145d272e00195ca9393000cac149c580064b5a4e1c0031bb127060018f509377000c9a349b580064c8a4d8c003287126be001939881d7000c075482f800620ba4d6c003256d266600193e6932f000c95c499580064bd24c9c00324f51ee600187b8931f000c92b498d8006477a4c5c00323b9262600191e08053000c0144605800618124c3c64b28b11bbe377854b09d526063c7869892f300eca51424f817a1b7c12740c1839e072c18a80c092eb069c0788126834b068c0d248db8366236a45cc5ef117107be1b181ee84f715cc13d48758fd6337a315c3630c55137624b887483cb1fb40f243398bee1372148c03f06710a3e147829092e71fdc7bb49718dde2ad212ac6ad04a92596404806e92af16ec4c4494d821625d203bc0771b19252e0018025261d244631c8e9a92170d8468148db8fd24f9245cc5f72b2922961e38e5291271fc4a8848718fca525a437c7312ab921ae333954290b715d4a9a48578ffa4eba429c807291520fe078925e907b201c1ef47bf827a06dc44947bb843a3e023d9c10900e91e862c193448f3f13ac28e40258f3e00944e1479f87021e7a0f7c57703dd1e7e0e6826a8f2f03e41674793839e07341b792fa8e9f1e843dd879e8e031fbc9f546958c6e08f4966467d863e2fa233dc08d24bd195e68a860d9a024d9a300c61b0c1a3e7a2ffc7330c8517e6022807c8be302a492f804128a9178e00187810f0a54122f0c1b3036229622efc5830f3916c660896368abb158c2ae877b0b5d14fe760908108d6427a29cca8f0a5332144ff4527949e31cc4fd44d3882a4392265c6a52b0d13263fb8856898f38ec2068e428983103c20d90f683171304293818b265113163be8373204910d639683030e9d10ce8608b87213510be3e987b288571dcc0da8b16884f0e0c169442589ea463a1f6ce591cc6103474343eb8d561b421f4c7fd24310f3e5e286d0878b0dac1e1c2a905950f0632784a924750efe1839514876b0c94b0443ad86da50021d0c36125fd009e3708026873f06dc0bd8335833e049a17bc3e727010a9e01b842484f7108c4a54217836204cc0a941ef8ee21fac3cd41a5834a1f820e3c1c70446085c7c041c79f36084480341c18c3653d2061c6170dbe2a84439893b19d5030639b82f680ff0b5c550886b23ca345a036c03510e1009e0628335054e216c9524021a49a10c200cc1c708a247f429c4005a2461034899400380da0f144b9807f0006001400c80c1041a0084206802722123ecc768898110260702013c20d00da0f041e2823f023e009c8d288131ed9008603683c1078a45ac7ea90f5023e204c7a74019800a000c4b9806d0be20efc2fc83c107860f1400c8fdb1f66009c229823f0cde047c3b08c5525ce26b200cc9730006030c206800500da008400c83c303de460c87e823f00f907be036802100325a14041800308a600e4a5a8dae83833d0411f8f6c81870014036802100320f0487a800d864a01f2002c973077e0f04002800d28750156a9b840b082e45ba006c003000a003403f806d07820f147cd90af2122186c01f80c1041a08f48e790071086212c02a862f10da228c0f782d720c6204c79b82c1130242f476284f51a8103060368021003201f2013cfd5081a3fba006c3c32131001617f80050186003406085e10186000c01f8223239e210c42588291146178400183c5004e44bc36e86e1226e43340e083d709ee0b047a241c188a244d2013c5e1000601fc013839f07ad009e900800300fe25cc0138019078a0f240e08c4d013a3bf20e0c3c90bce009c00c84c50866020c0e040c3800601fc013801907863f6c893861b007e088c8e78c4d1096228c06183d71b4616c4164918681870efc1e1830a801b003417f8005000601fc4b9806d00420ed41e080c10386186c01f8223239e210c425890b1052228c061827b22463b64206862f2266406411e88fa84f709ec1cfc027077e00641e18c4d061509ee013801907ae070662683c518563bf2061c00308a60272060c00300fe009c00c8fbd12ca030c6268eaf08a603047f840c3878a3fac27b84f516c9030601c83d7114a20ac64d400d8cee3fc433b800d078a469a006c223000600fc2ef91cf109221ec0e0892d1086234c33d867d0cee178c1d082ff000a01fc2b28973075a002c06280c3018200341e48427099616dc6a7839f079e24444ab895b11c221dc49b883d0a521e742068e0b1a920c34172827b03d10f3e397872b061900360068003044600fc2ef91cf109221ec0e0884324020e8417f800500fe315c263842f0b72) (ReplayFast.packedGroup 6 0x51863ec87cf0ed1515e3c0878513cd2d967e48b6509ea3faaa21c6352cd14f9e1ca87e1104b20949f352098d1612aa46cd20911b150ce0398d8ea1f31f4ca194e45a1e2391420790f8a8733f242058fd4a86b53cc8d854338d161ceaa18c7fb0da150be399820aa85b5304a11d23f1a2950668e392c2a82f16ec203495f8e5a257a3d5c7a70f55503e0cc90c72409503618a8e990ecd502e1cc8287240e017c9f6540780be08229b5c01b26d550162fb92c29a232c9459e8d11166d5006592944d166d4ff674c940ea7f33a0c8aa841b23614fde3568025073220045d987e0a7df2aec5138b1ea7db43ec10453e78f0218129b5c01126d516fe2df873d0c0928c65298a91060628c29f2d40d1b954f868e393d981aa4b0a3d5c7ab0fc14f4628084ff22a14f3661a84048e771cfc39d8604a78705042b053bf8d0a1f829dec0fd2c291d7e74c82ce8eb31d643af87e0a5133fbc7e4840d1fa9445e7008fef08363f22725d2892239392672591171c92102c72351178826106488b53af98561ed29d1c7d90f9e4e8a9d2c199034e431c09153a38d623b72298c0650a614e860db817aa73b1f443ef86d0a0b344c427e8f449c33386482c841b20994e6e03981aca52b52f4a3350e3a52a438a9ccc6d91d9d4e2636c830aa70f00943fd8a8f0da14e0e38987f90f614dfe1048c4d131a06b29b5c01d18a94d860d0819902fd4d660b7816303594d1e8e2912f05a14d0653f8a750dfa2a0280bc629202d44860db91f49c974484725840f22354cee3fc8768a66b08e49b25333824204648e65329824204640d65327909a0702991c31129810d5e9898356a64352f436b531fa1f6082a98ccc4d03594c3e0658028a61b04cc3b88190a61706840d380d8a60b0e5415791cd0051213e4c5884ea5ff28ac537830314994bee03c81b7189a05fa633cc6728c14bde3bf855aa5eb1f343ec86d4a5cf040c06c52d7806a20c441493a2a5a7526c16752d1943e0a3452c52cf84da0d1c13952cd8c324a2a5cfc85913012de65cf830316f14b2e3448c7e813b00dc04e52bb8e6a553a95cc6771199136626c8fca812302540489160a42b1cb490a52b7a0e23ecc10790129383270436a52b5865e16c2954ca13149a0a344fc4d03a6ce094c319866e803f007400f801b0cb6340a11bc23707514a963bf8560999f19bcb33913d072a09922f1c3950bc61f82416c0bf029e00d4667882c81c300d40708c9aa533160c2b48ae28287050c09f8028a52f10641128d488a6314c49f052899c9a103c8915263808e045408d91cd24c602a40ad9114a4f7142c4655141a28250d484f84492119042e08580d8a42b07741829214a4db06649c44397872e041c0d652659002199c98a50c781d203d44a54cb9895650da19cc401067234f23c1c4370f0632e424a426384c6050c9d24e8da18e08941138e8ca4c700948e68047135e02a292bc7fd270d4946acc812aa49314ac2a5854d24771f842dd8ef2a19b16248665239837e48de0848126a443018c02f81aca433106c1168af6a423141cb1351f78a022bda8f7c6172631479604981aca3c31dcc1b0858ca3bf0c9c3b550c79f46431c1168e2ea3bb0cc409449cb8622272a372c28329fd1b8e39191dd0dc61b9436586cd0fc14776b118722a3ab14449964e438c2a074a2ddc5bb1c8532162dd8c84986b16ec61a4eab8b763aaa643c5bb190d349e2dd8d26881316ec20440038b76000a5d8c5bb176112c62dd84b089cb16ec27251cd8b76569a8e3c5bb2cc947162dd965ca37f16ecb1a51878b76471a8b9c5bb267545c62dd966ea2c316ec91b513d8b764732897c5bb277920be2dd882e81ab16ec06a49998b762662893c5bb277d44562dd92b4903f16ec40f50fb8b764b2a87bc5bb24c91ee62dd87b8a1cb16ec94450db8b764882412c5bb10493a462dd9238818f16ec06347e18b761f820d6c5bb035938ae17f8e91244638aa866c7e52a7940be0d8835d26fe4c02813c1b71d4a049a80cc28d14a93f7e2dd9665282d3f2e5d987689b1f16ec721840495df50b45774d518bee1bac17e95e126c932f602d823d26c521162fb85ef0cd9170642291ef197916ee6a885bb0b82168c6c74faf802611026b3c6dd1acd3dee2358c5a99eb08ec67a4ccfa402234c6674aa185ae2a827bbc22503713dce30e87612cb53d6631b866c9e6318647984f51804613aa569cad315d120ce91a803d10653d0e540856914f12ea65d48569175d3cae5a4856916813c3600d807c95df3c2457a856915dd3c262b58583180d3bf63ec94669ddf0e542dd87fd0efa30d2774c57f1209373e11582291b9d3b9e3fd86d49dc31f643e786b30d5e3b7674c876895a72b4c56c43d9858a0f6276cc9ad18e53ad61af94449d57024c09095f09d4703e4b254e9b8afe4d0a74cc7170e1218126bcc7fb145e1b5226bc6310c3e56fc20284d71af13a5e05880b501d53a2e236908c9d0f1cd43b44e7d836e4d5407983349ab315dc6ac4e6389aa14d2730d3cd04f5394e4c581249c87019474c4e3b828e1e1c1b595708e0f15fc3834e0b989a05f26f0c4450d0a1ed26ecc1b725b605ea6d7c0b50051369e18993409b470e1409e859d0d8136360db80f102490dbe1b7825f188218123dfc59b0f7d35d605380a51311358ea7c92c49ab304cc99494e729d9353e5c084912cd5))) (q (ReplayFast.packedGroup 6 0x111c9a556b5a58635aa691c5ad1a46147ab59c4591d7d5ac68438ec508d642eab57ca2716352eb612d8bacad5b1cdc4d84b1f963e2c9c1af8b48ad57025c13743e1982a1dac38c83e0ad5317d42f6866ca9973a64a305439a8723f828d4d4cb2149457e8a98f6d0a0246ca81ac13b1f3934f6a708c131a79401627791a8a0070d8c5c64f219e42400c27b90049f7b42f484384fb216d2d7e1498a5896b3447480d8fbc964346ac8a8840d22d908c6118903495872b0c5ac8b5f144e2c8283fd14720363f8281fc9c309252f364d6828a97972ccc5e6864d17953de6a0a89ba965f193c3258b2e89ff457c27f9158981f3e4480d9076810b3de480d907f2102400c8418085207d2eb60fe860495e7303c5d6836315e55a9e290851f0b2613aab52d0bd216e421c27d95bea7fb00949fe5621858a09caa51d5ed006a3abaa35c19702f50ce62fb83389a0f00c468345e39002178a49fc025127d039611280e49aa308f4a5146f38de63542784c5811e1110d63f88434930f1fb44c34c73a8d631ca521c0251485267e2f6899e917317f445c49b5804a26d24c9c02513251e063c09620987b1fb461e52a383664a8a3c1c6af0f05098e0578262a5df1fbc977556f8a9214142f68445004617bc27453f5804a181287dc1db21f52e6627c8b9881cb00c407245df8fd2177a00cc61300311a463f68690a3b30d848ec4c2586c24fd232ac2210ca926c6ab789b0951f00945474afb95ea309457d41a9835227eab51c0b9035927364e691551e06117c8cb4c6dad46117463656a3a202112488356a181fa497ab4ec1b72062213a7cac0a500513d268a8915709fe3d227c4d49b04be552a7bccf951f2e3de47cc80851f11507e012941e9d57023c755569ba2aa451c2309150ad331a54b4bd2172d2b431c6185693983e27fa6bcc0251af15a364df9146ad0f01040548f0d80263c329f7d3ef1685572e37495caa14f119c8535685844a39c2a96d52d1d0159fe72795bea67f2004365801f0fc13ec67d88ecb267e3b0a7d8cfb1210611ac8554fb188ca117c8464e3f8446389a220ce3f044a3ec221fc43f088217d400d8206acf309b41a28272acef07f490b566f9cfe42dc11991aaa397472c8da45f38fca17ca8d1c56319be4a925c4d56f171105368d191ab235e3fb436e814caccb11648c056638ac61414952491d923a41c2b2ec62128f1595e6128b070b0a2bea834c38327053eae1b982649c6f3eac83482251c6d43fe22890fe81a7034c0d6564d800e4be29f7d3ef16914f261858b129937326c9e4922c9dbb196c4008edcac7f1b641365637a71209b2b1ac8010ed158ce1b594e09dbb233c76e562d95722cf41b18b24ac57001ca3c56298b062f3a9a4d06d20d6117c75e4b2396464d22b11cb1b161e0c0c59054f7a8a21db2591d4f706c60d745915349958a4d2455b4c258b0e162c6124351855e0d42b10c2b106a50e963f583a49fb73abc22c8fda99d71edc67585a8a68f00249a35613a9fe006cace56098bfa1a1ca7387e0ac07262429b5495a6862b4c1b18b9386ba2e4aa0fc995292940260128be70ec240927cec09304c9380e7018e292012084c7ce53a187024e8257ac5c3283e2bd2b00c51b01aa3622a79d4f30a4157d6228845922a24c6c77f53fd90024ff257ac7390af615f457a55f38d0e439603990e4a7fb4ff43684c2b98561f82af8c29b067d57863bf89950fc116fe2df87e0abb72f9c87245979002165a46dc36111b557463fd87b4ab971b9c06c55c9812a11029f3d3e70569571e91082069f0756a48384e139cfe3fb411290b6914b229472b4e039f06384c1078e02ab5736ecad555bfa10e315c7cd52b78466089c70041c7838e4adaad7ce4f1f36323c84355a99c8208947d955a7844e323c877559f86c65132accc1b10751565603990daab0f1f543da4ed7a25a3b5c235911aa4131f4c904558381ea03a40144ed588ba119476a5579a25639342099122a7fb1a9c35493fcaae31ba44ca556988263f0aab2d16724a9558e11482111c2155760ed820521f7003c87d554d986a505a1e6c3bb0799551e59e8b370b062ae2416c4f3105910462bf8410aa870aa4aa455379c563eda208c58b157d0156a9b8055227610448a950118e7a190a7d6d0111f5a08548775541843e08ac7be54918d5a57426f4d2411c3d042e155810a8e0b009438287b0992300c46f44ab395862acc1818ab68cff17ac2fb872288e752444f243f593122634a7340858cfe02142398c9107e954f64c58029018e049aa9dce7704523f9aa99cb250eea2cda3b3c8010b2e514436887670d4e3a62a8dc62123c554465a18775164d541638c88ca9a5708146958202a9f303e4b0a4b1996322cc41818b5ea9eb2f245e78add0b062f249a28b9ca9e71bbc28f54e78c661d0aa71d43b162241c2a6ed1fb25c9535e20c95b0a99742e420b90868de31bc41664cc5acd2082a000ccc5000152fe01e8f109b0b02f46c24f858c2a3e12618c1a7186152d619282cea963069c34e828aa947055c8f4869490671404419549d830a04a2a4bc52b0fc152563458604a8ef51dc1204f83844a08647c15491808e04a2a47c0730fc11d4e3f68752987b1fbc3f28c3ca8fb185c30d943d1ff951ee0468494a8ef18dc8c349c981ea2722775d1c5238e147a23acdcb08ea3baaa36c44f2309) (q (ReplayFast.packedGroup 6 0x153e061854f07324a8498381bf035a2b4490b454f9566030c1d98807004a599c5da9275254204a4983829d037e214c2ec812b072e558cb5e86cb020a539c58987e101f2272458894e519be1eeca428b9b1c860dac16487a710861e24436854f2b360c2cb49882f07921b3c82695d5203d2ace00380c3156612d433786351c8243ac87a840f2d8d2b0e403928f09620a2c12b81990bb2432c2c987889567001c97c94d690bb18546649254852b47144d940c382524c1c14e80c30c6e0a549359571040a1b2c99c931d2dad0d5e344826c852b04a407a80f92c7604a407480f5018618dc563812b036e06bc06d8bb9260e0d5c30385ed0bde187400382951542081c00d80a918fd0a5635d91db040a2c4413a9339150a521478e824d18a2125c1c1826710ba38fcacd8ac315662c5458c82950606160c6128b0e95431ab47bc4357a5f2030a0dcc025175a4ce2061c129037219840c2812901f200940dc85970cc249749508bb9260e485c93583571dba03c42fe80e925861eec353867510021d1406d829d0d760e846c3906920962ec459189f901865a4ca628b65287a074c6658843079221a480f90d11542453a061d007217a418c84390af05ae030a825c25f13090e86164931d04d50d5e01281b90b2e198492e9307242e2ee409480e91dba03e42fe86a7258643ac838910f22125a4c82584f5222106e609480f501f258ec09480f101f203a4983921701b62ee495080250d761eec1d087d90d961aac3548a2f26ce535c1ab8b1915662c542f785831622541c78e8d2f2b42531cb49937d1ce2451c8c983c905ba06e433b9176a9af1eec720901300a2535a1d0d6e7025203c407c83a10ff60e0c67543a182524c1c90b96232dd21eec5dc83a0ac47599c97982bd04d65b7c13943a181e2036c5598b15163217842c192a311fe20dc1d089f501e203d41b596e286af2ee497a936715662c5458c85e10b064a8c47f88370742588c012836b15fe0d5cb75c25f0c095ba63dd96e7025203e40749307242e2ee414e90eb20e239048099111000e5a4c02884f529ae442436694190212510c33756e782525b9607880f505925b8e24f827298a30b3462882d2adc30afc13555718cc200942cb88011b6a4bd436a92bf2afe55c43b456d7900200946c3876922e2233cb6b8204a09701cc40080250d7647148258b6aa9af43ac8879103133a535a825c0730eae4c749df904b17b6006487e56df84ce264462c56c7a1d6443c71f96c6adbb03b43dc4d919b2242eab6dc2bd17355b2604682610d155b1e7d996c72d922bdc228846721fa442c9348bc10a92273ab6ac6ad282a5b52b6cc223045e37fab6bc25b0fad5b564d880231375568e3568c72952f187c54b4b9f8c2a2e7c8e7516785e60b2a874d5a3140941ce8b391ce98db31b4878907321d12f465e890eaaa4b113c84f4fdf8a3e5a9ca928fdeada71a1c3c456d1a1f6571a297c52f27b133eeb358cfaa003206c80056cf8a621252af0c05103d14c760e693831d3149ae400931ca4bb009440081290212497439a8ad51d0e066c37395e124d55b363e98731283d4c1e0cc9306976f2edc504531da63a1cdc1608768aac718d4a0b4f839be6323c70f4e3f9f0638fc7c1822f2ac55b2e2358e56ad935554b63cfb3203643aaab3c4932a5f02d49b1506d9f32388c114906ca5db1cd4ab34e6da27a18123ddc7bb2a5d384630f92ec85f71cec17d4cfb99f6100478f863d05f5087610e8e6d1c21570e39a8406843f570c10f8e81082e395a10fc41d0832454a10ec21f043a3a025ebce41221a43ac20d95551c82404c8868ed121d608845eb56c59c0210547ea53b3a7661812b61c51f0a4214ac4ee47d78c6e1f5ab60d57f257d19ae30e866aa7071a0c34390da9aff4e0c3e98d7ead7f033c15a55639c4e08a47cd47bbaac61eeab5ed22126c55ade91791db0a6614d431f94c89c7f38fc70056699336080c5c08205022259a23ddc7bb1c01545e2368e82a8d7155c28e50d988be447a82cc0bd017e43625e7d05922392e765e78b9d06c62b725d0cba30c9a2e829e2cbc91aa62e7296bcb3d164a0d7c58e515b967a0d8c55c4917829e4b5a26ed13522661af48954463922e13742314ee386d6545a231c46322b6119477153ad9fd63c5c27c8ff293a74eb44e945438266150a0b8c19f28d505960b8816503593b2e2908ecb0a3d158e0a08562818f01cc063416d8e3214820b0c16d02c206b287cc7d921f1034e85d908708ba4292067c0cf01a53d2e3548642965f1c7c1694aeb90062baa596cb2f165934fe8fd85fd05b930368438f3709fa42da5e5c51f0a422e9c2a48d3e968b2f2c6068b450c962d1a764cec9217d3b2e2a684ea9d8f4efc2224e8b9d8e3afc74590889d8f3b1c23384691d953b1e860846b1d8d14fe9e2853e93a73f1c4e98eac9bdb5adc7f044ff9e9637b427f4c19983214829dfc681277d5aee79f854925c95ae68b893ecad6f316c8a347598d0e1a0c3ac4ec3a176426422c8ec49d83429485d84651d8911367618ec1089a3b2a760c46508963b02761cec3212e116485551b986d628d2226c44d213d2efe96f830a95d316045744b2f8ca22cbc5df4b2d965e2cb26f6cf4b1bda13f48dc539f8f864e7aa67c479299e4ea2a14c5af285216aab59c19909294f16b5993c51d955ace22896b2888f) (ReplayFast.packedGroup 6 0x302ead98c0a8e8f1d1c4bb8a4b06ba27ba3efc1851c2906ae0d587df2405123e901848f0d66101a696cd2d214550f602d85f8a7bb008c06c84db08894f660df80ce987b476c4068c3c9cab12445c08e549be33a546f853b3837e5152603c081155d15c62b88c06a75f0a0410153239d2e124a981d52b1d09461e0f99186a5db07cc4dd511d9376082a0b4c07322790016002911c82bb05a40ae911484ff09fc24a4a87894a126454352d780e60352963cdaf09254aee4df908aa54b0964142529b80ba3bca924d68d1fc113963e684e4a2ef06e42d75005a00a3f82227d193228e113c8bb4bdf80e649225eecbdd0c9a2f7a869c073186943460128ce3090938ce71990d1081e434a935c993298149767888c571e5d479611d8f5893274cdc4c9514fac6202cc05b8402a17f586485f4993932659ac2f594d4a01b141ca504ffb9f4640341098e2e895712ac9e74c3983321762605cc0b0aea30e2746d14f051531d663a90789c1301cc9ec406980d200a2617cc2f29c1325e7468ffb192e3822142c94b0509461e14189ba9be337c453684a714d5456e4c98b808a97471c2a5514fa18e4da2898c233044e37e2278d085211e13c4844512d93f229b41498a4ca24f4cdc2f4880ca24b585c85784ef210d446e019803d1ba544667c9908b045a387a889c0a5014e00a2884d08715ee3e6a808c0a5014e404287fc1db001e5b7283ad323170140460db89af1ca5400e68a922f29813956247848d016a395273acfa318b6423a176d22105da5a8a4c9d3372cd6264cb0f82849c4707c41224e158b4a32b218dc2450636461a61fce751f3242a41168e229727252c9034ad395a62e4c801833306c22b4a61ecb810406385402f84948fd330f43f487f3187d36be0588daea00b2bdc8a34df19d2a2982614c0cf176110be3e6842e96cb476c6f8497187f640422a6cdbf16c913963ed853682d725c483a954d0a9a13920afc16b02be06b25a4c4a5140d152e1e8854b292e2d220f4c62903d12ca659491309693471c2734abb957616242c38b4895772b142c28aba969b2d346144b038b0a161c2b68b0297272e4c5d24b4d969a13ec87f4b4da00a455a594d13709f6447257dcb4b16522d348848b3e8e732bec39c5109894e1322880c0391d591f6e3e987d90fb616fa87fc4f1229d43c65ce94f4990f0aa4aa187d306a505960b285ae8d2f05bc0b18c8687a70f4c34b50efa53639742368dc2999f333c6ec50e7a0d61b4a865c3c903512c7633b885c95732cdc58e8b3d144e2ae25bccb7917d5327e5a18c9f167d424e22e844b223141d60d081ab2a9941ae1f584b6a02f2b341818ae69fbf297c2c189de954f2bd45538c0a9f6f06fc40385d89f1f1fbc9ee8ebd8fde1d2a564d1272dd62b226fdd07520d63e3c7bd8ebc99bf37ec66f4f5ba11238a420790929ccb263c3d84d8f8b7606b46c780b100512a3e3fd8a8f0da9390e3fd8c5e99bf0e0466f4069931601a26fdc0f1199d377e39d936697b30e54a0c8bd899bf03c46ec4ccf814e0294664c98b258d323604791e49593449c9d948598d32216472144d389a655a46fc44d3881610646fd44c78802100c2fa8ac88983134c26084c698bf00949d746cf9c821b3c8754bdb8816377a5ebc7332b852d9623e81ac966b189c80b4b15941627dc1af89f4961f0d34b694ad18e665b32561d3bf24492ace88d912508a244b24e4c40b1cc91bc63788c50933f19e442e497d88d63962417c08728f51e9e6f385011d091e7e50289f714163ad44fa471b93ee5134502470b93ee28146468a0a8133090404c46cf881e43d232ac9f713ae0d8c50544d3a1de134c71c454f8cf2317a26cc4a3140910f6b4d845b08ba46b21e9d27107a503fe21e80ff08ce43fa21ed0f12226113c88043a189b63d6a10ecb291aa62d2a04cc099043a076c00794512c1a4a8426c8bb9260e04a4950809928a2341436984972c1a08741d0931526721fec12c854f087a34548e88b1101ea5b521d0c12925422e048e892a920e242e47138b112af608d407c83a08a9f3edc8868e4121d6106ca00835b274e4b5a26cc807037e255cb68443d83b6003c01296b7279e448403391db2cea03ac9bb937b12d50e865928ab9166a2cdc981915b2a1654a210ec09928a234145dc9367074208745db43a181321aec838910d17ae3904887901321d6182420d865504ea2f6c954826717090a76385871b0c0906e628f852d2d85066e4fb9343140903fe876845521cd030e8e680a88133066c2a7865b0cc2030c403809903b6003cab886cb2dae1d5c64291c50fae09ac15f897d2afe069c0dc40998a9e030cb3880ff0186153c32d8025254204a4983829d037e56f409586cb020a0e84a248d87119e009407889c927ae16b413096c9087a026207fc0c30a9e196c3308807004a13642fe897b25da078c36785d9032a065c0cc80690e3205b428c80cd01fe00a4275843d25491b3e06188070a9e198432d802509b2267c97686a70daa25ec2fe85d10b261b3ca3f80f91fbd1b3e38c854e8337030c2a7932d263619848f1826d0096005432d8807004a13642fe86a712f61a2434391710d9e1e9c2ec81950336598c9c1879e8f4f062445846cf8e6a4aec28594488a9f030c2a7861f100e0094b338bb50cde4be44ca863307b6487c8f18ac3002609b41398349199d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x9440386d10d521a9c0c08a091d3223220c0c8070da21aa434f94512c1a255c4f886d313f612d44fe80c11402125c9ce818114160d540c78a0286ab1f941c885b9092e108c2b985470ee22304463891311d21cb49ad827b0a8227cc09789d7097e2d8c0dd923a831f27ec24b8cd713fe16144fc83c90dfa27f40c783550a05063e46f88bf29b64e020c0c95713e227ec4fe81810a8e063c501418193f227ec01289a913fe0f24354895713e227f446088bd11d2063c501856d084654d423789f5013606044eb854306ab12fcaa7418f804a165455a865881831b4c24b939d28a258340128523018228241aa8807096a255c36889f9237e27f44fd89f1031e0f9c4d4938113fe230c1e488e10a4a12bc89d4355804a0d5450587fb145e1b421aac0c1141228143f7872b0b6e1b4c24b94512c1a1e2c0c7859f13ee25cc48088fd10ee21fc1b389fd13f615fc1aa82ff176e4ddcaa1829b13ea2c5419e838d0eea093413c933713e10d9e3698471096d0d5638583550f3d0306400931513e21b4435589fd015a1a9c34f85970da6125c4fc8477018227ca0c7c6ad13e20e443e7869f14161b4cb06818f06ce275ca38863a831f282435589fd0d3e063a1b3ca090e561f942db887912261dcc4fa836706ab04ec504957306da27cc5db835502023f9231dca090e5627dc3f586ad13e20e4435589fd0d521a7c2db94510ec618ec48982ff176e1dcca91957e8ec71aac4fe869f0da6063e24b88e3118e063c4fc463b8da6125ca768895118e4e041f389f888d311a42338f02872718d41c9425184a2047ca854251823e421c7cd80730c7607044df8dab2a12211cacd926f0ec60b1c85e8fbd09ea42bc2a5832709da0b1c85e84f5215e033485d882705ba42641288791058641e22a5c6cd0d96152a3b1c6350ec618743b0866e8ec71d8c276908700e642f47de84f5215e152c365847f108a0474488463ba10e3e6c039820d2b563dcc85e96a518ae406c27a95072b3642bc31d854b0ec71d8c3668670aa173b54b1c8daaa2bb13f48ae53938b26135466b85d90fa64e4a978c6fd25e25462a84d5071b554f0696184e701a2049a7c6cf8d2551450e00a801d00f941368ab904d228657e480f40b980ae02e2865ca5714be28f452893c11421419e77596a69f1b432cb494e1ba0ce386c1168f8c9b0b18646c25501949a0d8c538531f956e5abc598419d97e208b40ce42ef8fc20bbc98f54f5a106425c8568f3321564504a7a5249a96e4922a7ac6770d35535e22a914295f315cc6108af8937326e48f1520d8896426a616d15f241a1afc616426384c600a2a6ad0b71d8a11b485d4b0fa25e2c3c3f054c5983217a2375c52b0c7a1bac3a1547d89f63d82a3bc9af024d51b63e787d50f6130ee0818c3aa7d317a41355285859209ca8d1d1a30b5944663be87fd0f6130d661a84069ca314fc5994def9bde3f1a5f8d5011ca10366b1380d897bb44c488c45598bd230f20d2c495012a15640d24b4f8c961d42499cb4f12662f725d2d47704952df65f88ba506062df2938d47d250915662ac84448a771f6c29d5235a29e449a906d55b22a51e0690687809e9b103c7a647d18fa24fa234dc6110d3649c491a53af843e520478e530dab365204b1c51a983fe18128aec467137d3dfe7c58f7f04ee3e628acc46728d940868d4815700a93c2e10890209e0f1544ae44ee5a2b23b9478584671e0d45668ac915d08d246da8acc46d08d6456286cc98b21b14ade6d38127020622c286cc0eb024d3b6e68a82469dab551495b952c8f031e043024ba1965a2e824c6c9fb140e1a4c50542fd84be09aa176c025131a0bb417e445b88b64232706ced51db5374622e8dd09bd337a49208df9041e383276dd0d91db544c689895089ca3397472884591b8518063008f930c1e422a89cd08f15ee3e8a5d4ce4f22112b165d4857f15893d467a88444a16b13ec27790b4a1a328142bd8a0a850f4ce4a038286a1632bbc85b43b981f203c42d743b7876e0ee489c506d946639ac37e91c2a00b01cc8e24c0ba0da1106b6c8440977701cc8e34b078b0616045404b0193d2278c2bf89ee840308044d84af19ebe40148a384f723152b165d485671775104620890b115892bbe6058aef15e22c1c2b98b00a0975a5499c4117823a011c08b80f101853d0e7269133046641e2686c9f313fe28144fb8a0b14122edc39681b51a192a7e7a18a9f21a229ea7a1d04b1e8543462b98aaaa16316045ad504b8afe159c5524fd3a16213d48614dd3844e08cc6e94bef8b6242925e1cbef05a520864108bc28183030498647558fb61d52269c4d31fa53c264d590d098173c246054bcd862a5ab24b8c02517990f063f983c08fff017c9d747e98d6625c22cdc5c30fd10e862cd83a08bf71e14825436986d21ffa2cbc5fb0b2d4c3e2b28ef0839f073c9875495873652529bfc1cb26fd503622a95f4a3471dfc8d152098fb2482299fc6832c11068e0d1933ea61b1cdca0653058aee4c326f0c1cf26091b8e30e86e28f2702346f0436f8f260dba382c7f90e09525e033824089d705fc09b813d09d551fe4a5947b935a481a8c6d41503f61f645c447b983b6003c3dc4ef7a062029c42747db8f9a1f6a153cfe3233a3bdc153918c93132aec39c44e5ac062624272454b8a12152a851c307060a28a270ac10725c5) (ReplayFast.packedGroup 6 0x6dc3e4c07b20623c2a352c3c5147e575c9548bc50daa125c526838f14d606d44f0854714e217ce2c18573a4fa289c47f824d106e32ec1364547864a57bc1c1938718be2e6c135926109bf35cc09443c5abae4aa45e286d5092e00941b584df13c20f141ca9386878b29341c78a6b06d64aa40128a712a02160c9a182ff25fe0f14af3899103ee560a26fc36b2bae4aa45e2802502763984368438f949a29bc3f895d725522f141c5880714c21b5424b84b510b6284c53189e10b721a949a68a7109be29a42a387710ae62314a9a838f0f9228fc2f98a2a9cc3198c32e8ac890b7575c9548bc5100e1b5424b84b51cc229840128a1314e2298c1e78395147e3bf442d8a689dfb575c9548bc5100e1b5424b84b51cc23bf453843958cc60e541b984c518be0bf43a14e6194c2137c5098a631cc229a27dec4971cc1299e18883c48be71cac188952114cd137e52684df070217ca26fca4d0be603c426f4efd8706215a2f9d5d7100e33ec4f081b10be533ee0df95748be7575c95485f310d73bf443545f394de1fc4aeb8807037e17642b2925712f63a4c9548a1314ca27845318a710dfa16e435283250be64bfc67d8e3b23d228fcab68a668be70d8c3f894ed0be622443e08943079e19143a64fb580123eae3fd90e69ee71aac25b438f871e1f9439687c89e1703cc4274e7b806200ec6f141ab83561acc9b49202907b3c2c7e641ab8d66480c0d381990342123431a8641035639ec121883d22e53d9e27696b49cf71acc90180b1092217d473d8c7e9ea709cc7d5826c9cf71acc24683ff001b010400644e9859e107ca4d40d5a95615242fe888909d23d9c06a46bd883a1af25f6c08d004a0104784898b26b12c1602d807c8d7b183c35e846524162332574d16b1cf610548d243cf900e0f3a031c0630b1615fc572406395d22fb2007c1db001e26ac02f806326b10be60d382f9280d0a2699c8289160a082a662d4c119893cae08782f48ef3119ca9246b18d621de276dc9ab26c53b5e03992629d5343e49bb4e6d811a533a706d4e904c937b675485051d6107e60fc8dde81c7054427e803d01c64a741eb4d9d804a40426b3c38120610dc60db802506e2507481880a7131521ce4398b5b0ae62d0a439c5671e5521068a7934a83bf55047d641c98dbe07240ef884110e63672620c2090bee5afa39dcc410e7535967068ed69ab3278c520835d149d343632286d299af05446a94a2f865235fa3fcc7f90e2628bc9eb8be70da132b65cd89ca98374ac4a5e96b8977306640d3883c96c74da4249456d8a32061428e4399873215b48a791c72d6d2c1632e824a956b14048f749a988d656c240bc225102d204e1148812922719c497c8098922308f4474c05b11f51706307822d103a10542e048e18c1e08b420a95d291bf5a5414548c98a9217a2461d039041e42f23efce8522ae106c8d947798ef24e12271c7df1942188438f84e28fc326b4a7f47df870e09cc1c3961127191ede1c380090f2751b4a1846a7901a2b2c25d41ad850209aa004c793070e00243db95ef02ea4524b0881ad269a0b444b5826b1bb64af4106932d1be235ac92440e781ce4d72004c713001257ba0cdc0730e8500260d695c113421874012809b2636066c0ba80090e85066e9a681ad1be212f498d861d0cd21e4c10686a7047e18d478e819a8d4f06b430e86690c6e1e4c1208387004a06b43c986a7014e4bea353c61d0cd218dc05286a704811e4e3c98713035a19c23eed083228242ac7999097007a49ca3e8c7cd1ac91e4e3c9838704d51e4e65083870f6e05d48a496110f2606b49a685e906fe1e2c25e8df129ea338429c4793a65a4c6c30f87de8e871ea43d191c51cd9138e05383e2835b4d340d684b7070e2a3a0d6c38704e61f443c985a5265a1aac3fd8387004a026c05380a502de00240d69025227a1f8486d861d238a0fd40f0866e82171d0c271810a835b1f443c985a5265a026c004816f02c602943558387004a1df43bc8907160a06b424a8d752ac51e4e35587fb0fba0e1c01287b70f6a32b430e898f0f2618d49b084948fa31fec1c3802511be232428b87d10f6a317c5f38273014e059c0ad91731185237e1c387b702ea09ca464c1751941230e30e92f9058e0262460cbe72c1922fe30a9072917b01048b944f189e242d47e94879834e5b3a38dcdaf0e362e2241ec043024d1e7e0ab880c8a5f14bc0d6476389da4b0c5a6471b8fb2340424a46a780f226ba31dc5d10a41175e1de8d668adb500c43245438bae176440384b88a8312dc41e84b88a4b1a4c85d425583e209544a6940f0a0701ec4a544bf9f6a26fc876446f84ce31421aac355284911a6039938288471fac3ce43e78f9e561a1b3d4811db50d562348c1b22a9066e6f68181a4ee465a060c0c106aa2822060c3e706ce27fc0608a0102125144a098a03255a12fc9e78181140a1b4c24b8d3713ee108c7a989d70ad635640cd8a0b06b64e1a211c49702ae581a1f3d451018228049e781090e8a060450286d3092e009417f8bb9176e4ddc9b3899b0552019c98a904b13ea000c3fd824d13ae289c50543678e8a0604502945106ce0bfc5dc89f7176e4ddc15489f50856282c1b6c383270d0d9e0c084ed0e8a1b4c24b94511a6e1c6c1ad938721a23434aa1879e86ab06040c7c6d3100241aa0c0c0c11402)) (q (ReplayFast.packedGroup 6 0xb7c58986d12cce2ed443296610e86236c8a186c326d623ec0218695037e2ec4015827306b6257caf782c50a860e542b28b77118629d458e81c9041e403c791902318f23ada0e4d271076e3ee47e18fa51bda3df47e88fc51f9e02f431786770106072258ecc5719e5230e3a284ed2682230c7f9495f80da485c0d392e291b701b40c8874513f60b7c40386ad0da21d0cb33966110ca56145898a610d76236c7228df5044a38e471e803f1639236e403806d0d5a1b44a5881bf024a1d4603982c3022e09ca3a1c61f28f2061497c8547a6d2485a16fc06d05be09643569415004a560c1ccc1bf1b4d0e56039806d100e1ab48338f6714e90b7e03686ad282a09b447d806d281e4ce214ac06d150a29020d4d21305bd06460c88a7f0352149c14a806d10020e540379653096d0e5633080250cb6200435691710efe4cdca0191270732216a14ac073035201b429386ad032229fc32d8287004a096c467931d065258d20d4c32f14fd064653f81911a9601b20c8c32f0a4d01b660294d1035206442a38751049200941ca8a8112be278ca9f8079149e13b414a83cf0da629ec24b85830e8649f418188fd11fe3eac43f883711b63684980833f23c2184403646fb900e33ea2a3c295149e1fc40c8802503521d44124865d0cc6425c4f181b10a8e29ec4038cfb07d229e4540836300e606fc19280f92afa369c61d923721aa419c77586f70c0a4c1499f932e8a8f425c0d486fb15021fec2a346fb83520a54527909713c606c4331865d032213b401285832a2a4a8c47e88ff0b1a21fc41b8a4123c20cfc0e293010df601b284bc1a9032200940db80f307020c9477b95e492bf03cca9f8381064a1dde03d8d568b1b0dac1398b9b05fa181438782b1228a497c1684395a8a230aa14ac75114fd0646527802503521d44124832503c62a040c88a7483c71fec615877707064e1caf787d32ba22e6c1ca800919c649840ea82cb04820bcc15a41918ea206a42c68a7b079e01cc0d4875114fe1bf42c68a7b03c601e4403878b0fe200941248295076a278c0d883630b12257c7d5877323b204c4126932f0321078e03981a90ea2092440386d5096a1e2c07e83252a7e49d4996829503c657ea2c6c75114fe1bf40d483250fe200940da9519085624044a184351f5601e466f953f13c619141b1858d0f821d2a7d5ca41145a346e53395e72b0530ae03987fb18561b424b9d33106811d460d4886b29a11d0e1cd81a91f5619143338bc514fe5134a3a897306b61c943968901145a250c3a886f70e862a041af8a410622346a3a1c0730cba00943fd881f0e853eae2e190971f562a0284bc39b035254fc03d80790b861b4c7b986d1289a54541ad835f13c609cc52080f1036e0dc46f091c89e37119c62b44c788f2131a6f5cf1b1bd541ce039804528f24f8c78691730bda18842228dbf28d541ae07c92e284ff538413f4d57804a5a7234dc46b0f221a6a485c5fd1dba2ed23b8c6ab2696559a35ec6bd277657aa2a2c0990b61108e6ab8842874b13ec7b84217881e574a0aac61f2b1d048e03c812282671dcc3f5813305fe0e92099d4651216253c06d887f2be20b3a070c5770ee204cc0d88895111e20e44458937042e05549ad8545084602fc070503980e64f62624cc491f65030e03980490185409603c807b02850a160f98284a0232e6c0ea82729fcb185430790c49ee73dcc25e45d78c52175a7e9c07900f600a27e6c7a30f5243ea7a6c6372d813bf689e876c9df71fd4acc40e388ce038a748c0c1140d3a1616a965e9cf711e491e4e4388b248b264dc6bf19350d9605f83648b97393474287911d05166e2cd85ca9a7f3d249e884fd235d339e8be91a108b23bea410c07322291a6e41085e70d352f6e03980c2931f263c20c8f4c931f2f6c6f148c5a9ba3cfa410c6110e064ba44b1480fa8fa3d1a017ce7b1e2a00bc6ff47439c86198c3a188c48d874dac03e45238bee4eac10444cf8dba339a214c98f0f690fbe496923087c755bc28283e30026005469f43bba3061164780918308a20eec8a943cd80764b34a43882110950eee74883bb0ede3db21ddce91293e46cc1dd91a50a0a4e321ddcfef23061b0c27c84290dba02fc01d81c3077632c41e688430c4a234c40784cf009e148c1f7840722dd3a468c1845523553246a43800b192131ee2d2859d12d517c608491cd0be11b0e63d86c28fc307343f04e6580e63a42730c39b01f91a963fe86a481cf040c07348798fb221e265dc2832c250d460589640827f04fc1a843b787760eda62fc2090bee072c2f5947b04050c6e18d824a975b088cad346818d024a7a1e9c61307a52b260128ac8930b0094a3f48c5804a399242dc1cd17591ebe0a3878713091a963bd87ae878b1ccc3b6438f90061db4575942e81fb575c954886b2bae03f43fd87cd149a0e3c5358a6f255229c41e289e10d4a0c442c181b52a864ddc51f829b067e221445385c88d4b29341e289e12bae03f43fd8a71071e29ac97f9514878b0f14aeb80fd0ff6293453887cd25520e3c5358025070257945cd80a714c2272c2bf92ff28890f16aeb80fd0ff6293453892a9004a0d6c1b1835f173609cc4f08a3f014e47241578029064a01e466f40fdabae0e3c1e28a3f0d4a03f47da8a7081fb29341c78a6b070229bc95480250856299407e832519be) (q (ReplayFast.packedGroup 6 0x5ec0db93e3008a4ef42d0941b07be03cc2a187cf023239f47058079016a41cc24a4e0b836e05ec9f185a1277a01140798025001a382a73ec025090201742814d9d836e00946ce80a5014e16ec0ad8e5285c3262c9cd417b81e20b8408292a7036e0e046ce817a890b16ec20140f3804a06dc2d083df01e648dc73e87cb0f9e04a40938041020a040c86c848526be36242a189b9105d3ae642287312c6935fe1c18d7e9d6f2f1436a436f87064eac643836f2a853ad62c181909d570ddc1694e458e3a1c344da4e3d9de201b23f3c7e726e138e65168ace905b3c0c8d38f6f235a20b48c24df58c2a4d5c8e7483da796190c21441df83be3eb22f8c5f108be11ac81645f19d76117475c41df83be20f2039c0730be1035603980d49bdb01cc77e4da180e64ca2620c07318810a26039828897db01cc5f6409180e602420aec07302b914be039852e991b01cc64648bd80e622f260dc0731835152e039854a986b01cc61a4d8f80e6419a177c07305dd045e0398116961f01cc5874ba580e62e926a1c0732b8d0bb603982ec82d701cc0b5416580e605920afc07302bd30a60398c288a9b01cc2a6431b80e60c6a561c07315851a5e03986969a4f01cc9ac4cf380e6363a66fc0732da13216039941898f301ccab14bb180e64c725d7c0731d8d033e03980ce8eb301cc3ac416180e605825d5c073277d2e8603996b8971f01ccaed4b8380e658022dfc0730b7d2dce039954c965f01cca9e47ab80e61eaa596c0731dd52c76039941695b701cc9e64acf80e64fb2539c073224128b60399220939f01cc9bf46e380e61b8a2ddc0730b7526660398c84932f01cc755497380e6349a4b6c0731761257e03991be92b701cc8b9494d80e647d246dc07322c1207e039912e902301cc4cc47b380e6207a265c07327c111de03987fb0ef644f218ed41309aa562a056c801243625b436988010daa1a7c90d8db5149a284452880ad063a204465e87b304a6295423b8a28863b1b4c3338db5004a198440086d5132a2934ade8a59243629445089313063a1c249d58e871452132c52a431d93ee0c74aae945c9187017447d488780e6056c4d781670b75221603982831909137e5da89b2839b0734045925f09bd220e7a2907b20ee3e448ae907c89bf137c0e6c08b039a029c43bc0f1109d11ce0208472874b13f41d2483b80e63234132482581e20e7a3e4c7c5162518fe3be9068840318fc100479b843e563c78e4777a69e2cf4599857f166d1d3676b824a8e872e845968b248e5f1f4c412462f80e64ccc0ea45278026008c20544a19316140a172c01305c907a630781e8832323fc41b88fd10fe25cc0e2406d83220c94036442b8362293a1afc70d015f1c7430240aba1fe5792036c35f025202ac0c8835f00da09040f980af267209641e7c0252b0502be01280af24da0a044d79374871701cc646953c86bf064403d8079015651a4036802524ca0e2c0f8823d262a1b4c1af83cf0ff6125c99b80b7049a12844c582570a0629fc293862f060610aa317cb8f15b62eac5138bae8a4f2dcc5678b7f144e2e0a215c07300da00940c8807900f602ac932838b047a0d7c05b9315094210ac0ca953c885701b4012819100f201ec0559265071608f41af9315266e12844c5825b03ea10ac00386048a0701cc0db93188943475c036442bab06518a1c5c06d2d2e02aa1afc3cf2a4d0b9601192a485b301cc094807b2a79064e0df8996830f128453940ab815629f2080c1b719be0e043e440ab80da06446028a850742293c5208a2d0fea02ac06d80e901ea03c407c840b1ab2278c53a869f0d6e06c453985b90202061c540838328d9061e0d8838b0ee655ac2c4902f26020b6441d4101826201b437b8a4315021dcca9840ab80da064460283a1150a28b452780ab070610ac59782cb05a629fc4658a7529360c0c4e740ab980a06440368a8514c2293c3fa83a1145a2904540835f0ee602ac37b810114fe1cb432583030e9a25044a48187126e225c0ed879b1132500c2b28a7b09725762080c06d03221c2438b83b6815729043b9835f0fea0e2c516819100da0ed4a5a89e30536526c09881b1067e220c442887f110e21dc44695e3060629fcb3e8a770b6e1cbc080895b03260b9434f80ab2cd910ae1c1936e88174bb463943b7ad2a26d21d0d3f303e21f64120828b129a140a16fc02501e2337c1c087768323064460285268437095c13541919a6e06420e4c61f25f106460e4806d0d5a06443a2821b14f60e845898d43266e500c223824d04ae125c52082df0da21d4497c8ca70c3a0b441ad8381070651345408a2715b5086e10d89fa87430c4c16f4395ab0604a210dc1c90322293c1ca8191149e0c1c0e48a7b0ff61f2c3e6806d0d5a0e849e7821b14ed0e860ab91db1d190e5653d87fb0f9601b41838a81077e278c9238a4108563ad453a8565153e0e8409e8aa1014e4d5210dc06d036a2a0451683bf13c6491c520835f2bba57fc448821b29250b7e4fd81c900da1ab40c8802514f6293c1838395282a000c4f19515000e2a043fd86d105be340a1cace3f00da1ab49b58157032228b43968a4f060e072453d81b521ea29842fc865121d6102c9ff42df80da1ab40c887452c9a1b42001c10700050a56ad48bd0839325ec039806d2b0a201c35686bb03221d144fd82950666) (ReplayFast.packedGroup 6 0x16ec56d435788d636b2041c3571ab6114c6448077007218841ed851109da51e428b8caf18ca36946d48083082a36043168d7086af10c41ab80391ab6188421883db24f614448f68013088a512c1368c2f0c6e1c3c96f44319ab632242188d0b1b1600e428b8ca50312360c0a7846d21aa317404f88291096560466644318072145c2188c99031212cc6594431807216e40c4850909da142c0418d97099a235c45b84311b6d142646580388967115c036431d8f960c72256c61d0d9a56540b4866e88a7356c03b8453007216e42da85b70b66188425684b30aca14242998be517aa2f8c4d38c45027a311c4e1817d07f65aca299c4ad1d4a06ec0be813d007218842da85b717c20f6c93d8c3707bd142625685651d4a00e42da85b70c5a14240dd817d027a2f8493d85348a1318b425685651d4a00e431085b50b6e16cc1ed8be51cc62f8a259c03903123692256cc89007218840c483db23c649ec00b84ad195e053c6d244ad8072062431085b90b6a16dc2d98adf15ca2b845718a9907f618b497b44538072145c6ad43098dc203141844177881a3d146cc4039807232240bb80492d1205dc02483dd095a05dc6d885b50b66142428284b3195e36b46d284530f1e36042a58c651e1214cc66a454b80ee05dc3168d710c4e36b42dc8cb5082a47ac48a8cff1a2514ce0a588f7196114266c984ad1b622fec65744ad9dae142427684ad18c914269c68176895b12cc0bb8db10b6a16dc2578d930dba12b449c8d70896705dc98d8da8895b05dc03b8db10c5a1dbcb0a84ed1b0236946d6845388aa23ba0bbc1771ab636b41fbcda51a26119c036417782ee356a1bac08d011612ca0bbc17700ee36c42298c6500660dd465783f7095a26dc55a8d93113615248f592691c1611e46b844ad881e106c6b884ad1b510dd663280331b5a01dc6d88509081e106c6b88da90a66364c27a837517823602299c6350a9658f4b2784bd0ba204aa284cdad00ee36c44db8d930a1203546c08cd508a2406a26ac033007a312a256c47907263c1c25b85d10b75114e0bb80771dae0f5c1fbcdb11b5a32bc6c0803d0a020dd21ebcf0917da02c423e84b686eb37ec92694fc82ef322401cc0771b6236b41ba803908d625644758db11b5a05dc1ba80390c2211ac1eb88a111ea33646d28db11b5a05dc1ba861108d6114c1fb806d1a150fde2da854914f10dd61fb8d5b02ee36b46d88375095e12b46498cb319b215bc47c44ad9b6236b40bb84ad1ab60fdc1ba84af0a6636940bb8dad1b6216dc2d9878f08da336447c88f5109a249c6588cdb197e17a426a86a5105514ce6668d83194a33647918cb0895f1434b0a43f79ab612b40bb8dad1b620fdc6be969f11ba235c42688f319b2360c3b78ca5196233321fbcd5b095a05dc6d68db10c5a246454a83f7095e24d46c985350a662fec0cf87d30abe1dbc65744af8c5a2a6453b43f78b6e4cb49f184af1b360fdc6304a99a8561f349c94a778d4a36b404d963f0b6e12d453b8a9d0d262a6254ac5b50b6e2a543168b7697f75a7c46e884d1962335248cc8af115a21348f988f52d3e33646688d9719621dbc65544d597fa1354600482b90562fea256c4ad1b5920ae2da85b70b662ffc26a8c02895b16e421888bb109a479c66a41779b6213b42568177198659ecb0a8d5c82ef36b46d88cef02ee0dd62dc8d5b0ede0f8c66a8caf1b02108c658417789da140465780cd08d600e41e386110b7220ac2e7817706ea36042a482db12e505de27685b90f161e446a681770b5a3354b3991e708463602415c4ed0c2216e42da85b3180659cc6c08431117620ac1ba94a50f162462677ccef1ab600e46c9846b12b133be27684af1b2523ae0368d0e87f316e42db83f887ef0fdc6b644ad9b6213ec27688eb2c2a356a041c0830b7216d422b9681095933662368d9e99a3333466c83e319a112ce67784b31aa935060368d12895b16d42d984572d05114e22984ad249a35025d9c02517653d1692994ac91ef212c47b85909e47213447c4efd90063a1a775ced724713b1e20694ac9d7719049e74e0b8b7216dc029840f07e537ee228968e9a3b08948e74b75acce2ed401289b30c3a2dd40cd4bdfa2b2535c8aa4805900a45424d4d2ad279e06fc401967117be56f24d0ced7014e355a4bacdfb2aaa0a52499c053135121de1dd919e89ff207c16742e1836e00948188e5281bb00ec06e925481df00944a5825905c102c61c0817b036e02c4077829f04e509fe406827e853f01040b1895a81df0c94077415f853e09b2079c8070da103be0db8975036e05ec05880f301de049c0cf815f00824e820afc0b101e605ec0db80ef024e040c0128d67005103ce0128011003604140af884e8163009407980b10022006c43b40b182f606dc2a180f3016200940778127204e040c0208f9481df009407781150a0502c60db8025034e015c058947681e706dc0bd811f01e6068402b800d02f903ce0bd8119023e57640db85432ce23474079934d1b4204dc09e84ff08f2474c2f4945b0bda17f44d08b830e463d9c53a8e7d1266382c7724e7d804a01ec03c85029c17058413544ff82f6046408f95d9036e17643e785432ce2347407984951cfa01ec0208e0b0a423bc43388b4509fe29d2705c17b023e0464aec81b70a8617643e784951cfa0104244818281e7)))) (q (q (ReplayFast.packedGroup 6 0x349c087825b015e252a087c38706fe042c0518009270e16c2085c38704d6017c06f87a30f52159417f80a300121bdc1bf934d0216043c09b82492862523cabb91c30e4a514c5de8947114e171498489da826f1d64382410f82160e1c5cd802504e6029c06f816302de002407d8245104200a413585f504720992085c00901f6091406f838704e605d4053826b00be1e8c3d485a50b3a009412d810b0bd617dc35a85bf0576589c087410b81be03ec02f838704d6096c5cd802504e6029c0b1816f104200a40ba810b034e02beae580ae82170094410802905162c5c96b92e681f7037c1c3827302de058c053826b1736017c3d187a9014600247e6800f02160a0472280fa8217081c99a82ef06360922073c38704e6029c27180a301ce009487f898b26c20bb428140e7814a5aac71e40df80120e1c1f394310146017c1bf870d0e3a0b1c9b080df12e20c942d840df870e09cc053805f058e4b549b0826b0e3a1c3400483e72862028c012837f138a140c2d8825b235102d605a90ab08b6430205ac0b52106118484440b588ba429a051c38704e60e1c1358025070e06dc0789031014e262c10e800909c6017c9a6878b03fe17d42f685fd0d0e1a0c12d868928623be405185650b4a1ea40b18d27291e02d4014869702161d0406f820b0f79037e3a084e301e208741c3837f269a037c7c486eb0596123417f8325092e36447c340df870e06dc078903100be009407382bb109d02d603080b500ae12ec5fa91d10fb9028e77c83870bea00242718601004a06dc07890311316017c0a5936102fe140c09b830918a627148928cb701be489c42482050f7a2cfc94580a2840b016c902820486130e1c6b042ed80b60b820ffc025070e06dc0789031014e262c02f870d0e3a181417683e726c205fc24d83ad0a063e740ff8c7285db009402f870d0e3a18141768da30bd200241c39387036e03c481880a71316138c9a6878b0f521e8c7e690d30f7a2ce418482bb2876555c3ee86a710750c260128387036e03c477b42ed80120e1c02f89c5064a3f34121421d8e26017e1da805e82fb06dc0be8ea5034239f496d410f936a4c2c20540fb8502273a076c8c122e1017e65080a70f6e0dfc1c2805f01da03c41688dc902c605bc9a682ff0b4a09ac271800929e2043c93880a50fa234cc63d8565004a1e2c0a5898b1a4e1ffc3de80fb0b624b9410e40fb8f7a2ce4012827504b6500c30284bb0c4a190c07d853902ae3c9c9c58de5005e5782087c5fd15fe0acc0778c5881f73e647998d2d215903b607883851aad017e1c28025021e029c07682d3010e0e140ba89af085e017c5c440ed814e043c043819903420e14012830902ea03b415c80fb085e36bc176430985fe029c087819903420e141bf934d05a23efc0bf82ab18f616944a584e300121e4c3de85b11ad62bea087c025021e029c0838502821f0e14008801b021e349c217831305a643fc5c44239855e555a115cf491a7e0e947b541e194ca29d42518a8c83832f24031962900c62b72041cbdf100901de69385aa807318748028604804f0f9401c8027010601dc0e08da51b5a35042288d81072652bc0af89aa83830fcc6a0403980ee08e4115806b00720f940f08d3919aa54dc6c98813195e0b0469481c119060c220f0ccd5007208ac1f2823900d654dc1fc8da91b4a106c28381e087f30f941158da90836316c1f9c4671b590a4605f84f3290d08e61f28077045600e46d48cd50472364c1f98290847300e411c8291858e32ba11cc41b243213b427e81e18a6a07846d6422b87ca08ac632802701060104b0d823919d2344c66a83f924860a42013c0271ae108ae69c8c6507ca36a466a822b07f24c9c45d43f9810601dc0138d711cda36046fd8dac87cb00e46ad862107c90fdea11926a87e713dcb45895087cb020c90f8d5a87ab213c0ea4375804a221a0f0cdd7249a37ea0bbc065003a011c0ad816719e5009e013853303c200e46d48caf1d8e22bc66a884d058e179469c40278a6607840138d9300ee36a4206817709da13f429a83f31b5907866d680271b2601dc01c86e707aa009430e83e501060dd40f08ce31e1235cc9619209279d078604183e500721b9c1fb83f9191603448a181b703c10fe604183f9010e022453943f9804a020c02080390c3a0f94a1b8cb900121cd426143f7804a01042738e651716497c0ad8167286e015c297437587aa020c48880390a0e0fdc01c850709da00940418041099a16d42d98ce51aba0fe445688ab11ea22dc1ba81d5029615042c7859108aa1e546aa8d4708fa262c0b043d5899a01dc2a58d5b0a12184c1ea846714c10f562768509004e00e428784d507aa226c8f58e0b18c2141c634450f807214542878d968a9713346ad8c650a120fcc3098e0b23d6226c4a98467004e364c29ac0831b4a03546c04533899a356a284c4cd1ab6103c63243f38b7216dc30984511bf6227490083f311365332277c8e90f79133601c8621004e020c8e0850b1b25009e041803928be356c0418039099a13dc2778caf1b4a0b041648d291a9a49845e0808b1b02009c67c44cd8a1213341848039195e0b04694450991aa22a470583f91d8e020c6328ce9122236a21abc3252471020e6a0808306ae3222259c7351351114e8e88bc8863b4e4c3e6831c88633c1c41185d10b9e) (q (ReplayFast.packedGroup 6 0x5ac44bd805f24d20f5c5e085952b361b8c5d440718016198c333865d041a009435d80e5243e01c40698d91210e42ec7cd86cd096e00fc233847d08f242dc5f68bc12b362ea401c8675117e44243c584ed0dc503960058663041a42ec7628f9b2d62116423680372bd606149969099216e210c4258f3709da0f8c28888d3106242bc18d90bc81bf4b3c0a4400b864a002a06cc97b22ed02961618b9a80bf131c1c984790022007408884b71e0e1744679400b8016199c5e28663014a3b9c06f900d01be199c0528eb7100e2f14773931300be0364331921f00161974072810105a60b3c133868b2a95040661194c502bd037e33380a51d6e201c5e28ee700be0364331921f0016037c28f80e59a3e16ba06fc667014a3adc4038bc51dce017c06c800b0cc6197407280df0b5e05e45e140df811a037a072ceb7100e2f147739313004a325438786052d92037e012812902020752052c667178a009436680df200a078c05240df8cce2f1401281e300be1b3406c8667178a13fc05240d98cc6487c0278ed701310296005805f01ca03643668663243e199c5e2865d041a009430280a51356338c06f868b0efe1cbc2d585ad12f617442768ced02e6026476b8da7056a05fc7d98feb1f023ea403f8fd482ff577c0e8884323fa05fc82c8c6682ff3cb47ab8d691e5105ce11e8386814b009405240e5804a0394052c175014e029442740e58cce2f1436680d901ca009432e86631776181467180df0d161dfc37783d1247216aa06fc9ab0116099c343825b1ae64984a47824101be082a072c02503c503665e083d70251017e06c826d0016199c5e286630cba57bcaf285af01ca017c07c8b2d177d017e012865d0cc6002c2d5877f0b5e1f343668ecf1846017c96f804f0e1e22e437a40e5abde036400595e50b5e4354abe40d984da002c3338bc50cc6201caf780e50b2605cc86a91ed030a475400a82cf01b205fc587417392f658da072c97b04da1b64996830a80bf009414b400b841a017c86a931b0cc606148f6802b265a13b40b9865d004a15b4005823b0522004c35d940d01ca4604635826d0b1a5382072c0e508da074430a8f0510921e3c4968f3106fd0a4613982b721ba3dbc7f891ad1e0636148da400b830a0b3caa58675052203940e8884724de002c7b88f6f124a3a7a005c00b071903967f8846d1d5d002e633800b01c90a467b58e7f235a3fb430a8c9082e7017c9968663030a4c6c32e820d0a161c3c0b98290871b545c6e54291905a50347ed861522fe46041488f5680bf0c9402f4387809e04a202fc05f009e026476b835480bf04a403d802500be020c784808d109d0e1629e84d080e3199c3e786cb0d5601c21bfc8bf0bce19d4381954b21bd0c6e36e84d10e2a48cc29e8d34861300c4a1f42eda29a44fc2098e5e85d7029c02642978b1a30ba0f8cb01160e45a455540d9acf225b202fc667178a017c86a86630cba083435d89cd05d61b3406c8b2d02e74b7c13640d980be43544e6823f0d760834175823d01b209b420f8c2e81b3199caf786e280bf435403680d902e6421c0368f9b00da42ec27b850121aa017c10686bb0c364a2c423926f133e410c276806d041a1aec42c868d0f16087485096bb0bd105ce0368f3681b301b486a908700da08344df8f9a80e33adc36a95972281013e0b9826d047a34dc07c8a97052e05cc33386632cb61974106827305da036407480f506d60b248c394e124e203f4105853f1c4e013c73a8071289e3e4a06cc17301f22a5c14b820d03e203f406c42ed841a25d214bc0f9152e05cc33386632cb608f410686bb052e0bae185806d1d8a3e6c85d92b921310a5e1759675052d0baea8389cd00d90a5e35d82eb2b365394a4284752bd6211c4338297053209d41ce91b91c950bae72090f5081e061487542a5837e0e5a144c46b137d05ce0b989ab02e6497c33386632cb608f401280870116023414496db1d5105ce02386670cc6596c012817302ce056c51682a50f7202946ba826b019a2fcc272825b19890a960b3815b145a198c11e820d004a26bc0ba808d030a020c03682a480a736ac0298eaf1c023f247f889331fa9014e62d8e5722aa44ec30a8053102d0a969868daa838307049e24239a65a421a10ec6670dc61874a5089b30db642946e2820d2166418479a8615017a00ec8e7884310d20a9499690b3041a421410e841908ba08e471289bf20de08f416b8f20847308fca83421da1663524842421b8c2e309a10cc01123d9081611282191e1d07fe10d85b082a3391c72c81511bb905fe17582f3048105be30e81690cd904de87d8206821f11fc200410b804a265207dc0251359009e013838c81cf009c48740dfa2ce090206cd6b11b55028e386871d1385017e02f94bf1f25017e01f803b1e5d0026012837f269a052c1c384e30012028c02f80d910c6090c125805b1f6a1c441398b9b04d6039c03684bd1be21d344c580290b4a376c69380bb1bde0a0406e8a332b1a03f206cc1b7014600241c3837f04e6029c06c83e701ce50c42d8849b18e503661c38273014e017c0ba8d56815f474407e405f80be037c3d187a90b4a16740518009070e00941bf82731736029c0ba816301f6042c05785eb0bee24842d884b11db2262c15d873d01b102be06f838704e6058c0ba80a704d62e6c02f80251316) (ReplayFast.packedGroup 6 0x423a00ac00b002a20240e480070ff6201c356802511be5a5431b8ac72672096c30282ad0d2a4ec471f870a83935a5cb4a86ad03924dac00a87cd00161fec40488070fc60a1c99c9373049a096434a93770536009400189b12b0601046d381af04e60d6c10e82ab05f607c499288fd10fe0cf419d813113dd0bee52c82f3860e2aa2155ca3d060e292210eca0513ae282c4fa8eb52545072600a880900160a1c35693072672096409480251c7e2edca0a9582807341c41e89102802b002c3568039002a010c3614015801600e400a806f092e0a1c356821d260e485c99c93730c6e0724563824d04b204ac0df81b724be09cc71f8797070616bc1aa93ee843b187428b891280730054167800b050e1ab430e92f918620a2a00ac00b0d5a00e4b4c821d002a0074b2f91ed0131087640f8a85056900e6356881f00de002c1438025282a0aac86a86c311f6041cb3391430056010c0938199128a4ce4b3b82f30072523c1a695ef0f120bec9c7821c85f7002cb33948f0f1214f497c914321aa0bec9e78d5111e2393c29f8a7485f7002c7b38c8513fe001c17d82232d6256fa17dcf171fd60d947f942ab80160a1c35680252cce0aac1458099034e187c17d42ab80160a1c35692f9039218741558f792096103413980471f7d10361339286850f0ca46a5865b00160a1c39b963517624ce494796e105f10a1e6a586610cb6002c35682871762361c12d93f687f30d8c3d043f3941229741808a3887cf3a747a3846b1ec90f96106943d0f790f56007891287a3119403643cd85ca31aa0fcc0250bd617d40fc43b5845a1af21d6c00b09590e96b428fe0872f12a4959438d8f223e820d2c1a103490e1e3ab8bab00710e16767806c86ff374c6f542ed85da10644e44335a63609ca191d18b233213e47af431b8f461ea4a4741f783ee3caa18ac00b0da50a8e0369070852f515c9584291897256f2128c06d099108e68468b872101087607c94f28417065419a41e3804a1d5431a84aa837b4b445024177837a041c6ca41738c1608b41e6416d801609120b3cc5f0f7905862768e091ad5056eacd813b861601b2088c53f0d023ec2086c57f16a9003e007800b252a0c9c0074101a90a00ecaaf4061896e3c3405881d4801f0ca40308801004a165c3b3866126361b2c007882f1dba242c080809900823b5c1ea4101818e2eac342847d25be1cdc903955c818f1254406952e801f00941948767096e1b2c98d86610ff2165c00780c7176212b43bf80b1096e1b2c98d89ab0b5a23ec2a180990332481c9b140c7804a1d9c40094490e6e031c36c92690fae3a4c7848098801f0ca403088010e324ff498d86cb001e12dca23944919c63ae474380c70cf65a9a007c025105e003c04c80411e160752007c82f2d421c64400816d0ed2361c0078737159d035e1b582b105a1031e33080250e62233c39b875b15a2097c23740a583f62f3203fc7372ab901de0368daa80c3018476b880100fe011c03b800b0d96017c06380a50151031e03b80610cb600940b3815b02ee50cc24080c7222501de400806100ee1d941638d0480ef0094399807680ff009498d921f0a2e17ac3b28077822205dc4d5406592da0b42030c59700c20194a2384b52c0901962cb8061100200947b984b721ce519c24086612636230c02f8761171e4394290851f0efe58f403b405f9002026402f80670fa62e82030c06119c6007400a938d07024ff4a40810101ae0432030c06110020444032807f0eca0b14682407f80c220040888ef3291e01941338173271a0094005865b0cc233b447d8be70efe017c4c9897b12e6169c191876104565a4c98b406580c220040888ef3271a0094032800b0bc623ec02f807f12da1d8416840659002018477986d080c301944d580611a4e20040b0805d00ce4e3404c933d062a009404d8f73096e4d1c1ff81e305a225b409d85fb15922dac31141e3a71a0264400876121cd05fe012899527cd05ce5d58e7a820320040808025001619843b087572c36265402f41118fa61cd461a4101a00a1b9c355937c81cb00944ca86ab19da019426b407f8e6e0c5402fc6610016200404c87691332456a025c0570929002e02f800b00da012a02fc00b00da017a038cf170a023fca02fc05f1e6e42ec00586630d7608347cd803b243e3b1446695eb0bce19dc33c88432132410c4698071217a2e7c85b83e307b617a485784ed070901c600590bb041a198c02f921f1f363b14af5884b078e3cdc11c84ed0a22245c85b405f9e6e42ec8438f9b0c36002c35d820d251626fc42384ed1c9e13dc9378c7d0439013e9918b628097012c02782410016083435d90bb1f36389c1288031152e145c28990bd173e42da025c04b009e002c331865d041a009411f8043295242ec80390712122017c2f386750cee19e4302909920860244038801d2b46538419982b120c60b5c68b8851054501c602181cf1716418c03f90ae80bf1aec85d8ccb1f35012e027800b0cc6083401286bb21763e6c66586750cee19e43ed90992086025c02f824104a25694025960280bf010c65c84e500ba2e2a005c00b00be42ec85b846708da421c98d8ec480bf01c402f859301ca01c400590bb2d6225ec762845923da3ebc84c40e580e2002c331921f1b2225ec934405f80e2002c333865d041a009499680d31b22))) (q (ReplayFast.packedGroup 6 0x14be246851512aa142228ac00b0a11143e2fc93068a131234036850928f218844598a7e8a170ecc69b84bc8a13123403681290a2e22cc1259537168d140e5538738891b1234a82876a89ff2d1485c44fd8c3218548d0443188f210c425b44f38d261f9a272d02d20a635a48bd44d583aa02240438da1000d134613a936288d3141c62943ad8d960eb2211c5890aee2fe21a7cd5916b1094e1298e8a85f73ae45da41a7834e0262153cf931be6106c7cf425f8d0657ca129cfb107aa14fa0e4c4cd072638f20b7c00b0495005e00880170026560a0aec015262902bea6080ae80eb56f4016c01f09a200b2010c1c924ba00847d08c57211900860108c57196242042118ebe80433a9c7cb8f930042258a016c329003e5aa4786802d0e2e56247ac815d186201d20aec01f108a450c01680252d521c4c0b78f0d02362044136834f0f12154c26a402d8652007cb548f0d228600946c3946122e21a54016811b1022068403ac28b18fd00b619494611b0e45c48a182cf05a625b41a2826c803f0ca41368661001600b4681801f2286196c5d88eb91161007e0058043023e046c03e8821003e3ae4078807502b9071e12f835282bb01f402d825318a20b340a395f704e101d61b5832f0016010cb0d811f003e3ae48a1811500ea046ca3992c30cc200944008fcb1e1a03c403e882102921e0c86a815d06b604bc06d8745054e58bc2b2855104da093403e805b05f614fc4f1842b02a620d443f81c728410a9e96185af096e168c3b18739054d05766c393d6803f002c021807d0236208408f86610cb620043ab84e50bfa11a45d5941f003e057441244e5804a3b7226cc4d9007e00dc76f44e3865236f226cd1011f8d135e048958289ab59c425e44d1900612f21f5c80107d502566d78029012a480a01ac035007600dc75040359d6200d478c443dabda00eca514181887a060204ac09527351336231806c8987523c9588bb10ed111ce10e8cbc830f29840c38a7c8897125c6f88ac10b45107600489e287631f3c1d8441383224a8a1ebc4671c590f5636c86890a990ed638a868f10850e7e03690a4867352f42ff42a38c3a0ab214ac7d90dd61252025c05d0095091e0098472844304a4012839f0082213a10bce97186103960338cf4807318d41564007a0e2001c036402d80b63d6410e9362800f00b4720800728f2555488790eb005a390423384510072267202fc803183500e687e83d7221500b607290eb20e200e4016910d00d6001c7d9910f252e440c151805f00160f5202fc00700d600b4886907101ca58947d990eb221e4a5c881845121fa017c87a86352cea0904336405f9f6603948759071221e4a5c881840f00bd039601680e52219017e01c802d221a114423390fd221602345bd8bc1120e3d04aca94d3222100e6768802d221a443c01c910f2aaa41c48758fb30c2a3b44016910d00d6089449e8295252e085c87e805f220643d4a4b839283b70ce496f402da21e19140358007005a440c5958fb300620ed440e8ed11096228c946921f21d500b68878609000e076c20d822121d643f490f84131da200b426b41dba21e076c809864500d63ecca9b881d1096228c20e841321d620546eb82468827443c003921f1da2116420990fc883b19140359537221e2f4412584c2848f43d4b3a90fc83b7091c0ed910e848f091c20e80512ac23eca123d0fd0c52440c1109071221e182467f891f109a341c7d94221882a106c87a862d21d5076e32281db0896088403584cd048e440a266c629044232744918646848f091c02f84c317a1112e035844b08a2440c87582470987001c90f8ed100be130c87e84592a6e2cca261ce41221a3b44209c62d123a43d2072c0e5099a3b42072d10f00730d2401c405f9c82001c02f84d10986440c20990f502aa2554072889e89a3443c26a910d2222182c595805f1c82105487a862d21fa1344768802d08b2135e64d907089ab017c28b812889870d2402fce41000e43ac20c840f0836130c88190f5221a1b2c02f891289a3390400384cd21d6106420d84c322060f5488644cd800e487a261c007081e106c87a958f221912c613382d2839718dc15641a7802a4d8a0cbc69d0c6e2b1c0cf8197047a041c5d2800b034e072c258861d136a17f474c866889631a7431b8ac7033e065c11e8107174a12c48ee810328c203d420544b18c6e1a7400382ac895b03ec90344ab991a09b2171c03f223500f601e803b05c50c762c9831c893717d42f682ac85db0bb44b4416982d20ab21a4c349091b187ca3c949c8693187c8f1801326361234156965b0bea0d24a088c7e86930cd430f848d055a1b340b486312cb6478c0099479263609b47468348891b187c8f18013263609cc136848d21ca1b2c1938854891b0d2414391e5282111fea60888524d50efe5378a7114d629341df89e0826f04dc3de446fa15221dc036410d90e62d040868b5688b70eec8db40cf85a60b4406782e9056910be64f841f998e2d6c2c28b4a881b385c7478ffd2376432482e903d0062014413b81e887e713644fc433da74a0a2a19dcbb721460fca156c66f001619a2155c049093d087635680152962002c08f90d526d6048410e82ab1376010413683130912597ca0182ad05f74e2403642adad6259fa155c00b2285087600586ad16ce1b0a0e4cfa318ae) (q (ReplayFast.packedGroup 6 0x1cdc95f44c59af203b400586cb001257bc30b84c52cb618dc30e89ab04124d8c814925f07063efa262c61701da126c3658025098a066c1d687a501cb4b7407244c5abde185c31c80ed09361b2c262838304d63a3462c4639801218ba30bd5ef2636002400586172d0e026230bd5ef002a00240058eda81db1b2c01287fb0016003c0768287171e00b4261d2bf06920262039c1bf00e5107e6b29225083d0ede1948d7e86630cc443783b689070c9c0034471a90603ea219c38105fe03720f4cd2100a9014602881e8871737c485243739e2208b479d424780ba30d211fd36d1c3500e630f8038847303c40db81231bb201ec49f422186e625820b6c24d0f5d0496293840b1fa603d4123804c81bf037c09286d281bf1b4c19280de824b12dc0798807262a06fc96c876f024a1ae40b6960d0da612dc0df880725b21dbc9538cdf0f7a030206fc4b7037e02c4786914300c201149f1895b0df6037a047c08f012e12520edc257274e4cdc25b86d682bf06849dc414ba9524a8458e40ef97ea113a06ec0f10441024e31a81da810b08e4219402181ba00840498911004a43541d98085016207547848eeb1e1a47fc24580ef105e18c435794cb049103be07e806d09722a1ca5b408581ba008404989111dae009486a80b1037e3bac6188c3b03aa3c246d3848b0116021425c84950c621abca6588272b8222c2042d1412bfa0212049c0b10c5d008606e802521aa06fc0b1823d047e01ec03c826d01de052c2389403012609243e786312b820444a45847b09060e2c08a8e4f0041052e13684b90296182c036409381de126c06e816304da08f40df940318fe025c047809302bd03be06e816304da08fc0df80b1004a200c332865f0c2e130c5d8873125be57bc07746178cbe09b434194ca82c701d4338415f892a2534245414b8972185c85240efa892334c77e80252c5e56d425c8495034230c410b91a281bb30143218df10c7212f486a86470c3a037411f86591dae12c206ec4bd1be2429432385ed0c0e190c020863921aa586c2d8934b1dae48f4add844f1bde5a1c0a5815f036e058c07780bb01b9191e3238643097a37c431c90d50cb309ac1c08f09296d191e25e8df1214a190c020864700fa16c4ac4936a8c8f190c045823f03aa099c4d046438c7212f486a89cc8c7337c4036852e84731de411c462d86d6095c64346299522294c18389fe8c4f002c98a46258e621bd230ccba306c62b9a0fdc011003607ec5c446138c26277a30bd399030d184e4c189ea8c174e64136444fa14a113c036457980162e042bc40b3816612dc006828704d6182c12b800b2806596c65382d08c1709cc0b4cb9b107d02ce059800b0626111a059c00b001a09d4432821d016656ac87491991fc239c48159165232e184401895cf19f902ce10e8865050e596c30f8f1d00de4e9c0058ca712ca003407282ff05a203c46888ad318e9003630e86ad050e596c90b80b304e6003474640e59af212dc004827317360aac92f826b2012126c3fd81690c3a131467594c518b22034a0180e505a105a624d81692cb61df4a018c588bc700943ad85e28c0b1a5460d458d8b1a18063b58a088a67308429945ffa5c207c43ba45758c1e25e22b5cdc31ba226f2281c4311b21112657a96570a05107e55990932252112488f410d83ca00240f2810d0162107a208c1b71b4d043620881e50ad60432208c0b103cb275c20886010b1615d40f28b568823180455d8abd0b162d420f2c9d70c021044ac286010b16104429e85ff0aca2cc4b3881bf0df603e45048da716ba301c58c8efb1122250c0f28b3c8c030e0c30286010c1615942c38d611695182e3008abf0c0b159496e46018b02275a2ffcb57063a2d4a152d2a1260e0a920aec80702b917f60788cce8bcb0e044e24167841a059a2e2c0b114b116e61c080f1066208860db82208b6f0dac1548a672bce07dc023814313aa26c22dac58b29da0d8c9ed45b3a49e08cc1138e068b4f43bc6e6897d1d11169614380fc8b3b27dc0ee8a1085c350f48ed805482e303c40db812505c2029c0b84591896e01522c7c0bb290d1636621800686df0dbcaa14585802246322bdc31f1d5515e600587708ae3185492c4123820a048a142c01105090c663998dec853b002c1b640d181a20a720e3c785038d043e31c810e861300c468e403f807e0c220fcc31903f115be03690f0842b009439d419b8c3a066a0f4c21503d115b601287808acf408410f4205840a499a296c0251db111de2918722883b0fcc4fd429d8a5a5014b1e41f18ace170c2d18565092e37c40f8829d03c215f42bc841c853b1dec35593fb0cb210dc012829d08ee1b4a0f8c1f10afe128c53841f18b8607c42b38a810af629d42b5c3810f7d159e2e18a9f0ace128c2b58a788acf159c5e3856b8ad610722b3c56714d1138691c92110a0e322c27093c08ab34cdc2ac94028abf4e7c363454b987a500a1b7c73f06dd15062bf92fc8a6b06dc1c080f10443359c11044f989f207ba299cb0315f22bf2211c9e3084615c45fe425185fe0942297c4bd214914569f1852e8a131454284452fac2a04a202cc80727c617e402c92e30a264b62287cb4300da1f3440487fb164e544458f84c92a862c4a284c50f00da42941a485088a1f125c42985090c3e125c29785a323c61aac24980110a1d) (ReplayFast.packedGroup 6 0xf3446496b710810e16403806e81cb13648a386bb137a39dc6ff8e7910ba315ca6c867709ea13ec6f18e671cde35dc73940938cc2200400f90a5243609b41c2800301263c72062c2730d0e0afc852800d0882002c00a92f501ca3d3406281288d0f4294139826d001a005486a83efac660e120ecc1d90d0e21242f383ee8217042c36a452f800614ba342c77321991696350885e89e7137c1df800b004a4bfc17f8003149a29ac1d0877506b6218ca288cac89bf02c40df92ff020e0efc005802505fe218ca2889cb17b612aa208c0f108210efe1df8a4c8943000ca9943a1877e0fb41d08df087db29bc99583ed077d102e0128d1a87db1fc40588497000629c44f08a6106c64a040d8858b111e24dc20583ed14da1a4c3ce874f0f861d24362440b892e298c24e831514d90fb60059642877f27e41838a6e8743125c18a42df81e22d82118c3ed22ea106c4954113a72e044c379922e83b73454121417180aa000a0aec329091904fe090907281fb008c0098c72800704fc69b815d000604fc07e86ad03b608c4139817106263a341d0943105bd0e864d5965e85bf04fc07e86ad02ba08c40ed817100060bfc0798ed51a2108c61c0835b01fa04fc143815d00060bfc35681db07063a3416193692672099c11881cb0da603cc24b8ed5280108c607e813f02ba4da499c8259004a013472981bf01fa04fc14381db077e27e20aec00305fe04fc07e86ad03b6047c0ab914326d61b0c10e804511f62d9c36980f328a209b41ad8497279e50043de82811b420b1429186851d962992001c13f03b600940ae8003004600748a1839482bb04fc0ae80fc800703f409f828703b6000c5888006800704fc0ed80150da6125c3569431004a2a84a0a80f5000630c499c9373049a08c455c413f827e301452641ad870606b47224193804a064c8eb948c827f0e6c896832505be01b4730839b225a2a1451f83250742137c53689e10816026c67184f314e20e0c25082b50e1a1bb4169933b027d102e136839b225a0c94730802504b2102c00b82852b05102e730839b04b200948968a85147e0c942d282850052102caf78a708b4b0c949ca4239864a0e0411c440b864a0e841cd8025049a096c1a0887f111a53b497f840b2c9207d474c91de8817197c4f382b30ebd0a1600e80790816291414244df836a06c453582638162278209fc39b14564bfc09f80f113c104fe0128e61073644b400b813f147e29bc39689a303620d74aee888d04c603a420542638d3e009c5218a70827f095c1b5813f050a098a250c383064a0b3416590c71c89076e192800b180a03f43569431180a03f4356800b01e6301407e84a10d5a002c1b581da8943137c60280fd0d5a002c0128315096e02dca0181f30a4e0e041258b670941137e18a800b180a03f4a8684970b4a001c5bc95390d1e2df42f984de8d1f2e345c8830316e1169660285a48827160c20940718d0a01c434782251c9d1a3e3d38e568d0b1a14038868f22be089c727468fa03a11cc01046878f221962342c071041e393a038c0711f911a0e7568fe708da3f8a340c43123a10f5e71483d71c3d19be3a48a088abf0d8c2af45b38b665102336c64b0c9e28220cec19d077653ba308c3bb236114cea7c91468a273dd450342d7a28e0e9416b851705864664b0a84ed0a2614348c9918b0dba14cc8cb86ff127621348cc91970c22074c7f045338e8a19b2211c533084519b688281cb8c3e072a256c24b14110b5e1d291470a2e0314161876b220a090c50440c58c8a187c16182c9057a4c6c86a902b000e39c48cc90d71fc23acc16b8389018a56948c5415582aa00e217cc7570e12221417c84ac874b42941d291471fc2429486a82272329093e8528225041a30fc605945d1bc6003495f8e7905aa0b9c658824f1c6119a66f18f1504263c92333d53b220d073e07a81ce8a8b055c5c085448cc753841c242198a021a6a0aac15504322f5cb1a465d8e461ea43d18c348abf162c2af44599fba3fd422c8eb085e30b3c17888b08c6317a413644138366104a0bec0f102f901a601280110036007403c930700d114b625c8a828a23046c021811f004a024423e8b2e89bf405c56c428f8086047c92d828f09be047c6bf44df80fa016c78691430ce21ef41c18a09116616c4a368c54851f010c03e805b2c36450c08f851705823cac389871d0e1a496c33887bd0a5a281c14794e2866f00fc92a4333855609ca156c021001a0a7e30e962483d7273483f408d98da023476641e3801a001a072c00b001a026400a8f4c805758745dc8492801b593c07282c7058a002c3b0861d005600340db92290d824b549b0931b027a0ab426f9443170500363b082c505760b1c072802b0c3a002c26f849b03c60ab431a81eb04d62e6c006826483d7126c609878d088a07ac4298aef0896464a0f5c3490cba09ca015c00b0ec20b145ba84ed0c3a0ab431886350a22596c24d829f01ca403416382bb04d609cc8088b9b093e3a34132802b066607acad589f883d75394a42959b1c66557c30a833703d6083c1128e0e853f002c0db817b82f60a7caf240e58e3e0b14005876116ea039232ecc1319c6362232cc6152ac914462888b748c8f00f4789450780da39ac2c5861281ab141c06a46438db203be25d80ee819b1d8c5a680cd04550e2e25e838a8c2f))))) (q (q (q (ReplayFast.packedGroup 6 0xd602c80c507f600d403d808928f21884062802507ba085c084800b28a22a8c29b9339095e13a2044c059018a0fec03d80790a6a0224036800b004a58349e190b0811300d4660807b00f214d47788ce3223a05e201ac059018a002c660820d0a6a009408382550c1a195c680923f28621b4cb06847917e63f4c044937b20062774577896b09da00d4b1580ff097d00d6660800b0c1a50c429a8059018a1b4c23c86572c1a00942408bf31fa60954680808926f648fc801896b09da2bbc08389dd0226236c5cd81f905aa00d46b9941f0c0e540c005820d0d761424a2f845b2b260c3443d887d1092246c49d8a9b0ca617747fb403585aa002c106803507b249fc284845b08b2075c424887b2b260c32044c08919b905e6005824282eb016406286ab00160c54012807902ea1d3428884951de2085c9f1417580f6016406286ab004a30c424a817902fa0f740ba417d80b203143558c31092a009403d81791e1205d4a3c826d0c42023c2f4851d09b63f4a0bcc17d105e213a0bacf0906a904b602c80c50d5620bc0ea8ed70082009442740e580821aac18a961c813f016406286ab013e0394005800f00825872072c01f013d03162d184b70031027e0c7805990a6201c04f80590c4e0d243688243037e3edc35c876f024d027e1d98807000e027c00594510da2341494d8bc5287613ca04fc007096a0ecc0308f0d013e00b424d84432792005465e80b1037e041c9798127057a404204fc0070766201ca2886d11a0a52449b3833a812701ec0df8079165d00dea4880338f7a27e2017c15702e100663698019005e00cc00680c5025201046ab849e80670064369833525ea4c4c1cf80190da600cc01b826b0126027c62c825f0935027e4ab80b2812700641358257062a0e7c85291470da600640178d371f1a00dc00183c9079600cc97a86bb04d60bf416882af0696027c4d5862f01264e3ca4084d305da452c0ec8e4881270e7c01980930032596422788530b55027e8a383c9079600cc00c80250d76444c0db87bf104216ec20f82ed22960764269409380322a3a01bc01905a600be00c802f04e500ce8a3803713a500be0178175008e006424f402fa3260e7c18a810d074a119c7f38315021a0e942338565012500663698d0d0d7600640198ef5025a031404f8fe70d063f8c6ff8fe91d66260449488291146086c90e802e813f1b4c01980c51dea0c5401b84fd074a4aac425882901ca0434017814f013d03960198ef5006e0e9436980c509fa4aac423926f00321aec8cd8e4322f200cc1e691b88067006401983c703020e7a049d0a50da60c548cd810d044a083c73b8473205900ce3698315228e43541d290a504ce006435d9193232e3f847389051021a19e47bb402f8da6451c86a82d7005e0e9400c86bb1ec23c547b28b9f1ee10066072803304224294133801902f2039430d8219044a0c24421884723fa49bc7af83c7178252dc30d83c7062a1aec62d80932296353c272421982f239c2108c01901ca00dc019c2d71ebd00660728f1505ae0f1c00c83cd04da0fbc852401981ca3c5416b8fe702f2099c5e08f8b078e19e418a86bb1bfe3f646f78033003105e618a817881cb0c540728179825a05e4b43401980320f4c13a8f7f1702134a072c39f232e036c36980e502f2429498992f51fc204a40068211074a093c11283c727a6255c60e88a484231b4c06d8179135604a40068211228e338457b84c51e3a4ebc31a840512f650a2108d31b0da507ae282949881cb3f843698ef508d6451c1d28dc1018a1aec30a91cf109224b407288bf0bce19d433c821103d60f8c4e342118da603141e6831520aa339c04b8f53141507ae06d83230e05039630a8ef508d60e946e091cf108e219c36991470c3e03141e680db06b60c5401286bb214a0a641cd812905fe3a6c0de932d100e141415b89c0812748b42b8904e806f1b4c01b8ef501ca024c0f58f7b23ee3d920f5c037025a0f34127409381ca002c01b83c7025a0f3477a809303d611aca6c898f170219a20f5d14b170240ea049c00b01ca0f1c049812d0d763bd45048d2f0c364aac423926f08d60a2437e8698806f00dc36980e5818a466201bc3150da60f1c04983c7025a3bd40f5803708d634ba01bc1eb01ca186c1e38ef5006e04b435d9255108e49bc161912b23f234ba0f5d01b0c360f1c09689bd03d6206c2f841eb879a15e430540e5878e04b41e68ef5013215e407281eb08d63bb4231843f0cce15242128af683d7302c62d40e5879a0f1c096809917021bdc35d8ef521e6452c5da846b18ae03941148a090dfa2162096c3cd0da6002c062801f21aa32f4096914709b207ac1b28219023e010cb0d943923321aec62b9255108e49bc1088699232d084637e800720560844504421986ca1b4c005801f09362ed48a18f0d21aa13648a380c5079a1aec77a82191e2a3dc47b28c5710ba13b427a880f0cee3d7416e8f5484331aec2208fe71fd2086428088331f76153c05e8f8b1f4e0d1413244418d7653648d094d918ae48ac42e84ed09ee467433b919105ba45f21b2c6d3001607ac00f849b1e1a435426c9147018a3bd42358eed0792118c545844323f61114355961d231e14f4021836507cd07ae36990d503d50f361cf86d3079a52e486a8db50397072c2a343cd80163b3c231826d0c16) (q (ReplayFast.packedGroup 6 0x41c06c403d81a601b40b381e5014218bc1618267135600f48e895cd11a2174c0248b97271a487c043930309da14142f586070c225b140e18ca915d21afc1de86dd140e003c99c8a09040e1924028803b076a4a2a01ec267058618bc0698993170200f4028cde71e2e3cb47948f6d006209dc028403d82ce099c4c98b8101a601b40f280a10c5e26ac01e88d100922e5c9c689b90a0a18440f5840d20b63fc481b95f9230907ae35f8a0728a24ab201ec993170201b4388803d222e159c70c91cf0862210c4368db90c22106c0f6901e83cb18bc76a41678006034e0698167058607940f5862f2c7107ae1628ba883cb3e6c0b38fe501a60284161826700922e5c0f281eb271a141479b928b108642f480390bb208642e42eb90ae83d7264c5c041e582ce18bcac880d313f1059e98d862f02ce566c06982c303c9059e0698f9b05860284317816703cb00345d441679e6e00340b38e2d1c3e38bca6c845d08a207948524167801a42f484394d90832140c85240d39f36028431782c304ce338c4d580b501a6174c10981671baa08140f583728427325c7fd81eb83d6084a0b3c0871962210c434816703d656ac109c61f00924d8c67a965f20522a844c287d50c4a38420b3c7bd02ce0b54173823e81a70b0c31780a1016a034a0f2c4311c41034eb3f95af01a63644218959a816b003476a40a18c5e0b0c13389ab0142079405a88d11f360b141198387045a084c1ca83931e790e561dd8349214a11849064387ac1e38b2119cf8513c60e1c7148e2d1baa00ec11943879f0a00c410983871e7a08cc79c43879f0a0e4c11990452cde380c84d838721850e4e86490470b66427c805838789a224c2119d25510864804119878f0aee4124a5390a084674954423926f29761e6482040b59f3630341198bdd1bd2003467a8521016a29d2119d0b7181a3c6c85d41e581420b0c133823303ca0b1485d8f9b1e6e410c85e867900761e3c6fa4233a16e028631782c304ce01b411982c5070e23442e9808707264c6c22d80a1140e4ce48c090571cfe3dac7f691af2bf217048198b8122d90e4e98d966e870f0b14119862f0586384c290822b13fd0db673f91ab0006106c8a8423380da18bc0f2836d001a16cc23384552262234411983ba86db0ddc03681e50c5e099c161960b06da234498d85b307761154119c233044e37f21b6c06d03ca01c429085390892307c99c88071871064617f9539288a17245988ab703222c6a1b2c4b9266e16c20ebc3f3169212644bd89fc816b021405a83d703ae432484690c11e7a3e840f294d30b660e4c84a41d79e7e0d940eb8f111e723c6c7974365a11e119c86141d783ae422483286f91eb60e4c85f41d783ca119c9208bdd20be597c16a81d6804b00949d14093804a024a1afc02507290d160128fd2824b00940924335804a0d7a191c0250b6d0c5601284d6812b009404a4297804a0a5a186c025070d013e012804e8613009441e4301804a17f2051c02501450bf6012875e85f3009466442d9804a0b62176c02520490b7e0128428828700940a1419b804a066a16ec0250e350b5e012853a857f00949e1429d804a158a14cc025258d0a260128dae84fb00943ed4263804a377a12fc025207d095601285be849f00941fa4229804a3a6210dc0251dc108660128e52842f00944f34141804a0502108c0251899083e0128ed283f300944f241e7804a262a0edc6ab0b3d075e36f88d926d9068e6b08a74831f53dc14385970692002c04c8d43034e4afc39b81a2831b46f42b041818916076a0bec1370c6e0be20bcc16d14d904de30b8f4c80ff200468292b1262a01fa083c4c506d903b6b06813680cb045c032402d862e2934189802d02da0e6c3a28178805b0604076801902da041c00788010eda00b4007817c820f041c5f581bf00b204aa0c0c16d07361cdc0bcc3bf000d03b600184c902f20e6c0b6801905fe0efc076896682f305e42198003099105e60bc8003073605b41df84c882f30e6c0018a7102f24a649a281e715a505e60bc82ff0032000c53883f902da170c0128433031a1cdc0c0418d8736000c01a830115990606400876d2c6a198432d86cb0efe56520bcc019001e29c42e1839b00062414774856502f20b7c2b7417dac6a4a140944179800624142b48ee9178d05d630786091f8105b614e8a7102da098c0ba8315092e21ac1cd84f300061324535416d82ea0c5424b886b073613ccacf8a6b000605d4940888d10fe002ca28960d10d60e6c27980f312ae1a7c0b6809b04e609b41b5824d068228fa0b6ca61000618ac940888d10c206c43f5858b0b6a27440c68a1314d228fc0b6827c82eb51a4526412d870209acaf283250399044e8468791211d03fe24b86d281d737c429740bb8e3e5222044d0e30c0100d659b8b252a8e58b49a240298016514418a8497006a51a429a8059004a3dcc615802902ea01b4284943b0add00a6012800b28a20c5402c8f7318560314b06803500f601e410685350b5e16ac09684ed0a7a05041a8898b005203ac05d89a5182e10dc9ee8089183251e430380ff0b1e074c7b8884311a6180c7b440ff989210f478b8feb17323fca044c2bf202100d66608089006a34540bc4089801650c201ac059018a00d423c8314806b01ec03c853500b2009401a85af0b5605049c787d326f5) (ReplayFast.packedGroup 6 0x4d94100946e81f702ac1cd828d018216c2055c01313e2039c09a80ab14462e145088307000d02ae009813513e2039c00180fb143e4a4c4bd8807142e09ac5cd827302fa003424d931b04ca02ac036849900321b2c0308de91f1a5a84168863b055e51546c740ab801a09cc5cd92bf1f7e02ac92f417d900e58343de80f301da55743729573135503ee09a80e702fa03ec512417d8626004c51180030fde27c432882ff026a283439693eb128e229c95189d92a3a284403684a328e905c65b38b0482cf26ac1394135980a16c2080c0e701f713149c340e781ce27c400980e714120ddc1c0836b0706275c4fb89f514161fc40808a0501f623f4951410181ce0e041bb89d713ee06c40098a090fe20e0c505836b13ea16c41ad80fb111a253caee868505fe18a402c955281f7004c504887f014a0cfc392872d053655244f940e786ee039c1c1836b070230441ad801313b228445128a0f14460c1ca768895111e229c44589370d0a286407d8101254606f2080c97b063a285c50e827b00d903ee50894ed112a229c44681b10026288c3f88a1b0e56009c34f92a3143e03cc3228d3081cf0e0c1b5838106b6004c1468a5f13be28f452e87e501ce406439580a511fa253c3428c1f01f617840de8fdf0b9103ee1468c1112f6294437d885300da3ef452b40e7851a004c52e838314be1f941b58a3d0702277c1ad80e701f65a4c342894f014a1cb4b288a2881f70424009906b01f206f44cd966902523f7c19d8a2902ae167473185ab2029039e1c0828d13be0dac51e81310706297c3b9801314ba1f94608835b062628a439680a5106a253c3428c1f01ce17840de85f325920f442ef40e792f60c74429806d092e432a056c4c5286102963b9839110fe039c13c83408027004c95a832901f64cdca0180ad02020294223410184b607f411440a5814a03eca018101002612f2080c80325b22baca4592b102ba30f487b8681000503ee05680a5297a4ac407d880315d60c64a05825b045103ee00984bb014a52f407d8157260e59ac14540fb814a12340b840ad8ed6029605280ad057a09ac05280ad057a0b04009825904ae073c2c2884518a103be055849e815b004c010964a814b029405682ce814b0294056c61d0e1205f407d88de814b02b405282cd04ce0e04671801728c22e4a056c71307060b32052c013004209cc16480a528c20cf2052c26d04b20934af28269002e0cbc0098637014a5324751812b01b606bc0df8e3f180e27d44c48c2513ad004e14380ad001e09b49fe80ad0d9603bc2f190e5276a004ca708661001e478c09d40ef801e1b2c080801f1002361c07741018b2e2ec413640b9823204844cb883b01720d1c6d040efa2e2130a075d4ed13b102b6400801900de486c00180eb065e02b41468a17093201b2075c0190006038e0eb806c81b3006401040d381a615ac2328e5c81a715ac22f89bc81430284ac280d8814303640698949147602845588aab0e0234dc557864d14160cac00340d994be034c4a48a3b01422ac41ad80d9155629c4a2687011126125c32286d3155d0366069894911da239451d80a1156229c40df8a5f06d6292c06c8aaf100e483c05889ef0fe212d45408a8901c62a4c2c393eb26f240bc3288a9d01b60d5c50540e3896a2a2454088070df64b645528565026903664498a5e81a728ec0508ab106b6225c1bb8a5f2bba22640d88aab016227ba050cab106060ddc52f4085850226d2041c03d01424d3480880a1269a26ac3fe803d10ae1c7c6bd82bb0e261c3438e8085001a041c04185db241e087c2ea8195033229b432e92c504be0d3c0459269296d020e050803d10ae4fa401e80a10e3e4d3406c8d7b001a0214163871d0e1a1c4c4d5808323a2000c08380d30ffa0aec24a880d0342066496285d90f460bbc59d8d91069e4e445994083a69a11e432e93c71b8e020c53a8d59179d036608384b881a7028c25c40a18e3e35ec15d870d058e02140068107007a18e425e8711043e29b46f884dd187e435c7af9197228e3f8405e80e318b6464c578890d296d02160048084807f0b8c01f86468117061c24e8a62810b00f413580d913561c7c6bd870d0e3a0034083803d011607543f080850f461ea418d82550e82096c34480a100e616a40699291032a1574295808681a716c41c540858116075406c871f1af60034083803d010a1f2c9da877b00e64f2c0458baf0e3a1c343f0871f1af6041c069864310b606b42ac4085a7961c3438e82c7001a0df43da87fd0c8602140758ebb25bd03ae6f884bd089d02163de8245185e500c2d880851ab2220a06cc71f1af60aec386871d001a041c01e8d090efa358c60983530442071c0cf82d70bd20cd413e9075041e1fa4777831b01dd034e083831b06120b7c1fd945f01dd02868088b9b04d638341224087a3a203aa01ec381007901468e88002807b0c9401e931b07060ddc13380d3014201443178365010d028601e805101a601b4050862f0586099c4d586bb01b2003c0b384b50006126c15b9485020248f471981c3044a36e20e1d55f017a0034afd81c31d0a0e220e1d4e51b72413420783c91a32458a0b3c6cb001a159460e84b7018e4cdc6dd81bd06b628241b5819081b318bc043cf1d0005014601e800d01a60284161826713564c6c6769481132601441bb85b080a3))) (q (ReplayFast.packedGroup 6 0x4a8409594f924ea173c25c80c90066496c92b8d2501fa474497f965514c903f60878b730a621eac3be86f0806712e4064809101f206fc07a81f90162070ca7c92750b5a00cc0878d15048606fc04880f503f253e43de80fd01ba27e2019c2a523a20d4406082430065032604880f9037e03d40fc8093012a02c40e19275104e52049e080c90b5a0d4421c87d50539032633881c324ea52040df80f503f20a9495080c90d6e2e92064c82729ce20bc04787ab04dd025693a81bf0162200cade81e528c2063c25c8351076e16b2049c2c9012206fc07a8b9b03f102460df80b1023e010c02c80911042236c07c8c3b2d2a0c5414484b90a860a4429685db291616b43e687cb053a024c1f8867f2ab1024e25c808b004244148e190a48123047c02c8ed7008602c4048948b25b212e43b780c9012a024c14780f900fa016cb0d80210b5a1544025880d297a1acc0bf81108127024496c811f03423b5c0588093028a03e4af785ac8193047c048850b29150256036809125b2010c05880f9012a016c0a081430b5a35641c19078812b024496c948b0ede047c02c84b9004202c407c824300da03240d080210086586c786828f0b5a154424a82dd297a2c4ca1d8ffe812303240d0811f022a010c0df87cd0f9e202c401814b012a04bc24a80910a220d1402d93670676001a097c0f9008601740a081bf022a03243e7811f02960254b0d82ed08f2173c40587fd0fc604bc76b80db016258542118e3d1de2278c5278d59085652cc1d340958532017404a414b9006202c3fe87cd1dae010c02c8021037e02c425c808b0a863bd43b78f0701f216b40a0814b00ba016c40c805526ce4bfa0a5c043028201740a540f781ee58540a5c06d2bfa298207bc1610296200c40387cb037e495c0588153080e520407b816b0b265764263856126a60afc0cf92a71ab2011403d8521168a1224899416b8bee17ac4018a750cfe0f6c6b5822b121a173c0d540f782a6101c2fb85eb02c2052c40187cb037e495c0c280f714ea19fc27380cd27e2173c2478439079d03de2c995d901ee131c15f415382961f2c3f180b113c610ac0df8a4f00da004400d805d0b7607e410c812f028e0bfc06d8d590752225441c81530aca5764263855b095e0fc407c8a7505862ca20b0c14b100e06fc20084b91e3e34842a185eb0256164c1ed83250f3629820a5c1bf25b2052c4af85530909052e0df814b065207920a5c97b029601b4192964f09fd052ea4592d9037e33ec0b58d15090229d492b8515029617ac2fa85f721a60ffc33f82630aa60584b2a88db06ce2c4a0f2c14b0c6a18f43b641d78cbe0f120e7c5090131071e00285348387004400d81bf03f104f6618813c837b2d7c50241af86c21a120d6c311064506a60588072830f03c41b84183802630ca0bfc24900c103861b180e082670d8c099417d883a1dda0bdc1b31d6904f609182d88273129c2a041358eba0c32080c0f105f1039e192832106520c4c002964f016212f46f88bef07020e2c1358447000601b461986d910ee19443368a06800b00140db832502f50396a1d87bd269d00162088329000a0e0424b86c101e2060c05880c501ca4a9a002cd370bca0e043608139027a041c05880e700c200142e28ac5216d039e06288b50a95001600c80f10bca0e040c186bb05fe02c403084c914d6029c06280052c363672002c0b101e23dcc0c186c102be19d42f6849b243e0014a879289286a2c8401d87950cb1038e2f0953913d1022e0c38a87011629b206ec0612c71035e10f800281831adcace40af916654dc50440258d6a0092055cb9b039d018606e831301ce037403080ab026a035c06087bd28de02ba060c0ab018204d206bc273173609aca2888090b3e0c5c35483b129fe0aec15782b10c4605fa055c1350202039c5cd827324be34dc0be80dd001a039c135827318b2035c16882af1dc60a6c08381010c8a01840719693015606a403996a68353040406e82ff0e1502ae0d780dd05fe02ac1468a5f14521f940ee81a881c70374006817d000601840d686cb003201c407141ad835e0374006801301ce09ac1398c5901ae0b441a68ee30202191403082ff035a125c366948f0e4a539c03889d71b6601cc0de41af8156004c504828d14b906b606e8061001a041c08082ff0daa201c038870a82fb004c24d40cf819e4e6a080c0dd001a039c009810104d62e6c07882d102fa06dc0cad5e5014e079c9cd849b18b20abc14480b1018905f624d903482030de42d8406181ce09cc98d806101ce09cc080951d055504060738061252612f40808ed50a250406073806101ba09cc024811902420de45ed406181ba039c1398049173609ac2d881e726361b4c08085f91dae0aac0ab812100ae41cc030840904fd0406073827301f701245cd81e71b1a0aaa06ec0e70756000c07d85b1020205f40738013032a037432a81ad00720d24abc41ad81ce1514725419581ce2d9c29a96e282fb02ac146817d182206540838a5e832b065406ec0e701b906560be80ab051a004c52e87e5032a06f44ef92a311fa24044a180fb0c8a039c003822f0676266c80c872b28b2029437b8a3d0b9632f44c8419582fa3044055828d0026297407d864500b249d480c9215054a28a20bec0e7075503ee07d80e702fa0eac4fb417d8f7a039c5cd922316ce) (q (ReplayFast.packedGroup 6 0x16cb0d91431a6e568c030800f0da61ef4a2884971e9600ac01980c521ce3dcc1f5804b0ff6282401a80371166047c09f403780520184a1d40338da600a402c84b501e6037c08780368057003c369802900fa016c8a195a300c2015cb0d80012a3600ac4038059096a4b64a1d8da11e0e14fc530402b8da6125c3de8d370052439c3fd943b0069003e014807d00b6450cad180611a6e586c7868001003e435400782a3001a1aa43198059018a012c0158007075a1f244838e8a801f000400f849b21aa00a403e805b2286568c030961b1e1a00cc08f8e4f001e00647d8885308962e9c53a400f805200cc000801f093609cc03e805b2286568c00784b5008302e4136400f8d9a1b2c0148033023e01f402b8da10002007c24d90d500b6450cad180612c363c34062804b034a36fc975800e8067000400f849b21aa00a403e805b2286568c03080571e1a079cb0d8059018a1aac0258299088a1314007811b11b602542ab85190119003e0008c1d174e23140194001805200040208f0d038e02a2000c07300ca000403f86cd0d964c6c007806f001a041c0148bb5093602bc25a923d007a0b440028ce3254e4da40d492d9037e033c5ec8d22815f01bc002806f007a000403f800f093600a45da807300ca1b34365931b00de0034083826b016602bc1688c591dc60d34a4794e72852112485b4073822e01ba032c06f0002003403f931b0d9a1b2c039803d016612d41ef8a8510ca045c671806523d2363a039c06f007a000403f806f001a4c6c36686cb017e0f7c08b8ce300e6363a05fc00100fe003c037800d2636126c1358c59173600a45da86cd0d96041c25b8117298a148428f82d11dc60d2c1a6948f052a539c0cc8195285101fe037803d00fe000401480bf01aa4d8c5c0801123da3c7205fc0bf01ab0e1403780b3000102fe03f806f0052000495f82e70af20064006810704d634f405f885317ed02fe001931b228202fc60780032036044a05fcfa11f221e447d1407f9a6e01bc01e806f0002041c42980e7015e01fc3a39078815f00a4059806080ff02bc000806f06524c6c0738853020e0034938864505fe541c05f807f14e102fe72690011f2101fe07180290c32044ca61962d25e23fec647838c800301bc01e8005055601bc0028001062634dc17f81450da6125c5bd807f08621a042b289ab020e000c569802901e60394542820280ff05143698b7b00fe01bc0028001007a34dc17f8107005203cc13594af017e2e7408580632cdd02feac882311fae01b4112810c80ff01bc0028001022e00f40838e8300fe035405f86d281ab39640a8879513dd02fe037811700fe377472d8001000a0514741803f0d7602fc2768136817f37e40ec85751cbe02fc05e82bb01aa433a03fc10700de34dc0008005028a3a0c0a5807f173a000c233845d003259bc09b84ed1f0504de5bd810701e616ba03fc14500de045c388800500020c4c69b80290d7604dc19b884724de054c233845d00fe1a0400c413780de00144d58001007a0c4c69b8107026e1ef20a5c001020e01bc69b800502c105160378711000a000408b8d37020e00a40a58169164605140578337108e49bc70f8e2d0d761a347344169829601bc08b803f0e22001400083291a6e041c35d85b302d20cdc423926f02a60eec1138bdd0d1a38820b4ce051bfa37e433b845107a619445794161805219520a5c06f1a6e0004002814b022e1c4419b884724de0584083802902d201bc69b8117000200140a58711066e211c9378161236105a6116962d083645520b0c10700521aec0a983bb045a19520a9ca4f13c60d8c34c414b80de00144d58001007a0c4c69b8107026e1ef40a2c06f000a000469b8107005258b459180af054d04de01491db04063f5c98a93a715a50006037803d1e8601bc000803d1a6e0bfc083802902165714037803d000a0aaa085c00302f90006037803d226605d472683130052201c0589645035226ac201931504062cd46fb8001082a448a000c6bb000102be0148a8500c101fe5b2823080df02bc0078801264202bc007806f26360262037c801005201bc03f8661257e04dc39b87690dd2042a057d553015d04068e8802c815f04a40788145005202bc98d8edb013102be0b482c9020200a405741458d5a07349d29206820300a40308015005201843569029000e040407a80f3020e38ac217804905d616bc1b64101820202a20a1ceff2cca46b20a0c141031904be53f858113d900a61928028825701b495d8f9e81930624a2f80c8805300a40b74111a9d63c24308410fa8764ea4b1c40fd82ee0ecc07e8317097a37c41c585330026000c03083c70ce2453c02a40fd989e48fc0238be9057a127a07bc5a7046a001a068c5650afa068a066ce692a3e372a064c3bb1e02116c22b9188812b36fc2a683592735024e3a8800a811b13c4019ce8b14e9002ea7c80f9012249d40df812b25420a9400596711f6e4b74aec8dc7000e28c497f803323a22c74068867f169900ce41386e30199002e0df809101ea07e407c81c3054a04aca7c927501260254019880727aa34dc201808d09be474400581a6811b0264367819702da4c541014033812203e40df80f503f2024c04a80b103860a94a7c92750066176c54193af0b5a4bfc04680f68067024407c81bf01ea07e40498095054a) (ReplayFast.packedGroup 6 0x12e00089ea80930004556404180022aba01cc001144100de00084b8806b000425e4033800200d425d8479001200cc3d6833304d64044344819b010d00d63d6859527d100ce000847b05b6165425d402d805a0004024838b07ba478c08b803d0bda17bc15585a126c24b540dd83df0a3a150c9cd84eb0f9e08441fe815e805b0004459876b0066011401a80db059e30c40068a0904860e2c8f1802d25c500d60198f3701f24f8a019c76b005322cc014402d8bde40e41784029aa6e12b2010c0010715007e4eb800113d60a4c4ef40158002004c338400f86521daa006d0d507c900160108001801e00b40008029002a037c00286bb062634ac3de8e90800b005400680290626152a000d60d28a200540028d37000209b400f800d00524c3c29f819d00c2004c5048acb04ae255c01a8a04805b000400f800d061600340008029069252e422680610026072a00fcd37000209cc1ad826d049a293c036801505fe5794af7836b13c610ac1d1888d10fe2a041a08a40802b0054006800f003e073c0148033018a30f47b98509005a031c025402d8052007c01b800f039e2e04016800d0066031461e80fd149e005424b931507d6143c1838a7e806f003c00f81cf00ce00a428481a6805b005424b800d001e007c0e780290066031461e802d1ee61424036803700ce069c70e4037818e1302019c00f0057002c094401f800e003400f80010615007e00f8015001a0d2401582350052043400080330312050a019c0010052472c3b5866e805700541a4800f001a000401480c907763fe46e7858c803f00340078001019900663b58aed256216bc0a085aa802b003401480151caa214c0624015801e00340008029039e1b4c00a80610899003600f800d0056003c014801500c200642bc92bf1702125c1a4959b0059006600f800d0056003c355802901320d2400c8033092606649ea87bb083900ce31a8039026a055200fc01f000209ca00fc00d001e0d6c01b8041003e1b4ca9b86810065012e24b8100808300ac23c86d2803f0034015800f006e010400f806d06b659140ed8a4f0bfe114a020c03706b600acb22800f0052107400c847923a200ce01596450052076c0194037801a142400780292a6e001c0948515021a1dbc28b850d09da0532019c41d0941003600680ff005600340ed80332c8a0bfc0008005006e0104025804d04e60dac535949514990136015800d0d5650c2025c56500c6582c38f88ca8083000c2b78bc9149e278c1c180d1120900de015801908f2003c00695b900024f940ed80332c8a0bfc654803708da56dc0c483e30ede4c0c574895d1eda379c4708f4e806f01b452784c914f500d65918190806700ac00696450d560004019849708f2076c002943104e609b401a85af01f20b14a624035801e00048e880031d1615ba019c6d3001b00cc1a4800f000209cc01a8383001900d6000827305860132006c0010c620104014802b006a2ed421c824f000209cc161802b001a00cc25a8349006a126c000827300962e9c1158036809711f40b2854d023a2e9a020c00100660d24366802b001a1aaca47826d012e17a44838555000214645a6803786aa29d201ac02b0d5600042f18287146900ce01580331002486a019c02b001e1aac019932d0072013a019c001005600640198273005210745da8005001e1aac161849b001a4da4038849303c2531460c85210a3e09c42d58f510a561eaa019c97b00570004b1f401f800203dc772400f803e001c69b802b003e0164062809f038e003c02280291e1a13cc0198a590946006401a8037000214fc965826c806f000429f94cf002a50ea01ac4a30d560004014806102ae02b41368269049a4c7c1118015251100ce00f809f09e6071c02c80e3005603143558029000200cc3fb84a3006a0c1c2e6803700c202b4134802913ae282c0bd89f4806f071c01985ff06b6404201ac059006a0dac808403581c6128c4f6812f149202b42b98ab08067007c04f805900520bcc502402b803e027c02c81c7001e010c014806d006a00ac07e8a4f006e17fc019403786b60f0c6ac4035838e278c00f8059001e010c7a080351a6e293a01ac06d14f6335c2ff403398120c1c5a1402b805234dc589401f838e003c022804300523c348a18d37003e0314355802b006a00dca6784870066368420e8041001a2f4c02584451b7e051c2ab851b0e8e0b145e78a74809717d42f684370d120b1415d856d029101060388a75179606e428f8ba70a561eca01bc0291e1a071c0078043008a007c0158035065200cc20e8037093600345d3807114e900de0198497038e003c022801f018a00ac03686ab1a6e0bfc5e98055038100d6194801f018a00cc24b8491006e00d469b802b149e0bfc0368d52806b007c0628033092e1244014841d1a6e00ac52781c700da038c17f806b006900de00f8029083a34dc0158a4f00da071c07182ff00d607c401acc0917922db432887f1046e07741898b7e806700ac00f8a7b1a6e00ac1288a4e8057007c06281c7001e01140008029005614fc3cf80608057071c0078045000227340e3800f008a00ac34481190242000404a835480570004136401f803e00a44bd8807038e003c02280111e1a000407993150d5256b403080ed021e394200fc97b0002007c24d8273043a0102007c02900fa)))) (q (q (ReplayFast.packedGroup 6 0x6c053863f018e28942c189d8818f006c053863f0072031c254804d0096034451289d9143a567c17f81470f0e0dac12e85fb18264f7c10b824b055e0d12068c01b036a00e406384a91abe23fc49b883711fa239c053863f06d6038450c8a2513b2034427c8d6e81c3013402583270e325022068ca251a762762053c01b014e0342063c10f00372854070804d00960c9c00d8a1f01e2200c1db84ed25b2031c049821b03ae16b491c81bf002204f4203835081e303c401c869301e60e0489a40f3809a012c1ce848281e300e450984a501e202c44ec40f18d2606c42af40e18202286200dc3b700362dba053c383014d03761b5826b039a09ca068ca2501a200e40519539141e1dcc4bb81391429034602780c5809a16e402540a3865e028a053ca2f009d028e026804b063e2fa402680dd0095013e511804f144a013402583af142200244ec80390fda013402595ef0706026c1358b9b014e283c0d68a0d0e5a0c0c0628a190146192c50940c5809a012c38f96a1064a12c2053c35d026210b467b85651ac22862027c0a7009e2852053c1b3036a27641bc8a10809f00e425387071212225c05389d9180a2844062804f2501029e026804b00721c1c47f89370d2615fc1c0867d142221d450780c5036e03c411c818702460b2c0538de0818b0134192804a809f013402580650b061e2c0628573120203b44a1836b04e606b403f80d10e5a10d475e804f0c96000a068c6f72812034206ec31f189e0ddc5cd925f202215ec079824a809b08340264057800a1ef2026c061142a00e401080330a4a2892025c04d161600cc58680d500c2012a026c5c300c20082025c5251611010602580570082220402640c3818652e486a964a819f1a4c53840c38c3e435404380ce815f00cc5058891128606c408393b710e2280407089ff063a280a035c0e7086600d487084331c6e1072013c027002601aa051cd4525dd01ae0358020804f02bc02c89f714ba009c07383812af605c43de4027809a01ac52c8a4d095227dc07189df072e240447e88ff1206250c4738837126e24bc05183c1145228443168a3d0262009c1c180dd1f1e1bdcb0581050aca030c52b4105809a296452684a90b32293c01a8a5307920e9206ec39711fa21fc39287c12a920a6c2e38342804f28f44ef804d0fe625bc52f8fdf0e8e009a061c313275627dc1c1836f147a19cc21086b1042a1f140fd81fd27ea53c42fc953680d727dc019804d022201ac0588125149a193c52f8a5313be1624082805914ba1bf40848a55130e251c4a088e3111624dc06181af14ae28f437e91b3172a232c06e41098dfa06fc08492512365041602680330222297c0928a5300d6200cade815d020a0444526965314520574009806b0b3a58e495f9006820b06fc5278093006e1a4c9d993690d6e0412092c11100d63a8c01989f7149a297c026864f00b2509c52741118066297c527804d0d26044400990ba8223049409780b1015e016452783c7022104d601b81e8825f27dc097880302ba594c0028135023e4ac487b81de826b594c40181bf13ee0ca40ae92b103be082c71c412f93ee0034057805922a5049e2528a4c824b01640578e80823b554423841078e8a0472061c72b0315009e3b98027038a33c451392830e521c9c42f402790fe1fcc0e28773067e33c40138361144e1a4495786df0b49028e39683050c9a1d4a04bcff118b64552019c0930066041c1c192dd1506025c01985d10ffa4d34168911928da09cc67180c305d225b204bca8325ba16542e883e90ffa4d340518a75012e0dec187836905a21ec4a3693111852338c444830a812f028c1f487fd269a0e0c16887b1024a025caf7951319c64c42092c3e925ba165405183830fa21ff453a95ef15863642051d2dd0b2a0fa405140338066109a051cd6b12d60e0c1684033a5ba2a0c01985d1006e028c18d8879024d0266a6a89e301323b2208ec65101fd044e969851c820f020caf7410589961f1a048c2670cc501d664b913880370ca45388113003606fcb3895bd1006594c0588c3b020e079408e8091024e082c08288bd0c0a01d419c876b1b7a08a427080370f0616b2048c1bf0036024408ec12901ea07e200dc01302ba006c0118f0d020e4c32089c02b037e044c048813c822706fc1968112820f59c42598109020d044e43780232ca629c408982b5023a0d6c00582ca823b06fc01181170152297c0df8023022e044cb3885652b7a125c40180b1144a01044f78a4b0d464d4436488950c8a222c4638c1525622b5c3b694bd1b7a2ecc54e8a9304c20bdc8f8868b151210dc552411782ba00940924113852e0972008c011003601e40fc410f8b86000c010410ba66e00da083cefd08d22b52080cea3000a138a07fc66d01a90006000829e81fb000453640f78002064a079c001055903b6000897e81cb000428340df8002058a06ac001140d0346000906c819f0004b1240cd800219aa064c00103fd031e0008290818b00042cd408b8002022a05fc0010c2502e60008c068167000441340af80021d0a056c001131902a60008e6a813f00046f8409980022d1204bc0010a710256000843a811b00040c140878002593a03fc001146d01ce0008a3280df0004abb40658002470a031c0011d290166000867080af0004523404f80022da2026c00114b5) (q (ReplayFast.packedGroup 6 0xc4192801d001a09040618001002e003cb3a8bf080170034036800a8063000400e80c3001a005c01994e52d9611d200bc06d00020112005d24b1c3d0006192800d00ae002c12082c9002e03bc000400b80160c9400c800d059a000413383f70481000601c800b000227340258036801700e4000800b001a5394019400180160c94106800d0496030c04b8031064a003412580c30482002c00c94df00020fdc13382cc80630834192800d0496030c005809700a60c94006824b0186002c85d824100ce0724018820d03a2212c4148d2f08623c0c04e918480a70834192800d0496030c00594e500a5002e19280570016016c0068241008f011c077405b84e6002e00583830072016c106807680b7033c0bc400b80720c9400c800d00b6099c12083f71e3a042c01c800d064a016c120801904ce0fdc78e84972b36015c04d838307020ddc1ad80db015202fc0ac800b00dd016e1b58039064a0034120826d00b607cc141852706bd016e00c800d29c250b40ad4001801a4fe400094e480af0c9401640018032345491f800d08fe0002025c479061501160068e26803300640258045001a03ea025c04504e500e6061801d801a54fa00cc039008a015c00c8087003900e602280570032007415d82b9041a00343de807524f2014200ec20d001a54dc3dd863700b62e6c139826b003a2214066401da4be0b4a00cc039010e006401c8057008a00349d2812901ea032c160805905f651847bc937318a1006602f82bb24e2015c01c823b06220c9c15c8a85293635ac02b940304ea003405982b5003a33b400c804b191d017e01c8057008a003412081f500be1ba430e8c6327e9017e02282d3008a015c006824103e602aa01cc04500be035401c82b906260c8415d8075019230b4a4d851f0a5100e602f8057008a003409483ab2af60b04013876b011200a400f835d0072195202fc057150a003412582b90576015c711949b1ad6147c3888337109224b43118245008a09ac04286db14ea00ccae287df24624fe202bc05705760ae402f8061010e01d6727800d2c7200346478f8300ea3cbc0b9908a80bf0c9402bc057008a016e0068300805300340144057805a01140b380aa808b0af4022404b806e3c72019c00301fa008485d8033019d011615b802c8087041c046402f8446001a016c00d0251003e06989bc801b0034a7c800e80473994255400f801a3b5c0498021006a57bc1dc84cc801b003c1928321001a0ca408c812106260bfc00280e70046125c0168fe52176074c31780991086211c13689f907aa48049378ec501fe320484e402d804e28240018061003e03fc54281b113e627d4396835d1b6657740578a0480470014007831306520c9400680e71e1a18bc808836b13f203fc1708043280631ac045846e8033577c15094fa801f003c0228019037e51e4a8d85ef256d003e00c8005001a0ecc058923900463c34b43800f009600b4017803704e60dac0078a09228648e401989f9020e010ca01923500b6082429185eb116211dc27685931dca04aa021c061008627ea016c05d229e101c2fa8c7e801f06fc05895bd2ce236f460a800f09c200b2011c019247202c41d9800500f2090c0c0804b00aa015c651802280af13540ea92ff026a03044174023a47206041218079037e00bc01b805f0046040c02b80b70b7a48d202fc07901820d14047826c80ab06fc61d8117071d012e1cc8018805f0154001802f214a012c52740579c1a09b2021c26d29c23b0a017c0032692000c07e90a507da049a016c03715ae200c01985ad25621db41238783176500660028019008a51e4a8d85ef05a60b3c68f836b06ee0e0c0178ce32d0e00b4a8682b4805f003400c94790c0e074c424892d008a546c169838306ee0dac68f82cf27c613b4003809f006a0014010826d2332017c02182432a1a461ca4d858f1ec6133c7ae4019813e00d40028021000601b40178055048601ec03c812d2cd6404402b826703aa31c403e9691089e00640bf405786d6451c00183c9000a00bc388800d04da0f9c048858f230d00b601682d306d6015a03ed3371326164202fc0e301aa10740de801f13ea17cc05c405780de02a405f841301d9013e12c8243068a0acc042404d81c601bc05480bf0ae603b2025c3a1000d010e169806f1a3e0dac1c19539017e03b42f980a8801b0034026824d180a012c0108041841a009c11182932bca09cc1b595ef0081003602b805b041a01f4021804f1c2a015c02d820d00fa010c02792391a2a012c06f81bf009a3014006946f041a08242fb85eb0ffe00cc02f825718820b3c39184ed0146088caf48bac814750ec97f8006809f0134126820d180a009c025804f00c20a4c12b82ff2bde5794020404f8096013408c811f0242003412996212cfd0136136804b841a00142774039a48a27d200dc01b0146284200dc0390036013c50f4039806602c44ec8a25014e012c0df80f91b4e00e40d883631426283432595fe8097286406286fd0072012c5098b4f129202c444b80ea80970c0c50682ff1432031437e839b0162012c05f8003073a01344a08937035e07bc5078e3b1439013601c864b037e286406286fd0fea261c3a58a1b0e4a48e491f92c1058244da025c9d92502223c49b804d009606bc50782a903ee102a062c0331449029e511801b818a) (ReplayFast.packedGroup 5 0xdac1fb923f197603a488e400580020b0c120805d004500061928129000a54fc1928001002e000c003965d001a003c20b8014800f000400b8003000e517c01e8181247200d2003c0010dee005c0088c4f000e1884a4480bb04e65794136870f18620dac1268029005e00fc022805b23b200640a7800a800f090c00b8003007a59d409d4001864a15ec00b8011000e0b4c167804b06d600bc01d949b000228c408980131eea0122009c0350b9e48e467d804100c1004600980110006005a008c327004200e4008865f0cca014c01b8241004e006c07a80e9004a447200dc0210022199402980372c95004601088630486092c00d805f003e00441f0805118ee01941e7804f003a0bf2010c02101860014950802b005a01ac01a40238236045401183ce804303741db8243002204b41978020806f08f401b84b70b460362010c0630042015c0264011837e004402a406b837e49d463c40138026005a00dc11d0035019603e801a809b09d4026404f809e006a012c0250035000600093ac80c303dc00d405f850a006a02dc27501d9015e13a80e480a70cc400d40518a4e006a025c0011891011e172801a808b09d405f4041a46a006a01fc275015100f600092888077543400d4039ac8e006a01bd403003500ce13a807e806309d4039402f84ea0192016c001298d00ae0009484805326d400d402783e6006a00fc1f50035007612d801a8033000478b401780023e6a00ac0011f91003e0008fee801b00047f0400b9d5e0006000800b001e003400a802b0041003e00796e5001600b2007c00b00020064166800f00da00bc1c1837701aa16343498080801f002c3b5802880170bfc00c87510016005c00e81e305a1002e000800f00c22a143a882ff001a0c4c19089f5003e0b14b10826b0106093458a800b016201aa00fc001004e01b40868013003231bc168801f070602840d880ad02650076007875100da00640068225044e16cc1bf8e350776185401d80bd24aa212c418801704e609ac168801d00a252bc06b401d85561c846bd4017801e00f41bb826d049a0102007c017003200343a8800f016a0b42007c751002e00f41c182c506d60e04136801d0186003c7618ec129aa30bc60e85d10d3a0f5200ec00d1da9005e00090bb00321d4400b827305a2020c0564017800242ec1c180ac801f01c462b90868017009c05c801f110227d2000c325001a090400780190002011c1654001864a003412580c30482003c00080190702099c1fb800b0cf636e400b400b864a003412580c3048218dc000820d00320b3c01f82a303a21d743ab822910962eac4518db9001a01b4acd800a801f))) (q (ReplayFast.packedGroup 2 0x3b5c1394005800e001400b80030016004406180950055002e00094f90079001e0008005000e030c00b80030056045408f801106b60af41c0836b06ee0bd4005804700d20f3a005c05b005e00fc02280330ee61f9439680a5129e433407c8030800f00041618242800b00143208d1500ce000407a82bd0586) (q (ReplayFast.packedGroup 1 0x400b8003180a010a000c0050012000407a95ef0706127a002c00b0186005c0018005000203d4003802b04e62e6c1ba849e801754fc003c0050002) (ReplayFast.packedGroup 0 0x30022000402c800e8007)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37147 : (runProg 6 (evenMask 217) (s37147,get4 s37147 0) p37147).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1.H1 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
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
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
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
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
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
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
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
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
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
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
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
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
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
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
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
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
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
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4511 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6606 := (m.poolC false [36, 40] [30] 1 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [18, 40, 43] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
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
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h8 h44 h72 h76 h82 h86 h88 h90 h100 h102 h108 h118
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u26 := (R u90 Z1288 90)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s37147 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u127 Z3295 127),(R Z7309 u88 88),(R u1 Z3 1)⟩,⟨Z963,(R (R Z4778 u8 8) u72 72),Z963,Z963⟩,⟨(R Z1812 u100 100),(R Z5806 u102 102),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2537 113),(R (R (R Z6759 u44 44) u82 82) u108 108),(R u113 Z2537 113),(R u113 Z2537 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3591,(R Z7523 u88 88),(R u1 Z200 1)⟩,⟨Z1167,(R (R (R Z4875 u8 8) u72 72) u102 102),Z1167,Z1167⟩,⟨Z2010,Z6066,Z2010,Z2010⟩,⟨(R u113 Z2738 113),(R (R Z6875 u44 44) u108 108),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u15 Z531 15),Z3760,(R Z7665 u118 118),(R u15 Z531 15)⟩,⟨Z1399,Z5183,Z1399,Z1399⟩,⟨Z2156,(R Z6350 u88 88),Z2156,Z2156⟩,⟨(R Z2989 u26 26),(R (R Z7028 u44 44) u108 108),(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨Z721,(R (R Z4040 u8 8) u72 72),(R (R Z7808 u44 44) u108 108),Z721⟩,⟨(R u90 (R u86 Z1543 86) 90),(R Z5623 u102 102),(R u90 (R u86 Z1543 86) 90),(R u90 (R u86 Z1543 86) 90)⟩,⟨Z2363,(R (R Z6611 u44 44) u108 108),Z2363,Z2363⟩,⟨(R u127 Z3163 127),(R (R (R Z7183 u44 44) u82 82) u108 108),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3357,Z7359,(R u65 Z27 65)⟩,⟨Z980,(R (R Z4810 u8 8) u72 72),Z980,Z980⟩,⟨Z1871,Z5846,Z1871,Z1871⟩,⟨(R u113 Z2575 113),(R Z6798 u88 88),(R u113 Z2575 113),(R u113 Z2575 113)⟩⟩,⟨⟨(R Z272 u22 22),Z3637,(R Z7545 u88 88),(R Z272 u22 22)⟩,⟨(R Z1256 u26 26),(R (R Z4895 u8 8) u72 72),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2036,Z6134,Z2036,Z2036⟩,⟨(R u63 Z2811 63),Z6897,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u76 Z608 76),Z3810,Z7698,(R u76 Z608 76)⟩,⟨(R u90 (R u76 Z1432 76) 90),Z5256,(R u90 (R u76 Z1432 76) 90),(R u90 (R u76 Z1432 76) 90)⟩,⟨(R Z2188 u108 108),Z6410,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u90 Z3011 90),(R Z7054 u88 88),(R u90 Z3011 90),(R u90 Z3011 90)⟩⟩,⟨⟨(R u79 Z748 79),Z4538,(R Z7832 u118 118),(R u79 Z748 79)⟩,⟨Z1624,(R Z5714 u100 100),Z1624,Z1624⟩,⟨Z2387,Z6670,Z2387,Z2387⟩,⟨Z3203,(R (R (R Z7213 u82 82) u88 88) u118 118),Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3467,(R Z7403 u88 88),(R u65 Z62 65)⟩,⟨(R (R Z1017 u82 82) u88 88),(R (R (R Z4840 u8 8) u72 72) u102 102),(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨(R Z1919 u102 102),Z5883,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u113 Z2636 113),(R (R Z6824 u44 44) u108 108),(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u1 Z421 1),Z3682,(R (R Z7562 u88 88) u118 118),(R u1 Z421 1)⟩,⟨(R u90 Z1324 90),Z5070,(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2084,(R (R Z6178 u82 82) u88 88),Z2084,Z2084⟩,⟨Z2875,(R Z6951 u88 88),Z2875,Z2875⟩⟩,⟨⟨(R u79 Z657 79),Z3859,Z7741,(R u79 Z657 79)⟩,⟨Z1471,(R Z5280 u102 102),Z1471,Z1471⟩,⟨Z2316,(R Z6486 u118 118),Z2316,Z2316⟩,⟨(R u127 Z3063 127),(R (R Z7113 u44 44) u108 108),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z794 79),Z4628,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5753 u100 100) u102 102),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6714 u82 82),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3237 63),(R (R Z7246 u82 82) u118 118),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3536,(R Z7495 u88 88),(R u65 Z127 65)⟩,⟨(R u86 Z1059 86),(R (R (R (R Z4859 u8 8) u72 72) u100 100) u102 102),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨Z1938,Z6007,Z1938,Z1938⟩,⟨Z2684,(R (R Z6851 u44 44) u108 108),Z2684,Z2684⟩⟩,⟨⟨(R (R Z483 u12 12) u26 26),Z3719,Z7636,(R (R Z483 u12 12) u26 26)⟩,⟨Z1364,(R Z5151 u100 100),Z1364,Z1364⟩,⟨Z2128,(R (R Z6227 u82 82) u118 118),Z2128,Z2128⟩,⟨(R u49 Z2932 49),(R (R Z6996 u44 44) u108 108),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z705,Z3885,(R Z7768 u118 118),Z705⟩,⟨Z1510,Z5436,Z1510,Z1510⟩,⟨Z2345,Z6559,Z2345,Z2345⟩,⟨Z3112,Z7154,Z3112,Z3112⟩⟩,⟨⟨Z926,(R (R (R Z4758 u8 8) u72 72) u100 100),Z926,Z926⟩,⟨(R Z1762 u100 100),(R Z5774 u100 100),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u49 Z2511 49),Z6740,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3263 127),(R (R (R Z7273 u44 44) u82 82) u108 108),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R u127 Z3299 127),(R Z7316 u88 88),(R u1 Z8 1)⟩,⟨Z967,(R (R Z4782 u8 8) u72 72),Z967,Z967⟩,⟨Z1817,(R Z5812 u102 102),Z1817,Z1817⟩,⟨(R u49 Z2542 49),(R Z6763 u82 82),(R u49 Z2542 49),(R u49 Z2542 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3602,(R Z7527 u88 88),(R u65 Z225 65)⟩,⟨(R Z1179 u88 88),(R (R Z4882 u8 8) u72 72),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2019,(R (R Z6083 u44 44) u108 108),Z2019,Z2019⟩,⟨(R u113 Z2745 113),(R Z6879 u118 118),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z3764,(R (R Z7673 u44 44) u108 108),(R u79 (R u76 Z545 76) 79)⟩,⟨(R (R Z1415 u12 12) u26 26),(R Z5213 u102 102),(R (R Z1415 u12 12) u26 26),(R (R Z1415 u12 12) u26 26)⟩,⟨Z2169,(R Z6370 u88 88),Z2169,Z2169⟩,⟨(R u90 Z2995 90),(R Z7032 u118 118),(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R u15 Z730 15),Z4142,(R Z7815 u118 118),(R u15 Z730 15)⟩,⟨Z1553,Z5639,Z1553,Z1553⟩,⟨Z2367,(R Z6622 u118 118),Z2367,Z2367⟩,⟨Z3175,(R (R Z7188 u82 82) u88 88),Z3175,Z3175⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3378,Z7376,(R u65 Z34 65)⟩,⟨Z984,(R (R Z4827 u8 8) u72 72),Z984,Z984⟩,⟨Z1880,Z5853,Z1880,Z1880⟩,⟨(R u49 Z2598 49),(R Z6802 u88 88),(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),Z3644,(R Z7549 u88 88),(R (R Z295 u72 72) u102 102)⟩,⟨(R u90 Z1262 90),(R (R Z4899 u8 8) u72 72),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2047,Z6146,Z2047,Z2047⟩,⟨(R u127 Z2837 127),(R Z6907 u82 82),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R (R u76 Z615 76) u108 108),Z3816,(R Z7710 u118 118),(R (R u76 Z615 76) u108 108)⟩,⟨(R u90 (R u76 Z1436 76) 90),Z5261,(R u90 (R u76 Z1436 76) 90),(R u90 (R u76 Z1436 76) 90)⟩,⟨(R Z2214 u44 44),(R (R Z6431 u44 44) u108 108),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u63 Z3023 63),(R (R Z7063 u44 44) u108 108),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u79 Z752 79),(R Z4576 u100 100),(R (R Z7836 u44 44) u108 108),(R u79 Z752 79)⟩,⟨Z1631,(R Z5720 u102 102),Z1631,Z1631⟩,⟨(R Z2396 u102 102),(R (R Z6679 u44 44) u108 108),(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3215,(R (R (R Z7222 u44 44) u82 82) u108 108),Z3215,Z3215⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3493,(R Z7410 u88 88),(R u65 Z68 65)⟩,⟨(R Z1021 u88 88),(R (R Z4847 u8 8) u72 72),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z1925,Z5954,Z1925,Z1925⟩,⟨Z2655,Z6830,Z2655,Z2655⟩⟩,⟨⟨(R u65 Z437 65),Z3689,(R (R Z7566 u88 88) u118 118),(R u65 Z437 65)⟩,⟨(R u90 Z1333 90),Z5095,(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨Z2093,(R Z6198 u82 82),Z2093,Z2093⟩,⟨Z2884,(R Z6956 u88 88),Z2884,Z2884⟩⟩,⟨⟨Z669,Z3864,Z7750,Z669⟩,⟨Z1482,(R Z5284 u102 102),Z1482,Z1482⟩,⟨Z2326,Z6510,Z2326,Z2326⟩,⟨Z3086,(R (R Z7132 u44 44) u108 108),Z3086,Z3086⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4660,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1723,(R (R Z5757 u100 100) u102 102),Z1723,Z1723⟩,⟨(R Z2477 u44 44),Z6724,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u63 Z3247 63),(R (R (R Z7252 u44 44) u82 82) u108 108),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨Z139,Z3553,(R Z7501 u88 88),Z139⟩,⟨(R (R u86 (R Z1123 u82 82) 86) u88 88),(R (R (R Z4863 u8 8) u72 72) u100 100),(R (R u86 (R Z1123 u82 82) 86) u88 88),(R (R u86 (R Z1123 u82 82) 86) u88 88)⟩,⟨Z1942,Z6015,Z1942,Z1942⟩,⟨(R Z2694 u100 100),(R (R Z6858 u44 44) u108 108),(R Z2694 u100 100),(R Z2694 u100 100)⟩⟩,⟨⟨(R u90 (R u76 Z488 76) 90),Z3735,Z7645,(R u90 (R u76 Z488 76) 90)⟩,⟨Z1370,(R Z5156 u100 100),Z1370,Z1370⟩,⟨Z2134,(R (R Z6275 u44 44) u108 108),Z2134,Z2134⟩,⟨(R u113 Z2947 113),Z7000,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z709,(R (R Z3998 u8 8) u72 72),Z7781,Z709⟩,⟨Z1530,Z5461,Z1530,Z1530⟩,⟨Z2351,Z6570,Z2351,Z2351⟩,⟨(R Z3120 u108 108),(R (R Z7158 u44 44) u108 108),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨Z938,(R (R Z4764 u8 8) u72 72),Z938,Z938⟩,⟨Z1771,(R Z5783 u100 100),Z1771,Z1771⟩,⟨(R u49 Z2524 49),Z6744,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3267 63),(R Z7277 u82 82),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3318,Z7333,(R u65 Z19 65)⟩,⟨Z972,(R (R Z4802 u8 8) u72 72),Z972,Z972⟩,⟨Z1824,Z5817,Z1824,Z1824⟩,⟨(R u49 Z2546 49),(R (R Z6774 u44 44) u108 108),(R u49 Z2546 49),(R u49 Z2546 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3616,(R (R (R Z7534 u44 44) u88 88) u108 108),(R u65 Z233 65)⟩,⟨Z1191,(R (R Z4887 u8 8) u72 72),Z1191,Z1191⟩,⟨Z2027,(R Z6102 u82 82),Z2027,Z2027⟩,⟨Z2764,(R Z6884 u82 82),Z2764,Z2764⟩⟩,⟨⟨(R u79 Z556 79),Z3773,(R (R Z7681 u44 44) u108 108),(R u79 Z556 79)⟩,⟨(R u90 Z1422 90),(R Z5237 u100 100),(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨Z2179,(R (R (R Z6382 u44 44) u88 88) u108 108),Z2179,Z2179⟩,⟨Z3002,(R (R Z7039 u82 82) u88 88),Z3002,Z3002⟩⟩,⟨⟨(R u15 Z737 15),(R Z4216 u100 100),Z7822,(R u15 Z737 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5670 u100 100),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2371,(R (R Z6654 u44 44) u108 108),Z2371,Z2371⟩,⟨Z3195,(R (R Z7204 u82 82) u88 88),Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3418,Z7387,(R u1 Z38 1)⟩,⟨Z988,(R (R Z4831 u8 8) u72 72),Z988,Z988⟩,⟨Z1894,Z5858,Z1894,Z1894⟩,⟨(R u113 Z2621 113),Z6811,(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨(R u79 Z341 79),Z3656,(R Z7553 u88 88),(R u79 Z341 79)⟩,⟨(R u90 Z1268 90),(R (R Z4903 u8 8) u72 72),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R Z2054 u8 8),Z6154,(R Z2054 u8 8),(R Z2054 u8 8)⟩,⟨(R u127 Z2847 127),(R Z6913 u82 82),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u15 Z621 15),Z3830,(R (R Z7723 u44 44) u108 108),(R u15 Z621 15)⟩,⟨(R u76 Z1440 76),Z5267,(R u76 Z1440 76),(R u76 Z1440 76)⟩,⟨Z2235,Z6454,Z2235,Z2235⟩,⟨(R u127 Z3045 127),(R Z7087 u88 88),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u15 Z761 15),(R Z4604 u102 102),(R (R (R Z7846 u44 44) u108 108) u118 118),(R u15 Z761 15)⟩,⟨(R Z1656 u88 88),Z5726,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨Z2401,(R (R Z6687 u44 44) u108 108),Z2401,Z2401⟩,⟨(R Z3225 u118 118),(R Z7231 u82 82),(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3500,(R (R Z7469 u44 44) u108 108),(R u1 Z91 1)⟩,⟨(R Z1045 u22 22),(R (R Z4851 u8 8) u72 72),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z1930,Z5970,Z1930,Z1930⟩,⟨Z2667,Z6840,Z2667,Z2667⟩⟩,⟨⟨(R u65 Z447 65),Z3696,(R (R Z7592 u44 44) u108 108),(R u65 Z447 65)⟩,⟨(R u90 (R Z1339 u82 82) 90),Z5127,(R u90 (R Z1339 u82 82) 90),(R u90 (R Z1339 u82 82) 90)⟩,⟨Z2108,(R Z6211 u82 82),Z2108,Z2108⟩,⟨(R (R Z2907 u88 88) u118 118),(R (R Z6977 u44 44) u108 108),(R (R Z2907 u88 88) u118 118),(R (R Z2907 u88 88) u118 118)⟩⟩,⟨⟨Z690,Z3874,(R (R Z7759 u44 44) u108 108),Z690⟩,⟨Z1494,Z5297,Z1494,Z1494⟩,⟨Z2330,Z6530,Z2330,Z2330⟩,⟨(R Z3095 u44 44),(R Z7143 u118 118),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R (R Z885 u22 22) u26 26),Z4710,(R (R Z885 u22 22) u26 26),(R (R Z885 u22 22) u26 26)⟩,⟨Z1733,(R Z5761 u100 100),Z1733,Z1733⟩,⟨Z2495,(R Z6729 u118 118),Z2495,Z2495⟩,⟨(R u127 Z3252 127),(R Z7256 u82 82),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3560,(R (R (R Z7507 u44 44) u88 88) u108 108),(R Z164 u8 8)⟩,⟨(R (R u86 (R Z1127 u82 82) 86) u118 118),(R (R (R Z4867 u8 8) u72 72) u100 100),(R (R u86 (R Z1127 u82 82) 86) u118 118),(R (R u86 (R Z1127 u82 82) 86) u118 118)⟩,⟨Z1977,Z6026,Z1977,Z1977⟩,⟨(R Z2698 u100 100),(R (R Z6864 u44 44) u108 108),(R Z2698 u100 100),(R Z2698 u100 100)⟩⟩,⟨⟨(R u90 (R u76 Z497 76) 90),Z3743,(R Z7650 u118 118),(R u90 (R u76 Z497 76) 90)⟩,⟨Z1381,(R Z5161 u102 102),Z1381,Z1381⟩,⟨Z2142,Z6314,Z2142,Z2142⟩,⟨(R u113 Z2956 113),Z7012,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z713,(R (R Z4008 u8 8) u72 72),(R (R (R Z7789 u44 44) u108 108) u118 118),Z713⟩,⟨(R u86 Z1534 86),(R Z5588 u100 100),(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨Z2355,(R (R Z6583 u44 44) u108 108),Z2355,Z2355⟩,⟨(R u63 Z3127 63),(R (R Z7166 u44 44) u108 108),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z948,(R (R Z4769 u8 8) u72 72),Z948,Z948⟩,⟨Z1786,(R Z5788 u100 100),Z1786,Z1786⟩,⟨(R u113 Z2528 113),(R Z6748 u82 82),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3271 63),(R (R (R (R Z7285 u44 44) u82 82) u108 108) u118 118),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3325,(R (R Z7348 u44 44) u108 108),(R u65 Z23 65)⟩,⟨Z976,(R (R Z4806 u8 8) u72 72),Z976,Z976⟩,⟨Z1831,Z5828,Z1831,Z1831⟩,⟨(R u49 Z2550 49),(R (R Z6788 u44 44) u108 108),(R u49 Z2550 49),(R u49 Z2550 49)⟩⟩,⟨⟨Z244,Z3620,(R (R (R Z7541 u44 44) u88 88) u108 108),Z244⟩,⟨(R (R Z1208 u8 8) u22 22),(R (R Z4891 u8 8) u72 72),(R (R Z1208 u8 8) u22 22),(R (R Z1208 u8 8) u22 22)⟩,⟨Z2031,(R Z6115 u88 88),Z2031,Z2031⟩,⟨(R Z2777 u22 22),Z6892,(R Z2777 u22 22),(R Z2777 u22 22)⟩⟩,⟨⟨(R u76 Z599 76),Z3795,Z7689,(R u76 Z599 76)⟩,⟨(R u76 Z1428 76),Z5246,(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨(R Z2183 u108 108),(R (R Z6394 u88 88) u118 118),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u90 Z3007 90),(R Z7049 u82 82),(R u90 Z3007 90),(R u90 Z3007 90)⟩⟩,⟨⟨(R u79 Z744 79),Z4448,(R (R Z7826 u44 44) u108 108),(R u79 Z744 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5698,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2380,Z6662,Z2380,Z2380⟩,⟨Z3199,(R (R Z7208 u82 82) u88 88),Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3456,(R (R Z7391 u44 44) u108 108),(R u1 Z42 1)⟩,⟨Z1004,(R (R Z4836 u8 8) u72 72),Z1004,Z1004⟩,⟨Z1912,Z5865,Z1912,Z1912⟩,⟨(R u113 Z2632 113),Z6819,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R Z349 u72 72),Z3668,(R (R (R Z7558 u44 44) u88 88) u108 108),(R Z349 u72 72)⟩,⟨(R u90 Z1317 90),(R Z5063 u100 100),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R (R (R Z2079 u72 72) u100 100) u102 102),(R Z6163 u118 118),(R (R (R Z2079 u72 72) u100 100) u102 102),(R (R (R Z2079 u72 72) u100 100) u102 102)⟩,⟨Z2855,Z6925,Z2855,Z2855⟩⟩,⟨⟨(R u79 Z646 79),Z3848,Z7733,(R u79 Z646 79)⟩,⟨Z1465,(R Z5274 u100 100),Z1465,Z1465⟩,⟨(R Z2240 u108 108),(R (R Z6475 u44 44) u108 108),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u127 Z3056 127),(R Z7091 u88 88),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z787 79),(R Z4611 u102 102),Z7850,(R u79 Z787 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5743,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6702 u118 118),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R Z3229 u118 118),(R Z7238 u82 82),(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3519,(R (R Z7480 u44 44) u108 108),(R u65 Z116 65)⟩,⟨(R u86 Z1052 86),(R (R Z4855 u8 8) u72 72),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z1934,Z5994,Z1934,Z1934⟩,⟨Z2673,Z6844,Z2673,Z2673⟩⟩,⟨⟨Z455,Z3703,(R (R Z7618 u44 44) u108 108),Z455⟩,⟨Z1345,(R Z5138 u100 100),Z1345,Z1345⟩,⟨Z2113,(R Z6219 u82 82),Z2113,Z2113⟩,⟨(R (R Z2911 u88 88) u118 118),(R (R Z6987 u44 44) u108 108),(R (R Z2911 u88 88) u118 118),(R (R Z2911 u88 88) u118 118)⟩⟩,⟨⟨Z697,Z3881,Z7763,Z697⟩,⟨Z1499,Z5308,Z1499,Z1499⟩,⟨Z2341,(R (R Z6550 u44 44) u108 108),Z2341,Z2341⟩,⟨Z3101,(R Z7150 u118 118),Z3101,Z3101⟩⟩,⟨⟨(R (R Z889 u22 22) u26 26),(R (R Z4753 u8 8) u72 72),(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨Z1758,(R Z5767 u100 100),Z1758,Z1758⟩,⟨(R Z2503 u108 108),Z6736,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨(R u127 Z3257 127),(R Z7265 u82 82),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u76 Z175 76),Z3578,(R (R (R Z7517 u44 44) u88 88) u108 108),(R u76 Z175 76)⟩,⟨Z1133,(R (R (R Z4871 u8 8) u72 72) u102 102),Z1133,Z1133⟩,⟨Z2004,(R Z6046 u88 88),Z2004,Z2004⟩,⟨(R u49 Z2707 49),Z6868,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u90 (R u76 Z501 76) 90),Z3749,(R Z7658 u118 118),(R u90 (R u76 Z501 76) 90)⟩,⟨Z1390,Z5173,Z1390,Z1390⟩,⟨Z2146,(R (R Z6331 u44 44) u108 108),Z2146,Z2146⟩,⟨Z2968,(R Z7020 u118 118),Z2968,Z2968⟩⟩,⟨⟨Z717,(R (R Z4028 u8 8) u72 72),Z7799,Z717⟩,⟨(R u90 Z1538 90),(R Z5613 u100 100),(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨Z2359,Z6598,Z2359,Z2359⟩,⟨(R u127 Z3152 127),(R (R Z7174 u82 82) u88 88),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z952,(R (R (R Z4774 u8 8) u72 72) u100 100),Z952,Z952⟩,⟨Z1791,(R Z5797 u102 102),Z1791,Z1791⟩,⟨(R u113 Z2532 113),(R Z6754 u82 82),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3291 127),(R (R Z7290 u82 82) u118 118),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u127 Z3296 127),(R Z7310 u88 88),(R u1 Z4 1)⟩,⟨Z964,(R (R Z4779 u8 8) u72 72),Z964,Z964⟩,⟨(R Z1813 u100 100),(R Z5807 u102 102),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 Z2538 113),(R Z6760 u82 82),(R u113 Z2538 113),(R u113 Z2538 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3593,(R Z7524 u88 88),(R u1 Z201 1)⟩,⟨Z1168,(R (R Z4878 u8 8) u72 72),Z1168,Z1168⟩,⟨Z2013,Z6070,Z2013,Z2013⟩,⟨(R u113 Z2739 113),(R (R (R Z6876 u44 44) u108 108) u118 118),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z3761,(R (R Z7668 u44 44) u108 108),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1401,Z5186,Z1401,Z1401⟩,⟨(R Z2157 u44 44),(R Z6354 u88 88),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R Z2990 u26 26),(R (R (R Z7029 u44 44) u108 108) u118 118),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨Z722,(R (R Z4042 u8 8) u72 72),(R (R Z7809 u44 44) u108 108),Z722⟩,⟨(R u90 (R u86 Z1544 86) 90),(R Z5624 u102 102),(R u90 (R u86 Z1544 86) 90),(R u90 (R u86 Z1544 86) 90)⟩,⟨Z2364,Z6615,Z2364,Z2364⟩,⟨(R u127 Z3164 127),(R Z7184 u82 82),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3372,(R Z7360 u118 118),(R u65 Z28 65)⟩,⟨Z981,(R (R Z4811 u8 8) u72 72),Z981,Z981⟩,⟨Z1873,Z5847,Z1873,Z1873⟩,⟨(R (R Z2593 u82 82) u118 118),(R Z6799 u88 88),(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩⟩,⟨⟨(R (R Z273 u8 8) u22 22),Z3639,(R Z7546 u88 88),(R (R Z273 u8 8) u22 22)⟩,⟨(R Z1257 u26 26),(R (R Z4896 u8 8) u72 72),(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨Z2041,Z6138,Z2041,Z2041⟩,⟨(R u63 Z2815 63),(R Z6899 u118 118),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u76 Z612 76),Z3811,(R (R Z7700 u44 44) u108 108),(R u76 Z612 76)⟩,⟨(R u90 Z1433 90),Z5257,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2189,Z6414,Z2189,Z2189⟩,⟨Z3012,Z7058,Z3012,Z3012⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z4556 u100 100) u102 102),(R (R Z7833 u44 44) u108 108),(R u79 Z749 79)⟩,⟨Z1627,(R Z5715 u100 100),Z1627,Z1627⟩,⟨Z2390,(R (R Z6674 u44 44) u108 108),Z2390,Z2390⟩,⟨Z3209,(R (R Z7214 u82 82) u88 88),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3488,(R (R (R Z7406 u44 44) u88 88) u108 108),(R u65 Z63 65)⟩,⟨(R (R Z1018 u82 82) u88 88),(R (R Z4841 u8 8) u72 72),(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨(R Z1920 u102 102),Z5915,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2645,Z6826,Z2645,Z2645⟩⟩,⟨⟨(R u1 Z424 1),Z3683,(R Z7563 u88 88),(R u1 Z424 1)⟩,⟨(R u90 Z1326 90),Z5071,(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨Z2086,(R (R Z6179 u82 82) u88 88),Z2086,Z2086⟩,⟨Z2878,(R Z6952 u88 88),Z2878,Z2878⟩⟩,⟨⟨(R u79 Z658 79),Z3860,(R (R Z7743 u44 44) u108 108),(R u79 Z658 79)⟩,⟨Z1473,(R Z5281 u102 102),Z1473,Z1473⟩,⟨Z2317,Z6490,Z2317,Z2317⟩,⟨Z3068,Z7114,Z3068,Z3068⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4636,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5754 u100 100) u102 102),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2454,Z6721,Z2454,Z2454⟩,⟨(R u63 Z3238 63),(R Z7248 u82 82),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3538,(R (R (R Z7496 u44 44) u88 88) u108 108),(R u65 Z128 65)⟩,⟨Z1063,(R (R (R Z4860 u8 8) u72 72) u100 100),Z1063,Z1063⟩,⟨Z1939,(R (R Z6010 u44 44) u108 108),Z1939,Z1939⟩,⟨Z2686,Z6852,Z2686,Z2686⟩⟩,⟨⟨(R Z484 u26 26),Z3722,(R (R Z7638 u44 44) u108 108),(R Z484 u26 26)⟩,⟨Z1366,(R Z5152 u100 100),Z1366,Z1366⟩,⟨Z2130,(R Z6230 u82 82),Z2130,Z2130⟩,⟨(R u113 Z2940 113),Z6997,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z706,Z3886,(R (R Z7771 u44 44) u108 108),Z706⟩,⟨Z1516,Z5447,Z1516,Z1516⟩,⟨Z2347,(R Z6562 u118 118),Z2347,Z2347⟩,⟨Z3115,Z7155,Z3115,Z3115⟩⟩,⟨⟨Z934,(R (R (R Z4759 u8 8) u72 72) u102 102),Z934,Z934⟩,⟨(R Z1763 u102 102),(R Z5775 u100 100),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u49 Z2514 49),Z6741,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3264,(R Z7274 u82 82),Z3264,Z3264⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u127 Z3300 127),(R (R Z7318 u88 88) u118 118),(R u1 Z9 1)⟩,⟨Z969,(R (R Z4783 u8 8) u72 72),Z969,Z969⟩,⟨Z1819,(R Z5813 u102 102),Z1819,Z1819⟩,⟨(R u49 Z2543 49),Z6768,(R u49 Z2543 49),(R u49 Z2543 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3613,(R Z7528 u88 88),(R u65 Z226 65)⟩,⟨(R Z1180 u88 88),(R (R Z4883 u8 8) u72 72),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2022,Z6090,Z2022,Z2022⟩,⟨(R Z2750 u118 118),(R Z6881 u118 118),(R Z2750 u118 118),(R Z2750 u118 118)⟩⟩,⟨⟨(R u79 Z550 79),Z3765,(R (R Z7678 u44 44) u108 108),(R u79 Z550 79)⟩,⟨(R Z1416 u26 26),Z5218,(R Z1416 u26 26),(R Z1416 u26 26)⟩,⟨Z2170,(R Z6371 u88 88),Z2170,Z2170⟩,⟨Z2997,(R Z7034 u118 118),Z2997,Z2997⟩⟩,⟨⟨(R u15 Z731 15),(R Z4156 u102 102),(R (R Z7818 u44 44) u108 108),(R u15 Z731 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5643,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2368,(R Z6623 u118 118),Z2368,Z2368⟩,⟨Z3177,(R Z7195 u82 82),Z3177,Z3177⟩⟩⟩,⟨⟨⟨Z35,Z3380,(R (R Z7378 u44 44) u108 108),Z35⟩,⟨Z985,(R (R (R Z4828 u8 8) u72 72) u100 100),Z985,Z985⟩,⟨Z1891,Z5855,Z1891,Z1891⟩,⟨(R u49 Z2607 49),(R Z6803 u88 88),(R u49 Z2607 49),(R u49 Z2607 49)⟩⟩,⟨⟨Z300,Z3645,(R (R Z7550 u88 88) u118 118),Z300⟩,⟨(R u90 Z1264 90),(R (R Z4900 u8 8) u72 72),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2051,Z6147,Z2051,Z2051⟩,⟨(R u127 Z2840 127),(R Z6909 u82 82),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R (R u76 Z616 76) u108 108),Z3817,(R (R Z7713 u44 44) u108 108),(R (R u76 Z616 76) u108 108)⟩,⟨(R u76 Z1437 76),Z5264,(R u76 Z1437 76),(R u76 Z1437 76)⟩,⟨Z2229,Z6434,Z2229,Z2229⟩,⟨(R u63 Z3024 63),Z7067,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z754 79),(R Z4592 u102 102),(R (R Z7843 u44 44) u108 108),(R u79 Z754 79)⟩,⟨(R Z1653 u88 88),(R Z5721 u102 102),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R Z2398 u102 102),(R (R (R Z6682 u44 44) u108 108) u118 118),(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨Z3219,(R Z7227 u82 82),Z3219,Z3219⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3495,(R (R Z7429 u44 44) u108 108),(R u65 Z70 65)⟩,⟨(R (R Z1022 u82 82) u88 88),(R (R Z4848 u8 8) u72 72),(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨Z1927,Z5959,Z1927,Z1927⟩,⟨Z2664,Z6832,Z2664,Z2664⟩⟩,⟨⟨(R u65 Z440 65),Z3690,(R (R Z7573 u44 44) u108 108),(R u65 Z440 65)⟩,⟨(R u90 (R Z1335 u82 82) 90),Z5115,(R u90 (R Z1335 u82 82) 90),(R u90 (R Z1335 u82 82) 90)⟩,⟨Z2104,(R Z6202 u82 82),Z2104,Z2104⟩,⟨Z2891,(R (R Z6957 u88 88) u118 118),Z2891,Z2891⟩⟩,⟨⟨Z671,Z3866,(R Z7752 u118 118),Z671⟩,⟨Z1490,Z5294,Z1490,Z1490⟩,⟨Z2327,(R (R Z6514 u44 44) u108 108),Z2327,Z2327⟩,⟨(R Z3092 u44 44),Z7134,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4672,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1725,(R (R Z5758 u100 100) u102 102),Z1725,Z1725⟩,⟨Z2478,(R (R Z6726 u44 44) u108 108),Z2478,Z2478⟩,⟨(R u127 Z3248 127),(R Z7253 u82 82),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨Z141,Z3555,(R Z7502 u88 88),Z141⟩,⟨(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u118 118),(R (R (R Z4864 u8 8) u72 72) u100 100),(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u118 118),(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u118 118)⟩,⟨Z1943,Z6018,Z1943,Z1943⟩,⟨Z2695,Z6860,Z2695,Z2695⟩⟩,⟨⟨(R u76 Z489 76),Z3739,(R (R Z7647 u44 44) u108 108),(R u76 Z489 76)⟩,⟨Z1371,(R Z5158 u102 102),Z1371,Z1371⟩,⟨Z2135,(R Z6294 u88 88),Z2135,Z2135⟩,⟨(R u113 Z2952 113),(R (R Z7004 u44 44) u108 108),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z710,(R (R Z4000 u8 8) u72 72),(R (R Z7782 u44 44) u108 108),Z710⟩,⟨(R u90 (R u86 Z1531 86) 90),Z5463,(R u90 (R u86 Z1531 86) 90),(R u90 (R u86 Z1531 86) 90)⟩,⟨Z2352,Z6578,Z2352,Z2352⟩,⟨(R Z3121 u108 108),(R (R Z7163 u44 44) u108 108),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨Z939,(R (R Z4765 u8 8) u72 72),Z939,Z939⟩,⟨Z1773,(R Z5784 u100 100),Z1773,Z1773⟩,⟨(R u113 Z2525 113),Z6745,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3268 63),(R (R (R Z7278 u44 44) u82 82) u108 108),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3320,(R (R Z7338 u44 44) u108 108),(R u65 Z20 65)⟩,⟨Z973,(R (R (R Z4803 u8 8) u72 72) u100 100),Z973,Z973⟩,⟨Z1825,Z5820,Z1825,Z1825⟩,⟨(R u49 Z2547 49),Z6775,(R u49 Z2547 49),(R u49 Z2547 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3617,(R Z7535 u88 88),(R u65 Z237 65)⟩,⟨Z1200,(R (R Z4888 u8 8) u72 72),Z1200,Z1200⟩,⟨Z2028,(R Z6103 u82 82),Z2028,Z2028⟩,⟨Z2767,Z6886,Z2767,Z2767⟩⟩,⟨⟨(R u79 Z557 79),Z3774,(R Z7683 u118 118),(R u79 Z557 79)⟩,⟨(R u90 (R u76 Z1423 76) 90),(R Z5238 u102 102),(R u90 (R u76 Z1423 76) 90),(R u90 (R u76 Z1423 76) 90)⟩,⟨Z2180,(R (R (R Z6383 u44 44) u88 88) u108 108),Z2180,Z2180⟩,⟨(R u90 Z3004 90),(R Z7043 u82 82),(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R u15 Z741 15),(R Z4220 u102 102),(R (R Z7823 u44 44) u108 108),(R u15 Z741 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5671 u100 100),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2375,(R (R Z6655 u44 44) u108 108),Z2375,Z2375⟩,⟨Z3196,(R (R Z7205 u82 82) u88 88),Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3420,(R (R Z7388 u44 44) u108 108),(R u1 Z39 1)⟩,⟨Z989,(R (R Z4833 u8 8) u72 72),Z989,Z989⟩,⟨Z1896,Z5859,Z1896,Z1896⟩,⟨(R u113 Z2622 113),(R (R Z6813 u44 44) u108 108),(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨(R u79 Z343 79),Z3661,(R (R Z7555 u88 88) u118 118),(R u79 Z343 79)⟩,⟨(R u90 Z1271 90),Z5060,(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨(R Z2055 u8 8),Z6155,(R Z2055 u8 8),(R Z2055 u8 8)⟩,⟨(R u127 Z2849 127),(R Z6914 u82 82),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u15 Z622 15),Z3832,(R (R Z7724 u44 44) u108 108),(R u15 Z622 15)⟩,⟨Z1447,(R (R Z5268 u100 100) u102 102),Z1447,Z1447⟩,⟨(R Z2236 u108 108),Z6462,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 Z3049 127),(R Z7088 u88 88),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u15 Z762 15),(R Z4606 u102 102),(R (R Z7847 u44 44) u108 108),(R u15 Z762 15)⟩,⟨(R Z1657 u88 88),Z5734,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6690,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3226,(R (R (R Z7233 u44 44) u82 82) u108 108),Z3226,Z3226⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3503,(R Z7472 u118 118),(R u1 Z92 1)⟩,⟨(R Z1046 u22 22),(R (R Z4852 u8 8) u72 72),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z1931,Z5978,Z1931,Z1931⟩,⟨Z2669,Z6841,Z2669,Z2669⟩⟩,⟨⟨(R u65 Z449 65),Z3697,(R (R Z7600 u44 44) u108 108),(R u65 Z449 65)⟩,⟨(R u90 (R Z1340 u82 82) 90),(R Z5128 u100 100),(R u90 (R Z1340 u82 82) 90),(R u90 (R Z1340 u82 82) 90)⟩,⟨Z2109,(R (R (R Z6214 u44 44) u82 82) u108 108),Z2109,Z2109⟩,⟨(R (R Z2908 u88 88) u118 118),(R Z6980 u118 118),(R (R Z2908 u88 88) u118 118),(R (R Z2908 u88 88) u118 118)⟩⟩,⟨⟨Z694,Z3875,(R (R Z7760 u44 44) u108 108),Z694⟩,⟨Z1495,Z5302,Z1495,Z1495⟩,⟨Z2331,Z6534,Z2331,Z2331⟩,⟨(R Z3096 u44 44),Z7144,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R (R Z886 u22 22) u26 26),Z4714,(R (R Z886 u22 22) u26 26),(R (R Z886 u22 22) u26 26)⟩,⟨Z1735,(R Z5763 u100 100),Z1735,Z1735⟩,⟨Z2496,(R Z6731 u82 82),Z2496,Z2496⟩,⟨(R u127 Z3253 127),(R Z7258 u82 82),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3561,(R Z7509 u88 88),(R Z165 u12 12)⟩,⟨(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u118 118),(R (R (R Z4868 u8 8) u72 72) u102 102),(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u118 118),(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u118 118)⟩,⟨Z1978,Z6030,Z1978,Z1978⟩,⟨(R Z2699 u100 100),Z6865,(R Z2699 u100 100),(R Z2699 u100 100)⟩⟩,⟨⟨(R u76 Z498 76),Z3745,Z7653,(R u76 Z498 76)⟩,⟨Z1382,(R Z5163 u102 102),Z1382,Z1382⟩,⟨Z2143,Z6318,Z2143,Z2143⟩,⟨(R u113 Z2958 113),(R Z7014 u118 118),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z714,(R (R (R Z4012 u8 8) u72 72) u100 100),(R (R Z7790 u44 44) u108 108),Z714⟩,⟨(R u86 Z1535 86),(R Z5589 u102 102),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨Z2356,Z6590,Z2356,Z2356⟩,⟨(R u63 Z3128 63),Z7167,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z949,(R (R Z4771 u8 8) u72 72),Z949,Z949⟩,⟨Z1787,(R Z5789 u102 102),Z1787,Z1787⟩,⟨(R u113 Z2529 113),(R (R Z6750 u82 82) u88 88),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3272 63),(R (R (R Z7286 u44 44) u82 82) u108 108),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3326,Z7350,(R u65 Z24 65)⟩,⟨Z977,(R (R Z4807 u8 8) u72 72),Z977,Z977⟩,⟨Z1834,Z5834,Z1834,Z1834⟩,⟨(R u49 Z2551 49),(R Z6793 u88 88),(R u49 Z2551 49),(R u49 Z2551 49)⟩⟩,⟨⟨Z247,Z3632,(R Z7542 u88 88),Z247⟩,⟨Z1235,(R (R Z4892 u8 8) u72 72),Z1235,Z1235⟩,⟨Z2032,Z6118,Z2032,Z2032⟩,⟨(R Z2778 u22 22),Z6893,(R Z2778 u22 22),(R Z2778 u22 22)⟩⟩,⟨⟨(R u76 Z602 76),Z3797,Z7690,(R u76 Z602 76)⟩,⟨Z1429,Z5247,Z1429,Z1429⟩,⟨(R Z2184 u108 108),(R (R Z6395 u88 88) u118 118),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3008,(R Z7050 u82 82),Z3008,Z3008⟩⟩,⟨⟨(R u79 Z745 79),Z4454,(R Z7828 u118 118),(R u79 Z745 79)⟩,⟨Z1606,Z5704,Z1606,Z1606⟩,⟨Z2381,Z6663,Z2381,Z2381⟩,⟨Z3200,(R (R (R (R Z7210 u44 44) u82 82) u88 88) u108 108),Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3458,(R Z7395 u118 118),(R u1 Z43 1)⟩,⟨Z1005,(R (R Z4837 u8 8) u72 72),Z1005,Z1005⟩,⟨Z1913,Z5866,Z1913,Z1913⟩,⟨(R u113 Z2633 113),Z6820,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨Z406,Z3670,(R (R (R (R Z7559 u44 44) u88 88) u108 108) u118 118),Z406⟩,⟨(R u90 Z1318 90),(R Z5064 u102 102),(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨(R (R Z2080 u72 72) u102 102),Z6166,(R (R Z2080 u72 72) u102 102),(R (R Z2080 u72 72) u102 102)⟩,⟨Z2859,(R Z6930 u118 118),Z2859,Z2859⟩⟩,⟨⟨(R u79 Z647 79),Z3849,(R (R Z7736 u44 44) u108 108),(R u79 Z647 79)⟩,⟨Z1468,(R Z5275 u100 100),Z1468,Z1468⟩,⟨Z2241,(R (R Z6476 u44 44) u108 108),Z2241,Z2241⟩,⟨(R u127 Z3057 127),(R Z7092 u88 88),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z788 79),(R Z4616 u102 102),(R Z7852 u118 118),(R u79 Z788 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5746,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6703 u118 118),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3232 63),(R Z7241 u82 82),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3521,(R (R (R Z7481 u44 44) u108 108) u118 118),(R u65 Z117 65)⟩,⟨(R u86 Z1053 86),(R (R Z4856 u8 8) u72 72),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z1935,Z5998,Z1935,Z1935⟩,⟨Z2678,Z6845,Z2678,Z2678⟩⟩,⟨⟨Z459,Z3704,(R (R Z7623 u44 44) u108 108),Z459⟩,⟨Z1355,(R Z5139 u102 102),Z1355,Z1355⟩,⟨Z2116,(R Z6222 u82 82),Z2116,Z2116⟩,⟨Z2912,(R Z6990 u118 118),Z2912,Z2912⟩⟩,⟨⟨Z702,Z3882,(R Z7764 u118 118),Z702⟩,⟨Z1500,Z5309,Z1500,Z1500⟩,⟨Z2342,(R (R Z6551 u44 44) u108 108),Z2342,Z2342⟩,⟨Z3106,Z7151,Z3106,Z3106⟩⟩,⟨⟨Z917,(R (R Z4755 u8 8) u72 72),Z917,Z917⟩,⟨(R (R Z1759 u100 100) u102 102),(R Z5770 u100 100),(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R Z2505 u108 108),Z6737,(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨(R u127 Z3259 127),(R (R (R Z7267 u44 44) u82 82) u108 108),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u76 Z181 76),Z3585,(R Z7518 u88 88),(R u76 Z181 76)⟩,⟨Z1135,(R (R (R Z4872 u8 8) u72 72) u102 102),Z1135,Z1135⟩,⟨Z2006,Z6050,Z2006,Z2006⟩,⟨(R u49 Z2712 49),(R (R Z6869 u44 44) u108 108),(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨(R u90 Z502 90),Z3756,Z7660,(R u90 Z502 90)⟩,⟨Z1392,Z5174,Z1392,Z1392⟩,⟨Z2153,Z6334,Z2153,Z2153⟩,⟨Z2976,Z7021,Z2976,Z2976⟩⟩,⟨⟨Z718,(R (R Z4030 u8 8) u72 72),(R Z7801 u118 118),Z718⟩,⟨(R u90 Z1539 90),(R Z5615 u100 100),(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨Z2360,Z6606,Z2360,Z2360⟩,⟨(R u127 Z3153 127),(R Z7177 u82 82),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z960,(R (R (R Z4775 u8 8) u72 72) u102 102),Z960,Z960⟩,⟨Z1808,(R Z5798 u102 102),Z1808,Z1808⟩,⟨(R u113 Z2533 113),(R Z6755 u82 82),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3292 127),(R Z7291 u82 82),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u127 Z3297 127),(R Z7314 u88 88),(R u1 Z5 1)⟩,⟨Z965,(R (R Z4780 u8 8) u72 72),Z965,Z965⟩,⟨(R Z1814 u100 100),(R Z5809 u102 102),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u113 Z2540 113),(R Z6761 u82 82),(R u113 Z2540 113),(R u113 Z2540 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3595,(R Z7525 u88 88),(R u1 Z213 1)⟩,⟨(R Z1176 u88 88),(R (R Z4879 u8 8) u72 72),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2015,Z6078,Z2015,Z2015⟩,⟨(R u113 Z2743 113),(R (R Z6877 u44 44) u108 108),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z3762,Z7670,(R u79 (R u76 Z543 76) 79)⟩,⟨Z1403,Z5188,Z1403,Z1403⟩,⟨Z2167,(R Z6362 u88 88),Z2167,Z2167⟩,⟨Z2992,(R (R Z7030 u44 44) u108 108),Z2992,Z2992⟩⟩,⟨⟨Z723,(R (R Z4044 u8 8) u72 72),(R (R (R Z7810 u44 44) u108 108) u118 118),Z723⟩,⟨(R u90 Z1545 90),Z5626,(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨Z2365,Z6618,Z2365,Z2365⟩,⟨(R u127 Z3165 127),(R Z7185 u82 82),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3375,Z7361,(R u65 Z29 65)⟩,⟨Z982,(R (R Z4812 u8 8) u72 72),Z982,Z982⟩,⟨Z1874,Z5849,Z1874,Z1874⟩,⟨Z2594,(R Z6800 u88 88),Z2594,Z2594⟩⟩,⟨⟨(R u86 Z281 86),Z3641,(R (R (R Z7547 u44 44) u88 88) u108 108),(R u86 Z281 86)⟩,⟨(R Z1259 u26 26),(R (R Z4897 u8 8) u72 72),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2042,Z6139,Z2042,Z2042⟩,⟨(R u63 Z2826 63),Z6900,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R (R u76 Z613 76) u108 108),Z3813,Z7705,(R (R u76 Z613 76) u108 108)⟩,⟨(R u90 (R u76 Z1434 76) 90),(R Z5258 u100 100),(R u90 (R u76 Z1434 76) 90),(R u90 (R u76 Z1434 76) 90)⟩,⟨(R Z2210 u44 44),Z6418,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3018,Z7061,Z3018,Z3018⟩⟩,⟨⟨(R u79 Z750 79),(R Z4560 u100 100),(R (R Z7834 u44 44) u108 108),(R u79 Z750 79)⟩,⟨Z1629,(R Z5716 u100 100),Z1629,Z1629⟩,⟨Z2393,(R (R Z6675 u44 44) u108 108),Z2393,Z2393⟩,⟨Z3210,(R Z7217 u82 82),Z3210,Z3210⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3489,(R Z7407 u88 88),(R u65 Z65 65)⟩,⟨(R (R Z1019 u82 82) u88 88),(R (R Z4845 u8 8) u72 72),(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨(R Z1922 u102 102),(R (R Z5935 u44 44) u108 108),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2647,(R Z6827 u118 118),Z2647,Z2647⟩⟩,⟨⟨(R u1 Z426 1),Z3684,(R (R Z7564 u88 88) u118 118),(R u1 Z426 1)⟩,⟨(R u90 Z1327 90),Z5072,(R u90 Z1327 90),(R u90 Z1327 90)⟩,⟨Z2089,(R Z6182 u82 82),Z2089,Z2089⟩,⟨Z2881,(R (R (R Z6954 u44 44) u88 88) u108 108),Z2881,Z2881⟩⟩,⟨⟨(R u79 Z659 79),Z3861,(R Z7746 u118 118),(R u79 Z659 79)⟩,⟨Z1478,(R Z5282 u102 102),Z1478,Z1478⟩,⟨Z2318,Z6494,Z2318,Z2318⟩,⟨Z3071,(R (R Z7123 u44 44) u108 108),Z3071,Z3071⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4656,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5755 u100 100) u102 102),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2475 u44 44),Z6722,(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨(R u63 Z3239 63),(R Z7249 u82 82),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3546,(R Z7497 u88 88),(R u65 Z129 65)⟩,⟨Z1075,(R (R (R Z4861 u8 8) u72 72) u100 100),Z1075,Z1075⟩,⟨Z1940,(R (R Z6011 u44 44) u108 108),Z1940,Z1940⟩,⟨Z2688,Z6855,Z2688,Z2688⟩⟩,⟨⟨(R (R Z485 u12 12) u26 26),Z3724,Z7643,(R (R Z485 u12 12) u26 26)⟩,⟨Z1367,(R Z5153 u100 100),Z1367,Z1367⟩,⟨Z2131,Z6255,Z2131,Z2131⟩,⟨(R u113 Z2943 113),Z6998,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z707,(R (R Z3984 u8 8) u72 72),(R (R Z7777 u44 44) u108 108),Z707⟩,⟨(R (R Z1525 u22 22) u26 26),Z5453,(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨Z2348,(R Z6563 u118 118),Z2348,Z2348⟩,⟨(R Z3118 u108 108),(R Z7156 u118 118),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨Z935,(R (R Z4760 u8 8) u72 72),Z935,Z935⟩,⟨Z1765,(R Z5779 u100 100),Z1765,Z1765⟩,⟨(R u49 Z2515 49),Z6742,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3265 63),(R Z7275 u82 82),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3316,(R Z7319 u88 88),(R u1 Z12 1)⟩,⟨Z970,(R (R Z4800 u8 8) u72 72),Z970,Z970⟩,⟨Z1821,(R Z5814 u102 102),Z1821,Z1821⟩,⟨(R u49 Z2544 49),Z6769,(R u49 Z2544 49),(R u49 Z2544 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3614,(R (R Z7529 u88 88) u118 118),(R u65 Z227 65)⟩,⟨Z1187,(R (R Z4885 u8 8) u72 72),Z1187,Z1187⟩,⟨Z2024,(R Z6095 u118 118),Z2024,Z2024⟩,⟨Z2756,Z6882,Z2756,Z2756⟩⟩,⟨⟨(R u79 Z551 79),Z3767,(R (R Z7679 u44 44) u108 108),(R u79 Z551 79)⟩,⟨(R (R Z1418 u12 12) u26 26),Z5221,(R (R Z1418 u12 12) u26 26),(R (R Z1418 u12 12) u26 26)⟩,⟨Z2171,(R Z6378 u88 88),Z2171,Z2171⟩,⟨(R u90 Z2998 90),(R Z7036 u118 118),(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R u15 Z732 15),Z4164,Z7819,(R u15 Z732 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5653 u100 100),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2369,(R (R Z6635 u44 44) u108 108),Z2369,Z2369⟩,⟨Z3188,(R (R Z7202 u82 82) u88 88),Z3188,Z3188⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3412,(R Z7381 u118 118),(R u1 Z36 1)⟩,⟨Z986,(R (R (R Z4829 u8 8) u72 72) u102 102),Z986,Z986⟩,⟨Z1892,Z5856,Z1892,Z1892⟩,⟨(R u49 Z2609 49),(R (R Z6804 u88 88) u118 118),(R u49 Z2609 49),(R u49 Z2609 49)⟩⟩,⟨⟨(R u15 Z320 15),Z3647,(R Z7551 u88 88),(R u15 Z320 15)⟩,⟨(R u90 Z1265 90),(R (R Z4901 u8 8) u72 72),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R Z2052 u8 8),(R (R Z6150 u44 44) u108 108),(R Z2052 u8 8),(R Z2052 u8 8)⟩,⟨(R u127 Z2841 127),(R Z6910 u82 82),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R (R u76 Z617 76) u108 108),Z3823,(R Z7716 u118 118),(R (R u76 Z617 76) u108 108)⟩,⟨Z1438,Z5265,Z1438,Z1438⟩,⟨Z2230,Z6438,Z2230,Z2230⟩,⟨(R u63 Z3025 63),(R (R Z7077 u44 44) u108 108),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z757 79),(R Z4596 u102 102),(R (R (R Z7844 u44 44) u108 108) u118 118),(R u79 Z757 79)⟩,⟨(R Z1654 u88 88),(R Z5723 u102 102),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R Z2399 u102 102),(R (R (R Z6683 u44 44) u108 108) u118 118),(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨Z3222,(R Z7228 u82 82),Z3222,Z3222⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3496,(R (R Z7448 u44 44) u108 108),(R Z87 u82 82)⟩,⟨Z1023,(R (R (R Z4849 u8 8) u72 72) u100 100),Z1023,Z1023⟩,⟨Z1928,(R Z5962 u82 82),Z1928,Z1928⟩,⟨Z2665,(R (R Z6834 u44 44) u108 108),Z2665,Z2665⟩⟩,⟨⟨(R u65 Z441 65),Z3691,(R (R Z7583 u44 44) u108 108),(R u65 Z441 65)⟩,⟨(R u90 (R Z1336 u82 82) 90),(R Z5117 u100 100),(R u90 (R Z1336 u82 82) 90),(R u90 (R Z1336 u82 82) 90)⟩,⟨Z2105,(R Z6203 u82 82),Z2105,Z2105⟩,⟨Z2902,Z6972,Z2902,Z2902⟩⟩,⟨⟨Z688,Z3868,Z7753,Z688⟩,⟨Z1491,Z5295,Z1491,Z1491⟩,⟨Z2328,(R (R Z6515 u44 44) u108 108),Z2328,Z2328⟩,⟨Z3093,Z7138,Z3093,Z3093⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4694,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1726,(R (R Z5759 u100 100) u102 102),Z1726,Z1726⟩,⟨(R Z2479 u44 44),Z6727,(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨(R u127 Z3249 127),(R Z7254 u82 82),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u12 12),Z3557,(R Z7505 u88 88),(R (R Z162 u8 8) u12 12)⟩,⟨(R (R (R u86 (R Z1125 u82 82) 86) u88 88) u118 118),(R (R (R Z4865 u8 8) u72 72) u100 100),(R (R (R u86 (R Z1125 u82 82) 86) u88 88) u118 118),(R (R (R u86 (R Z1125 u82 82) 86) u88 88) u118 118)⟩,⟨Z1944,(R Z6022 u118 118),Z1944,Z1944⟩,⟨(R Z2696 u100 100),(R Z6861 u118 118),(R Z2696 u100 100),(R Z2696 u100 100)⟩⟩,⟨⟨(R u90 Z491 90),Z3741,Z7648,(R u90 Z491 90)⟩,⟨Z1375,(R Z5159 u102 102),Z1375,Z1375⟩,⟨Z2136,Z6298,Z2136,Z2136⟩,⟨(R u113 Z2953 113),Z7009,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z711,(R (R Z4006 u8 8) u72 72),(R (R Z7787 u44 44) u108 108),Z711⟩,⟨(R u90 Z1532 90),(R Z5477 u102 102),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨Z2353,Z6579,Z2353,Z2353⟩,⟨(R Z3122 u108 108),(R (R Z7164 u44 44) u108 108),(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨Z940,(R (R Z4766 u8 8) u72 72),Z940,Z940⟩,⟨Z1774,(R Z5785 u100 100),Z1774,Z1774⟩,⟨(R u113 Z2526 113),(R Z6746 u118 118),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3269 63),(R (R (R Z7283 u44 44) u82 82) u108 108),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3322,Z7339,(R u65 Z21 65)⟩,⟨Z974,(R (R (R Z4804 u8 8) u72 72) u102 102),Z974,Z974⟩,⟨Z1828,Z5826,Z1828,Z1828⟩,⟨(R u49 Z2548 49),Z6776,(R u49 Z2548 49),(R u49 Z2548 49)⟩⟩,⟨⟨(R u65 Z238 65),Z3618,(R (R Z7537 u88 88) u118 118),(R u65 Z238 65)⟩,⟨(R Z1204 u22 22),(R (R Z4889 u8 8) u72 72),(R Z1204 u22 22),(R Z1204 u22 22)⟩,⟨Z2029,Z6110,Z2029,Z2029⟩,⟨(R Z2775 u22 22),Z6888,(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨(R u76 Z593 76),Z3793,Z7684,(R u76 Z593 76)⟩,⟨(R u90 Z1424 90),Z5243,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2181,(R Z6386 u88 88),Z2181,Z2181⟩,⟨Z3005,(R Z7046 u82 82),Z3005,Z3005⟩⟩,⟨⟨(R u79 Z742 79),Z4224,(R (R Z7824 u44 44) u108 108),(R u79 Z742 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5693,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2377,Z6658,Z2377,Z2377⟩,⟨Z3197,(R (R Z7206 u82 82) u88 88),Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3451,(R (R Z7389 u44 44) u108 108),(R u1 Z40 1)⟩,⟨Z990,(R (R Z4834 u8 8) u72 72),Z990,Z990⟩,⟨Z1897,Z5863,Z1897,Z1897⟩,⟨(R u113 Z2623 113),Z6815,(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨(R u79 Z344 79),Z3663,(R Z7556 u88 88),(R u79 Z344 79)⟩,⟨Z1287,Z5061,Z1287,Z1287⟩,⟨Z2064,Z6158,Z2064,Z2064⟩,⟨(R u127 Z2850 127),(R (R Z6915 u82 82) u118 118),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u15 Z634 15),Z3842,(R (R (R Z7725 u44 44) u108 108) u118 118),(R u15 Z634 15)⟩,⟨Z1452,(R Z5270 u100 100),Z1452,Z1452⟩,⟨(R Z2237 u108 108),Z6470,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 Z3050 127),(R Z7089 u88 88),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u15 Z768 15),(R Z4608 u102 102),(R (R (R Z7848 u44 44) u108 108) u118 118),(R u15 Z768 15)⟩,⟨Z1659,Z5738,Z1659,Z1659⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6694 u118 118),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R Z3227 u118 118),(R Z7234 u82 82),(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3510,Z7473,(R u1 Z104 1)⟩,⟨(R Z1048 u22 22),(R (R Z4853 u8 8) u72 72),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z1932,Z5982,Z1932,Z1932⟩,⟨Z2670,Z6842,Z2670,Z2670⟩⟩,⟨⟨(R u65 Z450 65),Z3699,Z7611,(R u65 Z450 65)⟩,⟨Z1341,Z5134,Z1341,Z1341⟩,⟨Z2110,(R (R (R Z6215 u44 44) u82 82) u108 108),Z2110,Z2110⟩,⟨(R (R Z2909 u88 88) u118 118),Z6982,(R (R Z2909 u88 88) u118 118),(R (R Z2909 u88 88) u118 118)⟩⟩,⟨⟨Z695,Z3879,(R (R (R Z7761 u44 44) u108 108) u118 118),Z695⟩,⟨Z1496,Z5303,Z1496,Z1496⟩,⟨Z2338,Z6539,Z2338,Z2338⟩,⟨(R Z3097 u44 44),Z7145,(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R Z887 u22 22),Z4718,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z1736,(R Z5764 u100 100),Z1736,Z1736⟩,⟨(R Z2501 u108 108),(R Z6734 u88 88),(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨(R u127 Z3254 127),(R (R (R Z7260 u44 44) u82 82) u108 108),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u12 12),Z3572,(R (R Z7510 u88 88) u118 118),(R (R Z166 u8 8) u12 12)⟩,⟨Z1129,(R (R (R Z4869 u8 8) u72 72) u102 102),Z1129,Z1129⟩,⟨Z2001,(R Z6034 u82 82),Z2001,Z2001⟩,⟨Z2700,Z6866,Z2700,Z2700⟩⟩,⟨⟨(R u90 (R u76 Z499 76) 90),Z3746,(R (R Z7655 u44 44) u108 108),(R u90 (R u76 Z499 76) 90)⟩,⟨Z1388,(R Z5164 u102 102),Z1388,Z1388⟩,⟨Z2144,Z6326,Z2144,Z2144⟩,⟨Z2961,(R (R Z7017 u44 44) u108 108),Z2961,Z2961⟩⟩,⟨⟨Z715,(R (R (R Z4014 u8 8) u72 72) u102 102),Z7791,Z715⟩,⟨Z1536,(R Z5598 u100 100),Z1536,Z1536⟩,⟨Z2357,(R Z6594 u118 118),Z2357,Z2357⟩,⟨(R u63 Z3140 63),Z7171,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z950,(R (R Z4772 u8 8) u72 72),Z950,Z950⟩,⟨Z1788,(R Z5792 u102 102),Z1788,Z1788⟩,⟨(R u113 Z2530 113),(R Z6752 u82 82),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3273 63),(R (R Z7288 u82 82) u118 118),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3328,Z7356,(R u65 Z25 65)⟩,⟨Z978,(R (R Z4808 u8 8) u72 72),Z978,Z978⟩,⟨Z1837,Z5839,Z1837,Z1837⟩,⟨(R u113 Z2569 113),(R Z6794 u88 88),(R u113 Z2569 113),(R u113 Z2569 113)⟩⟩,⟨⟨(R (R Z270 u8 8) u22 22),Z3633,(R Z7543 u88 88),(R (R Z270 u8 8) u22 22)⟩,⟨Z1251,(R (R Z4893 u8 8) u72 72),Z1251,Z1251⟩,⟨Z2033,Z6122,Z2033,Z2033⟩,⟨(R Z2779 u22 22),Z6894,(R Z2779 u22 22),(R Z2779 u22 22)⟩⟩,⟨⟨(R u76 Z603 76),Z3799,(R (R Z7692 u44 44) u108 108),(R u76 Z603 76)⟩,⟨(R u76 Z1430 76),(R Z5248 u100 100),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R Z2185 u108 108),(R Z6398 u88 88),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u90 Z3009 90),(R (R Z7051 u82 82) u118 118),(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R u79 Z746 79),(R Z4480 u102 102),Z7829,(R u79 Z746 79)⟩,⟨Z1617,(R (R Z5708 u100 100) u102 102),Z1617,Z1617⟩,⟨Z2384,(R Z6666 u118 118),Z2384,Z2384⟩,⟨Z3201,(R (R Z7211 u82 82) u88 88),Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3460,(R Z7397 u118 118),(R u1 Z44 1)⟩,⟨Z1006,(R (R Z4838 u8 8) u72 72),Z1006,Z1006⟩,⟨Z1917,Z5870,Z1917,Z1917⟩,⟨(R u113 Z2634 113),Z6821,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u1 Z414 1),Z3672,(R (R (R Z7560 u44 44) u88 88) u108 108),(R u1 Z414 1)⟩,⟨(R u90 Z1320 90),Z5066,(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨(R (R (R Z2082 u72 72) u100 100) u102 102),(R Z6174 u82 82),(R (R (R Z2082 u72 72) u100 100) u102 102),(R (R (R Z2082 u72 72) u100 100) u102 102)⟩,⟨Z2871,(R Z6947 u88 88),Z2871,Z2871⟩⟩,⟨⟨(R u79 Z648 79),Z3854,Z7737,(R u79 Z648 79)⟩,⟨Z1469,(R Z5276 u100 100),Z1469,Z1469⟩,⟨Z2295,Z6478,Z2295,Z2295⟩,⟨(R u127 Z3061 127),(R (R Z7093 u88 88) u118 118),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),(R Z4619 u102 102),(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5747,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6706,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3233 63),(R (R (R Z7243 u44 44) u82 82) u108 108),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3522,(R Z7488 u118 118),(R u65 Z118 65)⟩,⟨(R u86 Z1057 86),(R (R Z4857 u8 8) u72 72),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z1936,Z5999,Z1936,Z1936⟩,⟨Z2680,(R Z6846 u118 118),Z2680,Z2680⟩⟩,⟨⟨(R (R Z480 u12 12) u26 26),Z3706,(R (R (R Z7625 u44 44) u108 108) u118 118),(R (R Z480 u12 12) u26 26)⟩,⟨Z1356,(R (R Z5148 u100 100) u102 102),Z1356,Z1356⟩,⟨Z2121,(R Z6223 u82 82),Z2121,Z2121⟩,⟨(R u49 Z2920 49),Z6993,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z703,Z3883,(R Z7766 u118 118),Z703⟩,⟨Z1503,Z5311,Z1503,Z1503⟩,⟨Z2343,Z6555,Z2343,Z2343⟩,⟨Z3108,Z7152,Z3108,Z3108⟩⟩,⟨⟨Z922,(R (R Z4756 u8 8) u72 72),Z922,Z922⟩,⟨(R (R Z1760 u100 100) u102 102),(R Z5771 u100 100),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u49 Z2509 49),Z6738,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3260 127),(R Z7268 u82 82),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u100 100),Z3587,(R (R Z7520 u88 88) u118 118),(R (R Z190 u72 72) u100 100)⟩,⟨Z1153,(R (R (R Z4873 u8 8) u72 72) u102 102),Z1153,Z1153⟩,⟨Z2007,Z6054,Z2007,Z2007⟩,⟨(R u49 Z2717 49),Z6873,(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R u90 Z504 90),Z3758,(R (R Z7662 u44 44) u108 108),(R u90 Z504 90)⟩,⟨Z1393,Z5177,Z1393,Z1393⟩,⟨Z2154,(R Z6342 u118 118),Z2154,Z2154⟩,⟨Z2977,(R (R Z7022 u44 44) u108 108),Z2977,Z2977⟩⟩,⟨⟨Z719,(R (R Z4034 u8 8) u72 72),Z7802,Z719⟩,⟨(R u86 Z1541 86),(R Z5616 u100 100),(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨Z2361,Z6607,Z2361,Z2361⟩,⟨(R u127 Z3154 127),(R Z7178 u82 82),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z961,(R (R Z4776 u8 8) u72 72),Z961,Z961⟩,⟨Z1809,(R Z5801 u102 102),Z1809,Z1809⟩,⟨(R u113 Z2534 113),(R Z6756 u82 82),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3293 127),(R (R Z7292 u82 82) u118 118),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u127 Z3298 127),(R (R (R Z7315 u44 44) u88 88) u108 108),(R u1 Z6 1)⟩,⟨Z966,(R (R Z4781 u8 8) u72 72),Z966,Z966⟩,⟨(R Z1815 u100 100),(R Z5810 u102 102),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2541,(R (R Z6762 u82 82) u118 118),Z2541,Z2541⟩⟩,⟨⟨(R u65 Z221 65),Z3596,(R (R (R Z7526 u44 44) u88 88) u108 108),(R u65 Z221 65)⟩,⟨(R Z1177 u88 88),(R (R Z4880 u8 8) u72 72),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2016,(R (R Z6082 u44 44) u108 108),Z2016,Z2016⟩,⟨(R u113 Z2744 113),Z6878,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z3763,(R Z7671 u118 118),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1412,Z5189,Z1412,Z1412⟩,⟨Z2168,(R Z6366 u88 88),Z2168,Z2168⟩,⟨Z2994,Z7031,Z2994,Z2994⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z4048 u8 8) u72 72),(R (R Z7811 u44 44) u108 108),(R u15 Z727 15)⟩,⟨(R u86 Z1546 86),Z5638,(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨Z2366,Z6619,Z2366,Z2366⟩,⟨(R u127 Z3166 127),(R (R Z7186 u82 82) u118 118),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3376,(R (R Z7365 u44 44) u108 108),(R u65 Z30 65)⟩,⟨Z983,(R (R Z4826 u8 8) u72 72),Z983,Z983⟩,⟨Z1879,Z5850,Z1879,Z1879⟩,⟨(R u49 Z2597 49),(R (R (R Z6801 u44 44) u88 88) u108 108),(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R u86 Z290 86),Z3642,(R Z7548 u88 88),(R u86 Z290 86)⟩,⟨(R Z1260 u26 26),(R (R Z4898 u8 8) u72 72),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2044,Z6142,Z2044,Z2044⟩,⟨(R u127 Z2834 127),(R (R Z6903 u82 82) u88 88),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R (R u76 Z614 76) u108 108),Z3814,(R (R Z7707 u44 44) u108 108),(R (R u76 Z614 76) u108 108)⟩,⟨(R u90 Z1435 90),(R Z5259 u102 102),(R u90 Z1435 90),(R u90 Z1435 90)⟩,⟨(R Z2212 u44 44),(R (R Z6430 u44 44) u108 108),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u63 Z3019 63),Z7062,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u79 Z751 79),(R Z4574 u100 100),(R (R (R Z7835 u44 44) u108 108) u118 118),(R u79 Z751 79)⟩,⟨Z1630,(R Z5719 u102 102),Z1630,Z1630⟩,⟨(R Z2395 u102 102),(R (R Z6678 u44 44) u108 108),(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨Z3213,(R Z7220 u82 82),Z3213,Z3213⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3491,(R (R Z7409 u88 88) u118 118),(R u65 Z66 65)⟩,⟨(R Z1020 u82 82),(R (R Z4846 u8 8) u72 72),(R Z1020 u82 82),(R Z1020 u82 82)⟩,⟨Z1923,(R Z5947 u118 118),Z1923,Z1923⟩,⟨Z2653,Z6829,Z2653,Z2653⟩⟩,⟨⟨(R u65 Z434 65),Z3686,(R Z7565 u88 88),(R u65 Z434 65)⟩,⟨(R u90 Z1330 90),Z5090,(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨Z2090,(R Z6194 u82 82),Z2090,Z2090⟩,⟨Z2883,(R Z6955 u88 88),Z2883,Z2883⟩⟩,⟨⟨(R u79 Z660 79),Z3863,(R (R Z7749 u44 44) u108 108),(R u79 Z660 79)⟩,⟨Z1481,(R Z5283 u102 102),Z1481,Z1481⟩,⟨Z2319,Z6495,Z2319,Z2319⟩,⟨Z3075,Z7130,Z3075,Z3075⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4658,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1712,(R (R Z5756 u100 100) u102 102),Z1712,Z1712⟩,⟨(R Z2476 u44 44),Z6723,(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨(R u63 Z3242 63),(R Z7250 u82 82),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3547,(R Z7498 u88 88),(R u65 Z130 65)⟩,⟨(R u86 Z1110 86),(R (R (R Z4862 u8 8) u72 72) u100 100),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z1941,Z6014,Z1941,Z1941⟩,⟨Z2691,Z6856,Z2691,Z2691⟩⟩,⟨⟨(R u76 Z486 76),Z3733,Z7644,(R u76 Z486 76)⟩,⟨Z1369,(R Z5155 u100 100),Z1369,Z1369⟩,⟨Z2133,(R (R Z6274 u44 44) u108 108),Z2133,Z2133⟩,⟨(R u113 Z2946 113),(R Z6999 u118 118),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z708,(R (R Z3992 u8 8) u72 72),(R Z7780 u118 118),Z708⟩,⟨Z1529,Z5457,Z1529,Z1529⟩,⟨Z2350,Z6566,Z2350,Z2350⟩,⟨Z3119,Z7157,Z3119,Z3119⟩⟩,⟨⟨Z937,(R (R Z4762 u8 8) u72 72),Z937,Z937⟩,⟨Z1770,(R Z5781 u100 100),Z1770,Z1770⟩,⟨(R u49 Z2518 49),(R (R Z6743 u44 44) u108 108),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3266 63),(R (R Z7276 u82 82) u118 118),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3317,Z7322,(R u1 Z18 1)⟩,⟨Z971,(R (R Z4801 u8 8) u72 72),Z971,Z971⟩,⟨Z1822,(R Z5816 u102 102),Z1822,Z1822⟩,⟨(R u49 Z2545 49),Z6773,(R u49 Z2545 49),(R u49 Z2545 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3615,(R Z7530 u88 88),(R u65 Z232 65)⟩,⟨Z1189,(R (R Z4886 u8 8) u72 72),Z1189,Z1189⟩,⟨Z2025,Z6098,Z2025,Z2025⟩,⟨Z2761,(R Z6883 u118 118),Z2761,Z2761⟩⟩,⟨⟨(R u79 Z555 79),Z3771,(R (R (R Z7680 u44 44) u108 108) u118 118),(R u79 Z555 79)⟩,⟨(R u90 Z1421 90),Z5235,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2172,(R Z6379 u88 88),Z2172,Z2172⟩,⟨(R u90 Z3001 90),(R Z7037 u82 82),(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨(R u15 Z735 15),Z4176,(R Z7821 u118 118),(R u15 Z735 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5654 u102 102),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2370,(R (R Z6636 u44 44) u108 108),Z2370,Z2370⟩,⟨Z3194,(R (R Z7203 u82 82) u88 88),Z3194,Z3194⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3417,(R (R Z7383 u44 44) u108 108),(R u1 Z37 1)⟩,⟨Z987,(R (R Z4830 u8 8) u72 72),Z987,Z987⟩,⟨Z1893,Z5857,Z1893,Z1893⟩,⟨(R u49 Z2610 49),(R Z6805 u88 88),(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u79 Z340 79),Z3651,(R (R (R Z7552 u44 44) u88 88) u108 108),(R u79 Z340 79)⟩,⟨(R u90 Z1267 90),(R (R Z4902 u8 8) u72 72),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R Z2053 u8 8),(R (R Z6151 u44 44) u108 108),(R Z2053 u8 8),(R Z2053 u8 8)⟩,⟨(R u127 Z2846 127),(R (R (R Z6912 u44 44) u82 82) u108 108),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z618,Z3829,(R (R Z7718 u44 44) u108 108),Z618⟩,⟨(R u76 Z1439 76),Z5266,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2231,(R Z6442 u118 118),Z2231,Z2231⟩,⟨(R u63 Z3037 63),(R Z7085 u88 88),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z758,(R Z4600 u102 102),(R (R Z7845 u44 44) u108 108),Z758⟩,⟨Z1655,(R Z5724 u102 102),Z1655,Z1655⟩,⟨(R Z2400 u102 102),(R (R Z6686 u44 44) u108 108),(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨(R Z3224 u118 118),(R Z7229 u82 82),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩⟩,⟨⟨⟨Z88,Z3498,Z7461,Z88⟩,⟨(R Z1044 u22 22),(R (R (R Z4850 u8 8) u72 72) u102 102),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z1929,(R Z5963 u82 82),Z1929,Z1929⟩,⟨Z2666,Z6836,Z2666,Z2666⟩⟩,⟨⟨(R u65 Z446 65),Z3694,Z7591,(R u65 Z446 65)⟩,⟨(R u90 (R Z1338 u82 82) 90),(R Z5118 u102 102),(R u90 (R Z1338 u82 82) 90),(R u90 (R Z1338 u82 82) 90)⟩,⟨Z2107,(R Z6210 u82 82),Z2107,Z2107⟩,⟨(R Z2906 u118 118),Z6975,(R Z2906 u118 118),(R Z2906 u118 118)⟩⟩,⟨⟨Z689,Z3873,(R (R Z7754 u44 44) u108 108),Z689⟩,⟨Z1493,Z5296,Z1493,Z1493⟩,⟨Z2329,Z6522,Z2329,Z2329⟩,⟨(R Z3094 u44 44),(R (R Z7140 u44 44) u108 108),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4696,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1727,(R (R Z5760 u100 100) u102 102),Z1727,Z1727⟩,⟨Z2494,Z6728,Z2494,Z2494⟩,⟨(R u127 Z3250 127),(R (R Z7255 u82 82) u118 118),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u12 12),Z3559,(R Z7506 u88 88),(R (R Z163 u8 8) u12 12)⟩,⟨(R (R (R u86 Z1126 86) u88 88) u118 118),(R (R (R Z4866 u8 8) u72 72) u100 100),(R (R (R u86 Z1126 86) u88 88) u118 118),(R (R (R u86 Z1126 86) u88 88) u118 118)⟩,⟨Z1946,(R Z6023 u118 118),Z1946,Z1946⟩,⟨(R Z2697 u100 100),Z6863,(R Z2697 u100 100),(R Z2697 u100 100)⟩⟩,⟨⟨(R u76 Z496 76),Z3742,Z7649,(R u76 Z496 76)⟩,⟨Z1376,(R Z5160 u102 102),Z1376,Z1376⟩,⟨Z2141,Z6311,Z2141,Z2141⟩,⟨(R u113 Z2955 113),(R (R Z7011 u44 44) u108 108),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z712,(R (R Z4007 u8 8) u72 72),(R (R Z7788 u44 44) u108 108),Z712⟩,⟨(R u90 Z1533 90),Z5505,(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨Z2354,(R (R Z6582 u44 44) u108 108),Z2354,Z2354⟩,⟨(R Z3123 u108 108),(R (R (R Z7165 u44 44) u108 108) u118 118),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨Z941,(R (R Z4767 u8 8) u72 72),Z941,Z941⟩,⟨Z1785,(R Z5786 u100 100),Z1785,Z1785⟩,⟨(R u113 Z2527 113),Z6747,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3270 63),(R (R (R Z7284 u44 44) u82 82) u108 108),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3324,Z7344,(R u65 Z22 65)⟩,⟨Z975,(R (R Z4805 u8 8) u72 72),Z975,Z975⟩,⟨Z1830,Z5827,Z1830,Z1830⟩,⟨(R u49 Z2549 49),(R Z6777 u118 118),(R u49 Z2549 49),(R u49 Z2549 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3619,(R Z7539 u88 88),(R u65 Z239 65)⟩,⟨(R (R Z1205 u8 8) u22 22),(R (R Z4890 u8 8) u72 72),(R (R Z1205 u8 8) u22 22),(R (R Z1205 u8 8) u22 22)⟩,⟨Z2030,(R Z6114 u88 88),Z2030,Z2030⟩,⟨(R Z2776 u22 22),Z6890,(R Z2776 u22 22),(R Z2776 u22 22)⟩⟩,⟨⟨(R u76 Z594 76),Z3794,Z7688,(R u76 Z594 76)⟩,⟨(R u76 Z1426 76),Z5244,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2182,(R Z6390 u88 88),Z2182,Z2182⟩,⟨(R u90 Z3006 90),(R (R (R Z7048 u44 44) u82 82) u108 108),(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨(R u79 Z743 79),Z4232,(R (R (R Z7825 u44 44) u108 108) u118 118),(R u79 Z743 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5694,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2378,Z6659,Z2378,Z2378⟩,⟨Z3198,(R (R Z7207 u82 82) u88 88),Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3452,(R (R (R Z7390 u44 44) u108 108) u118 118),(R u1 Z41 1)⟩,⟨Z995,(R (R Z4835 u8 8) u72 72),Z995,Z995⟩,⟨Z1911,Z5864,Z1911,Z1911⟩,⟨(R u113 Z2624 113),Z6818,(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨(R u79 Z346 79),Z3665,(R (R (R Z7557 u44 44) u88 88) u108 108),(R u79 Z346 79)⟩,⟨(R u90 Z1315 90),Z5062,(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨(R (R (R Z2078 u72 72) u100 100) u102 102),(R Z6162 u118 118),(R (R (R Z2078 u72 72) u100 100) u102 102),(R (R (R Z2078 u72 72) u100 100) u102 102)⟩,⟨(R u127 Z2852 127),Z6922,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u79 Z645 79),Z3847,(R (R Z7726 u44 44) u108 108),(R u79 Z645 79)⟩,⟨Z1464,(R Z5273 u100 100),Z1464,Z1464⟩,⟨(R Z2238 u108 108),(R (R Z6474 u44 44) u108 108),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 Z3051 127),(R (R (R Z7090 u44 44) u88 88) u108 108),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R Z4610 u102 102),(R Z7849 u118 118),(R u79 (R u76 Z785 76) 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5739,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6695 u118 118),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R Z3228 u118 118),(R Z7235 u82 82),(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3517,(R (R Z7479 u44 44) u108 108),(R u65 Z115 65)⟩,⟨(R u86 Z1051 86),(R (R Z4854 u8 8) u72 72),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z1933,Z5990,Z1933,Z1933⟩,⟨Z2671,(R (R Z6843 u44 44) u108 108),Z2671,Z2671⟩⟩,⟨⟨(R u65 Z452 65),Z3701,(R (R Z7613 u44 44) u108 108),(R u65 Z452 65)⟩,⟨Z1343,Z5136,Z1343,Z1343⟩,⟨Z2112,(R Z6218 u82 82),Z2112,Z2112⟩,⟨(R Z2910 u88 88),Z6985,(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨Z696,Z3880,(R (R Z7762 u44 44) u108 108),Z696⟩,⟨Z1497,Z5306,Z1497,Z1497⟩,⟨Z2339,Z6546,Z2339,Z2339⟩,⟨Z3099,(R (R Z7147 u44 44) u108 108),Z3099,Z3099⟩⟩,⟨⟨(R Z888 u26 26),(R (R Z4751 u8 8) u72 72),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z1737,(R Z5766 u100 100),Z1737,Z1737⟩,⟨(R Z2502 u108 108),Z6735,(R Z2502 u108 108),(R Z2502 u108 108)⟩,⟨(R u127 Z3256 127),(R Z7262 u82 82),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u12 12),Z3575,(R Z7512 u88 88),(R (R Z167 u8 8) u12 12)⟩,⟨Z1130,(R (R (R Z4870 u8 8) u72 72) u102 102),Z1130,Z1130⟩,⟨Z2002,Z6042,Z2002,Z2002⟩,⟨(R u49 Z2706 49),(R Z6867 u118 118),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u76 Z500 76),Z3747,Z7657,(R u76 Z500 76)⟩,⟨Z1389,Z5166,Z1389,Z1389⟩,⟨Z2145,(R (R Z6330 u44 44) u108 108),Z2145,Z2145⟩,⟨Z2965,Z7018,Z2965,Z2965⟩⟩,⟨⟨Z716,(R (R Z4020 u8 8) u72 72),(R (R Z7798 u44 44) u108 108),Z716⟩,⟨(R u90 (R u86 Z1537 86) 90),(R Z5599 u102 102),(R u90 (R u86 Z1537 86) 90),(R u90 (R u86 Z1537 86) 90)⟩,⟨Z2358,(R Z6595 u118 118),Z2358,Z2358⟩,⟨(R u127 Z3151 127),(R Z7172 u118 118),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z951,(R (R Z4773 u8 8) u72 72),Z951,Z951⟩,⟨Z1789,(R Z5795 u102 102),Z1789,Z1789⟩,⟨(R u113 Z2531 113),(R Z6753 u82 82),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3274 63),(R Z7289 u82 82),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3352,(R (R Z7357 u44 44) u108 108),(R u65 Z26 65)⟩,⟨Z979,(R (R Z4809 u8 8) u72 72),Z979,Z979⟩,⟨(R Z1843 u44 44),Z5843,(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨(R u113 Z2570 113),(R Z6796 u88 88),(R u113 Z2570 113),(R u113 Z2570 113)⟩⟩,⟨⟨(R (R Z271 u8 8) u22 22),Z3635,(R (R Z7544 u88 88) u118 118),(R (R Z271 u8 8) u22 22)⟩,⟨Z1254,(R (R Z4894 u8 8) u72 72),Z1254,Z1254⟩,⟨Z2035,Z6130,Z2035,Z2035⟩,⟨Z2806,(R (R Z6896 u44 44) u108 108),Z2806,Z2806⟩⟩,⟨⟨(R u76 Z605 76),Z3800,(R Z7695 u118 118),(R u76 Z605 76)⟩,⟨(R u90 Z1431 90),(R Z5249 u102 102),(R u90 Z1431 90),(R u90 Z1431 90)⟩,⟨(R Z2186 u108 108),Z6402,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u90 Z3010 90),(R Z7052 u82 82),(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨(R u79 Z747 79),Z4511,(R Z7830 u118 118),(R u79 Z747 79)⟩,⟨Z1623,(R Z5713 u100 100),Z1623,Z1623⟩,⟨Z2386,(R Z6667 u118 118),Z2386,Z2386⟩,⟨Z3202,(R (R Z7212 u82 82) u88 88),Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3465,(R Z7401 u88 88),(R u1 Z45 1)⟩,⟨Z1016,(R (R (R Z4839 u8 8) u72 72) u100 100),Z1016,Z1016⟩,⟨(R Z1918 u102 102),Z5872,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u113 Z2635 113),Z6822,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u1 Z415 1),Z3680,(R Z7561 u88 88),(R u1 Z415 1)⟩,⟨(R u90 Z1321 90),Z5069,(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨Z2083,(R Z6175 u82 82),Z2083,Z2083⟩,⟨Z2872,(R Z6949 u88 88),Z2872,Z2872⟩⟩,⟨⟨(R u79 Z656 79),Z3858,Z7740,(R u79 Z656 79)⟩,⟨Z1470,(R Z5278 u102 102),Z1470,Z1470⟩,⟨Z2300,Z6482,Z2300,Z2300⟩,⟨(R u127 Z3062 127),(R Z7094 u88 88),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),(R Z4620 u102 102),(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5750,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6713,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3235 63),(R Z7245 u82 82),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3525,(R Z7491 u88 88),(R u65 Z126 65)⟩,⟨(R u86 Z1058 86),(R (R Z4858 u8 8) u72 72),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z1937,Z6006,Z1937,Z1937⟩,⟨Z2682,Z6847,Z2682,Z2682⟩⟩,⟨⟨(R (R Z482 u12 12) u26 26),Z3707,(R (R Z7626 u44 44) u108 108),(R (R Z482 u12 12) u26 26)⟩,⟨Z1363,(R Z5149 u100 100),Z1363,Z1363⟩,⟨Z2122,(R (R Z6226 u82 82) u118 118),Z2122,Z2122⟩,⟨(R u49 Z2921 49),Z6994,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z704,Z3884,Z7767,Z704⟩,⟨Z1504,Z5312,Z1504,Z1504⟩,⟨Z2344,Z6558,Z2344,Z2344⟩,⟨Z3110,(R (R Z7153 u44 44) u108 108),Z3110,Z3110⟩⟩,⟨⟨Z925,(R (R Z4757 u8 8) u72 72),Z925,Z925⟩,⟨(R (R Z1761 u100 100) u102 102),(R Z5772 u100 100),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u49 Z2510 49),Z6739,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3261 127),(R (R Z7270 u82 82) u118 118),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨Z194,Z3589,(R Z7522 u88 88),Z194⟩,⟨Z1155,(R (R (R Z4874 u8 8) u72 72) u102 102),Z1155,Z1155⟩,⟨Z2009,Z6062,Z2009,Z2009⟩,⟨(R u49 Z2719 49),(R (R Z6874 u44 44) u108 108),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u90 Z505 90),Z3759,Z7663,(R u90 Z505 90)⟩,⟨Z1394,Z5178,Z1394,Z1394⟩,⟨Z2155,Z6346,Z2155,Z2155⟩,⟨Z2986,(R (R Z7027 u44 44) u108 108),Z2986,Z2986⟩⟩,⟨⟨Z720,(R (R Z4036 u8 8) u72 72),(R (R Z7803 u44 44) u108 108),Z720⟩,⟨Z1542,(R Z5621 u102 102),Z1542,Z1542⟩,⟨Z2362,(R (R Z6610 u44 44) u108 108),Z2362,Z2362⟩,⟨(R u127 Z3162 127),(R Z7181 u82 82),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z962,(R (R Z4777 u8 8) u72 72),Z962,Z962⟩,⟨Z1810,(R Z5803 u102 102),Z1810,Z1810⟩,⟨(R u113 Z2535 113),(R Z6757 u82 82),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3294 127),(R Z7308 u88 88),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37147 ok37147)
