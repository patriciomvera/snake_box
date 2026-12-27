import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1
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
private def s32036 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3244301) (lf 7748398213060121411620) (lf 57349)) (node (lf 8117414157133615890572) (lf 837765192095219747) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1459221259480481796) (lf 117660227125306) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16040911015) (lf 103360468844592) (lf 16040911015) (lf 16040911015))) (node (node (lf 9731907719) (lf 3473729) (lf 801731996492890150) (lf 9731907719)) (node (lf 127005338443943) (lf 981902379597906006) (lf 127005338443943) (lf 127005338443943)) (node (lf 113813078204559) (lf 1008919572671742004) (lf 113813078204559) (lf 113813078204559)) (node (lf 16040911023) (lf 120952655151172) (lf 16040911023) (lf 16040911023))) (node (node (lf 44533509398543) (lf 3342701) (lf 114354578554928) (lf 44533509398543)) (node (lf 1089971177395601554) (lf 7600923328666862616592) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 65426915254343) (lf 1099000913752653832) (lf 65426915254343) (lf 65426915254343)) (node (lf 9150697582724241866934) (lf 74771354484744) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 14429642887) (lf 963877533110681628) (lf 1098981670956597308) (lf 14429642887)) (node (lf 67623924883483) (lf 12215189558) (lf 67623924883483) (lf 67623924883483)) (node (lf 778327) (lf 860290893927120932) (lf 778327) (lf 778327)) (node (lf 1056879) (lf 738671707312914452) (lf 1056879) (lf 1056879)))) (node (node (node (lf 1204363) (lf 3440925) (lf 801730898189238308) (lf 1204363)) (node (lf 1826971) (lf 138551552344116) (lf 1826971) (lf 1826971)) (node (lf 1712327) (lf 136353267253326) (lf 1712327) (lf 1712327)) (node (lf 1117024664420122792) (lf 860290894866645042) (lf 1117024664420122792) (lf 1117024664420122792))) (node (node (lf 5033271307) (lf 3195211) (lf 846770192460939306) (lf 5033271307)) (node (lf 11342749833) (lf 1117024657037197379) (lf 11342749833) (lf 11342749833)) (node (lf 15101206735) (lf 9298167921729048674362) (lf 15101206735) (lf 15101206735)) (node (lf 1153054011731837136) (lf 936859779543466058) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 720655664502898824) (lf 3506553) (lf 1062970465587003440) (lf 720655664502898824)) (node (lf 31339638464533) (lf 11275567132) (lf 31339638464533) (lf 31339638464533)) (node (lf 189124053827673) (lf 891789698409218060) (lf 189124053827673) (lf 189124053827673)) (node (lf 1153058410315284664) (lf 936823495189987336) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1946378259) (lf 102265857007674) (lf 1098989367538040900) (lf 1946378259)) (node (lf 68723839311931) (lf 117659019165748) (lf 68723839311931) (lf 68723839311931)) (node (lf 9445746397716005126304) (lf 990882084351082532) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 2056415) (lf 846758097833033748) (lf 2056415) (lf 2056415)))) (node (node (node (lf 4630814725) (lf 3211559) (lf 7453331372673524531236) (lf 4630814725)) (node (lf 15100813469) (lf 963877535123947578) (lf 15100813469) (lf 15100813469)) (node (lf 14698504331) (lf 864786790262145070) (lf 14698504331) (lf 14698504331)) (node (lf 16846250155) (lf 122607895085112) (lf 16846250155) (lf 16846250155))) (node (node (lf 1206973497100812292) (lf 3277139) (lf 945849385739649066) (lf 1206973497100812292)) (node (lf 1433647) (lf 927833891879370768) (lf 1433647) (lf 1433647)) (node (lf 16174948497) (lf 8265123247394833252438) (lf 16174948497) (lf 16174948497)) (node (lf 2007157) (lf 1099000918718709842) (lf 2007157) (lf 2007157))) (node (node (lf 14161191059) (lf 13086654499) (lf 97862441009202) (lf 14161191059)) (node (lf 101717107957927) (lf 131951865233436) (lf 101717107957927) (lf 101717107957927)) (node (lf 9224371956933029675162) (lf 1004396185324437524) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2072701) (lf 738667310608580620) (lf 2072701) (lf 2072701))) (node (node (lf 14698373275) (lf 13087653934) (lf 990907372917162066) (lf 14698373275)) (node (lf 138551150198940) (lf 1008926174573494362) (lf 138551150198940) (lf 138551150198940)) (node (lf 1990887) (lf 1004406082137194534) (lf 1990887) (lf 1990887)) (node (lf 8657969249) (lf 7305739396888977145876) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 11208302727) (lf 3277107) (lf 8707755005684329529380) (lf 11208302727)) (node (lf 1351717) (lf 1008913531800387648) (lf 1351717) (lf 1351717)) (node (lf 129757137731786) (lf 8855364992568851546158) (lf 129757137731786) (lf 129757137731786)) (node (lf 16175177957) (lf 1004418178241675324) (lf 16175177957) (lf 16175177957))) (node (node (lf 3154239499) (lf 3375457) (lf 891813885987192880) (lf 3154239499)) (node (lf 8781505959233624260750) (lf 136349106503696) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 133605092909203) (lf 105012487651336) (lf 133605092909203) (lf 133605092909203)) (node (lf 16980549861) (lf 6051198663690790535176) (lf 16980549861) (lf 16980549861))) (node (node (lf 10537312403) (lf 963877532305375248) (lf 990893079265837112) (lf 10537312403)) (node (lf 66524816023605) (lf 8043618171436002656284) (lf 66524816023605) (lf 66524816023605)) (node (lf 14832853149) (lf 990873288258060308) (lf 14832853149) (lf 14832853149)) (node (lf 139105067180221) (lf 7674674273965792755724) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 103914386186381) (lf 14362894422) (lf 103914386186381) (lf 103914386186381)) (node (lf 869299194305118368) (lf 12214255668) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1941733) (lf 1004403883382341674) (lf 1941733) (lf 1941733)) (node (lf 3219847) (lf 7453376399873705295892) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 90119) (lf 3375377) (lf 846766893926055972) (lf 90119)) (node (lf 221207) (lf 878307492130979886) (lf 221207) (lf 221207)) (node (lf 47834057990151) (lf 138550948364346) (lf 47834057990151) (lf 47834057990151)) (node (lf 16712081639) (lf 108864469516336) (lf 16712081639) (lf 16712081639))) (node (node (lf 9731907717) (lf 3178821) (lf 891803990382477350) (lf 9731907717)) (node (lf 6715398561535624495238) (lf 1117010368419266646) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 8781650092566125265038) (lf 8855301946572114755638) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 62129856946225) (lf 129757338239044) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 26940249612297) (lf 3457393) (lf 129749620391984) (lf 26940249612297)) (node (lf 31339638579237) (lf 9150449830861283524624) (lf 31339638579237) (lf 31339638579237)) (node (lf 103367511432038939215151126) (lf 738667311078342668) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 13872528070710259515480) (lf 1098953083654111240) (lf 13872528070710259515480) (lf 13872528070710259515480))) (node (node (lf 12416376969) (lf 1116978477548199964) (lf 7748542341442337062972) (lf 12416376969)) (node (lf 103916399648939) (lf 14362673238) (lf 103916399648939) (lf 103916399648939)) (node (lf 1827031) (lf 122606552907812) (lf 1827031) (lf 1827031)) (node (lf 1007711) (lf 738671708655091732) (lf 1007711) (lf 1007711)))) (node (node (node (lf 1597587) (lf 3408159) (lf 801730899531415588) (lf 1597587)) (node (lf 1564815) (lf 963870386754863158) (lf 1564815) (lf 1564815)) (node (lf 1663051) (lf 123159932829786) (lf 1663051) (lf 1663051)) (node (lf 7315742795) (lf 122607492431922) (lf 7315742795) (lf 7315742795))) (node (node (lf 11476770955) (lf 3342667) (lf 93464394334250) (lf 11476770955)) (node (lf 32438747488267) (lf 756690508969115664) (lf 32438747488267) (lf 32438747488267)) (node (lf 16174948559) (lf 8043744292016778559552) (lf 16174948559) (lf 16174948559)) (node (lf 8255332435) (lf 1062960569982378058) (lf 8255332435) (lf 8255332435))) (node (node (lf 936836693155217544) (lf 3375485) (lf 828760192534904882) (lf 936836693155217544)) (node (lf 64325524299813) (lf 1008898685977493532) (lf 64325524299813) (lf 64325524299813)) (node (lf 51133398212635) (lf 1004418175020449804) (lf 51133398212635) (lf 51133398212635)) (node (lf 8389615675) (lf 6936642381429482881036) (lf 8389615675) (lf 8389615675))) (node (node (lf 3959644179) (lf 117659019796566) (lf 1098992666072973380) (lf 3959644179)) (node (lf 35738221977629) (lf 864791195288076342) (lf 35738221977629) (lf 35738221977629)) (node (lf 942181) (lf 1062972118612672548) (lf 942181) (lf 942181)) (node (lf 2023615) (lf 990873288056373268) (lf 2023615) (lf 2023615)))) (node (node (node (lf 10000375941) (lf 3162411) (lf 8707709969688055742500) (lf 10000375941)) (node (lf 12953329809) (lf 1080966176089964602) (lf 12953329809) (lf 12953329809)) (node (lf 129206509461643) (lf 8855256906177794457646) (lf 129206509461643) (lf 129206509461643)) (node (lf 68727060930667) (lf 1004418177973239864) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 86321394720907) (lf 3490135) (lf 1098971775352111146) (lf 86321394720907)) (node (lf 25841409253391) (lf 1080956279210246160) (lf 25841409253391) (lf 25841409253391)) (node (lf 12470512453668972421186) (lf 9150666047623862812768) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 68727597867061) (lf 134148203995224) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 14161436819) (lf 107213659176976) (lf 9002902918560800620594) (lf 14161436819)) (node (lf 135802102669479) (lf 7084333436405832597532) (lf 135802102669479) (lf 135802102669479)) (node (lf 68725987057755) (lf 828743699524943892) (lf 68725987057755) (lf 68725987057755)) (node (lf 68727329366109) (lf 846753699786522636) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 51129237069837) (lf 1597492) (lf 51129237069837) (lf 51129237069837)) (node (lf 516151) (lf 1117024660258488432) (lf 516151) (lf 516151)) (node (lf 1925315) (lf 1004413778718703654) (lf 1925315) (lf 1925315)) (node (lf 17249050865) (lf 8707691946493453205524) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 11208417415) (lf 3424567) (lf 7748569349845961801764) (lf 11208417415)) (node (lf 10773348927598900822020) (lf 963883583041880142) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 129757137682572) (lf 9150566940944269787182) (lf 129757137682572) (lf 129757137682572)) (node (lf 1957999) (lf 1099000917242314812) (lf 1957999) (lf 1957999))) (node (node (lf 9731956871) (lf 3490145) (lf 101160975794224) (lf 9731956871)) (node (lf 62126769446929) (lf 7895990169053459496976) (lf 62126769446929) (lf 62126769446929)) (node (lf 16443400341) (lf 105012487815176) (lf 16443400341) (lf 16443400341)) (node (lf 8121147447) (lf 9002677715489687502856) (lf 8121147447) (lf 8121147447))) (node (node (lf 10537312389) (lf 1080953530431176720) (lf 891813887195267128) (lf 10537312389)) (node (lf 136902151184567) (lf 9150449837458353291292) (lf 136902151184567) (lf 136902151184567)) (node (lf 1843421) (lf 1099000914557960212) (lf 1843421) (lf 1843421)) (node (lf 141304224522429) (lf 7748479264659274694668) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 103914654638221) (lf 15033983072) (lf 103914654638221) (lf 103914654638221)) (node (lf 1153027620231119008) (lf 14362001460) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 15906676901) (lf 891806191083634730) (lf 15906676901) (lf 15906676901)) (node (lf 3318163) (lf 9002947938064399990804) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1138821) (lf 3391763) (lf 936838887815643172) (lf 1138821)) (node (lf 1319067) (lf 1080971124630487086) (lf 1319067) (lf 1319067)) (node (lf 12027736546106338197510) (lf 123158187999296) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16712081637) (lf 14965997616) (lf 16712081637) (lf 16712081637))) (node (node (lf 11342585993) (lf 3293509) (lf 6789203551122010554406) (lf 11342585993)) (node (lf 8486322024707295297670) (lf 1080983770423492698) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 53331750412305) (lf 9150666024534118629430) (lf 53331750412305) (lf 53331750412305)) (node (lf 111225898279995991998988336) (lf 909835982755938374) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 82209907429028706310520840) (lf 3178869) (lf 1098987168514752560) (lf 82209907429028706310520840)) (node (lf 33538661834773) (lf 8855401004873196158992) (lf 33538661834773) (lf 33538661834773)) (node (lf 1108007568553951430) (lf 860285394758287372) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 13872528070710259286072) (lf 828737102790721544) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 12416458889) (lf 1376291) (lf 9002956967253887303740) (lf 12416458889)) (node (lf 7010609527555859234970) (lf 16644374648) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 70925010280529) (lf 909817291058266148) (lf 70925010280529) (lf 70925010280529)) (node (lf 115457138689183988937637950) (lf 6936723450620822208532) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 1409359877) (lf 3522847) (lf 7305739405685070168100) (lf 1409359877)) (node (lf 4362346525) (lf 1008913531129298998) (lf 4362346525) (lf 4362346525)) (node (lf 12175256455500754599946) (lf 131956428636256) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 7181262891) (lf 1004417078058942514) (lf 7181262891) (lf 7181262891))) (node (node (lf 11476885643) (lf 3539279) (lf 828755794488393770) (lf 11476885643)) (node (lf 102816082649227) (lf 8264843985735028801552) (lf 102816082649227) (lf 102816082649227)) (node (lf 1843409) (lf 9150666030031676768320) (lf 1843409) (lf 1843409)) (node (lf 16443662547) (lf 122609505861712) (lf 16443662547) (lf 16443662547))) (node (node (lf 5570207763) (lf 3539325) (lf 828760193877082162) (lf 5570207763)) (node (lf 1499191) (lf 10469408796) (lf 1499191) (lf 1499191)) (node (lf 104575551798932480008470554) (lf 1062926485121916940) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 16980599019) (lf 9002677717688710758412) (lf 16980599019) (lf 16980599019))) (node (node (lf 10537361555) (lf 131952670957680) (lf 134148203937860) (lf 10537361555)) (node (lf 106115557187741) (lf 963875884648546368) (lf 106115557187741) (lf 106115557187741)) (node (lf 876579) (lf 860280998456541222) (lf 876579) (lf 876579)) (node (lf 2105473) (lf 6936777493816350752788) (lf 2105473) (lf 2105473)))) (node (node (node (lf 1105927) (lf 3309867) (lf 945846087204765732) (lf 1105927)) (node (lf 303139) (lf 1116999922454822970) (lf 303139) (lf 303139)) (node (lf 14027415693) (lf 7600923345159537033262) (lf 14027415693) (lf 14027415693)) (node (lf 1639371844329750628) (lf 1062972119954849848) (lf 1639371844329750628) (lf 1639371844329750628))) (node (node (lf 9731940485) (lf 3359067) (lf 909824986230177840) (lf 9731940485)) (node (lf 96218744414351) (lf 9664102416) (lf 96218744414351) (lf 96218744414351)) (node (lf 102158438020456222074355730) (lf 14965833791) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 13724936101522781798452) (lf 1099008064269221996) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 29139004465157) (lf 107212047810576) (lf 846777889579302968) (lf 29139004465157)) (node (lf 9076653869361651925158) (lf 9150368772665060474908) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1567320846489067610) (lf 81370236354580) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 114852675792889672658419804) (lf 990868890009862156) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 51131384569877) (lf 13087752250) (lf 51131384569877) (lf 51131384569877)) (node (lf 1564855) (lf 105564793733166) (lf 1564855) (lf 1564855)) (node (lf 8929278100447367282850) (lf 1004423674323501094) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 17249018081) (lf 7674692292762348781588) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 1122313) (lf 3359035) (lf 945846087607533604) (lf 1122313)) (node (lf 125355399856260) (lf 1008919579315667022) (lf 125355399856260) (lf 125355399856260)) (node (lf 61028331806795) (lf 9150666020136072118318) (lf 61028331806795) (lf 61028331806795)) (node (lf 7449731119) (lf 122609103093828) (lf 7449731119) (lf 7449731119))) (node (node (lf 13892706443) (lf 3228003) (lf 103358656905264) (lf 13892706443)) (node (lf 32439150206995) (lf 864770297587728400) (lf 32439150206995) (lf 32439150206995)) (node (lf 134155184259220) (lf 909801897895477256) (lf 134155184259220) (lf 134155184259220)) (node (lf 16712130791) (lf 738665110243147784) (lf 16712130791) (lf 16712130791))) (node (node (lf 5838921751) (lf 1135014318145765392) (lf 936849883469054008) (lf 5838921751)) (node (lf 136902151184553) (lf 9150512887853136592924) (lf 136902151184553) (lf 136902151184553)) (node (lf 15101304989) (lf 1004396186398179364) (lf 15101304989) (lf 15101304989)) (node (lf 139104127525053) (lf 1098955282677530636) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 121506572181645) (lf 16644333688) (lf 121506572181645) (lf 121506572181645)) (node (lf 614467) (lf 16643981364) (lf 614467) (lf 614467)) (node (lf 7986798663) (lf 990896932791222314) (lf 7986798663) (lf 7986798663)) (node (lf 3178761) (lf 6936723459416915230756) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1138823) (lf 3293461) (lf 1062939679261065252) (lf 1138823)) (node (lf 1826977) (lf 117660831105076) (lf 1826977) (lf 1826977)) (node (lf 13893165191) (lf 117661569302606) (lf 13893165191) (lf 13893165191)) (node (lf 2040049) (lf 134153237332016) (lf 2040049) (lf 2040049))) (node (node (lf 1138699) (lf 3227975) (lf 9002857875967457067046) (lf 1138699)) (node (lf 12416524455) (lf 1080987068958376032) (lf 12416524455) (lf 12416524455)) (node (lf 1513262256791076880) (lf 9150512904345811009594) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 16175194321) (lf 1004423676470984774) (lf 16175194321) (lf 16175194321))) (node (node (lf 79724190736521) (lf 3252619) (lf 1098992666072973360) (lf 79724190736521)) (node (lf 64324987412501) (lf 9150593946049359642640) (lf 64324987412501) (lf 64324987412501)) (node (lf 9076798001593970114710) (lf 860290892316508172) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 17249018101) (lf 9002839845076273135624) (lf 17249018101) (lf 17249018101))) (node (node (lf 101165137297544) (lf 107214062026798) (lf 1098987168514752580) (lf 101165137297544)) (node (lf 9224227823600260169882) (lf 864786797241565230) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 106390194929471083827036192) (lf 945860936114782244) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 2105567) (lf 7748398204264028389396) (lf 2105567) (lf 2105567)))) (node (node (node (lf 2483134469) (lf 3260709) (lf 8707691955289546227748) (lf 2483134469)) (node (lf 6510092321) (lf 1135014320695902262) (lf 6510092321) (lf 6510092321)) (node (lf 14698537163) (lf 138554572243056) (lf 14698537163) (lf 14698537163)) (node (lf 15906726059) (lf 1062972119552196658) (lf 15906726059) (lf 15906726059))) (node (node (lf 1155085) (lf 3293521) (lf 9002857878166480322602) (lf 1155085)) (node (lf 1053944579064422562) (lf 783718703803252752) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 15101206673) (lf 9150593980134220103758) (lf 15101206673) (lf 15101206673)) (node (lf 16846315731) (lf 115455096979538) (lf 16846315731) (lf 16846315731))) (node (node (lf 82814444134824463330082835) (lf 3506559) (lf 9002857882564526833714) (lf 82814444134824463330082835)) (node (lf 65424633258023) (lf 113260167282716) (lf 65424633258023) (lf 65424633258023)) (node (lf 121510733373595) (lf 738671709124853780) (lf 121510733373595) (lf 121510733373595)) (node (lf 16846315707) (lf 738667309266403340) (lf 16846315707) (lf 16846315707))) (node (node (lf 12550627475) (lf 138551552704636) (lf 9002956972751445442630) (lf 12550627475)) (node (lf 105565801365660) (lf 1116998271979421760) (lf 105565801365660) (lf 105565801365660)) (node (lf 1990885) (lf 1004400584578973734) (lf 1990885) (lf 1990885)) (node (lf 8658067521) (lf 7748434233061047418900) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 4765048839) (lf 3522863) (lf 7453376408669798318116) (lf 4765048839)) (node (lf 1351843) (lf 963875884313002048) (lf 1351843) (lf 1351843)) (node (lf 15906611409) (lf 8855301942174068244526) (lf 15906611409) (lf 15906611409)) (node (lf 139104396091627) (lf 122608163520572) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 1171471) (lf 3244381) (lf 1062947375842476080) (lf 1171471)) (node (lf 855780147877691534) (lf 113259361976336) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 16309248211) (lf 738665112055087112) (lf 16309248211) (lf 16309248211)) (node (lf 16980549875) (lf 6789032397843495747592) (lf 16980549875) (lf 16980549875))) (node (node (lf 10182836931262867980292) (lf 864780748316999696) (lf 909828284765208632) (lf 10182836931262867980292)) (node (lf 1515577) (lf 864776894657495068) (lf 1515577) (lf 1515577)) (node (lf 15101305051) (lf 936830092729516052) (lf 15101305051) (lf 15101305051)) (node (lf 114852675792886373586534460) (lf 801717704049704972) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 85837127663781805736280076) (lf 13087801408) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 96718788228421268288176160) (lf 123156980039726) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 7315693605) (lf 1098969576328912934) (lf 7315693605) (lf 7315693605)) (node (lf 17248821441) (lf 936830091722784788) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 145136138895364) (lf 3350935) (lf 1062939679261392932) (lf 145136138895364)) (node (lf 10847144912192639614982) (lf 1117005970372755534) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 100949364644900102929465358) (lf 1135009369000722484) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16175194287) (lf 115461539381316) (lf 16175194287) (lf 16175194287))) (node (node (lf 7600842263877932630150) (lf 3195245) (lf 1062952873400696880) (lf 7600842263877932630150)) (node (lf 133603213631667) (lf 7896026197850478526480) (lf 133603213631667) (lf 133603213631667)) (node (lf 1761367) (lf 990866691188293640) (lf 1761367) (lf 1761367)) (node (lf 16577880247) (lf 6789167505832317108232) (lf 16577880247) (lf 16577880247))) (node (node (lf 1761431) (lf 107212853116956) (lf 1098979471933505592) (lf 1761431)) (node (lf 1531963) (lf 8855446047466539712540) (lf 1531963) (lf 1531963)) (node (lf 16980353181) (lf 860285396368900132) (lf 16980353181) (lf 16980353181)) (node (lf 9445872513899808129212) (lf 738671705970737172) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 8117288054694580748428) (lf 16912769148) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1728707) (lf 123157516910646) (lf 1728707) (lf 1728707)) (node (lf 2023655) (lf 122607492284464) (lf 2023655) (lf 2023655)) (node (lf 3293449) (lf 9002758795676143108132) (lf 3293449) (lf 3293449)))))) (node (node (node (node (node (lf 90117) (lf 3260685) (lf 765702102512386084) (lf 90117)) (node (lf 270363) (lf 837765192699297838) (lf 270363) (lf 270363)) (node (lf 1459221259480481796) (lf 123157785346106) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16577781959) (lf 12818350128) (lf 16577781959) (lf 16577781959))) (node (node (lf 11342520455) (lf 3506497) (lf 828753594659766310) (lf 11342520455)) (node (lf 100616656707719) (lf 1008923975214694486) (lf 100616656707719) (lf 100616656707719)) (node (lf 8781650092566125297862) (lf 1080977167783411764) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16040714415) (lf 122610311200836) (lf 16040714415) (lf 16040714415))) (node (node (lf 26939175837705) (lf 3285391) (lf 115454224400432) (lf 26939175837705)) (node (lf 1089973376418857106) (lf 7896071233846752313360) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 48934106488855) (lf 860268902083624972) (lf 48934106488855) (lf 48934106488855)) (node (lf 2039929) (lf 936823494652854280) (lf 2039929) (lf 2039929))) (node (node (lf 14429905047) (lf 981891931620196380) (lf 7453376421863937851452) (lf 14429905047)) (node (lf 94905178124558541550665770) (lf 12483625018) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 778319) (lf 1004406082002976804) (lf 778319) (lf 778319)) (node (lf 1056863) (lf 7305649324896429572116) (lf 1056863) (lf 1056863)))) (node (node (node (lf 1335435) (lf 3490077) (lf 7305712384087305895972) (lf 1335435)) (node (lf 1237135) (lf 837769597188259894) (lf 1237135) (lf 1237135)) (node (lf 1630345) (lf 131955757547606) (lf 1630345) (lf 1630345)) (node (lf 1925227) (lf 1004406082942500914) (lf 1925227) (lf 1925227))) (node (node (lf 5033517067) (lf 3244363) (lf 93463052156970) (lf 5033517067)) (node (lf 12416524425) (lf 1117024662070427760) (lf 12416524425) (lf 12416524425)) (node (lf 16174948559) (lf 9150666026733141884986) (lf 16174948559) (lf 16174948559)) (node (lf 1990771) (lf 1004418179181199434) (lf 1990771) (lf 1990771))) (node (node (lf 936828446616682632) (lf 3539321) (lf 1098999263142838320) (lf 936828446616682632)) (node (lf 64325255864357) (lf 92369446141980) (lf 64325255864357) (lf 64325255864357)) (node (lf 1794139) (lf 909804096918732812) (lf 1794139) (lf 1794139)) (node (lf 2056315) (lf 6051198665889813790732) (lf 2056315) (lf 2056315))) (node (node (lf 1946378251) (lf 105564391891008) (lf 945870276460675140) (lf 1946378251)) (node (lf 33539064504349) (lf 123156577386548) (lf 33539064504349) (lf 33539064504349)) (node (lf 1153045214564843680) (lf 1004423674189283364) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 2056383) (lf 81368424251412) (lf 2056383) (lf 2056383)))) (node (node (node (lf 9463472261) (lf 3260711) (lf 7674692301558441803812) (lf 9463472261)) (node (lf 1319057) (lf 981886984287633466) (lf 1319057) (lf 1319057)) (node (lf 15772246155) (lf 1080959575597154350) (lf 15772246155) (lf 15772246155)) (node (lf 15772246187) (lf 1004411580903374904) (lf 15772246187) (lf 15772246187))) (node (node (lf 1206980094371930122) (lf 3342675) (lf 1098971775351947306) (lf 1206980094371930122)) (node (lf 26941189349415) (lf 963862688898400272) (lf 26941189349415) (lf 26941189349415)) (node (lf 1728595) (lf 9150566962934502342742) (lf 1728595) (lf 1728595)) (node (lf 68727597867123) (lf 120952655151192) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 12013723795) (lf 734172510832263184) (lf 990889780730953778) (lf 12013723795)) (node (lf 101717107957911) (lf 136349911810076) (lf 101717107957911) (lf 101717107957911)) (node (lf 9224371956933029609626) (lf 105013292957716) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 68727732084845) (lf 9002749775282748817420) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 8043618171440365453450) (lf 426019) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 138551351550108) (lf 1135026964140097626) (lf 138551351550108) (lf 138551351550108)) (node (lf 1892547) (lf 105014501081126) (lf 1892547) (lf 1892547)) (node (lf 8657969217) (lf 7453313349478921994260) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 13355786375) (lf 3309875) (lf 9002902910864219226148) (lf 13355786375)) (node (lf 1315079680977813508) (lf 1080969474624847936) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 120960239353996) (lf 9150512897748741242926) (lf 120960239353996) (lf 120960239353996)) (node (lf 16980517101) (lf 122608163684412) (lf 16980517101) (lf 16980517101))) (node (node (lf 3154239495) (lf 3408225) (lf 909828284765110320) (lf 3154239495)) (node (lf 35737416622097) (lf 138548129792016) (lf 35737416622097) (lf 35737416622097)) (node (lf 8929206034056095482002) (lf 122604673695752) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 1135043461982863588) (lf 6789068426640514777096) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 10537312389) (lf 981891930814890000) (lf 1062950674377506872) (lf 10537312389)) (node (lf 1405189058262908980) (lf 9150422815860589019164) (lf 1405189058262908980) (lf 1405189058262908980)) (node (lf 16980353243) (lf 1062930883168428052) (lf 16980353243) (lf 16980353243)) (node (lf 141304224719085) (lf 7748461250260765179916) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 121506572230797) (lf 14631067738) (lf 121506572230797) (lf 121506572230797)) (node (lf 1153027620231151800) (lf 12482723892) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 2007269) (lf 105014769516586) (lf 2007269) (lf 2007269)) (node (lf 3260675) (lf 9002902902068126203924) (lf 3260675) (lf 3260675))))) (node (node (node (node (lf 155659) (lf 3457297) (lf 90164517273636) (lf 155659)) (node (lf 221199) (lf 927848737299611694) (lf 221199) (lf 221199)) (node (lf 56630151012359) (lf 113262583201856) (lf 56630151012359) (lf 56630151012359)) (node (lf 1974503) (lf 111063492804656) (lf 1974503) (lf 1974503))) (node (node (lf 11342520453) (lf 3195205) (lf 936839987327270950) (lf 11342520453)) (node (lf 8486322024707362447522) (lf 1135024766928781398) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 8781650092016033906830) (lf 9298023804341949300790) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 62129722499121) (lf 134153237332036) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 44533509398537) (lf 3482023) (lf 134148203774000) (lf 44533509398537)) (node (lf 31339638579221) (lf 9150512881256066826256) (lf 31339638579221) (lf 31339638579221)) (node (lf 103367511432038939215052822) (lf 1004392886252634124) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 13872528070710259515448) (lf 6789203534629336137736) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 10805747849) (lf 1116978477548462108) (lf 7748569363040101335100) (lf 10805747849)) (node (lf 103916399648923) (lf 14631108698) (lf 103916399648923) (lf 103916399648923)) (node (lf 1827023) (lf 891802892548751396) (lf 1827023) (lf 1827023)) (node (lf 1007679) (lf 8707601874500905631764) (lf 1007679) (lf 1007679)))) (node (node (node (lf 7158066364012550996100) (lf 3440927) (lf 9002812838871671652388) (lf 7158066364012550996100)) (node (lf 1826959) (lf 963877534855512118) (lf 1826959) (lf 1826959)) (node (lf 58829979639883) (lf 131956025983066) (lf 58829979639883) (lf 58829979639883)) (node (lf 7315742763) (lf 1004411580500721714) (lf 7315742763) (lf 7315742763))) (node (node (lf 13624254603) (lf 3359055) (lf 1098971775351783466) (lf 13624254603)) (node (lf 10994736874783047434250) (lf 85771570872336) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 14027448465) (lf 8855401031261475225664) (lf 14027448465) (lf 14027448465)) (node (lf 7718199347) (lf 1099000918181838922) (lf 7718199347) (lf 7718199347))) (node (node (lf 1204243) (lf 3391869) (lf 7305739413381651562546) (lf 1204243)) (node (lf 64325524299797) (lf 1116985077034582044) (lf 64325524299797) (lf 64325524299797)) (node (lf 67626072694859) (lf 76972190007308) (lf 67626072694859) (lf 67626072694859)) (node (lf 8255266907) (lf 666609715228344332) (lf 8255266907) (lf 8255266907))) (node (node (lf 6107127827) (lf 117660831776854) (lf 115454627168324) (lf 6107127827)) (node (lf 68723839311925) (lf 1116992774421282870) (lf 68723839311925) (lf 68723839311925)) (node (lf 876647) (lf 1098983323445657636) (lf 876647) (lf 876647)) (node (lf 1958111) (lf 1062930883168043028) (lf 1958111) (lf 1958111)))) (node (node (node (lf 11074117765) (lf 3195179) (lf 9002857874867945439268) (lf 11074117765)) (node (lf 15100813457) (lf 1116994970222805027) (lf 15100813457) (lf 15100813457)) (node (lf 8634058124478159274122) (lf 7084387489496965791790) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 68727060930661) (lf 105015709204536) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 9731940491) (lf 3178841) (lf 828760191729549360) (lf 9731940491)) (node (lf 61026049810471) (lf 1116985076229275664) (lf 61026049810471) (lf 61026049810471)) (node (lf 12470404365078690807826) (lf 9298240000213807661152) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 68727329300533) (lf 134155384815704) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 7748434236364146507923) (lf 10939924496) (lf 9002947954557074407474) (lf 7748434236364146507923)) (node (lf 100617327796375) (lf 7600842270470639566876) (lf 100617327796375) (lf 100617327796375)) (node (lf 53332555816989) (lf 1004403881905946644) (lf 53332555816989) (lf 53332555816989)) (node (lf 68727329366077) (lf 76970377740300) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 18143888187405) (lf 12215148598) (lf 18143888187405) (lf 18143888187405)) (node (lf 516143) (lf 11677368366) (lf 516143) (lf 516143)) (node (lf 1925283) (lf 1004418176765280294) (lf 1925283) (lf 1925283)) (node (lf 17249050849) (lf 9002839851673342902292) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 13355901063) (lf 3506487) (lf 936838888352776228) (lf 13355901063)) (node (lf 125355601207458) (lf 981897979403911246) (lf 125355601207458) (lf 125355601207458)) (node (lf 129757137731724) (lf 8855446057362144362542) (lf 129757137731724) (lf 129757137731724)) (node (lf 7584211047) (lf 108858027065412) (lf 7584211047) (lf 7584211047))) (node (node (lf 11745239183) (lf 3514795) (lf 990893079265738800) (lf 11745239183)) (node (lf 1369129474381430800) (lf 8264925050528321617936) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 16443482261) (lf 74773166587912) (lf 16443482261) (lf 16443482261)) (node (lf 7986798647) (lf 738665108900970504) (lf 7986798647) (lf 7986798647))) (node (node (lf 1237015) (lf 1080971122617221136) (lf 9002902921859335503928) (lf 1237015)) (node (lf 12416639145) (lf 9298023790048298139676) (lf 12416639145) (lf 12416639145)) (node (lf 16980386013) (lf 860278799299035172) (lf 16980386013) (lf 16980386013)) (node (lf 139104664527069) (lf 891789696731480076) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 121506840682637) (lf 16107462768) (lf 121506840682637) (lf 121506840682637)) (node (lf 1597507) (lf 14630469684) (lf 1597507) (lf 1597507)) (node (lf 16443547813) (lf 1004411579963850794) (lf 16443547813) (lf 16443547813)) (node (lf 3326211) (lf 9003074038853966594068) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 1204357) (lf 3178773) (lf 945846087204601892) (lf 1204357)) (node (lf 1319063) (lf 1116999921649516590) (lf 1319063) (lf 1319063)) (node (lf 12027736550504384708614) (lf 131954281152576) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1974501) (lf 120952655151152) (lf 1974501) (lf 1974501))) (node (node (lf 1187977) (lf 3342661) (lf 6936777503711955402790) (lf 1187977)) (node (lf 101716168335525) (lf 1117012567442522202) (lf 101716168335525) (lf 101716168335525)) (node (lf 62127843434513) (lf 8043645209526441345082) (lf 62127843434513) (lf 62127843434513)) (node (lf 13577380161132323012656) (lf 936857580520210502) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 82209907429036952849072140) (lf 3195253) (lf 936859778536783920) (lf 82209907429036952849072140)) (node (lf 64325524299827) (lf 9150548910053085855760) (lf 64325524299827) (lf 64325524299827)) (node (lf 999917328870719638) (lf 1004400582834143244) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 13872528070710125068344) (lf 7674674271766769500168) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 828750302433935496) (lf 1376419) (lf 909835981346619460) (lf 828750302433935496)) (node (lf 9224227824150620029098) (lf 16912810108) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 106390194929471084095537232) (lf 1004413778584485924) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 2105595) (lf 9002758786880050085908) (lf 2105595) (lf 2105595)))) (node (node (node (lf 2483101701) (lf 3178789) (lf 7674674287159932289060) (lf 2483101701)) (node (lf 6509830173) (lf 1080971125167358006) (lf 6509830173) (lf 6509830173)) (node (lf 12175328513094792527882) (lf 136354475212896) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16040960235) (lf 1004418177570586674) (lf 16040960235) (lf 16040960235))) (node (node (lf 13624369291) (lf 3178833) (lf 7305739408983605051434) (lf 13624369291)) (node (lf 129205167055019) (lf 8855139796094808195088) (lf 129205167055019) (lf 129205167055019)) (node (lf 1974481) (lf 8043744299713359953998) (lf 1974481) (lf 1974481)) (node (lf 16443662515) (lf 990906273606893648) (lf 16443662515) (lf 16443662515))) (node (node (lf 5570224147) (lf 3359103) (lf 9002839868166017318962) (lf 5570224147)) (node (lf 31339772796967) (lf 100066027552796) (lf 31339772796967) (lf 31339772796967)) (node (lf 104576584825608357357961242) (lf 1098983321835044876) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16980599003) (lf 738667307924226060) (lf 16980599003) (lf 16980599003))) (node (node (lf 10537361547) (lf 131954482937968) (lf 1098999263142838340) (lf 10537361547)) (node (lf 139101174472891) (lf 981890283158061120) (lf 139101174472891) (lf 139101174472891)) (node (lf 106994141370981130044981282) (lf 105014500917286) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 8658067577) (lf 801722102096216084) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 1543577607) (lf 3326251) (lf 90165859614756) (lf 1543577607)) (node (lf 319523) (lf 1135014320964337722) (lf 319523) (lf 319523)) (node (lf 15906611403) (lf 7896071250339426730030) (lf 15906611403) (lf 15906611403)) (node (lf 1639378441600868458) (lf 1099000916973879352) (lf 1639378441600868458) (lf 1639378441600868458))) (node (node (lf 10537279629) (lf 3391835) (lf 936846584397054000) (lf 10537279629)) (node (lf 131403384971431) (lf 100065222246416) (lf 131403384971431) (lf 131403384971431)) (node (lf 14698602707) (lf 630578720997998600) (lf 14698602707) (lf 14698602707)) (node (lf 13724936103172250566708) (lf 1099008066416705644) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 1243008891726479364) (lf 819744752043212816) (lf 7674692312553558081592) (lf 1243008891726479364)) (node (lf 9076653869361651925142) (lf 9297942725255005323292) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1567305453124927516) (lf 122605479165972) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 114852675792889672658288700) (lf 1062926485121531916) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 51131384569869) (lf 12885426211) (lf 51131384569869) (lf 51131384569869)) (node (lf 1564847) (lf 113261375242286) (lf 1564847) (lf 1564847)) (node (lf 1876069) (lf 1062954526560845862) (lf 1876069) (lf 1876069)) (node (lf 17249018049) (lf 8707709960891962720276) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 1188959098322862084) (lf 3391803) (lf 8707809048879858073636) (lf 1188959098322862084)) (node (lf 1368103) (lf 1080977171206242382) (lf 1368103) (lf 1368103)) (node (lf 44535523139599) (lf 864791188308672564) (lf 44535523139599) (lf 44535523139599)) (node (lf 16175194347) (lf 114355585286212) (lf 16175194347) (lf 16175194347))) (node (node (lf 11745222791) (lf 3309923) (lf 936852081955274800) (lf 11745222791)) (node (lf 92487031301390908245950482) (lf 927820693310439440) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 16376283284) (lf 945830694914506760) (lf 16376283284) (lf 16376283284)) (node (lf 16712130775) (lf 7674584199774221926408) (lf 16712130775) (lf 16712130775))) (node (node (lf 1237139) (lf 107213659275292) (lf 9002947957855609290808) (lf 1237139)) (node (lf 16711688377) (lf 8043744272225569259548) (lf 16711688377) (lf 16711688377)) (node (lf 2072797) (lf 105014366699556) (lf 2072797) (lf 2072797)) (node (lf 9445872513900345131228) (lf 9002902897670079692812) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 121508719730837) (lf 16643981379) (lf 121508719730837) (lf 121508719730837)) (node (lf 680003) (lf 16912449588) (lf 680003) (lf 680003)) (node (lf 7986798631) (lf 1062942977796333610) (lf 7986798631) (lf 7986798631)) (node (lf 3211529) (lf 7674593222366639472676) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1204359) (lf 3326229) (lf 1098968476816900132) (lf 1204359)) (node (lf 1269911) (lf 119859854393396) (lf 1269911) (lf 1269911)) (node (lf 15503909063) (lf 119860592590926) (lf 15503909063) (lf 15503909063)) (node (lf 16712081577) (lf 134148203995184) (lf 16712081577) (lf 16712081577))) (node (node (lf 1006739467) (lf 3260743) (lf 936839987327434790) (lf 1006739467)) (node (lf 11342766217) (lf 1117015865977405536) (lf 11342766217) (lf 11342766217)) (node (lf 1513271052884099088) (lf 8043744288718243676218) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 17248952557) (lf 1062958370959122502) (lf 17248952557) (lf 17248952557))) (node (node (lf 114908697059469) (lf 3375481) (lf 1062964968028782640) (lf 114908697059469)) (node (lf 33538930286629) (lf 9298167898639304491024) (lf 33538930286629) (lf 33538930286629)) (node (lf 66526963769431) (lf 105012756250636) (lf 66526963769431) (lf 66526963769431)) (node (lf 141303956283577) (lf 846751501300236296) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 101165808402568) (lf 11275624500) (lf 936859778536783940) (lf 101165808402568)) (node (lf 1548349) (lf 1080959579355742254) (lf 1548349) (lf 1548349)) (node (lf 1153045214564942032) (lf 1004418176631062564) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 2105535) (lf 9002776801278559600660) (lf 2105535) (lf 2105535)))) (node (node (node (lf 4630618117) (lf 3309861) (lf 9002839860469435924516) (lf 4630618117)) (node (lf 1319069) (lf 864793393975787578) (lf 1319069) (lf 1319069)) (node (lf 15772278987) (lf 138555109113976) (lf 15772278987) (lf 15772278987)) (node (lf 16040943819) (lf 1099000916571226162) (lf 16040943819) (lf 16040943819))) (node (node (lf 15944059559947) (lf 3342673) (lf 891806189405896746) (lf 15944059559947)) (node (lf 1053937981793255562) (lf 92368640835600) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 16174948497) (lf 9298167932724164952142) (lf 16174948497) (lf 16174948497)) (node (lf 16846315699) (lf 1062964968028889170) (lf 16846315699) (lf 16846315699))) (node (node (lf 10134659219) (lf 3539327) (lf 891810587452407858) (lf 10134659219)) (node (lf 65424633159703) (lf 117658213859356) (lf 65424633159703) (lf 65424633159703)) (node (lf 120410684874907) (lf 1004392886789505044) (lf 120410684874907) (lf 120410684874907)) (node (lf 16846250203) (lf 7305649320498383061004) (lf 16846250203) (lf 16846250203))) (node (node (lf 14698111123) (lf 11677319203) (lf 9002956974950468698186) (lf 14698111123)) (node (lf 138551351550138) (lf 1008919577503727694) (lf 138551351550138) (lf 138551351550138)) (node (lf 1876163) (lf 860288695038050342) (lf 1876163) (lf 1876163)) (node (lf 8658034801) (lf 9002812830075578630164) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 79187223900077411688054791) (lf 3211569) (lf 7674737337554715590692) (lf 79187223900077411688054791)) (node (lf 1368227) (lf 981890282822516800) (lf 1368227) (lf 1368227)) (node (lf 14832771213) (lf 9150449847353957941294) (lf 14832771213) (lf 14832771213)) (node (lf 16175177963) (lf 891816085010505788) (lf 16175177963) (lf 16175177963))) (node (node (lf 1140973579) (lf 3277149) (lf 1098976173398310960) (lf 1140973579)) (node (lf 1071961176664260774) (lf 117657408552976) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 14698569875) (lf 1004392885984198664) (lf 14698569875) (lf 14698569875)) (node (lf 139104933028069) (lf 630578719186059272) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1243022086335799300) (lf 878307490117713936) (lf 936849882932084792) (lf 1243022086335799300)) (node (lf 35737953558581) (lf 1134992876326256668) (lf 35737953558581) (lf 35737953558581)) (node (lf 139103322218715) (lf 1004418175557320724) (lf 139103322218715) (lf 139103322218715)) (node (lf 139105067245805) (lf 9002812825677532119052) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 85837127663780156267462668) (lf 13825761358) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 96718788228421268019740704) (lf 131953073193006) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 7852564549) (lf 1099000915765919782) (lf 7852564549) (lf 7852564549)) (node (lf 9482761497348356702400) (lf 945837291111743508) (lf 9482761497348356702400) (lf 9482761497348356702400)))) (node (node (node (lf 145136608681990) (lf 3375425) (lf 9003001990056021557284) (lf 145136608681990)) (node (lf 88859811120685952352403462) (lf 1135020366734786638) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 100949364644900102929432590) (lf 1080969471201902644) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16040943823) (lf 115455096930372) (lf 16040943823) (lf 16040943823))) (node (node (lf 1187857) (lf 3244397) (lf 1098981670956531760) (lf 1187857)) (node (lf 133603213598867) (lf 8855256889685120040976) (lf 133603213598867) (lf 133603213598867)) (node (lf 48934106587207) (lf 1004423672310235144) (lf 48934106587207) (lf 48934106587207)) (node (lf 16577781975) (lf 801715503818473480) (lf 16577781975) (lf 16577781975))) (node (node (lf 12282159251) (lf 878307490923020316) (lf 891816085010546748) (lf 12282159251)) (node (lf 33539064487979) (lf 9150666010240467468316) (lf 33539064487979) (lf 33539064487979)) (node (lf 1826911) (lf 1004400584444756004) (lf 1826911) (lf 1826911)) (node (lf 9335178535360133824700) (lf 6567779561946705330196) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 8117414157133615939732) (lf 16912449603) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 178127595151426) (lf 131953610063926) (lf 178127595151426) (lf 178127595151426)) (node (lf 1892551) (lf 105015708942384) (lf 1892551) (lf 1892551)) (node (lf 3326217) (lf 765702099828031524) (lf 3326217) (lf 3326217)))))) (node (node (node (node (node (lf 155653) (lf 3293453) (lf 801730896981262372) (lf 155653)) (node (lf 270351) (lf 864786790262095907) (lf 270351) (lf 270351)) (node (lf 1630279) (lf 131953878499386) (lf 1630279) (lf 1630279)) (node (lf 16577781927) (lf 6375899184) (lf 16577781927) (lf 16577781927))) (node (node (lf 1122439) (lf 3522881) (lf 846767993437683750) (lf 1122439)) (node (lf 127005875314855) (lf 1008923977362178134) (lf 127005875314855) (lf 127005875314855)) (node (lf 8191291231262545068174) (lf 1080987063388209204) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 8855513644349823500462) (lf 129755190755396) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 44531361882121) (lf 3375473) (lf 5906137136) (lf 44531361882121)) (node (lf 8929061901273685835922) (lf 8265006115321614434320) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 65426781003847) (lf 666609717040283660) (lf 65426781003847) (lf 65426781003847)) (node (lf 70926621122649) (lf 74772696662024) (lf 70926621122649) (lf 70926621122649))) (node (node (lf 10134659209) (lf 1008913529384468508) (lf 7748524327043827548220) (lf 10134659209)) (node (lf 94905178124558541550665754) (lf 12886278208) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1843423) (lf 105014366863396) (lf 1843423) (lf 1843423)) (node (lf 1007735) (lf 7674584206371291693076) (lf 1007735) (lf 1007735)))) (node (node (node (lf 1597579) (lf 3522845) (lf 7674647265562168016932) (lf 1597579)) (node (lf 1564823) (lf 864791194952532022) (lf 1564823) (lf 1564823)) (node (lf 1712265) (lf 136353804124246) (lf 1712265) (lf 1712265)) (node (lf 7449976939) (lf 105015306387506) (lf 7449976939) (lf 7449976939))) (node (node (lf 9597722763) (lf 3260747) (lf 909820588183650346) (lf 9597722763)) (node (lf 828755251310133384) (lf 1135039060579942512) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 14027448465) (lf 8265069192104676802624) (lf 14027448465) (lf 14027448465)) (node (lf 7852679251) (lf 111057050468426) (lf 7852679251) (lf 7852679251))) (node (node (lf 936836693155233932) (lf 3187075) (lf 1099008059235991600) (lf 936836693155233932)) (node (lf 64325255864341) (lf 927833892684677148) (lf 64325255864341) (lf 64325255864341)) (node (lf 51133398278219) (lf 936825694683004940) (lf 51133398278219) (lf 51133398278219)) (node (lf 8389615731) (lf 666609713886167052) (lf 8389615731) (lf 8389615731))) (node (node (lf 3959660571) (lf 113260973285454) (lf 990906273405468740) (lf 3959660571)) (node (lf 68723570860085) (lf 131952670539828) (lf 68723570860085) (lf 68723570860085)) (node (lf 843877) (lf 1062954526426628132) (lf 843877) (lf 843877)) (node (lf 2023663) (lf 936830091722620948) (lf 2023663) (lf 2023663)))) (node (node (node (lf 10000343173) (lf 3309863) (lf 846766895805202468) (lf 10000343173)) (node (lf 1581217) (lf 1008908582051905594) (lf 1581217) (lf 1581217)) (node (lf 129207314800843) (lf 1135002771930906670) (lf 129207314800843) (lf 129207314800843)) (node (lf 9224444023324234301610) (lf 1004413779926663224) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1206980094170578948) (lf 3359063) (lf 9002902914162754109482) (lf 1206980094170578948)) (node (lf 61026184060971) (lf 981877087407915024) (lf 61026184060971) (lf 61026184060971)) (node (lf 63228026216531) (lf 9298140915524447191126) (lf 63228026216531) (lf 63228026216531)) (node (lf 68727329415221) (lf 129749620613208) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 12013756563) (lf 878287698908119056) (lf 1062947375842623538) (lf 12013756563)) (node (lf 135802102669491) (lf 138548935098396) (lf 135802102669491) (lf 135802102669491)) (node (lf 9224371956382669815962) (lf 81370236190740) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 68727732084797) (lf 801717702841729036) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 1286173) (lf 1335348) (lf 1286173) (lf 1286173)) (node (lf 532543) (lf 1080987067146436704) (lf 532543) (lf 532543)) (node (lf 1892515) (lf 122606687125542) (lf 1892515) (lf 1892515)) (node (lf 8657838145) (lf 7674674278363839266836) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 11208351879) (lf 3424565) (lf 7748542328248197529636) (lf 11208351879)) (node (lf 1315106070263537698) (lf 1080971125838446656) (lf 1315106070263537698) (lf 1315106070263537698)) (node (lf 129756332376204) (lf 8855401021365870575662) (lf 129756332376204) (lf 129756332376204)) (node (lf 16980484325) (lf 1062954528037240892) (lf 16980484325) (lf 16980484325))) (node (node (lf 5301985295) (lf 3440993) (lf 936849882931986480) (lf 5301985295)) (node (lf 62126769446959) (lf 783705503489703952) (lf 62126769446959) (lf 62126769446959)) (node (lf 16443482323) (lf 1004400582565707784) (lf 16443482323) (lf 16443482323)) (node (lf 2023543) (lf 6936642379230459625480) (lf 2023543) (lf 2023543))) (node (node (lf 1286293) (lf 1008895936393117712) (lf 1098979471933341752) (lf 1286293)) (node (lf 106115288719529) (lf 9297996768450533867548) (lf 106115288719529) (lf 106115288719529)) (node (lf 14832853149) (lf 1062972117538930708) (lf 14832853149) (lf 14832853149)) (node (lf 141304224719037) (lf 828739303156154380) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 121508719730843) (lf 14631329882) (lf 121508719730843) (lf 121508719730843)) (node (lf 9445602264933595545760) (lf 12885426228) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1876133) (lf 93464864260138) (lf 1876133) (lf 1876133)) (node (lf 3285391) (lf 7748542319452104507412) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490065) (lf 891802890870849572) (lf 77978150488493595035746308)) (node (lf 188431) (lf 963877534318641198) (lf 188431) (lf 188431)) (node (lf 12027736550504854511682) (lf 117660629778496) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 2040039) (lf 114362027737136) (lf 2040039) (lf 2040039))) (node (node (lf 1122437) (lf 3227973) (lf 1062940778772693030) (lf 1122437)) (node (lf 8486285992611741450374) (lf 1008926174237950042) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1712209) (lf 8043744286519220420662) (lf 1712209) (lf 1712209)) (node (lf 13577380161132323242064) (lf 134148203995204) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 82208726765350394861289480) (lf 3506545) (lf 108857557303344) (lf 82208726765350394861289480)) (node (lf 64325255864371) (lf 9298086833846011674640) (lf 64325255864371) (lf 64325255864371)) (node (lf 135804116164807) (lf 860280996711710732) (lf 135804116164807) (lf 135804116164807)) (node (lf 113643749955258445950812216) (lf 801715505026449416) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 12416458901) (lf 1116999920441557020) (lf 9002947960054632546364) (lf 12416458901)) (node (lf 138001394393267) (lf 15033761888) (lf 138001394393267) (lf 138001394393267)) (node (lf 1843297) (lf 1004411579561197604) (lf 1843297) (lf 1843297)) (node (lf 974959) (lf 9002749779680795328532) (lf 974959) (lf 974959)))) (node (node (node (lf 1089541) (lf 3473695) (lf 6936804524210208047140) (lf 1089541)) (node (lf 8191210140627507527822) (lf 981891933365026870) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 50033081278475) (lf 136354072559706) (lf 50033081278475) (lf 50033081278475)) (node (lf 7449960523) (lf 1004413779524010034) (lf 7449960523) (lf 7449960523))) (node (node (lf 11476787339) (lf 3457359) (lf 6936777505910978658346) (lf 11476787339)) (node (lf 10994736881380117200906) (lf 7084252365015470014480) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 123709085573265) (lf 8855446067257749012544) (lf 123709085573265) (lf 123709085573265)) (node (lf 16577896691) (lf 945870277333106768) (lf 16577896691) (lf 16577896691))) (node (node (lf 1543675923) (lf 3416479) (lf 7674674294856513683506) (lf 1543675923)) (node (lf 64324987297813) (lf 1134999475544096796) (lf 64324987297813) (lf 64324987297813)) (node (lf 50033349713947) (lf 122604942458892) (lf 50033349713947) (lf 50033349713947)) (node (lf 8255135803) (lf 7305577262904345001996) (lf 8255135803) (lf 8255135803))) (node (node (lf 3959644171) (lf 123156577935456) (lf 1098993765584617540) (lf 3959644171)) (node (lf 68723839311901) (lf 1116994973444538426) (lf 68723839311901) (lf 68723839311901)) (node (lf 942183) (lf 1098968476817285156) (lf 942183) (lf 942183)) (node (lf 1958079) (lf 1098959680723877908) (lf 1958079) (lf 1958079)))) (node (node (node (lf 11074183301) (lf 3244331) (lf 891802890871013412) (lf 11074183301)) (node (lf 15101075617) (lf 1116994973108994106) (lf 15101075617) (lf 15101075617)) (node (lf 14832771275) (lf 7600896323561772761134) (lf 14832771275) (lf 14832771275)) (node (lf 13429788193594314408036) (lf 122607895248952) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 10537246859) (lf 3211609) (lf 846774590507466800) (lf 10537246859)) (node (lf 91277957943850287122169870) (lf 1134999474738790416) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 12470512451469747699730) (lf 122606552866852) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 13724936103172250681444) (lf 1062970465587028060) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 1220629) (lf 13087408144) (lf 9002956961756329164850) (lf 1220629)) (node (lf 135801968418983) (lf 7895990175650529263644) (lf 135801968418983) (lf 135801968418983)) (node (lf 68725718605853) (lf 1004406080929234964) (lf 68725718605853) (lf 68725718605853)) (node (lf 68727329235005) (lf 936825693676109836) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 33537050976269) (lf 13087719478) (lf 33537050976269) (lf 33537050976269)) (node (lf 1581247) (lf 100067235512366) (lf 1581247) (lf 1581247)) (node (lf 1990851) (lf 122606687289382) (lf 1990851) (lf 1990851)) (node (lf 17249050817) (lf 846758098370002964) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 13356032135) (lf 3522871) (lf 8707800041680603316260) (lf 13356032135)) (node (lf 1026913085091496068) (lf 981897981551394894) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 1695823) (lf 9150593962542034059310) (lf 1695823) (lf 1695823)) (node (lf 7584211023) (lf 122608834625604) (lf 7584211023) (lf 7584211023))) (node (node (lf 13892722831) (lf 3539297) (lf 1062950674377408560) (lf 13892722831)) (node (lf 1466419) (lf 9150368766067990708240) (lf 1466419) (lf 1466419)) (node (lf 16376365266) (lf 122604673859592) (lf 16376365266) (lf 16376365266)) (node (lf 7986667575) (lf 6789140484234552836104) (lf 7986667575) (lf 7986667575))) (node (node (lf 5838659603) (lf 1116999919636250640) (lf 7748542339243313807416) (lf 5838659603)) (node (lf 16711622839) (lf 8265069172313467502620) (lf 16711622839) (lf 16711622839)) (node (lf 15101304989) (lf 1004393987374891044) (lf 15101304989) (lf 15101304989)) (node (lf 139104664527037) (lf 936825693676273676) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 121508719763613) (lf 16107724912) (lf 121508719763613) (lf 121508719763613)) (node (lf 565315) (lf 15033172020) (lf 565315) (lf 565315)) (node (lf 1892455) (lf 936842187357421610) (lf 1892455) (lf 1892455)) (node (lf 3350935) (lf 747687701318516772) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1335429) (lf 3227925) (lf 90165859450916) (lf 1335429)) (node (lf 1319055) (lf 105564055535668) (lf 1319055) (lf 1319055)) (node (lf 14430101703) (lf 136352327729216) (lf 14430101703) (lf 14430101703)) (node (lf 2040037) (lf 129755190755376) (lf 2040037) (lf 2040037))) (node (node (lf 11342585993) (lf 3162439) (lf 828753596807315494) (lf 11342585993)) (node (lf 11342766245) (lf 1135026965952036954) (lf 11342766245) (lf 11342766245)) (node (lf 62128917192721) (lf 9150449853951027707962) (lf 62128917192721) (lf 62128917192721)) (node (lf 13577380161132188794928) (lf 108858027212870) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 82209907429036952849072136) (lf 3277173) (lf 1098989367538040880) (lf 82209907429036952849072136)) (node (lf 29140480991253) (lf 9150566924451595370512) (lf 29140480991253) (lf 29140480991253)) (node (lf 1108007568553951382) (lf 860288693293219852) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16712130805) (lf 828737104132898824) (lf 16712130805) (lf 16712130805))) (node (node (lf 87970997764232) (lf 1376323) (lf 936857579513495620) (lf 87970997764232)) (node (lf 9224227824150620029082) (lf 95668786331694) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 106390194929471084095537184) (lf 936838888822538276) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 2105591) (lf 6789167512429386874900) (lf 2105591) (lf 2105591)))) (node (node (node (lf 4630585349) (lf 3195173) (lf 7748461263454904713252) (lf 4630585349)) (node (lf 4362346513) (lf 1116992774085738550) (lf 4362346513) (lf 4362346513)) (node (lf 12175328519691862294538) (lf 138553498501216) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16846266603) (lf 122607492595762) (lf 16846266603) (lf 16846266603))) (node (node (lf 13624500363) (lf 3211601) (lf 7748461266753439596586) (lf 13624500363)) (node (lf 129205167022219) (lf 9150287701274697891856) (lf 129205167022219) (lf 129205167022219)) (node (lf 1712273) (lf 8265105228598277226574) (lf 1712273) (lf 1712273)) (node (lf 16577880275) (lf 1062963868517261392) (lf 16577880275) (lf 16577880275))) (node (node (lf 5570256915) (lf 3383707) (lf 846774591044419634) (lf 5570256915)) (node (lf 65424767508519) (lf 102265050841116) (lf 65424767508519) (lf 65424767508519)) (node (lf 104576584825608357357895706) (lf 1099000914021089292) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16980598971) (lf 6789140486433576091660) (lf 16980598971) (lf 16980598971))) (node (node (lf 12550643867) (lf 136350717468792) (lf 1099008059235991620) (lf 12550643867)) (node (lf 139100906021021) (lf 1008911880922333248) (lf 139100906021021) (lf 139100906021021)) (node (lf 1892581) (lf 122606686961702) (lf 1892581) (lf 1892581)) (node (lf 8658067569) (lf 7305712375291212873748) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 2617319431) (lf 3359023) (lf 1062939679261229092) (lf 2617319431)) (node (lf 352291) (lf 927847087293972544) (lf 352291) (lf 352291)) (node (lf 14832722061) (lf 8043645202929371578414) (lf 14832722061) (lf 14832722061)) (node (lf 1639378441399517284) (lf 105015977476156) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 10537246853) (lf 3490139) (lf 97862440861744) (lf 10537246853)) (node (lf 131403384971407) (lf 102264245534736) (lf 131403384971407) (lf 131403384971407)) (node (lf 16309215443) (lf 666607518017028104) (lf 16309215443) (lf 16309215443)) (node (lf 139104933028083) (lf 6051162634893771505672) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1243022086335799314) (lf 878301992559493136) (lf 9002857885863061717048) (lf 1243022086335799314)) (node (lf 9076653869361651826838) (lf 819740897712701468) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1567320846287716380) (lf 891794096455729172) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 114852675792889672121417788) (lf 1098955282677366796) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 85835946946058649289785356) (lf 12886237248) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1581121) (lf 117659421818926) (lf 1581121) (lf 1581121)) (node (lf 7852630117) (lf 1062972118746890278) (lf 7852630117) (lf 7852630117)) (node (lf 17248952545) (lf 9002857866071852417044) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 1188959098322862084) (lf 3506491) (lf 9002956954059747770404) (lf 1188959098322862084)) (node (lf 30239724199943) (lf 1080977173353726030) (lf 30239724199943) (lf 30239724199943)) (node (lf 61028197556295) (lf 1080963973643681844) (lf 61028197556295) (lf 61028197556295)) (node (lf 16175194343) (lf 122609505796164) (lf 16175194343) (lf 16175194343))) (node (node (lf 13892706439) (lf 3342691) (lf 945859281344233520) (lf 13892706439)) (node (lf 92487031319405306755432466) (lf 1080943082922737680) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 134155184259220) (lf 1004418174752014344) (lf 134155184259220) (lf 134155184259220)) (node (lf 16712130743) (lf 8707601867903835865096) (lf 16712130743) (lf 16712130743))) (node (node (lf 1237127) (lf 10940022812) (lf 990893079266000952) (lf 1237127)) (node (lf 16711622825) (lf 9150548916650155622428) (lf 16711622825) (lf 16711622825)) (node (lf 1810589) (lf 90166329212964) (lf 1810589) (lf 1810589)) (node (lf 9445872513900345131196) (lf 936825694213242892) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 121508719730829) (lf 16644595832) (lf 121508719730829) (lf 121508719730829)) (node (lf 1630403) (lf 102266795671606) (lf 1630403) (lf 1630403)) (node (lf 6912794663) (lf 1099000916034355242) (lf 6912794663) (lf 6912794663)) (node (lf 3227913) (lf 747687704002871332) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 1335431) (lf 3375389) (lf 6789203550022498926628) (lf 1335431)) (node (lf 1269903) (lf 123158389325876) (lf 1269903) (lf 1269903)) (node (lf 14430036103) (lf 123159127523406) (lf 14430036103) (lf 14430036103)) (node (lf 1974441) (lf 134155384815664) (lf 1974441) (lf 1974441))) (node (node (lf 1812045835) (lf 3342663) (lf 1098969576328691750) (lf 1812045835)) (node (lf 101716168319113) (lf 1135030264486920288) (lf 101716168319113) (lf 101716168319113)) (node (lf 1513271053890756624) (lf 9150566947541339553850) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 16175177937) (lf 1062972120894373958) (lf 16175177937) (lf 16175177937))) (node (node (lf 114908697043081) (lf 3424633) (lf 129749620555824) (lf 114908697043081)) (node (lf 33538930286613) (lf 9150666003643397701648) (lf 33538930286613) (lf 33538930286613)) (node (lf 189122443157590) (lf 76972189843468) (lf 189122443157590) (lf 189122443157590)) (node (lf 16712114361) (lf 936823494653018120) (lf 16712114361) (lf 16712114361))) (node (node (lf 101165808386184) (lf 100066833752118) (lf 945866977925742660) (lf 101165808386184)) (node (lf 35738222026805) (lf 100066832859188) (lf 35738222026805) (lf 35738222026805)) (node (lf 1013431976714698912) (lf 122606553071652) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 2056439) (lf 801722100888240148) (lf 2056439) (lf 2056439)))) (node (node (node (lf 2483200005) (lf 3326245) (lf 846766894463025188) (lf 2483200005)) (node (lf 10805813393) (lf 927843788759089210) (lf 10805813393) (lf 10805813393)) (node (lf 13893197963) (lf 819750793317351470) (lf 13893197963) (lf 13893197963)) (node (lf 16040943787) (lf 1004406083345154104) (lf 16040943787) (lf 16040943787))) (node (node (lf 15944059559941) (lf 3162451) (lf 909820588183814186) (lf 15944059559941)) (node (lf 1053944578863022218) (lf 819747500822282256) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 16175079633) (lf 9150666037728258162766) (lf 16175079633) (lf 16175079633)) (node (lf 16309182643) (lf 1062972121699680338) (lf 16309182643) (lf 16309182643))) (node (node (lf 10403094675) (lf 1597475) (lf 936846584397201458) (lf 10403094675)) (node (lf 93696104730989123407855638) (lf 119857237147676) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9224371956933029675210) (lf 860278798225293332) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16846250171) (lf 7674584201973245181964) (lf 16846250171) (lf 16846250171))) (node (node (lf 12550627467) (lf 11678277678) (lf 990902974870650954) (lf 12550627467)) (node (lf 1135012671898730652) (lf 1080977171541786702) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 1876131) (lf 1004403883113906214) (lf 1876131) (lf 1876131)) (node (lf 8658034785) (lf 6936804515414115024916) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 9597689991) (lf 3244337) (lf 7748524313849688014884) (lf 9597689991)) (node (lf 1400995) (lf 981891934036115520) (lf 1400995) (lf 1400995)) (node (lf 15906513037) (lf 7896134300734210031662) (lf 15906513037) (lf 15906513037)) (node (lf 16980484331) (lf 1004411581171810364) (lf 16980484331) (lf 16980484331))) (node (node (lf 3154255887) (lf 3342685) (lf 846777889042399280) (lf 3154255887)) (node (lf 1071961176664260750) (lf 123154966773776) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 16309182611) (lf 860278797419986952) (lf 16309182611) (lf 16309182611)) (node (lf 16980582645) (lf 630578720528236552) (lf 16980582645) (lf 16980582645))) (node (node (lf 10537312403) (lf 927831143100301328) (lf 945857082321043512) (lf 10537312403)) (node (lf 66524279136309) (lf 9150404801462079504412) (lf 66524279136309) (lf 66524279136309)) (node (lf 1810651) (lf 81370236518420) (lf 1810651) (lf 1810651)) (node (lf 139105067245789) (lf 828739301813977100) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 85837127663781805736230924) (lf 13826023502) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 106115557171361) (lf 136351119769646) (lf 106115557171361) (lf 106115557171361)) (node (lf 7852564517) (lf 105014769352746) (lf 7852564517) (lf 7852564517)) (node (lf 3162371) (lf 81369766592532) (lf 3162371) (lf 3162371)))) (node (node (node (lf 145136608681988) (lf 3408193) (lf 9003074047650059616292) (lf 145136608681988)) (node (lf 100617059377319) (lf 1135020368882270286) (lf 100617059377319) (lf 100617059377319)) (node (lf 114912858300615) (lf 1135012667535654964) (lf 114912858300615) (lf 114912858300615)) (node (lf 16040943791) (lf 122609640030276) (lf 16040943791) (lf 16040943791))) (node (node (lf 9346855575561) (lf 3260781) (lf 108856349327408) (lf 9346855575561)) (node (lf 837769598262853778) (lf 9150404794865009737744) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 65426915254355) (lf 1062924286098661384) (lf 65426915254355) (lf 65426915254355)) (node (lf 16577781943) (lf 828737101985349640) (lf 16577781943) (lf 16577781943))) (node (node (lf 14429642899) (lf 927831143905607708) (lf 945859281344299068) (lf 14429642899)) (node (lf 32439015923739) (lf 11678318638) (lf 32439015923739) (lf 32439015923739)) (node (lf 794719) (lf 860288694903832612) (lf 794719) (lf 794719)) (node (lf 9445872510601273245884) (lf 6789140490831622602772) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 8117414157133615939724) (lf 16913031292) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 178125514752004) (lf 136351656640566) (lf 178125514752004) (lf 178125514752004)) (node (lf 1892519) (lf 122607894986800) (lf 1892519) (lf 1892519)) (node (lf 3178765) (lf 6936741473815424745508) (lf 3178765) (lf 3178765)))))) (node (node (node (node (node (lf 286725) (lf 3326221) (lf 828752495148138532) (lf 286725)) (node (lf 778273) (lf 864786790463569966) (lf 778273) (lf 778273)) (node (lf 56630687948871) (lf 136351925076026) (lf 56630687948871) (lf 56630687948871)) (node (lf 15503777959) (lf 14965833776) (lf 15503777959) (lf 15503777959))) (node (node (lf 11342520455) (lf 3547567) (lf 91264028901414) (lf 11342520455)) (node (lf 100617059360903) (lf 1080981571400237142) (lf 100617059360903) (lf 100617059360903)) (node (lf 8781650092566125297806) (lf 9150422830154240180278) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1974385) (lf 129749620613188) (lf 1974385) (lf 1974385))) (node (node (lf 44533509398541) (lf 3441009) (lf 120952453627952) (lf 44533509398541)) (node (lf 33538930286643) (lf 8855301925681393827856) (lf 33538930286643) (lf 33538930286643)) (node (lf 47834326425623) (lf 860277698176778252) (lf 47834326425623) (lf 47834326425623)) (node (lf 66528305946681) (lf 1062924286098276360) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 12416376981) (lf 1080971123422527516) (lf 9002902924058358759484) (lf 12416376981)) (node (lf 94905178124558541550600218) (lf 13825802318) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1827035) (lf 90166329376804) (lf 1827035) (lf 1827035)) (node (lf 1007727) (lf 7748371182666264117268) (lf 1007727) (lf 1007727)))) (node (node (node (lf 1335443) (lf 3359007) (lf 7748434241857140441124) (lf 1335443)) (node (lf 1826967) (lf 927841589735833654) (lf 1826967) (lf 1826967)) (node (lf 13960265864) (lf 138552827412566) (lf 13960265864) (lf 13960265864)) (node (lf 8255283307) (lf 97862910771250) (lf 8255283307) (lf 8255283307))) (node (node (lf 10403029131) (lf 3293515) (lf 936842186350526506) (lf 10403029131)) (node (lf 1400875) (lf 1135043458626453624) (lf 1400875) (lf 1400875)) (node (lf 15101206735) (lf 8855365002464456196160) (lf 15101206735) (lf 15101206735)) (node (lf 7852679219) (lf 990902975072010314) (lf 7852679219) (lf 7852679219))) (node (node (lf 936836693155233928) (lf 3219847) (lf 6936804531906789441586) (lf 936836693155233928)) (node (lf 33538661720085) (lf 981877088213221404) (lf 33538661720085) (lf 33538661720085)) (node (lf 67626206978123) (lf 945832893937762316) (lf 67626206978123) (lf 67626206978123)) (node (lf 8389615707) (lf 6789068428839538032652) (lf 8389615707) (lf 8389615707))) (node (node (lf 6107144219) (lf 113262785265742) (lf 1062963868517138500) (lf 6107144219)) (node (lf 68723570860061) (lf 138549740404788) (lf 68723570860061) (lf 68723570860061)) (node (lf 876645) (lf 1062939679261450276) (lf 876645) (lf 876645)) (node (lf 2023647) (lf 81369766428692) (lf 2023647) (lf 2023647)))) (node (node (node (lf 11074084997) (lf 3326247) (lf 8117414159328276348964) (lf 11074084997)) (node (lf 1843361) (lf 1008913531397734458) (lf 1843361) (lf 1843361)) (node (lf 120410416439435) (lf 7084369475098456277038) (lf 120410416439435) (lf 120410416439435)) (node (lf 1941613) (lf 1004417078461595704) (lf 1941613) (lf 1941613))) (node (node (lf 1206980094371930116) (lf 3424599) (lf 9002956957358282653738) (lf 1206980094371930116)) (node (lf 26941189316623) (lf 1008898685172187152) (lf 26941189316623) (lf 26941189316623)) (node (lf 50033618214931) (lf 9150666044325327929434) (lf 50033618214931) (lf 50033618214931)) (node (lf 68727597867109) (lf 129757338239064) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 14161240211) (lf 92369916657680) (lf 1098976173398458418) (lf 14161240211)) (node (lf 101717107859607) (lf 783712100559470620) (lf 101717107859607) (lf 101717107859607)) (node (lf 1810525) (lf 1004400583371014164) (lf 1810525) (lf 1810525)) (node (lf 68727732019293) (lf 828739301008605196) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 33537051025421) (lf 548916) (lf 33537051025421) (lf 33537051025421)) (node (lf 516155) (lf 1135030262674980960) (lf 516155) (lf 516155)) (node (lf 1990891) (lf 1004411579695415334) (lf 1990891) (lf 1990891)) (node (lf 17249050873) (lf 7748461254658811691028) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 13355835527) (lf 3359031) (lf 909817290588504100) (lf 13355835527)) (node (lf 1315106069256880132) (lf 1116998271643877440) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 1062970472298791052) (lf 8855419035764380090414) (lf 1062970472298791052) (lf 1062970472298791052)) (node (lf 1135039063399416036) (lf 1062952873400983612) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 9731956875) (lf 3473761) (lf 945857082320945200) (lf 9731956875)) (node (lf 62125695688721) (lf 6715398548333900709904) (lf 62125695688721) (lf 62125695688721)) (node (lf 14832787605) (lf 1004403881100640264) (lf 14832787605) (lf 14832787605)) (node (lf 8121147479) (lf 666607516205088776) (lf 8121147479) (lf 8121147479))) (node (node (lf 1220741) (lf 1008913528579162128) (lf 7453376419664914595896) (lf 1220741)) (node (lf 12953526455) (lf 8265006121918684200988) (lf 12953526455) (lf 12953526455)) (node (lf 139103053766813) (lf 1098959680724262932) (lf 139103053766813) (lf 139103053766813)) (node (lf 141304224653501) (lf 7305757406889440149516) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 88521223348365) (lf 15033720928) (lf 88521223348365) (lf 88521223348365)) (node (lf 1153027620231151776) (lf 13825065012) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 16443613413) (lf 122606955561002) (lf 16443613413) (lf 16443613413)) (node (lf 3293443) (lf 9002920916466635718676) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 1106053) (lf 3522833) (lf 909817289648767012) (lf 1106053)) (node (lf 86441664369572614215221262) (lf 1008913530592428078) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 12027664488512300269574) (lf 119859653066816) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1892521) (lf 115461539381296) (lf 1892521) (lf 1892521))) (node (node (lf 11342520453) (lf 3260741) (lf 1098969576328527910) (lf 11342520453)) (node (lf 8486322021408760414342) (lf 1008926176385433690) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 62128917192783) (lf 9150593966940080570422) (lf 62128917192783) (lf 62128917192783)) (node (lf 13577312605488510795824) (lf 134155384815684) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 82209907356971112272592904) (lf 3539313) (lf 1062958370958917680) (lf 82209907356971112272592904)) (node (lf 33538661834789) (lf 8043744265628499492880) (lf 33538661834789) (lf 33538661834789)) (node (lf 118211661586583) (lf 105012756086796) (lf 118211661586583) (lf 118211661586583)) (node (lf 13872496543863466033208) (lf 9002812823478508863496) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 12416360585) (lf 1135014318951071772) (lf 8707809062073997606972) (lf 12416360585)) (node (lf 103916399583387) (lf 16107503728) (lf 103916399583387) (lf 103916399583387)) (node (lf 53332555800657) (lf 909832139095752740) (lf 53332555800657) (lf 53332555800657)) (node (lf 909375) (lf 6789149498030877360148) (lf 909375) (lf 909375)))) (node (node (node (lf 872488965) (lf 3490079) (lf 828752495953510436) (lf 872488965)) (node (lf 2214830097) (lf 1008906383028650038) (lf 2214830097) (lf 2214830097)) (node (lf 12175328519692063694914) (lf 138553095848026) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 8255266891) (lf 936846585403932722) (lf 8255266891) (lf 8255266891))) (node (node (lf 13624270987) (lf 3490127) (lf 7674647268860702900266) (lf 13624270987)) (node (lf 90068884532267569981440010) (lf 7600761199080276983824) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 132505178595473) (lf 9150593972437638709312) (lf 132505178595473) (lf 132505178595473)) (node (lf 16846332147) (lf 114355585351760) (lf 16846332147) (lf 16846332147))) (node (node (lf 3422724115) (lf 3506557) (lf 7748461271151486107698) (lf 3422724115)) (node (lf 93091568025198314593337364) (lf 95667980976156) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 67626072629275) (lf 990868890211549196) (lf 67626072629275) (lf 67626072629275)) (node (lf 16980599027) (lf 7748299120674179547148) (lf 16980599027) (lf 16980599027))) (node (node (lf 6107389979) (lf 123158389915744) (lf 120952453791812) (lf 6107389979)) (node (lf 68723570810909) (lf 927847087629516864) (lf 68723570810909) (lf 68723570810909)) (node (lf 942187) (lf 1099000915631702052) (lf 942187) (lf 942187)) (node (lf 9445859000902036996286) (lf 6789203541226405904404) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 738671712145571973) (lf 3260715) (lf 936838887815807012) (lf 738671712145571973)) (node (lf 1335331) (lf 1116994970222878778) (lf 1335331) (lf 1335331)) (node (lf 15906513099) (lf 9150422825756193669166) (lf 15906513099) (lf 15906513099)) (node (lf 13429788193594314408036) (lf 1062950674377728056) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 86321394720901) (lf 3277145) (lf 97861098684464) (lf 86321394720901)) (node (lf 91277957943850287122137102) (lf 95667175669776) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 12470512453668770955282) (lf 122607492390962) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 13724918087124272316468) (lf 1098999268176199772) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 29139004465171) (lf 878297594512916496) (lf 1098976173398622258) (lf 29139004465171)) (node (lf 7010591510958326464662) (lf 8855220867485170778140) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 68725987057693) (lf 105013293121556) (lf 68725987057693) (lf 68725987057693)) (node (lf 68726792364093) (lf 76971719917580) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 51129237020685) (lf 12483584058) (lf 51129237020685) (lf 51129237020685)) (node (lf 1564859) (lf 102266258800686) (lf 1564859) (lf 1564859)) (node (lf 1990819) (lf 990896932522786854) (lf 1990819) (lf 1990819)) (node (lf 17249018097) (lf 7305757411287486660628) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 7305658333200028598407) (lf 3277113) (lf 9002947946860493013028) (lf 7305658333200028598407)) (node (lf 1026913085091496068) (lf 1008919577168183374) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 44535523139655) (lf 9298167915131978907694) (lf 44535523139655) (lf 44535523139655)) (node (lf 7584210991) (lf 111057050353732) (lf 7584210991) (lf 7584210991))) (node (node (lf 11745222795) (lf 3162467) (lf 1098979471933243440) (lf 11745222795)) (node (lf 32439284441139) (lf 819734300642934800) (lf 32439284441139) (lf 32439284441139)) (node (lf 14765670548) (lf 1004411577682149384) (lf 14765670548) (lf 14765670548)) (node (lf 16712130803) (lf 6936714436824497684488) (lf 16712130803) (lf 16712130803))) (node (node (lf 3691175943) (lf 1134996725959720976) (lf 909828285704781880) (lf 3691175943)) (node (lf 12953526441) (lf 8855364982673246896156) (lf 12953526441) (lf 12953526441)) (node (lf 16980386013) (lf 860280998322323492) (lf 16980386013) (lf 16980386013)) (node (lf 139104664395965) (lf 945832893065232396) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 103914386137229) (lf 16643981347) (lf 103914386137229) (lf 103914386137229)) (node (lf 581699) (lf 16107044916) (lf 581699) (lf 581699)) (node (lf 7449927751) (lf 122606955724842) (lf 7449927751) (lf 7449927751)) (node (lf 3490055) (lf 6567788577942053109796) (lf 3490055) (lf 3490055))))) (node (node (node (node (lf 1597573) (lf 3277077) (lf 990882084149395492) (lf 1597573)) (node (lf 1564833) (lf 113262784528436) (lf 1564833) (lf 1564833)) (node (lf 15503843527) (lf 138551351017536) (lf 15503843527) (lf 15503843527)) (node (lf 1876137) (lf 129749620613168) (lf 1876137) (lf 1876137))) (node (node (lf 1384585) (lf 3211591) (lf 846767993974652966) (lf 1384585)) (node (lf 101716168335497) (lf 1080987066810892384) (lf 101716168335497) (lf 101716168335497)) (node (lf 1513271053890756686) (lf 9298023806540972556346) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 16175194349) (lf 122608834773062) (lf 16175194349) (lf 16175194349))) (node (node (lf 82209907429036952849055752) (lf 3309941) (lf 114355115524144) (lf 82209907429036952849055752)) (node (lf 64324987412517) (lf 8855446040869469945872) (lf 64324987412517) (lf 64324987412517)) (node (lf 1108007568553853078) (lf 1004403881369075724) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16712130745) (lf 8707691939896383438856) (lf 16712130745) (lf 16712130745))) (node (node (lf 101165808402580) (lf 1597608) (lf 945864778902454340) (lf 101165808402580)) (node (lf 9224227824150619963546) (lf 819750800967778350) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 106390194929471084095471648) (lf 1004417077119418404) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 2105583) (lf 7305676346494193844244) (lf 2105583) (lf 2105583)))) (node (node (node (lf 1409392645) (lf 3227941) (lf 828752497295687716) (lf 1409392645)) (node (lf 6509830161) (lf 1116999922186387510) (lf 6509830161) (lf 6509830161)) (node (lf 99740291233317385788735498) (lf 136355548954736) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 15906726091) (lf 990896933328093234) (lf 15906726091) (lf 15906726091))) (node (node (lf 7453250302387237781643) (lf 3244369) (lf 828755795830571050) (lf 7453250302387237781643)) (node (lf 837765199679471754) (lf 11275468816) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 16175079633) (lf 8265123242996786741326) (lf 16175079633) (lf 16175079633)) (node (lf 16577880243) (lf 1098992666073096272) (lf 16577880243) (lf 16577880243))) (node (node (lf 5570453523) (lf 3408255) (lf 7674692309255023198258) (lf 5570453523)) (node (lf 30239992635415) (lf 105563585773596) (lf 30239992635415) (lf 30239992635415)) (node (lf 121510733439179) (lf 860277698713649172) (lf 121510733439179) (lf 121510733439179)) (node (lf 16846315739) (lf 6936714439023520940044) (lf 16846315739) (lf 16846315739))) (node (node (lf 14698127515) (lf 136352529449080) (lf 9002920943954426413126) (lf 14698127515)) (node (lf 139101174472861) (lf 1080969474960392256) (lf 139101174472861) (lf 139101174472861)) (node (lf 1925349) (lf 860285396503117862) (lf 1925349) (lf 1925349)) (node (lf 8658067553) (lf 7674647256766074994708) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 4764803079) (lf 3506479) (lf 1098968476817063972) (lf 4764803079)) (node (lf 417827) (lf 927848738507571264) (lf 417827) (lf 417827)) (node (lf 15906463885) (lf 8265006131814288850990) (lf 15906463885) (lf 15906463885)) (node (lf 1639378441600868452) (lf 103360468910140) (lf 1639378441600868452) (lf 1639378441600868452))) (node (node (lf 702640716170477700) (lf 3178845) (lf 990889780730806320) (lf 702640716170477700)) (node (lf 131403384938639) (lf 105562780467216) (lf 131403384938639) (lf 131403384938639)) (node (lf 14430134419) (lf 860277697908342792) (lf 14430134419) (lf 14430134419)) (node (lf 16712114419) (lf 6567671468958578475016) (lf 16712114419) (lf 16712114419))) (node (node (lf 1243022085866012676) (lf 837759150552727568) (lf 891813885987291192) (lf 1243022085866012676)) (node (lf 9076653868811560468630) (lf 837755296490618908) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101305051) (lf 1004411578487455764) (lf 15101305051) (lf 15101305051)) (node (lf 114852565098911132447113276) (lf 6789203536828359393292) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 85837127663781805736280084) (lf 12885450816) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 96718788228421268288241696) (lf 119858445107246) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7315693637) (lf 1098983323579875366) (lf 7315693637) (lf 7315693637)) (node (lf 17248952513) (lf 891794094777991188) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 1188959098322862084) (lf 3522875) (lf 990882084149723172) (lf 1188959098322862084)) (node (lf 10847144907794593103878) (lf 1117005968225271886) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 43435743043599) (lf 864793387331960884) (lf 43435743043599) (lf 43435743043599)) (node (lf 16175194319) (lf 115454224400447) (lf 16175194319) (lf 16175194319))) (node (node (lf 13892968591) (lf 3178861) (lf 990895278289027120) (lf 13892968591)) (node (lf 102816619585683) (lf 7084369458605781860368) (lf 102816619585683) (lf 102816619585683)) (node (lf 16376365204) (lf 122604674023432) (lf 16376365204) (lf 16376365204)) (node (lf 16577880279) (lf 9002749773083725561864) (lf 16577880279) (lf 16577880279))) (node (node (lf 1499287) (lf 13087506460) (lf 1062950674377670712) (lf 1499287)) (node (lf 1116998273120780456) (lf 9150566931048665137180) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 16980353181) (lf 122606552743972) (lf 16980353181) (lf 16980353181)) (node (lf 9445872513900345000124) (lf 9002956940865608237068) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 6936696433977169445004) (lf 16912449571) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1663171) (lf 105565330604086) (lf 1663171) (lf 1663171)) (node (lf 1958119) (lf 105015306240048) (lf 1958119) (lf 1958119)) (node (lf 3260681) (lf 8707610890496253411364) (lf 3260681) (lf 3260681))))) (node (node (node (node (lf 1597575) (lf 3391773) (lf 6936777502612443775012) (lf 1597575)) (node (lf 1564827) (lf 131954482479156) (lf 1564827) (lf 1564827)) (node (lf 8486466157489704943750) (lf 131955220676686) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 2039977) (lf 1004403883919212594) (lf 2039977) (lf 2039977))) (node (node (lf 2885787659) (lf 3162443) (lf 828755793683021866) (lf 2885787659)) (node (lf 12416524453) (lf 1117024657037197347) (lf 12416524453) (lf 12416524453)) (node (lf 1712335) (lf 9298140900131284402234) (lf 1712335) (lf 1712335)) (node (lf 17248952529) (lf 1099000917913403462) (lf 17248952529) (lf 17248952529))) (node (node (lf 114909770817677) (lf 3449251) (lf 134148203937840) (lf 114909770817677)) (node (lf 64325524332597) (lf 9298239956233342550032) (lf 64325524332597) (lf 64325524332597)) (node (lf 189124053770326) (lf 122604942295052) (lf 189124053770326) (lf 189124053770326)) (node (lf 17249018041) (lf 1098953083654275080) (lf 17249018041) (lf 17249018041))) (node (node (lf 1269787) (lf 107214598897718) (lf 111056580591684) (lf 1269787)) (node (lf 35738222026781) (lf 105564391079988) (lf 35738222026781) (lf 35738222026781)) (node (lf 1153045214564941984) (lf 990896932388569124) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 2056431) (lf 828743699055116308) (lf 2056431) (lf 2056431)))) (node (node (node (lf 4630683653) (lf 3162407) (lf 7305757420083579682852) (lf 4630683653)) (node (lf 12953329821) (lf 963872585778118714) (lf 12953329821) (lf 12953329821)) (node (lf 15772377291) (lf 837765192095268910) (lf 15772377291) (lf 15772377291)) (node (lf 16846250187) (lf 105015709040696) (lf 16846250187) (lf 16846250187))) (node (node (lf 9887580933094851559428) (lf 3227987) (lf 936842186350690346) (lf 9887580933094851559428)) (node (lf 8633913991695749628042) (lf 864783497096069136) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 15101206673) (lf 9298239990318203011150) (lf 15101206673) (lf 15101206673)) (node (lf 9224480056519836713138) (lf 1098993765584617535) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 12013707411) (lf 1335363) (lf 945853783786160178) (lf 12013707411)) (node (lf 93696104730989123407757334) (lf 123155772080156) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 8191345281055680184474) (lf 1004393986301149204) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16846119099) (lf 7748371178268217606156) (lf 16846119099) (lf 16846119099))) (node (node (lf 14698111115) (lf 11677491246) (lf 1098989367538155594) (lf 14698111115)) (node (lf 1135012671898730652) (lf 1117010366607327318) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 1925351) (lf 860290894061338662) (lf 1925351) (lf 1925351)) (node (lf 8658034753) (lf 828743699860488212) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 10134560903) (lf 3162419) (lf 891802892078989348) (lf 10134560903)) (node (lf 1466531) (lf 1008911880586788928) (lf 1466531) (lf 1466531)) (node (lf 15906611341) (lf 8043708253324154880046) (lf 15906611341) (lf 15906611341)) (node (lf 139104396091621) (lf 936852082962071612) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 5301739535) (lf 3318163) (lf 101159633616944) (lf 5301739535)) (node (lf 1071961176664227982) (lf 131951059927056) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 120410953375891) (lf 1004393985495842824) (lf 120410953375891) (lf 120410953375891)) (node (lf 16712114405) (lf 9002641686692668473352) (lf 16712114405) (lf 16712114405))) (node (node (lf 1220755) (lf 927848735286345744) (lf 101160975892536) (lf 1220755)) (node (lf 66524816023607) (lf 7084387479601361141788) (lf 66524816023607) (lf 66524816023607)) (node (lf 16980353243) (lf 122605479329812) (lf 16980353243) (lf 16980353243)) (node (lf 139105067245757) (lf 7305739392490930634764) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 86322065875085) (lf 14362632278) (lf 86322065875085) (lf 86322065875085)) (node (lf 141300197728441) (lf 138550143057966) (lf 141300197728441) (lf 141300197728441)) (node (lf 6778560549) (lf 1004400584847409194) (lf 6778560549) (lf 6778560549)) (node (lf 3187075) (lf 1098959680724041748) (lf 3187075) (lf 3187075)))) (node (node (node (lf 9731907719) (lf 3440961) (lf 6936741474914936373286) (lf 9731907719)) (node (lf 96218610196615) (lf 981902377450422358) (lf 96218610196615) (lf 96218610196615)) (node (lf 131405532717255) (lf 963883575726948404) (lf 131405532717255) (lf 131405532717255)) (node (lf 16040911055) (lf 14965997636) (lf 16040911055) (lf 16040911055))) (node (node (lf 26939175854093) (lf 3309933) (lf 111055641018416) (lf 26939175854093)) (node (lf 1089973376620322978) (lf 9150422809263519252496) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 48934106587159) (lf 1098953083654496264) (lf 48934106587159) (lf 48934106587159)) (node (lf 16577650871) (lf 846751500763267080) (lf 16577650871) (lf 16577650871))) (node (node (lf 12282159239) (lf 927848736091652124) (lf 103359999148092) (lf 12282159239)) (node (lf 67623924949035) (lf 1376308) (lf 67623924949035) (lf 67623924949035)) (node (lf 778331) (lf 1004403882979688484) (lf 778331) (lf 778331)) (node (lf 1056887) (lf 6936714443421567451156) (lf 1056887) (lf 1056887))) (node (node (lf 8117414155484147122316) (lf 107214061076526) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1459221259480481796) (lf 105565599039546) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16040911047) (lf 105015977410608) (lf 16040911047) (lf 16040911047)) (node (lf 3195149) (lf 7305676355290286866468) (lf 3195149) (lf 3195149)))))))
set_option maxRecDepth 524288 in
private def p32036 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xf9a987c24507cd4c3640c8916a6170194982828ca613091c0cd42d78f5e0b5c116530780da181c20f530581e603bc01553038b86007c146530187a21bd40bb83529f5315f43e285948ad715ac2cf4f519f5243dc0e68f50a5ff0f4c075920aa5fb05e497252fb84620e7c97cc1a503ad4bde11988ed03ae20964438824a5eb2adc1748b8ea5e71cd41c945998afa1662978c6750ce61742977c3d102ee0d3a976c8e5123b247c48e52eb8bfa1882974c7950f3a1dca200c3ed007e055c9548400a5cf0fe427952e58b121bec20d8516a5c716248f092d50df6145a970c3f70c8617421cac3cf07294b7e123859e90a718ac04f85b3055623d443c8852a5bb4b4c96dc23b043607ea96cc60125a94b5e3cb86330ef14b56030828e8c03181430087ae85e7095c17952d38476064a968c2e718b54b3e39a8394a4931f2492452cd8f9a0f923fcc8df0ff14b2e121819aa593096c2fe828aa58f03741674397879e0e5a962c643016a0af2961c7b30d921d4a16fc3d305bd4b061e6823f07c109c612c85eb04e14afe16d92bd8d0219f42e852bb89f6147a2d1c255013e0ab225ec4bd0faa168a1f4c7d907d14ae695c8efd020a3d1a95cc10702163b6295bc7b50ea54ad60bc851487ff00ec1ff52b38422086c0ca52b184aa028c156404b84b2012a957c6b109dd1f7e2eb862b07da095404f803b0fbd224646f8890a55b084410d819aa42b48540ab481991be2062025c04b04e14aae2f3876d0dc54aa6449881b90f2206a8f0c60723c14a9e3e68778a54b12543e0866f2547239c950c90b12121a4a94fc66f07960b9c06e82cca53b0edc94dc7cd07cd4a663dc83d6a52f15f43e084950b2d4a5612483e6a5270fb41ffc5d707fd4a462ec862b04aa027c91682ab251f47e441950558bca178482a528da0161a2c827528b8e5e1f1c3d7528987ea162c2c4841ea50b1f6494252878e2e1c7c3d7485f81460aaa094c92510bd048e0948215024509be12c804d04dd4a162c2824d0b4506760ce85dd0bb246d20ced0550baa415a0ccc19904260672941c14909c50cf61e4833ca50300d41ff807524ff1fcc445527d8bca09b2929c3c524a549ee01a83fea4f30fd403380f7083d49de2f29275809609b242ac93510a949ce4719271925a207a937c24524db05e40cd526b8f8215f4336847b23fb1a4c8fe88aa8e5f1cc439785d0a4d309240758126a4cf18ec342426d84b209b2146c25b0519478612d91e0a4cb0f341f452638bc61b7431052618bc61c74310525f8e66159c3bc525d87ea0924093806701da107a92dc1a70a69121e2c580f7090d496639b84d90a81495e2be823924a6165c92ac88311d323ac474525384720f6a928c049027600aa927c177048a0d9c0cd524d8e5a06bc1c2524b879e1cf4924c6730f5d491e2c2856d0b3d080635e8149060107fe0ff8211040148be2d9922f0ca9491618c812f02b1490e2fa8059082549068e9923f80ee48f641a87f3924e1fca91dc6790d411fa63f4923aa43f0ca413447e990761fa4448915f0bca0fb481b8041243d48ee8af85e5206e01042e991d2897f12fc90152398e6a1eba91bc7c90ee548d647d8836a4671d2432a5231912a22221fdc3ed07f548be47b892511dd48b6128803904d1100e1f68402a45718ac32852298476065a0efc0d703be079c1165227871e08b2912c3ff0caa488e44688fb923223ea90fc5d30801212690f88488fcb1f9448a86d08fbf0ab442487df1112100a910c6ff03060d4a44fc89f243f2494444521d9e2a040c8744267807609542ef82668317062c0c2822ca437176c01f8402a43317741968268a42f1bfc0c18514a42b20e440bc903102d484e062889f124a1ff238ac7150e321eba908c4a3241f19dc350520d842a084c16f87a506a9482e33c82dea4131ccc2a052078bca09aa902c0a901ad480e2c285a28caf17f414c834700d20a3a329c6570b4e194a900c18d0efb061c116413d8c521952003c007000a480209dc13d027608b2243c683090d0b761e982dc8ef71dec3c9877ca3b7097c8ed52018d4e0bca423c58b090d1fb63f68846a3ff1e44349893323fb24d448251fb924a227a44ac7df112947e64928848a3ef1f8445050bd82f208b2460c62b0c5242f244bc7e5118121863f288608fc31f8444b51f5806a00cc8f9c02f1e7147c632a86510f6a1a4a453c5e320ad0b661e982d890971fa445348419082249c425483f924a20fa426c919109947be12c8270a3db239c405c90b101547ae11e80cf03f106060be8181005547a60bf817b0055479e0ba817300550f9e1e683e6a3cb03741718114a3c7178435051e180da0a3a8efc3b1047e0f9a1ecc3c507b12ee609f830097572ee41b0835b17552ee65dc835d1751477624f841ea3b704fc3598300a3b308ec8ebc1770335474e1288266a24f096c2e082f9052128268e991271412412c1849138a3a7474c18f8307063640aa8e8d1d1063e0c6c80d51cf8f361e4c0da839494130c34191901e92b7473c532895b05ce28228e7d1cf14220b8c4b551d5a0120c5c8665127a24e474e8e98313065240728e9d03b061e44ca8e8d007065243ba893d02d224e0c5c8aa51cf85ca0ba44a751cd8f361e648e5c06500d208b28e4c2e505d22bb28e3c7990f2607042a051c586d605dc0cc43fd87da0ff28e1c23907ad) (ReplayFast.packedGroup 6 0x4e1e9c38478a74b10e424353a381da034c09253a1921a1a4a9cfc439273b070439f8542a737105424487818f4a145a34ac387054e0b72347c6950f021a3a9ccc231272f1f0c1ec53958c8e11a29c9c4b502494e464068882a71f03ac16e538d8f8a0f629c5c04704d94e2605c9387885211a29c2c66527071b843b95381a52e4dfe93981d8a6fb198c908485791d2215a9bdc1a703b14de63e2937507b14dde0cc817706ed4dd692a8432a6e7037c23c5371a6ca1a4a9b7d31507f54db62b792dea6d71ccc2a15369910a243a25fc247097d16862a3824b849612e42d05367849615aa9b2d3610b314d8e219936191d224329afc67905b94d7634182dca6b719c4167535982ae206c4165357822a203e4078692a6ab225c447535381be1faa9a8c22303354d3e3aa934d91ea238a9a5d297269347b408a43e9879a0fa29a3c5710b414d16448882aa687013493e534182be065a99fd0ed213e437c3ef8f46a67b037408a533b8fd6238202ec05d00be08b23f3c7e710554ce62fd93178bc21882985c24524c94b8e10788eea5b3044c348880f901e243a963c5db262d4afe2f092eaa53308ec9945281819a00aa93dc4150a2d49ae06f8114a4b7011c93e525782920c0a924d00b0bb6406a922c7b70a9e1652920c67905b548ce2589202a44b21dc476521982921af4181520d8ea617543aa42d787a60b5a0efc04903bd214e12a8852a3cb0fb491251dd87a64afa8e1c25b25b124ee1f69280927300cc920493784b64c2a49ac25b25c524ce2ea9232925b0f1492b492b891e49aa2b5c5850ad5249e3989248924b0f2c963491f878a4a6248cc3ed24f5217e318885e922b15fc92d490b842e4832484c03d243123ae01f924484c7094413143db878a0f6a166c3cb05990ab612a82ac855f095415742ab84aa0aaa21bc3f1086d165e11a91e4886715f42cb440d87de1032209c3ef08250cfe1e4833e84f3094c13c427784a609da13dc25304f50b3e1e582ce87070fc421942f5878e0e0a132c25104c909a6128826884af095c17a48df878a470a1ebc3c507ad23561fa91dc910f00fc1fe44cd87e61332207c3ef081d10461f7841089930fcc26444d187e61342265c3f3099514c62bf85308a6b15fc29a44798b0611e2408c88710212216443888490ef221c43b486d910e21b242cc88710b1203e443880e841f23ac107405b91d6016a411c8eb104522be47588ae90f323ac46a480d91d62032006c879001920f643c883c900f21e440347fb90f21fea3f3c8df0fcd22e646f88b8900b237c402490392162422456c90b1159219648f8864918f247c4634139925a04e247ac92d1255234e49688d290e724b44394831926a20c23f5c9350fd5234649a88d0918b24d446248ab926a22aa438c93510e1219e49a886691e7240c48a48db9206236a467c903119d21be481886e91b3246446c48b7923222da451c9191145217648c885c9003246440048cd924e233245ac9271169216e493885a905f249441747dd924a1f7245ec92511791e4649d879091e324dc3c848ef92721e42418c9330f2116ce47885b2905f23bc2d9482d91ea16ca415c8f30b65083e417820e904f20b410748119062083a3f7c82b041d1fae413820e8273204409c405b8fde016a006c7eb00191f9e3f3800c8fc71f8c00647dd8fba003240fc2330afa165c471892d103e06940eb892b0e521d4c470893510e20c641c25337889611f4235521f84a2175490f4385878e0e121c3c3c7070d14ce2bf85328a131604284450b8b02142a23dc58308f510c61f88430886b0fc421a442f87e210ba267c3f3099d16562be85948b2715f42c94fa984723ea2979c3cf25e548262c39208897b161425e52cd879a4b321f4c24d07d14b7e2c292dea5af1e7c96b52d584b64b5295ac58925694b8612e92e0a59f0f3c9675297846e4a5a929c7c524a54ac631892b0a5071af4941521b87da486a916c5d92459491e1209246a49b0f1c926520784b2481a921c3ef248549662c39258a4170f4c90548a78bca229a16dc3d305b50b861e982e084d70964135448b8b16122a15bc25d056d0aee12e82ba8573097415c453d8b0e14f2225c3f708952ee612f8bb8890b162c24244838b16120a244c58b09110d461e8835086ab0f441aa435787a20d5a1ccc3cf07310e4e1e7839287230f3c1c8428f84b60a3a145c25b05150a4612d8290857b097415e42fd84be0bf2180c25f0601138e1fc84e28513096c14445198b12146228bc5890a2d14562c48514869f0f441a7435387a20d4a8efc3cf23bd0c1612f830485ff097c17f430384be0c0a15fc25d057d107e1fa841e8a23162428845138b12144a1f1c3cd07c50f961e683e487c30f341f0459f8b0a167a2a2c5870a8915062c385408a7f161c29f45438b0e150a2cec5850b39166e2c2859a8b4316142d0530787ea4c1a980c36d26014cd62f49274a58b097496253338bd609ba94ec23f2539485e2c492168403097c100522187a2488232bc25b0cad4cc62c2856925bd4cbe2f186e2a65b049c995c06505194ca60b28194a64f406c3a49016a64b12d40915323896648ea414c829041d4c8601f8402a63f05649548402880304c4200531d8bc6188498dc5c10dc5232647588c890d3247c43453198486049a98bc6cf08064c564488916a62704bc2005311847e)) (q (ReplayFast.packedGroup 6 0x1b9446a46eb834a0f1c2be92650f2a1e5c3758afd05de0e1443988f111ab1bb458987e382f249ea375c1a5046615f4375881d03ae0534a3646eb834a23444f780d9108e10a421c8915162916ce243935d085210e41538b15070e1bac29a41018a9e08cc3db857d17e216cc5508a9f19460f1c0d28729103e124465e810111aa31c406e89f314963244177838510ea23a4411820f0b2a4f9c0ec816f02e202ec05e851f119e1f8a525c365179127ce6518729034a153c11987b70afa2fc4932879513e6207449481d70ea605343608325063213cc90c90ca93e721c44f7838505de32424f7c3c710e21fac1c2816b05da0d4a46ac1a5090e4d742148439054e331c1c389150dd721e443a4101834a0f1c083810103b2207443887eb070a0e1c0b582ed05de0a9c648935d18e20b145e4883106ca1b941a945b38a9e2fc43db8495103e301a07fc0ff168506b610e8542821f1ca41e38b2b046e0b9c4c589890f6e15f421988d5269e238447188310c96192443888f5290e043c1b28b5d05de1bac17a85b3109a51f41c2410f8dca2d444c5898924ca52343cb838505ea52540d682ab16ba213437585b281ff2b8461b940117e230542a788d505ce08cc246942b11c649c407f8a4b17222f741b7810f24c923563c38689269d043e3ca8797292a2ff43c9848d046650ac47088ab021e1c9c61681c10aba23542a194051841043e1e489f313de153c119942b11c623d4a43927127ce239c40588e10f6e15f49a7920d1062192437586ed105a30945d6810f00e249b25d6c3c9017602f4006816f0fd6067c0d38c2d0aba134c2a04a4b891a1edc2a7881f175a0dbc24687b70a9e207c1738c4f175a08cca1588e324e203fc47389031016238445592650f2a1e5ca4a8c87293202e452587870e4e327464c86470d19293e04b926e94970f2424687b70a9e207c1738c4f175a292c52782332856238c47a948724e203fc9f388e10afa4d3c90686470d12192441886eb270e20b2a4cc1dd021e0534a4bc07103314e1e1e48a4b149e22ac119857d017202ec05e800d02de1fac0d38c9d1933157446a8c9881ff082c07f81d891ab15743cb879301ee10e416f848b0a7a0a0413f88d4993312349c38c98a92b09f416f822306a95006a008b42a83f0d9459551c78382507c8e3549385fe0bf40a29258a9232064428548f89a6485a46ac4d311a9523617682ef16ba09f41a8547d835a0aaa0d4c66f01ba1ca411b8115022600bca46890510aa21c494f82cf28fa0aa402a87fd0fba0bc40d48384a91b1edca3d548b846e1edc21988e71206238c47a88e110e2262c4c48729269e483432491f12912037c34a868316e15226473880b11c221c408a8113005e51f606281ad013e0e1a8f8c7fd100a20bc47f866b23e1500624687b7046650ac4738903186e5004a3e535d81ee4d72a43c6c50e4a4adaa42c03b0806520e0609481900e224aa3fc89308054f9e0a793e6a8fb127c610547b8cde1a4aa21c3cf288551e6022805d005551de9a68594a8eb08740935473898613ca9d8c733276151c643c81a70e4e083c27f8532a8df1f64901546d82ee065a9bcc23926f151ae2f5826a92630aec15b8643126151a62f2804aa8cf011ca32c5e923dd518e46388e4a8c31064244545f847607f2a2ec8d311c5516e4118882a8b3037c08954578bca0a7c13754558c8e119294ac7d7252950860d29420a8a706c40d9802aa8430e9ca10545184924a6aa27c1b703f951361a58300904f202c4134161836205840fd53dda7ba150aa25c7950f3a1de2480c8071201512614a9332a88f1bdc3d754458ce211e2a21c739072a1ade35b87aea88308fca1fc7d707cd50f633882cca8770134138539581724e52a1cc04d23dd50de44188e90b3150d601d80c4a8671cf41cb543189a615043ce8514a5b3037433792d8a85f0eb43dc83d8a84b1f2ca12542d81ba0b8c089542b8a9e50a63db8432a84f1f3498754258ade1de2952c2e72549508e3cf8396a8431ca41c3541f84020e52a0ec639057142f62c490bca8371f549a3541991ea21f2a0bc16302ba00aa9bec7c926f9505645788eea8271f649f454118ae20904a07c7d90b3d50362b882410b391a5606c820b0d29502e0db93b0a6cb4d943485409893e4e92a03c7930f2e150c2a092c509b64c1416e416981aa05a40fc534f8f824d3c94b5405885211e29b3c7cb26cd500e16c82df0cfa0af2a00c66d0d254ffe3e5856f0b354ea62b787cb27514ff680893fb8bbe4fe602093f787f609a49fac83d11254fce1118192a7e315cc23353ef81ca11ea9f6c7cb26d94fae39f8544a7d309141b79264a7cf06840eb53e581224f8e1218120a7c312541749378a7bf05dc1a953dd88524dce3369372a7b712c494253d98b720c029ebc2e301ba4f561ec939102250bee39c82faa7a703a409342fb83720bec1cc53d18cde0b949cc93690d2124c60e08542904b209449853cf8aea13b29e6c2f7069d4f2e10a822303294f260bb8354a78f024c98c53c5882e17429e1c0610519484633b80ed2422049422b8846a7834d3c21953bf8bfa0a329a3c241268d4ef62f4826aa77706dc2a153b98cda11e29dbc64708d54ed60d3854d27671c9c29a53b18872150a9d7c76d09ed4eb62ec922d275748d432a538184664e029d4c24d0b3d4e9e11d816503f1) (ReplayFast.packedGroup 6 0x531ca5c8d6b007a52f4a65c157102e20e413454c98eda0eeaa63c3cf07a204ac09782fd1b6d53161e883cf042e2c8c112819516ea36dca5f8cdd0e3a375c35394b91ad617740198703297a530e13494c19072373e47986ce9b6720ec3fc807d05c636ca591d4bf0f361ea439094c1297a08943cd821703362c8c5d1842524052e9e2118516964752fca5e81650dba13ac5918ba70a9e373aa60c225042e065aa5cd343044a085c2f294b8a97f52f41e883cd17e20ddc6dd835f173d52f6a598db7079e0f441e694bd1ad60c2418a8317061e36ec69e8dd71b7e0ddc0b286dd077952f6a598db707a20f34a5d8dd706320c3469e8dbb04de18541bb54bb844a085c99985eb297309b40238194a96f011c2f5826ca9670f3c1e894b2a96b1c746eb54b385fe0bf45ba85b90d66004c69e826d1bae0cb46b5428987a20f4c0308288a9630eac48f54af878e1ca441853d58f8608d417493d4a95b01049fac3fb27ea474aa55c25d04b60b6aa54c7d727d11ade35d86b6a94f3f148b9832d2065529601e8262a9471b6437092bca943091c0bc859f0f2a145aa4fc215108d527624f8486a88b0394a22549b82f20652a4cc8e910f210cc101853496bb152439387b7046650ac1d78b5ca92b02bc0528464975b08dc06f8bad0b31524e12283e0a91b00cc2ee8323291701e491e8268a913015401a807924fe0ff2a43c1c10e7e1502a3ec7c70dba1c825b1c7b716c551ee3e88720a8df039c074802a8113022403f802aa7234e441ed5461834a1ca41c254598dfa0d5aa26c7b70a9210ca8e6c797239a0b7aa00c2370922516219fc6ed02e20cfa1b8c3712801507e1d38c04a82b153c0ec541190e623c2a05c5df0805501e9a68758a8031f4c93253dd91ca239c48e89030e221e34346525181520974928537f8466069c2a5937f0b290e1e0d283a70e520e1a617d3dd185e152c5a253dd8a92153c59e53c58e4e24529e0c6e70e1949a625a9268a74b0f3c0da822ca65303d433b9460a3c706dc21f854299931e4c39c873d23c6174265ec23b15fe4ca265cd12728992c66069812296172c2c6648b1d092232f2585cb0b092a124c65c4b0b9632123c585539f8d0603dc244534fa69e30da9c6c5db08064c543664afd82e22bf29c3cb7514114d060549340a69f30cc24a8ae0a68318e415d528184724e321c3c871070d495e0da92cea41b2a840e08931072d48162b9873308724ec49c2853d08c2087426c865d278a12128f8c5b70bd200442258468a38f037c11784912856331e8f68112995f05c4376820f10d60cf2651c0f3050e0b7a64ec15f02ce00aa64cc793238d209e4138112992b010c06b4c9189a61452643c5e70dc52c4e3418b12989f0b64612c22306ad2f263938754820304040eb4169862e3c2207fc0ff02d230525d6c479115b22b44734b7b85de49325bbc2ef07092dd609f82fc96e3060c28b4b6982f2145a5b1c59516bb4d343a94169a82205a457049158f6e4f020b4cc37122a05a258ad30505bd2bb657684d30f3a150229fc3f907ee14fa0b4cb1502d230ca589c0f705bd05a693283e107621ed424a85490aea27d44f88c2d036e2c4c0b4940711562f744828b2b85ce51ea58acc3317e2245494b88e311ea23844558871092a08dc2be87b50aea0f8493283b10f2a1e5c60387290ea62c4c61681af249a0c3417790eb17fa0b9c4f7869517b92c4e4f889f50f2615d40db940b0a8605a4a038c2108522f7406f944495ff15d410d817502e64e9c0b4928095fb1bb419e4aed89a614fc28a844103012ad624392c526b9207e470843281ff03fc40f8caf13e712c44f94aa188822a7e0df85429497292c0cd819902ce479a525c0830116479c9a0802a93e715a42ce498b8872262a40fc81f096230ca408c8111161262e3c987970a86262610e884690eb0d9493287950f2e525240fd46f18650406411887481ff2d0c570810101fe30dc60a854f252e239c48184950f6e207c4c4947b17b926261738bdc903f207c48ac36f1721207e2a7929711c222ac24a92650f26207c3c38727185a07049d28c2101be11e421488d58aba150a40fc54f252e23844558495269e191c40f8c2d03824e942ae93dd1841207e94b88e111a2069c29a93810dd710a405c84648b67012490243358aba4e7a0d4c04901ad040607f87b717e204045848cb1192a2da424a810f8a9e207a080c7b717e204045bd8ab516c61254394810f0a8e15245bb85b316a20b9c0d4941f16ba0bbca4990d2835319bc17380dd17e22d8c087854916ee151c39483c7046e12543db857d24ca43943ca879303522154418892504e61bac19a8b5c8dd727bc0cf92590a82495c1a841a985ce12544c58989101206a22d9c237092a2d8c5f893a516e2037c33685b3283e2d7417786eb033e496417f913707be4fa459546eb878e15f41c2887311e21b9437545b3a74a2dc433680df16c60f1c11b84950afa2fc493287950f2616cc5ae82ef0dd6067c2a0854309a610a45ba84790dda5052375c3c7070a21d4457820f08f605ac0b884050a2e2dd22d9d2650f2e1e54a4a8b2a821f1ca411b84951316262494b810f269e238c473864b0c9223d44819487291647c45a880dd291104063db857d17e2153c0808b1d15fe0f1c0d28729103e123c58585b315da19bc375836715fa0bbc1c2887311e2))) (q (q (ReplayFast.packedGroup 6 0x5046949948129b92dee396941116f54a869508880aa6b00bc0819533a98e01f2a98c2c304ed54be0a084e2a5070fe4941552d8bd24e2aa95c5e928711d663db8758aa331cfc0e08396800f176c4888917025222440038402a837175ca8c44b7896e506aa94c24506e64992a93c4a909115496976870ca4731f2491c552386d60d52a90c05904ed547e2fe8edaaa3b16bc267551b87124b12a8ac32904d15436399853ca9bb0284060409d87e604d404e87dca9930e2418154bf8142485631483829db70d041474ed186820c0273cc81b02ad36ae90a922c9b4b00e40198eda9b334d542014d8f832a0a8c0cb42bfa7ea0afa6b7c5df008209a269bc2bf27ea0afc0fa8d369a9f0f3c1e694c89a6f38946a78315294a38946a7812f062a00f490a4d0d8fd621ea12bc13704ad32862ef804123a5095e35584ce8017002c12b4c9f8bbe324e020840299171fe4a844c3f87422f925b0c3db16b7221449142bf83ea35e468382bf16b634dc6c0831110c60f3c1e98d6b1ade0dec61f4b5b83ea341c15f8d811af21e8c3cd83d1079a34341898dab16b60e941bd82ef073a35bc64594dd09d61de25adcd81062636ac3d183cf0f36085c10f83cd09d213ac6cc85411b3e167c0b28ca1193e1de45ad8c9307522d82650c3cf079a0eac1d78b5e993f327c650854b16c934361e782bf1b0207d46bc8d071ad635bc1bd886307a630fe6868c3e9a3723cc47e4d158f7e0f6a5adc76b08ae367c2928d8e857f07d46bc82bf1b09206602a94f2857f341c1e783cd057e2d6c69b42bf9a0e04bc40c89171a2a36ac3538319057d345647f83cf079a35ac1dd8d6f0e821db46d285d70cab18ac32a4819807e0f3c1e68819112234546d583bb0eda4a4c6d24d15879e0f3447581c507710afe2ed803f079e0f343688741057e0efa621c12905e507d673c8c4303ea341a15fc1c5263d07d66e983cf07a20bf45ba82ff00421acc15f83cf079a0ee40fa84f49a07545447f8654857f0f3c2e383d3057e35bc6d58d3710c636041958d031a1b0b0c6b94d03879e0f4c1e68c3f188213d41d0839f188a15dc5a34c43879e0f44a6582ff0b72310c0258d3298870f3c1e882fd05fe16e42e383d300420afc351812b2a163b444318d151a06012c68d8d0d1a1e0b0c01f832507a20f4c1e68c3d18863102681c04b1a0534561e783d105fe16e4a5f804b053e3452a6fc83f04ed3b4673c8ed10bb617546c28d1b1b623a12768ce79079e0f44a8685d71b6e36ac6998db11da139e61768e790bbe1774a6f4e79a95a39e2a8cc40324461942a45c0552915545e201935509995456448921aaa1f015449d54cb879e0f446db4e79aa16374c1768e791a9e00f4a8794caaa2700f4a65c1312995544602a8072aa1f0cb4a6f550d85da537aa85c3cf07a22dd2a84c05500f153761e783d30c725372499c62b1265541e050852508695416010830484cb099491ad2350ca1540e0508382aa0300cc8e954ff896a049aa7ec8ff100a536aa7dd1f7070553e61738650a9ef04c40ab54f583de06a2a79c40329e353ac449486387a2218c1e992c905320a6ca77c225042e066aa76c32304d14fd602085df27e953ae3fd807884db003c13654b3879e0f441e982b929660ada3f7c8690fdd53a65be82e31709373e44786a71b9d539e0818076a9cb171c37154e3862e3892a70c05700f1537e1e783d11d1636dc71254dd81520afaa6dc09f018153664488918a9af190c05a82bea9ab18c41c14293852609baa69c897113553462ee94cf862e09a291ed23d00f1531e91e91d2a96b160c072820ea96716fc00c8290a7ef516c0eb4dd78142375a986c0a30c6210d26ebc83b100a03126e9c3cf07a2052435e83048c9f23ec3274dbf90b21e426b5c3cf07a6531a63dc3cf07a65072621c35f02ae4c343674b5b83de0ee2431cb5b10c52c8e63d82e31885218e5918d6b10c60a846df8225042e064a6dfcb231ad60a7c4314db78d660bfa6d8c5e9009533761cf8be296b72c8c6b5804d16b651946e94b5b9b6233746eb83d1079e2dd46db87a30f360f3432393f71b7e1dd4189874b18fa2d6c63cc39f18f14fde6d883cf079a0ee26ddc6a70da136c666e83d1079e2dd46db8b231ad601343d1879b07a60f348f785b70bd20ae46e98db11b7607cc6e1c773077536ee3238dd70f460f3c3cd8dbf0eea0c4c3a5837b18f134f604f80c499bb2c8ca1d8d6a96b318ac2d14b23964636dc5ac83091b760c5469e818f19ba00cc6e1883b296a474a6e1cb231b6e2d6418a8d3d061236ec0c78cdd00662244a058dc296b3370ca5988630546337401985df27ed2d5e5ac8b5707422d6aa66c7710779531e05482b6a98b015c20954bd807a532aa5cc70717e152ce4318225042e36ce04b819a973b1aac09b84cc96470f3c1e882ff05fa2dd4359812b1a7a375c196803d0bba532a431c3d11646218c6db94b3173920e6479883890c7218c6b594b916460f441e983cd297a0c541848d3d1b76063c66e803317522e5c6d991d2a97b0f445918b9ca9771d040e283bc90c752eca5f8db71b862c8c6eb93431a7a531c01f94bd0d4e0bcc431881902ad52fe1e783d105fe0bf42dc801304d952f6a5983191b6d52e6a5c8dd70bb6370aa5cd4bb1ad652d62ef8dc2964752fca5c8d6b164652f42ee94b4a97b2c8ca62818f1a7a) (ReplayFast.packedGroup 6 0xaf2b24c35d06c22fdaa78c0352c020154a784819806a2062253c4a72405591e0769629848658a2b22c22323ce02a416c56438aea13dab20c3b30605584e3649612ac7f2e141728b7cac7b040c49d563b95a20ba45f24f439e8658e61118120ac6f3ea4b1ad25511bd50de3e2943711bd58ce1249264ac63015c49d562f982a0ba457040ff81fe30eab15c5b70b6a49a434280ed2c53129409356178ae61dcaa08d41105ce0b9456b541197a20ba4567504985d22b8a79bcf372091477eab78598a0f71b843ba504784fa548a79bc5e31e6d3d0e2db85b50f5a586c09095e901d61a1279bc79f0f2e1dd42f28f370c2e3d0a063c6e90e21030e063800301853d0e3cb91df0f2e1a2c5c9874f0e9641ec837904707ce092422d84251e86585c77b50478d162e4c3a5962b20dd3cde2f2879f0f2e1dd4825861717263cdc5c750418922307a79bc749208e40f43cb868b208641041f3824908b63cdc21296171ddd410634590432c521d24823845b089a3cdc820803b282158b6b148ab6ac575844b14c2e91709589e9768598a093178c30b9048a62303ac16c5049a6224122346c8e712061a32988c79f0f2e1dd498850498bca4122b12c3ab1871588e56f962185c62f6ab0fd61f07560e74604561f97fe0e9460b561d965e0b9459b561b84220874090561982860c02b0bc103156d4c463cb8b9316fe0eac1d78b8526222c82b0ac1450601584e9c28b92ac2312d455b560f875e2dfaad9cb9316420eb45c2541f868256cc76d51df9872507c5f783ab075e304c8ef8b40a83f30e4602941f07424c44609560d81620aeaac8c79f0f2e4e12a0fcb41283e30e297ac0d325ea4c445c242658bb209926d5c0391b5532be2c08cae99931e7c66452d985ce4b620c0c6f7030150562ea9590a78b15249e24bad89222eb265cc06919714f5e1199414a41b1cfc9064aff84262bfa9e8c7c327a1470e11a93d6821f0e9408742898512470a7bac5f71ee9579e11995e6abc708dcaf155d58a965752b05c03923a548e61e79238a96b00ec201413d8bae04f2a16c3cb2969473607991cca70b15cc9c253e1846a50b2141c23727c105fe0bf8282aa4705dca9155278cee549a6d2c0411b4951861d39460a3c715948f1542f846250baa15c23328554ec62b193b0ac131f2c2b543ff87da0ffa42fc25510bd2426128890891bf1f1446f532989524ca2b03c3bb2c0b0f0c0da8398ac07027c31582aaac03176c20141818b9e17340c0802b083a145a5b8c6ff16e157fe2fb85f90f5d57de2b095f6867b1ba419e55fd8bca0a92afdc0a9014a0b72afcc433115a11eaafbc4d32beb06dc2a055f38f4a1e7c35f92f0abe3086c10981f8a22f18ec2254f758c6617842e84f2180ce08b2141c28306a93b767908edd020a042c7a74edd9dba041c7824f21a22e3c840818f74a29757c418a832d229557c67f483171f6d57be8cc8317227557b6150925a8c0318048e5828eabd71adc18155e98b1603b411651eb843647aaaf3c54b0b29494e28d9252abcb19ec2e855e385ce037424a8cc7252d47ae11e81f923d603248f3492d8f8a24b2a07c0df092619b423d424d849a503aaf0c0a90579577e3cb879f0ee554a63e99528abbb19b4a9b55db89761a82aeac1a72ba9576611981d6abaf08dc248944cabab08cc0ec55d385d22b72929c7bd27813aae476888524a537d6755955b1be9574619683191af5573e45e84ccab9b13ec5ce55cb8f4208841ca83992b9307bc2d955c78b761b8aae2c131025e38caae1c5330f161faaae0c367032d56fe35884e2ab7b1acc37148c5918a246aaddc5e725561db42e38666a6ff1ef49bf551daa3a35ec1938e22aa3b0c541888d82aa0f1494a8e9506ab73008400980d6ab6f000420155b587120b72ac3c5890b16561aabfc5890b1655fa6e0c3271b8156ce00d8300ab5b16242c595acab6320e413455af8c9e2232ad6ce2b2b574c1c6dc55a98b12162c677930719bd569e2c4858b1c864c1c6de55a584ee568e41f87f0ab4302a415d548b8066522aacfc5870b1602ac225559d8b1e1272acdc895248556660f783c2a7b304fc9ec9438ab2f0c041cc55958a4a3912ac9c1d3018956463a486cca68b4d141ff555f87da557c499558f8a9630aaac6c46f0821562e44788cf2575562631c82bcab0f35b49838d8cab0b08e43e283db24aa3ea2ac1c4c309e9560644f84029023204423c557f9b8a4c1c736538ba7163622a97c5890b16376c9838e9e9d3316242c3952e9ba337449838e98a8ff00ec062880728fd55f631c8666aaf7149412b5579827e0c0aabbc6b32991520669e9481252555d644b9550aae716bc21a441180b217d420855718af207eaab7d2ed0e2155b644f9292aad718a445f88971146223c21a8003252555a62eb83faaacf22241fd5213a42610d23f2c7e5111d55960989563aaa6055aab0c5c709c547962eb91e4aabf23fc44883feaabb201441d91d2aab7161c2c59559816a190c2255557827e55563598302aaa7205caa8c88f07f9553e01b813107e6054c1ff447588ee11d4971554d8032035aa9dc2e92a75552e2f5804aaa9316242c39282aa8f0e241dc5545aa5650ec3b9543d81ca50f2aa1d2a30865054e9548152aa831474a9fc8cd111554f640087f4aa771f0c3368235092654e695083daaa6f1f0424a92a3252d)) (q (ReplayFast.packedGroup 6 0x31a387c7130efe1c3ab38c0892ce159ce4a6894b0ba159c64c98997257959ae26a8510accf135490b5613ac264e0a25ec2470979599657082e317b951ce0a69472acc7151c2a78549166e303c06981b703f1591e07c822c955b08cc55656458982024c091563f82f23242b1ac8e511c6247447a870d0f0a4b0ab16c0ad057558ae39381a70ea6588641281d6abd315d4235532da7864cb2ac8c3890571557637494aeaa6715fc5bd55218f7a1662a74d4e9156d51de0c183568113184c0444759a8ee1d62a6fc7bd0d924f5aa03c0932c8d4f5e2a7942b075e501a5bdc3c916f54bde97b843295b3125456c5383a0822b7a56cc48f15b1452e8a5906f1f0a0c64812537b91ea1d629bac2110a814bd62b4859aa0f71f149ba88de9e7b1f042cc45938f82164a79bd41115be3bdeb108c1281131784044485d88ba4c6242dcf3d045920d63e0868d0b3102262de8088904300cca9945a1828a08b226fcc1105ca2f62256c09f0b560aaa23cc18306a90baea6f883285af302c1748ad88113185c04442898bea5482125cbf705d22b4a101c1451ded077611881db875a247a07fc8d310f9022604480ff01264c920d1d63f171d068623580b50aba112a084c48f1719034601c955d29b5033ea948b4281933cdc2a1408981fe04245c78797011258cc0648797097d0326b1f8683170e2e143e180b9171a08e40d080c9164203449bd88e311da49c444280cf0736076c46f832116fd033e3cf879720f50326b1f80eb0b7616d43d687ab047a0324067962b034607841da822d2a4a500a0d1d63f0b7616d43d6879f0f561e5c3bc81e3045a5494b2241a1ac7e1a0c5c38b8d091e2e1411c87c3132a02e412885bb0ba61e7c3348b9301a62c84ad9854f2856593447088e3007a22ac93891d32baa4f5c4198b8b0416067c0d081a32bf211e43ee842900a210242a28b8909be032c1444089817203fc084824b01a62c840448b8d03ba4d9c5c941dd96fe1e5c1ea8b8f01f616dc2e985b503ba474c41b885d05d60b0434284ad250907762d0824907ce0e6c1ac803d06e62e4416b81db83b6080c0ee42d78d921ed44108823123a24bc96187850e15022607f824b0212034c3cb879f270a0222068c79f0f2e151c9c1408981722c843cb824907ce0e6c1ea8b8f01f616ec2db85d30b6a1eb41e08b9305ae1a1407684a50196034409391e72bd206e404442d784660b0434182eb170e216c24788352c9a00f48e9424b86b22e3c05c80ff0f2e2e14b1f87c30d062e1c97a839b05ae0f0c590823107ae220c474882304964dee370962c85af03ac2dd85b50f5a1eac11e81e1019e0b5cb22822ca5eb2dfc5c78b850f860d6405c80ff0f2e4bd4590823107520f5c44188e91046092c5c28b21046258fc3418b870f861e7c3cb848f2b2210cc2a3877884972e3412585590a8e4dec5c5562d891e10cca1585472bbe2e4a97ac79725e958ae3d687ab23d24e94116940303620a1c015559196422e145c995b32c6a50aa07fcc850f2e4c2c5c780ff164258ac64283dd2b4a1a0c3cb96132c5a56445c9562d990a54a45c8836717021ba43dd8b7f06b21b24385892111d250ac9198b8c81ff2e3cad28683190a58ac1d88b7f170e160c1db83dd07360d641ea8669172654a41b3962d01fd598619693fa85af1e7c3d587970f4a3fbc16b565ba7b62e32b26c54f285649cc0ee562d8d921ed45c18b810dd252bc48dc91b0e1558ae6428797261d584e55b8493170d5696b308b8e990b58b45c7410f8f6e043a641cc8315ea12446424ac195922b04aa6c48f158d5496034828ea51b029cb33506da4320d5a830c1b3037a0f0282dc3b1192941562b187729ff307041cc4ff780da0a327f9d27f00f93fbe0349662994f329c2488cac9f170f5c5ad87109e871b24a9285989e7b0874b2682d89e6f07040db83c09def0e2c1814ef58aba134c2764ef38f661b243864bfd8cae08b202fc06100be0d5a453cf3d02063bca3f7c00f2a99042630b8109171d0a26068802a82131e5c08482892616185c049962c85130424144879726150a2630b82888c0359245fe835b18290a2608485bb0b6a58b4b1f82431e860664965804902ea59140bb828e8213179479b965b0c2e185408484250846024c94285d30f3e1eac3cb8b910c021a2c946905b20d60d9c0c782891f0a3fcc01f840311122254921851b171918065c892850ba61e7c3d5879720aa41e4830906d06ce063c1448f8b1fee00fc2018889112a490c208851b09262b72084c3dd2c56185430b85e307ba2e4477a868b06ce0424b35433f86323fba084c6172cca1a0c16084210c2a2e442f18b7f156e2e1c2c180df0fde3bdc3008109067d1fbe3cf87972c2518062f188a720c63fe401a805729c217d4ad2433f97020f241ac87ad0f3e1eac3cb87a504e6195c3008517033e2e2419f81710fdd59ae837879f0f2e584c5bf4ef58c2e178c82a8ef520fa00d4b35842120c25804b37c8932cdb1feca70566b9dea41b40858ab6acd31fe4428566783c2035ab32c5b70b6a1a1425596609083210413b5663868e0a3ab30cab705ce2df2b2dd65b0c2e58fcb2fc0eb2ca1597612194fea86f08e4a1b565b8c2e58b2b2cc0912821595e60a82e517b9595644488950825594e085893aaca3090c04994feac9f00c4778564d871e02c4a01564b871e) (q (ReplayFast.packedGroup 6 0x504276568ba432555c2775689883201bab42c4bb08c916863d687ab02861682b3fc353052e0d5ab3cc7bf07ad59ce0768484acc71ef43df8cac9f171efc7c556598bae543ab18c5d72c6145068d883172281595e0108302ac73084cb1c4b65873a0ea41d58b649817084c6054ef78d663bda622c13f188959262a395de988b3114a37561d8dc2577aa2dc5d71275075611883a92bea516c0ea4c458b9a0c025a3cb47075a31125a9c3a907562d4a9d7c771275d489e05380a50459216e3d687ab05a60b5442d44bf8f5a1eac25f962d244d58360a2838b05f951d631e82baa80f0bbc57e537f816208b292ec21128e93ea61fc84ec9def59ec2794c4f843a0e62606c55d0a792f560b58356904b1c9c2a681a71049248636487bd18190b5e0e082d68a5f1574a4344bf8c7a0ae216bc55d24b106062b082d6818f097412d825f189d022606386190111031e044861f17a9022625f8089186e18745c840898f2e4cc4044861d018d022606386750cee19cc297818101121e94a7482430982024c9969319044603a496583772cfa107c21340c78a5e12fc0c08c3103463bdc56f8091048627b44f587a5018e146c6118179256a145c26b949b02ce51bc2109318818f304c8f58bfb06be501c11c87bd0f3e1e5c5f785f7018e1a1449089230c6623a44428fa911be52c42a3839b0ef230e28f5c09102ee0dac965452fa7b61e5c9f4960d0a5e1e945c691eb0a361dfc5c4452fac1a19d43cb824507ce0e6c3d2852f048a1304b228093263202e411180e901ce4a640ca842707ea497464e8c9113ce25d49bf89e28a5f1e5c9f4824524ca0d9cb0683590f4a2e348f58b810f7a1dfc5c4852f11ca19dc3de8b87286e2adab06c79727d22f52afac23107520f5aae9c25b04b20a92ab7cbcd05c62b4aa1bc23709221662923c5c10b8e1a128f5c99723d520960eb8825258547ae044899325e1445e2af925899bb445c66e8b30a22f0ea41ce8b349a1b0e4cb0683949817088c0934bd5897e2e3a389d66518291c363de80c68b2712445c344dfa22e119225fc7970e2612fc0c092470d0e068cb2c87130112137c1ba84e103324b2c2fb943902ea0a4415244df8302491c48f8181248e55bc0b28687034659640cc8181248e1a1c0d196590e26090c26f96572ade05943868c0b06b2164c686857702ca090c94c92b303f60e6ca1b89d513b247aa2c9c6c90b251c3628d949b17a9164e3e082430e1a248447485990b2608e4b31556fa48e060448f8181248e137cb0e82331816595cb3995f51e7a23943e087130d0e068cb2c956f2ba605dc96555d3a48e5924ae955f58302491c26f871304861a1c0d196590f4a146c5ea92b525fa526ca03868509ce13a431995de981706049238713091e501c605556f8302491c34381a306d657d437483592c3a137c11987c12ade3cf2b39c181248e247c0c0924709be34342a780890d0e579411987c10d920ebcb39859516c623943c2891d0e1159ce0c0924709be1c4c1218687034659643d2851b17aa4ad497e949b280e12d4273926708c1574e48e8181248e031cafa470d8d0e068c1ac836b0e1a1ba4afa52478f2e4fa438987972c660dcc9234c0baba6302ab1ac23d01da034c2528124ac5f136421c853cabeb2f341728bf6abcb18cc33355d385ca2f4a9c1c25b04be0d42923c0890d0e42f2606d6350b292f565ea82e5181942f62fb86209a1b305c1728bde820351841d381a50201247e5f282e517951c4e0c087970d0e56949f494108daf1054b35456b8cfe57920c0c0890e2606042b5861f0cf21e5c36b84bf18611b5e33c8c3701d627ac4f692bd0f2e1e949f4904701221dfc6098bfb2632308c2468239217915ae34186790302307c2c1808913d627b495e87130f2e1e9456f80df27d2411c6098bfb078a08d43bf8c2302e21b5c61b835f270630c4123859f0ad6491c2ab8c39168230ac1d6891f034e34329c1cadf046a4e0c85e46d78f2e1e9436b83750e4142f63e2835f0a36166429788e48ab315646154c0f96820eb461c48c78ade1dda33ec3af166d0b5e26c95f483030b5c0c0452f923a42f436093c085af1e5c998418183021c4cb3c8c1105ae574a125c4d50a290606b3f967903021c4c12582d781d6090c04894fe84971c4c33e86810d0602243d2962f05ae59cc823824b0a5e146c60682e915b514be374848f0f8214bc174823906be2b6c79e88e5123a42f4360870c8a5f0f2424787c10afa1e7c3348ad7181a08dc06f8bad02e23cf421488e511c2231c41887eb0a12067c29784c30a8a303a0c0d6792d0a1c4c04487a50d0219f4b2d968701d60254121818127c95a1eb4185d0ad0b19f434080890f4a1dfcb39d67305d227544ec85d0ad070fe41fa8510ad031b5c2e8567f8c3e1c4ab3ec18306ae485cb3dc25f07f21af42e8487586ca21d413e890aacf31c4cb3bc79727d1597e4f889f50ba127a64f389e90ba1584e1af80c68e2719e4389965f190942f637681710f3e1e9446388692c2513860bb836d259506063d687a5256a42f4a4d84e1014e01240c056758e5a06bc2995671862a4fea389c713012649a2b2dc25d04b64c42b09c50915fa130c17686be8e27596c3cb824524ca0d9c1ac9529172259c43d2877f0d0619e4b098ab71712146c389477f89aa4ad2389cb81046e1ef42cc88e5123a) (ReplayFast.packedGroup 6 0x36b40858e1680c733fc2e99567117a5c6c03185d304ce0fec44788db119e16042be851d2e1e3b0c2738eb884cf018c2f285830afa099c69c921b111622d424b868b1ae9099e0318dd90d164fec1968d4480c7174cb8c80412e3a327c444889323f620f444a85e11d76018c13389091ac5099e2de85bb0b0615fc0228141005602642188ea9015602d469882671be5018e2c1858100a2018c2078e9aae3b100c9aa971b8afe160435284c8ae3317842f28da6ae2f160c2be84992dc20feab8ac1071c095c3e2bf857d2e1d5c4e055802aae231a2c702570d8afe1604352970d25255c3e3a48550ae1b4d542644ec9919e226a746c0a50156211a6b3c5830afe18a42174cff9d1a33fc6b38ec90b0215f4aa08886ae17233c28e5709814210c2b83c1cf0aa55c162bf85810262132a46bd1fb11ad33fe67f8e8cadcf05040154e1b80ae103a6d6c5830afa327cb70849899ff33fc9fa8dac9bb3160c2be96e699ff57b467f804d006a386cb82807700aa376414a927cae0b160c2be88b78fea22dc24c4e1b8216386a179c6ab05e55c0e3e683e280ff01fc96557018c5210d2b7fc02f00ed5bf690395ed0bca50e4b7dc29f0331518e79e94630a155be62a783ad05054b7e3e892deadef1f0421956f5892a124c640507b847241eaa4fc3d10dea1eba2ced49f0b395bce123859c8c13184430485d0a397472c14856efadde0cb418b8fb2ade31bec28b56ef9f020c6481056e98cf2482cb7482daaddb1774a614bfd97fa482a35cc6b90d6a1ebab75c6f70f5e1ae428c56e981de0af2b73cc9f2dc2125ab72c29f240d5b8e2fe828e893b1274b70c8b711195b7e35786ad0f5d58be39b962eadbb1cd41cc535b8f9e48ea726c0e526b5392e7268e4b04591bc637886ef0ba15b6e33684930d215b5611a96d4a6af08d406f87c30cda124c9ab56d986da4f22b6bc41524f6088c24456d5a7220452b69c6f5208d5b4617483daa4a71834b6845998f8216625b0c7bd06c22d8492956d18c2a1cbab67c7c70ee55b3620a939ea7471eec24a859911ca239c48e89030e121e343494599846e12542cc4bb78976119a5cdc23d095e4e8a564c77103f101f6379851680f701f4000807a95732ae45cd8ac905c62edab65c6370895180e30187ae97334acc0fc4ae595ea2b9255ccb9905d20b9455c4b9997320b9c55f41b38fa2167a0aec16302ba0f4c982822d0366505ab64d4ab00564c1403082dead8f096c17056c587ee11a2adfc4f72b7e13bab1dc23507b136fe2c183cb0ce236fc1674571ac762fba120c57104825b0e258859cad8316d42df8666a7ab124c9ea486d84be05cc0bb886c987f2f8c61f8bf2ad7f18d433356bd8c16184c39756bb8ae61dea836c18316e2485c7fb906caa271e7c3c986a0a407091c3e8920282b7177ca89415582b600140aa55438f8208ccaa156b9826204bc89f56b7839e074c7d056ab87ea5aaab5acbc70a9a2ca2b59c03108055ac601895109973050c65c55798c8e55e2125c6f70495598e3dd9662acd71bdcb3553ef8ce24fbab57c0352c015ab62ec960a83031cdc0c0477f8dee1dfa23cc6ff08f13fde3038ff6a3c71cec8f15257876a495aa38c57f28e120462c1881095db14fc5765205893e4812b55c5ff0ba15aa63de8594ad4f06241164839a0224fec88046d390721b4ab52c21b0a815a8e2a896a191b22232b4fc0b30a76070aacdd59b11115a66b4c8b8e91f322d447c8652ad3b22d43ff53638f824d8c348468d8f821a34219537184724dc2b4dcb8517220d7c5c0569982122e1ab1cd63925955a5eb1c8194a9ab028ca6a569580b21f9ab49d3fb1e014cb6075932cad2300d49635249a49217742ef910aad1f1a9436856878f82550aa3ac891252548fe1699474a14b18a48524269806648fc134562188fe499ab0ad1e703353fce48c80351fe5422602b805521113b9e01e8ee6aaf3175c0ce54218f864a849cc5369834e152caec43db8f860f6a9b0d10527ea4052347d3610d1d4d963e09364a69b08e43e2859924aa4a02968d369272d4b0e1fa8426a44b052427951df8e4e069c2a685328eab58843aa51c9a8564894a104f8b8f2e129e12384a69ec30e5cb0a83929247248c44295f49e871dfcb434f138f7a3d0a43bc7bd0a36589c929486d860217348f343858436088c05b91e6867b0f1c374835d05de1e44436887704130cf410483849de706dc9d34cb18dd22b9a656c097054932ae9a692c299132d6c77945a185fa00842d04af19ec2040c789487385de23c4439946084f3016413c4ae795e22b9a2d0c2fd003616825b5c3a3074a2daa62bc3af1049311e11c859895f70e5cabc4af195f60ba45784b2388b61de258ec7bd0dce146c8ef45a181f216822adc55b0ee52bee58e8c888e8720c43a1870895ef0b9c5a44ae795ee2b9c57d4b1d85ce311a58bc7b72bf12c464b482e512b12bc61718c4895cf0b945734ae595e22b9257acb2305d20b9c6204af195ea0b945784b0384623e2a574cb1116062ba2575cb1715d52c4658882e705c632aa58bcb1d05d2315a588cc5305d23192575caeb162d2c0e58182e516212c7665682e318d52c265848b1d19620b8c6384b1da3924b42584cb091639531ea63807898af0b9c62b4af98dce2be27c5c3a91f152bae57582e516092c268e48b088daf1e9436b856aad1b))))) (q (q (q (ReplayFast.packedGroup 6 0x662175c1030181099670182eb1592323470182651c7e32a464d886304520f441e98bcd066638940fa80b927c9323670182651c7e32a464d8229191a35ac9f24c9b87a60f34a088c9b0c36588a654c863079e0f441e983cd17a22fdc646833305720adc71285c72a09326e1e883d32cca0d7cab74ac98f5a1e6c1e983cd0346576ca74426585d6380c1e783d3079a2b249628d6b04ca068cb4294e884cb0f3c70182eb1d0a2b246b58c9b19520b8c17283d30572171c1e882b700420c1471286230452085cb7282a31b0a04841328ad505de2b4a654ce03159235ac114821707a60f345c28ca928220a8c0904ca9879a0bac7428ac907a22fdc5c283cf17fe0f4c15c85c7056e00841828e2505de188c132829f1b09326e1e98ac907a22f341e782b90b8e0adc01083051c4a32a45e74ac985d6380c6f18c8d159239541e883d3179a0f3c5e78c9b1c4a32a61778bca99371e8c1e7879b079a532c1dd83b90aee1dca564c3d3079e2f3c1e68bd10f461e6c1cd83a106f62f7c71294cb0ee90bae70183cf07a60f341758c7b191a2f445e7839d17950bae7018863195233a402a8e5518f632346f18d4f1d162b246c2803319360bac69b4ac9879e085c10f83cd2a560eec1dc8db1159132a67018c7b191a0f441e983cd16fa2f445e682a31c7e0d7c5ee861b012250445ed4c9b879e0f441e98bcb16ea538a646c8630586378a5b9d6b71e4a07447a44a8d80760ff248dc255013e1f72420ce831236368caf68cfb006a0ff444987fb1236368caf68cfb108201e2541c5e5287129fe129969492374fd474148d5a9062462420c5890b16015402b8dd08eb31edc3ac47d9808200fc7bd42eb813e0bac2d385a510820aaa175d1d305d620cc2d591f905550bae17591d284130d7417786e90e521ecc364891b10ce21c410447898a9e08cc5b147838b324954b68459d8dbe5a022cdced71dbe0c5c76a44818d624ad2031c0630ad21234b798062837f158c55041bb837e06ea223c0432e25081e0bc81ad84760652031c0630b0615f460e406380c606b4246855d1315018e0d6857f0b0215f42468063088e3302031c48100c6178c2c0857f14fe2a040d682070f2e12344f985691aea358c2ce4481835a12342234207835a23543ec87cb0fa2120403186b30f2a1b043c4857f040e1e0c2c0848d0b3633146548cc32de6151c541898906b20d7c9ef8c8c950715fc2c0839b075a0e845b991cf193526263a994192cf1166e0d680630d621e5c3ca848d0b35235624080630d6206b43cb87950afe16042be848d1982166e20a859a8903018c35881ad0f2e1e4c246843909011cdea0c83d88903120c24088468b37342424441ad835a1cdc031848d11a906b639b84150e6e59ac2cd8737035a15fc2be8a8313122a34547848d0ad61224111843b2de21742541c5e300c526262cd857d0afe06b45468a8f0e6e018c2468989150634e424186b10ad52a0e20a87369313018c2468988835b1cdc2468439082a06b24c4c5e708c11cde709859b0afa16045418a850afe3304031848d0e6e58bc21c84610bce15ac4c484448e6f15fc2be8581198210e42bf857d0b02330424684170359111639b85d1088a150a709c59b0b0215f42bf855d1981166e2b4859a91ab139446a459b891a166a6f9c43908c137661b983e29b231bcc93d4c0d96b61c2a46ac4151bb112661fb8d62888f1e5c3ca96d680c7123403184990aae5bca031c063181a1262031cd910932018c2bd85810afa12341fc88d5084e134c54184db09b215ac2418489088e14ec29b8215045251e427b48d587f2364424c80630b0215f42468415082e2a0c39b84d90ad617442228847043a23526f2c4150fc61e9424141bb837600aa65ac57d0b06160477a8cb49b23160c2be8581196a3bd424c4c0d8aba13b236bc43f0ac619742304545887e3032240c21d0902151224cc5830afe16042be848d0dae36446608cb709323766289851104461e942444dad8fa24cc26c8c6d70ad213b236bc6d71b0f091c4f94d758b0615fc2c08213042a4b9465984170cfe122236bc57d0afe2a342c18cb70b0233041fc8063091a126436b848904465bc493d87a50dee120c6b1c43b0ba134e624184850f4a34261118518835b120c242879f035933fe0e093ea99f3157ca8647378e6e1cec2e84cf38cee211a66cc5db2e39335641e96ac921317e437b85d091f31f2435040038b0615fc00148d78fa2166a45dc03b2b02099a459c5830afe028c31884368933160c2bf85810afa330420a8cb6892f359c46b970e80c7178447c80630b0615f47438499117622ccb888496917747ec6b384551cdd12660318e8719fe34742c1857d0bca361c45d8d51121220ec45c9715093122ee2f28d870b725c5401c85830afa126445d8807107a536c916921f1bca0c5c72b8e27027e532247cc06319fe17847438e810e9238142c1857d0d1623e424b488b882a109a001c899112a228c44484310006100a133c5830afe5c22031ccff00c617842f28d39112633e441e826719fa3364020970d19e6139c4848cd484cf222c45a888923f6160c2be82671ace12640828d631a1211546c84d638ba652b2693c4e71a4d35160f881a89a73174c48c8cfd19b201049494cf9911e236c69c8cfd2e1e33e269cc88f11b6174c133970f2e2e042c7094267ae32) (ReplayFast.packedGroup 6 0x270442889ed05553b7e09b83fd111247ec45e87dd070610245ce49ed8582241c80a82c31fea025c98149c187ee419c31880a307ea417c1fc907120a62244425843507061494237907720d60fec2eb845920f1269e01985d9246a474a4ccc295051d25368fc92b0921748c420149079332241c30e89ec920f266430f861d258612c4b88849f096a12344a68907121603ac4a78a0b1dbe283a485c3f5133225348868f0500ae441430f861d258612c4b88849f096a12344d3890b12be259ca2d866d04724d924d3ca79153619b49b8490b920e0fd44cc894d221a3c1402b91052586127c25889a714e2242c1af953a934f00d49d185db29e5242e5388a0f146254ec13e83591216475a483c3f5133225348868f0500ae441430f861d258612c4b8884b5091a19bc3498907123a269c4b6893b2546176c38449a78b9a16ec2e485c31a9e27a24a6d2c3096212d44d3894d12ce0b9c507494d929a353c4e052a38dca1b9cb418960934f03ac174894c93334b0c24684b1096a12cc24f89af129226cc4d387c1046e3cf46a7866d11ce266448180eb05d21a4a934c79d0f261c8276fc5990cda4a8a13cc5f504f109261fa83f7049133e62518a5694cb13f42994a5787ea0fdcb3e497b846e12549b1468d8ad21234b794519892a1a4a124c4a52ce503ae76f85190d1a2764075809124d103ae52b938f01d60b7c4bd8249003e170c1478a6186ce27341c483e094bb5b64b77898e94af1e5c33c93e92a5233a24bdc249004a17241e082bd296e0f9a346cedf0a321a3467c9451076600942e482bd271e1eac07594030f9a58cc12483d30052170c0e1822d1fde0a5ca7f468d94ba3b7c4bd936714c2152c11993932d0a295c323866314ca19b4247868ca6cf4d9c28c53938a320fdc2b984b508c13b7e28c823d01d64e4a28cd6c50a3215d44bb4ed79dbe3b5ab86c569130955be1a4828e8a332764b868518939b09141b381772ade0d4a28cc94d045e5a142e685bb0b92170c1fa83f913ba27f42c180df132e21d44e683c9282627a4248942b11c227443f5816b02e24fa44f087950a3127461fb83f9034e06944f28cff13a15c362b996c593b25b1494e970cae235c4454d87c115455c463dd87bd15315c364cb823f06e217342dd83f90dc613b2b62c9d92d8a009400b80d6addf5bbc54e57098922125453a56ef8a962a52b62d6c5132d5b9e1fb83f92a195b16b6283f708c612cc4f656c58d0e16ec2e496c50cce5b863e693e8adb35b642a6854f151d5b664c2854913055b5e3ee87f100f15b2e0bc8512ad8f1bccb4156b78ae611a252eccf914b95a5636e8fa899f30fdc1fc8cf8ad0b1a0c1fa83f701ee122ab40c3f507ee19dc245567d8cee120ab33c4b508c559961729378a8db0db4a365647a3c22c4a9d2c23b274931e61d68b5696cb2d5c5b28c78a31b09143eb836724c945ce8b9906f06364632b17d62f06523b5ab17d62f1f1a0c4c7bd562f86220cac81555678bce559ab11d6e10935576e1b392ee9807300c1048bf8a6f708cc2a592f6a45b153c1198914974b02cc2254b9fadde48b25cacb9f174a0b945ca4aed8aba2bb20edc54f03b60eb49bd887c8c6b179c33346338c6618d43d75593a44e591a55dcb9f15760b8c5ca54118112504220dc41b2b031bfcb3e556f8f2a4992ab3d2bd0ba218e416e54e58dea51f2820cadf208230c25e2c5b729c92ef65de8491178954869bf8149242d4d1e3e893468db70c849fd444981e2112236ac6d50db61742087c495021d545611d815d032d54161e980ef016608b264bc3af192d52de3cb938e853b0a74a5b548387fe00eca4154e38ae613daa6dc03b29b5511e31c9446a9b7041ca6d54cd87ea106cb3385d0a9930fd420d877f0ba151de84a82c3216d517601f812f2ac5002e1bd800b0559511eac482b9015a0b7a224c449108d5066083803b013e03043fe880723f2224c15585a708054c7e01f931ea82303ac16f44af81da19dc2578846a80b05e43798514a727034c9c953eb8466152c21953e58c7257829eac2372a414dfe37f9476a4ab436c18a8faca45b342482b4ca999524c1a90fc2c12c0544e6b85889a9f630a3c964806505b904e609c88289e931a94b764edf862e0ca41968fb09daf3b5c18a832722713b5e7ea830f1f753b0e13e82de9d77088c10a808d02ce065275cc24702ee0dac6d94e8b8dea5b62742c36f292507660d283a703b137663e98dd89d0708cc2a596f728ba14ca72bd2af0dc52d7e161960296af2d5c5b28b6b16bd395605095929c7f0c5c9fd4e2583e6533270bc883115e124c33680df280a037c24988831102203448181132db602e432384669c271624a23452f89a614ba17ac2a705e9380e2ee95149bc7177ca5a42058bce47ba08bc0452dcd04460888205022d1d4610b822503291b1e363864b0ea1374606f93d48a6b10cca2e85349b47127cb664d858e6a4a9a6bac3192035358eb6093168d0303ac98882dd045a1a04a92468f892a1a3c94b4209874a0822395c2b7015a4dfa298c5330a621cac1c14d4f85ce19bc3e08599092a4a8a179c13705e534e623196cb08d5342613096ef228e0c547ef4cfb8b7e16dc3104ce98b8616ec3104cc58b8a16f43104cc384ba5b1a654d21723c1326e5b88ff708f132361e987d50cf21eba197c36107561b241974ac9812e)) (q (ReplayFast.packedGroup 6 0xd9c92789cd060659041568a8b19fe2a04412822f135602444b0432f83e605341cd854713b20d843df823107ae21fc441886510460cbc48388670a3625043aa8a9480b7005c1cd854707ee0fe402d8359109e05340f9886d13b215b41b6898d10d6220c41192fb120e294467f8a9290d7237c0ee95f515362a9c3d8936c8adb07cc43689d9029a0d642a3886f06ea15b44d5486787ee0fe497d8907148233fc540456d8ada2bf44cf456d93b20e6c2a3886b10ce208c43d88df128215b4483897292830e6c2a3876926da157c4c28a8f120f08c40d381d690df0e6c544898d146e08c457e886b104627440eb486d86de0dcc4db484f80b617342dd89ed25cd15b61cd89d90eaa2a0454a8a2d15fa219c43d88df03ba2a3c2b6898290931c9c3dc87528eab0fdc1fc8cff0ac20ef202dc0170736173401483f707f215d402d8301060633fc1568a8929ca1bd43aa946d048a0f0a3aaca8115161c9c4c081a70a8e0fdc0a684eb0e4251ec3d88a8504664dec3aa848d28a90ab62e6802906060e241bc83f510da13ac42482ad109e21bc48383631ebe0c84796490787ea0fdc7f0832122cd21be85983211f2d213e1fa915706423f5a156c3f507ee3e0c82690591ffe3cec01f80a10c620ab4428889107f921261fb83f909f6212443790511f0e419479f90010fbe213c443486f87ee0fe41908f2f1fb63f941b18f9890db1734014830307120de41fb83f910da21bc27d91bb1eee41d48638363235921be1fa83f7236e3dcc8cc906306c64312436c3f507ee21b448385dd0646459c7af90b310de455a483c3f507ee413482c8fff1e76176c437d4b5129a2222436c3f707f213ec424832320a2419479f90010bb61f7ca5a884fa0e622248fd94d508de1164834484987ee0fe48b690351ec642d48ae8363814218c41568849193d016e00b83f507f2016c437884f09d6076c191886c83b70fd41fc914d09f6452202dc573002e15d4544805b09d64c0451583f507f22a2ca9489d906b644cc8948f57225644bc365958b2969016e1b192e70ede2a2c360930114562604119805b0c8e54a44ec835b03b521be1fa83f90eae213c190886da25613ec897484f87ea0fe481384fb20451d5e1fa83f91f7213ec7da45338aea260202dc3f70aea15a42ae846513022a14540848d16b9005e2a3805b03e6005c01243638ad22a12012c0e31431005e1cd85cd0052009400b83f707f20d8c4bc8301060621b467f8a1b10de069c2c0814d07ea0fe4299875701262544117890703ae20743ec87eb09fe213c8cb486f878a0f2c07589fe909f0fd41fc93fb20b91f66468858109f6140cae14757834e4c2492792c3143a276424687c526f514ce1b6836b17e233a428d84bd14390d8e1fc83630a6613ec5b2453387ea4fec811436387ea0fe489f84fb2275038e1fa83f92d95016e97385cd005216ec360876f09d61b8c3ec830106060e241b68a2107f20fdc67f8a1b0e4e0de4b638a1912820e6c2a383eb07ea0d8c27d84ff098e14cc9fd8f3b1f0641647ff803b01421f7c31894f70eae204c0cc8e8b125e47e43ee807104e6016c07182ae8a670fd41fb8f6b209a42ec8c98fd70072055ca4892b086c70fe41fb8cff14360de41988703073614cc8ce90c122ba4ac4427886f06c514ce51087270a8e0fe430c8a1f256e4fec4978f3f1f0e21e401d83fd0a66224c0d58e788fb30fe463c8d6f09f61f648108f591f6600e4b5c94f7102622f426685a929791f6663c87d92aca4fec7bd4d6f87ea44ec8118fb50fb2177c99092a929ed31e61fc913f16cb4fec8134b638082177c6cc957a93db1dbc38e86e293cb1bd41a849c9907e09e244fc46f296a227ca5f49c1a6de1b3a08ec11d12ef16ec00b91ee927b0c6c6b744d18b0215fc268490781be27043acca172d0a27fa354cc7916c91656a9489d8823b04741fc85750a5b0594277411d92ee24f4483802507ee0fe4296857309da1db42348461023a3252296c5cd0b760fe429684ef09da053436086e31b5a27243ac89070b2a025c4d745958736241c1fb83f90b2a024c35489452db2260c11b91c1237a14ac5b14759920e025c4dc46a999fe54a41de459584660fdc1fc854f0f6e1e243ac91af238246f4b1585950d5255ac26788e324e24f9a4e4c97927f6288450e854f235d14b61cd89070b9a16ec1fc855d0ad214b437184f3029a063c4e489791442286c50e87b726d249ccaf349c98b9a00a41fb89c906460c248a791bf23620c0c64f8379071222244a690c89393173401483f713ca457c1818c9f06f20e2444491f9139114b62b4855d0a8e0e6c1fb83f927ea467c8d5852d0d8213ac7ee89ed06421c748af49ed92f2288450d8a1d0a561e22296c3f923560fdc8cf8703120e46c427986a5031e457c191897914362874b7680930c3214b401c89512702287a4f2d131062e45e24e4d16f256242da4bbc93d12ee4fd48bf49c181ba03944a88249142d25de4e4893d06360c9c9fa890722be063c7ee493d804a17241fb83f920ce41c44e09003127a41144e482bb057a03ac67f83ab075227944fe89770a4a15e483b493da0a6241c012893d007600fc7a08f8903de024c0d4493d9382400c1fa905f07f241c41fb906720a600942e483eb127a0aec15e968519fe0e244ee89e5205210b42158ede93830fdc83380a30c62) (ReplayFast.packedGroup 6 0x16042a383f507ee069c74184ff0fd60364245857314fa282c2e480ea838f0ba417380eb13b254a450940258f82146c2c0854707ea0fdc4b693010ae615d42ae895512e225144b183c902e21bb41198727034e00944af849f01c3121424180d90cd211ca012c7c1091e19b401240c181c62782012c8ef11d24faa00bc0e3004a14cc01280170aea15cc4c74017804a005c2b480e10aea2614060851b13190386070847100760ab405083fd112604e640380c4818337644ec83ab12f1016e213809719d100962b480c1004a005c02d40ed8752509c4ec405b8a361c0c1fa83f90ae62a74076805b09d62874364919109f6461a076c51b075e2872012c0c101c615a454285730aba2a2c5408025075e2862012ca8b04661c0c1fc80ed09e60534412802481db1734ae340c18ad2038c2a383f707f203040768a85150208cc67f855f14822a2c39494610f6e0e9c0808871029a24a497386c10ea503b6060801707ea0fe4076813908e2071c0ed84fb1e760ca41938f7309d63cb20edcf3f06520c9c7bb84eb1e5d071e1fc81c709f63cfc9fd8f6e838f0fd47b593fb1e7504e61fa83f707f208340e68139038e076c9fd919d09f6464a0edc3f507ee0fe482c84fb20c9071e1fb83f9038e13ec8328fe5065213ac8dd41c787ea0fdc82c8fe1065213ac8db4139839a173401483f507ee0fe409c84fb038e13ac3ab8f831fae177c9fc83a906360c0418189d905223f020e3c4fb07ea071c8269199065200e47a441c78142173401483f500760ff44448893111e47ec41e88f3086a169c2d781c703b6418c9fc893d075245ac180836713b1071e96383af0d9904e61fa83f9093613ac09c91b920ba465c19493fa827302840e681c7046616041fc85010a0604e43db83af07d600ec9fd83fd20ea222496391fb2ae50fae05083f920a239dc8d680390e8a380cb7688330b5e47ec23a843682730fe409c9051235a0ca401c85dd0da6380a09cc0a10b020fac1fc803b07fa222444791fb11e610d421885a70b5e16c420484770d9a1f7475f8138893707342e6802907ee0fe43ab8fdb1f0e4fec1d4831b06020c0c4ec8fc7052333fc1b48a92841b0fd41fc82ad0142038401d83fd1112223c8fd88bd11e610d4b8084310b4e16bc316862f041a46148c7846f08b2462a106c2330b02151c27d84fd099e396c098813503ae3f3c40e84eb1062461c3db86cc81c30fd41fc80e081db157454740e1a2fa13ec8bd40c181c6005c2a383f507ee069c10680c115362a145389685141e0f2c6ec89d90462038467c8a990f860b9407683d9091a1f6406c848481db08c4b428a0f0796069c1fb87c305ca4f441ec86470fb2037423284a512cd03861d685731539030610681a701c6005c2a3881f018229a407083ad0ea90386b428a0d07ea0fdc0708961095e59cc543848d2cc90386b428a0d05c60a0c9bc8a87091a295a060c01701c6069c106881f0a8e0a4406080e113ba5a14124894f050633e450840e187521d62060c5470582213c06083a90b86285c07080ed12a103861ea83f507ee1214b40848b091a1e94a3e8359125a09244ad40c18a8e0fd41fb882901b2038423880c126f21234242886512bd03063e28233034e151c1fa83f705ca21bc46880c125ee12342428a752c8a257a060c547018111c61fa83f91ece13ec7b440c1834e00dc06087fd10061ffc40391fb102e22d4449853109360ff4238903c90df238440e93eb2baa241c9b4482990de0ab43e283c50466069c2bf87d907b20b9441487eb24e22384aea936927d60284483c03701825a7424d486f87ea0fe427f850323091f662bf83f507f2220c43d820f0fb213fc8c2484f8466151c06e82e3109e15cc53e85c3093e0a0c52b8aa490db4fdcb1d42918466151c53c82492d0a25b450980dd05c60a44427c3c528e2220ca17481f84660fd41fb80eb13b2213c6ec8a1314f2092412283cb103e037443683e50f2e127c241486d86b20d9c6578a36909f21b44ec420d81c6005c2a385730ada083407589d9109e21b66ec8a88909f213c435c7d7261d213e4278867103e037c6ec8233034e284c5519711154e0f2c338872708e613fc741486787ea12d4432c093084d213e2478491103e4a546ec8aa2903f37644b6420d841a2a2454585c9091e186454345c9875a1f1411981a725ee10cc0a688e325ce23d4360884888e31f1411992f720f60c84a7b420d8f8a0f1411981a70afe0fd41fc85c3055a08342e4918509fe14ac3f58471103d17263ec846f103d083615683f507f2083423b852b2309170e1d689fc841b08343e283c50466069c2bf83f5055a11c423b92f720f640fc36d917a8adb17342dd85c90b8627a2239c57f041e20a447788d314c911c615683f507f211bc2388473230a083c27e88ee865f186454c42ad87ea0fdc1fc918309f64622148c573154d005e071801680b717342dd801f87f21b8c27940178b9a16ec02d8703002e4b9c3b786e2802f016c0f980171302146cb864017802e00a4275805b0b9a007c2e1832f07aa03ac1568291060215b41b783df109e076c4d5484f802e016c36487550a3626e49b689ae8eab15cc545456d8b9a00a418083f507f215b4383909122523d5c895912f203a01642fa8de309f659522b6c5cd00520c0489981db06ba28aa156c029029a0e6c2e683f707f2))) (q (q (ReplayFast.packedGroup 6 0x264a1a8c25f04b60d941a8834f0f2a084c1f2436986d227922cac25f04b6576a27fc2ef21ad031e06384ff13cd031e4de825b04ba4c440634531938a273c1d189748a5b1f04336880f2801031e063899281f7109415240c78a5a03ec3e089bd018e1234a55866912960ba429885948da75a841fd4531937a0e6c29889cf0b9b0e744e24595a5424a02296c9bd018e1234a5587a50a5a256411b874506b2187c5338421163a2da452c452d8b2a26f207dc7d91379031e4de8755018e596c2e6878f09221b4c4b440c7937a031cb2d894a818f26f412d825d01f6031c1cd853129560b643cb821507ce28ec04487e6818f26f412f825b04ba52ac16c87a50f3e087406383990eae26844ce852d13351d5e4de80fb29561e9406387970eae4fa45124757937a52ac12d825d248203ec3aa859514c6097c3cf82d9043a0e6451d87c10e8a285417790af06b20f2411180d90cd21e9411b857d06ea299c374833d16f60e0452d8caf192229623a2c25b04b232b22cad677295514b6177808921a503ee3aa823701f615f44de852d04b609743e287570fb20ba4401859525021d64a5582d90f4a19a406c80c70e8a289a401c9bd0eae1f6417487e784be0974869837b214d1f6636989ea8eaf26f43aa875704be096c12e94ab24820b643cf8c4f14911e3e296825b04ba490453947578f8a08dc296825f05d21d5c9bc92810eb228f41fa8a6b0a9615244be925714f51d662a382e91c2d1d5e1cd8531139d1d5627f89bd0a5a29bc4d686d3152e19b42c1825f04b60974b2d94ab05b225942e687a50f2e1e7c06c821d018e0e645178a450e8a4fa452f47458792097c12d825d05d21f0c11a90d3214e422c1be833986fe0cdc19c92e28da7096c12e92408c5f5b741dc462d8dca0d5a304c0df2da9173627f89bd0a5a17342b6c56d12c9173627f89bd0a5a172624a849314dd170e4a5849513cd16ee812903306163e122cac28326f215b6247895c8a7f153c9bc453d8742273a299c975073e273a298c25f04ba0e441c9821d0f3e330a296c0f70d06330a27fc9bd2956096c12e82d9042a1e5c91944fd8a9a21221fac1c107e9131e5658ac30a362b1a257c5fd05364b52003c6a7000e1b3a24dc01724a511de11c848f0cda047223ac0171816090c9e3819500ce039c64e4473876a07ea0a9c03f02a6100a238c0170e721cf43044437862e5bb221acb731ea10fe61d38c7c87ef08cc118822f16090fd612f825d0e7e0e621f5c231045e256208ec7c32a71005e00b811c878b125496c432f85ce3bf2124c7cf06e658ca075c7c501d5076e3cf8776838f176c36741b3806a53ca076c407098e1f9a075ceab188d038e3e6963281c30eac1b088de80b700eca404029846e4d2200fc3a725f1005e07180eb002e016c96f832f01d6005c02d92df03b62a7450e80e1003e26144f085810b9a00a41fb83f9038e1ed40768cff0a7a291c1818723260228c4376887281db03ac00b805b25be076c54e87b5038e007c4c28a1d075e0fe427686c101c227842c08a5d151e069c39392b7125e24a443c8a651061016e07580ed00b62872076c1b313c203b437380eb0b02007c00b85cd0b760fe4276805b0d821b8c4c296e7012e2a3c30e8a992e22071c12489d904620ea41b08c0d2cf10926122836f249e4b34518839b07662dec52341b381d6016c4d740ed81d6016c54d40eb93c2007c00b85cd0b760fe428d80eb131a13b4277814d17e21b8cb738a9303660e6c07641b3834e0fd40d987c526f612344db8097084d06ce4ec87cd27d226da075c01f01d6187c4b940eb83660e6c0758dd913b20ea40ed8a20836706cc00b83f909da1b04277814d078a152c0d395d924e2238c0ed8233049218645524249adee4a5c2478971049229f21e2c54b04661edcb1541db802e5a520d9c1db03661f142ca41db802e3ea20d9c6dd0d82005c1fc84ef029a076c0d9854f0c3e26e20edc233002e0fdc54a8a1b03b659349ca93d683b70fd424684270c32024c548849512c506ce0a686c107ee0fe467f853f0a7a555c0cf87232602576440e882310e224bc3a98a2114a62ddc51c405b87f2005c27685cd0b76091c0d996090dc5007e00b83f90a59005e2b48017078a007c0ed845b07ea016a00fc3c501c6278428d801f1546187c4d9401f878a005c1fa845b084e024c04b8ce9003e54a44ec85470ae6170c1418948803f007c30f8996803f038c4f0851b002e007c4c643c58c3218742b480e313c226bc28d89b683e3401c9fa90de803f17342dd81f10aee007a156c23b03ee086c0cb401792ee005a148c521018354fc1fe402586ea2b2200bc0c1002e009428d861913e900962b4856c802f009400b40eb87360eb46ec89d881c30f141e580eb141d005e2b480c10b02005c176854707ea0fdc54c851b154615cc2ba855d26022a944c38a9114661edc11981a70e4e0f240b8829108ca109c323809312d60ab40709708855b1c9c11985c9122a27641cd8dd8852308cc24684b5093e50ac4b58a7526a62382012c569004a15b2106c7c305ca1a4a0edc61f135d071e336866f14e25a1450740258182005c176854707ee146c4338025046e4a5c24a88e1038e1a3c32384652a6e19bcaee81db041a5a142ba897e83b7151caa1866f03b60834b42855d14d9083624f8a0a83b719bc334878f0f0e) (ReplayFast.packedGroup 6 0x288c1f2824f0dd2165a064c23d076207141db81ab147a1edc1b4824f0e461c9c52180c70ce208f42b280c908522eb428d85978c3229321b4c6e70dda29341b48a22849f031c33887b7046e15f41e588310f2223bc470880910b222bcaeb940124d600bc45441ab93b61ca43db857d018e0f2c12f825b0ce206ac477824f13be4dfc3aa861b1325093e2e785bd0b96171437386ed2cbe0da44e541ab818e19c439487b7046e15f406e83cb11d2203445795d7286e5004935944527de00bc02b81ab049e14043c888591151093e92184130be236fa0d5c0a102722272006c9b90b92252c4ea89e713b6031c11e839b0f8a470c9408883101a165c017887b10aa22bc9bc934d0ce251149f7943d1c9a028400685271151003602b83f100e208f41cd9281110a21ec3e282370afa031c06e83cb049e1e442809243113a226400688a3261a06ac3f5816b253122a6a2293ef287a4c34b3688a89373031c4dc894b05c627524dcc9eb047a08fc1d883b70fae264c932861b06ca1d522e4c4bd13d515b62e4856c936f089c115806e936724cc0ca49af8bc2199a4d5c06b1e41268630a860d0ba1267e36c84d909d9267639986dd0f8e219c30684ed270a197426c85d0933715d44bc81f8932f02d432182ba88e706d4239498fa0960c6480f498b81ea00aa4a8c98b12a126361cc822d05a24caa3acc561036e1d6229ac1a7046614d2478c495046e4d2a37bc4932a9914462888b710dee0c02469c7270826103c2f7846f11e2234c9d949878bb2223447d86550e822f124c2c5570b3e084c64849298bfa096c4944603806201e22ffc5ff0c05137626e86b30295260e1b08c892961005e00b95149303005cab346d5802e1b524bfc0171629045e00b81168b3b005c2ce4447802e111a222c0170889242600b89088377005c0dd497d802e5b224bcc01728a51bc600b86f082bb005c0ae4977802e5af24b9c0172c290e1600b83848ad7005c2b54971802e57ca4b6c0171ee925ae00b94a292d3005ca374967802e32f24b2c017282d258e00b8c9c92c3005c928495f802e4af24adc0171991255600b8afe92a3005c902494f802e51e24a6c017149524de00b89369293005c9784945802e47724a0c01725151cbe00b872e927b005c8f44933802e479a015c0170055174600b85d0925f091cb614929802e1c54320859c922b35d480249079266346ca0a4437807a1a9c21b433f84be096412d832d067d237e2b496f2916b146c9a6437f8b720dfa27ec3ad09f90836337820c913f175c44f46a987aa1aa2439c39b2c5d21be1228a6090cf1ccc82a478384721e0a42dc2e926ad0df642d837c90cb1f14623484f8bb652d2414c7d7247501fe0ba807e904f08d4b6848258b0a3232224c67b0891207e0318d58901f018c73947d980c63aca3a2c0631c5d19360318dec8c5b018c6ca45cd80c634922b3c0631d6914f60318ea08a67018c756453180c63ada25fc0631d25119e0318eae87af005c16080c726090e4611992f686ff170477b437d8c7a12fa1a8c36116050ce612f8c44866f0f2465742cb873a2daa164c0f52d110b1e3df9612858b175c326423d847a14f416382c50722031c1e5825f04b615e433182cb0592512c2bf81af0672252c06e823707ae0d4405c837d13b619c42489401104e20240b5885510e20d5c492924d066e272a1bec23d26fa0e421a8c391058a15e411e87c90cc6497c01185cb06a2112c251846a86a308f41c88663058a15e4259846686730e4411e87c9058a198c92f85790046172c5cd80d308962eda11ec339058a034c1628339047a0e441a88567289d0d461a88339058a008c2e5963508950d4619c82c5072215e4b334339858a0e4494e8338867b031c19e82e305ce298a19ecb11018d0ce6163880f0a7a031c1e5825f04b609744a589eb13aa037433782e7046a1f0c9cb90a1210a380443d837d06fe1fac19c883102d618b44e542cb87221f24162866324be278a164c2c5096e279a163c2c507224a744ea85cd0a790b1616293ed07210b16163825f04ba0e4497980c704b60b144e7897513ce06941198531101e42141bf82cb059214cc4e5833d13aa0d444c9453385de2712298c25f04ba0e449798530867b15f406383cb04be096c3e29281110621ec10787d910610b1606382c7058a097c12e839125e6096412d89cf13ce15f41eb894b28a227544c985330f8a203c1bf8091054a0dac1ba89cb138a0cf44f843d7818e0b8c41242c78722509c4c989e70a7a1d142be825f04ba0e4497980c70796096412d89d512ea14cc11c87c5034a41fc85690a1058e207c107888307ae0d6404a82a4903f097c12d816b066e272c1b5834e8e8b097c12e839125e6031c4ea894b0a660b8c850453d84be09741c892f3139d0f9639187270e5257dc521439187ca097c12e882513f21d1429e83ad072206d44ba4745904a27e43a2884f0b9e16f44e286e31052207a427c9c5075620a438e881e8e8b1d144c9481f818e096c12e881e9053203c063825f04b2096c12e91d5062e3ff41618ff0904b0f944ea481fa1f6426416190b8901f031c12f825b04ba42b486682c32125200e0318e5e8a7b14f44ea47e7836e15849d347d98dca2f523c7ccc708651d6611d816503f51d5e01d8d3c86d3097c12d83688eab272c4fc89c513e208244e743e59d0a)) (q (ReplayFast.packedGroup 6 0xfc43a48e9d122310844a588b487e30fc42ee8c93111e23cc3c8893f0a8e1f9427688dd8a8e55247158d47084222d474c894708d51f962ee83171b751e461f8879111ba0fbc2a384ed0a4e130caa486a30fca17d46ea8dc51b7201041e2c31707891f962ee82510fca324c7448e29062e1b44488882f0c5218ac42cce712ab6379a3f2c5dd04a22224447882f11e61b4418b87e50c5218ac42c955b1bbd23761f888a9a7ea3a3a3c8c6ed07e20fbc12885470a4e1a8c3c895790e92376c74785f51926222441786290c5637d23c8c54707e213b42618ed31d1238fc3f243f1927e1bb46d78d6d1b5234ec2ea879104a622a44a18d9311ba0fc4415889107f6362245ac5471169250e6d78da90e921e442ea854712863634210894b88d6149c4a3c5c72b3d250e454825307de17d4917493f829a23e62a384f68eab1a9435387551b3523762a385f51b1a22d62108460915318a43158d932ab635c242cc5890b0e38b49418ea28fcb16242c38e3925063af23c8c6a30d4a3a646cd4755aa9235ea376c29f0dd91c8e0818d1e8ddb151c2c3858b04d649f493b91f08d97183c2e846c580a65b5a2e5c10b1c0d1726042802a8b8b010496345c38472146c37389828b2f38cc27d8e2a8b2b398c6ce83291d9515be1b9947c8adb38d418a8d9c8acb3b041968d9a8aab15546b48d3b062e351a2aad5d11c760c546d74529884a39d2293c4f71d3213b228cc6a50d4e144673e95491c5114062b986dd25d1129e4af897e87eb196c33085d087d702c40c896a687b356047fb8b7080171a9c2ea874b0c561b4448891f90252002a07ac0f101ea258a1e2c5db0e921f94949433b8a2205f428942758bc61c74ade41c99102240c3da866f0a3100364e2800d132504560bb8356801b18740064063865a3eba006c94b04be096c1e28275001a28d4977836b136900560a6856909ed003619d81c9001a097c12d801526fe05dc977835706d61e54253823d0736268c4d489ad00c622d200ac33b002a072408a83c507ea025c1ec80550a010cee13a8595139507260e480c684eb031c0e48275078a00541f5833b06de33121f5c11504be09641f5433da1a6446418b901084eb00541e28331067a0fd4063811504ea025c28083d88a073ccc7a283171ea9140619e8015022a097c12c85012912402a280c03300f21fec4498c9f096f442c18b90ce87eb0ddc5d5833a87d70ccc86d83232009045612f825904b604521f2d3f522150f6612f8259029d0f1630f89928677097c12c8023a1de401c18b90ca802b031c01180151296072617389ea802b003433b861909520052011c023001a096424f816ba0224fd4880416981ae11aa0a8c237022503263e08692804712342e785bd0046480c9ff86e2804712340068023019219dc30d80148193170c4f540238046018e4d88947092a26b2011c48d001a19dc30c8015847a173c2de92ab11f21b8a006c00d1296005403180c90c3a00344a5801500c6032425e8022829f3bac0b48efa822b42047f68317211d03262468a7314c612449428a96802b252c031800d002a29cc2488d87152d00564a5800d002a12dc30e8023935a12444d24015801a008c00a80d707aa08f41e183b90046172c1fa844b091a198c9f84063801a12342b6806312ba03249f6896e8193031c33786870f6a4a1419e928504be0974a06933113e6250c3c98211029e0e644ab4063818e19bc031848d05ce124c9f68a7b0f6a03249428a54819308f41cd963b10f64fb453d80c9240629da064c25f04b6097499889f30f2a1e4c108821306ae0e64513955d14790036063800d0192252c08a813985ce1f0433791fc822b00344a589db01924dcca078115018e0b9caee85270a5208dc06380dd05ce353c20287c10afa031c33783cb04be096c34991ff121a24143728501285a21540b582cf06760d5c28b8a28822b252c00681510192031c17387c10cde4e8406389db046e0374173880d0226045401787c111d210cc2cc857d07964dcca0780a1078a140c10781c90aaa04e446e43c581ba0b9c3378b2b120a215494f82cf261a47dc92143b789a6144a1b4c903041905464a580c9046e00343e080c702a20f1406e82e70cde1a44486880d022a00bc4828855115e08f41cd93c5018e22a44ed415182a2031c2a7833f85ce093e337953682a3031c173866f01ba1f044ed93a10c9208dc474880d115e513408a8113005e4dcc05092128193279c064824112e90326064894a829f069406380e50b0608f41cd825f04b60fac4ac83d9110621eca168855295e05ac16786e506760d5c4a940c9829e00340a880c913ce4ea44ea40c9845e031c17381c5047a0e6c1ea87c32c760efc4ed89e70ade03220d5cfad1f3a0c5c7bc415182a2097c12e89e713f25b74108960882a31d040a7c1c5047a0f0c9ed89e6819312c470b400d9296032400685c9029e279c4ba8151047a0e6c063854b13aa0b8c9bc414f8b92279c006894b019225d40a78151939e0fd44f1414f846e15f406380dd047a0e6c1e581a70a96273c4ed893f076619c44fc89c528561edc9e28727162e2d74470853526f618a441886cb0d8a0cfc2168151029e17c453f40c9801a27ac11e8379077252a44c9400d847a00341db89f9001a26e44f585c91296279c11e83b70762071412f825b035628f40648a3f26fe) (q (ReplayFast.packedGroup 6 0x10141498e41044208ac10c8e4b024a1e64257842719ce12cc01a83fd1112224c45e883d2b9a392427487211ca64bac14a94d11afd110e1e28405052602dc72082210456089c10c8e4b024a151c2c487a70b0e097c941813f09da39248ed95570d6613ec1aa83790bfa51242e88d7f193e222444a88bd088610946738057082616b426485251c8a556c228844f1bc2345c3ef8e50888702dc110822b044e086472585850b12161c2138e4700c201142c7802b1982110caca43c5852602dc2a382270b121e9c2c3858b1c864c1c1aa83c51c3e149e94191db09d90f1605b8e411c86173c2118ce70842391c2fd928900a2149c722803507fa222445e82932af639242748e530bb60f12293c0b708ae39442eb83c5aca637f2149c0b70a8e16242c3858b2b7e006c1498e43058b17ec20f4293816e3904110822b044e08647258d4b110e224c3fd8889112a151c27795490f4e0d4c2c485872b7e008401f87ab0f3216142c58293084a12bc7238d391b7a163cac682df1bfa3914aad84571bc2394435082c30d1631aa149c0b729c2339a134c4fb1352534c5ce41538bbe0c249fc41258bc60b1205bc0b7024a17f414c82930b12162c98385471cda177c1fd81531d3a09a438e926109661184235955b2b3e261c6f54269824a16242c580b7260e054c74e82931cda01042a384f709da149c74f814d11ba1a8c1e24153852616242c580b7260e049473685df07f6223c47982730a8e17840a984f709da149c74f95490b8e56b43f287410e46199a0a9c0b70bc217f414c85890b164c1c2a3871d24c212cc3318427031e395a092c0b704d217f414c85890b164c1c2f1871d25d612cc21392d50662018476d86870526096c2a382270442161c0c780932b7e395c095802109ba1d043318d390ba2118464a86232ab6071409281550bbe0fec0a98d65130e35020aace29062a354a092c9b702aa04942e588151d1216a432745cb82aa04944098c431c5109a605b829916fe02dc2c4858b260e151c27b82990a4e16e4276954905261e843cc86ed084e12cc25a92eb0b9609a40f7845d2b961dcc1b983bc84d30a4c2a384ed2a921bb4366805704c209a44ae45cb8b9639a41878e3a8ddb151c0c784f68d9b340418b8ce4858b151c2dc852685270a4c3768d8885270b144dc80b70a8e13dc29385b9052636bc2ed83fb111e23cc2e386a305324bac38186cd282a1d043338da8937302dc2a382c509ee16242c593070e450b164dc80b704b617f437684e90d62178c38e82991a76174437192eb110e188c32d87410d0e22346d488fb058926e62c4858b016e4c1c2a384ed09de178c38e829925d61c8e259872282d3177c18a816919ca38c402b96531bf126de9fd8d52936b073c98f49b18b12161c2c58019003625beab0844a87e34fec74743e78b7e4f0a0b4cd57062a38aa0acc549164d049601f955302b102de3d382270a8e02dc277954906ae049438e85e31cae0f9c3b68227043205a4151819482d316242a385872b7e0084009822704320ddc0ca8093253a10940b443e7824a1c742a380b70bc6395c3d3822709de55241ab85890b0e56fc01386b10f421e6410c87790cba174430783e706ed02de1f8896f016e117439185fb251200644d2c165035125be05b804907e20494274871d0dda151c3d0879912de35b46d48d891b3636742eb83fb111222544d48d8d0bf64a2445a80192b3e2f143bc81ef01ad25be0c7896f134a327c44488bd112a101405b812509d2109c22889ad00ae52246e58dcd1b9213ec29284130b5a13224d6ccf719be33d44d4c4fb2485269609284e91b8a39f473f80590bea13ec209889d11361fb444b8b9d1c52476c198827892df02dc1f881250e3a151c3d08799135217ec94488b50032567c5e294f50ef102de09284e90dda173c05b8959134a25bc4d4d3f51cd926969fa8d1e92df25bc4c184fb27ea39f24c1d3f51cfd25be9fa8e891b8a490c66a889c92b335b46d48d8d1b12342c6cd8d9d07fe23e627d959a816f0fc447c8425089e1a742e789b7001a258c11587ab05be04942f187990432088405b895907ce3cdc6da8e072912338a4acc6390eda199a47cc5cf0e47063c21345cf8a8e161c2c585fb08424a2400c8d3887e312d411593c6824b151c115821911f20fc425a8125024e032c04084ed0a4e173c08b45cb862e0ca471145c5820a23521f8c95907e2178437685470f5608ac16f85cb054613b429395490b821a8c31087032b4a38746bb8e0712ba17122e5c5cb07e21bb42a3896f08ba13b4aa489831346015c1348daf1b12342c2ed963c84d3269445483170bba4fe43918268934b4fd471449a399b633b46728e3f1a01260e4ae894292df172c202842692bb38746bb83171bf125661f886630c3a16142c3895797262e2c2a48b8c9297252c5f549538b0a162c641494b97da15245f94947adea2b424a1d2491aee4fe470345658b0e16242aa92830aca356a2e5c6ed0b963a7c6c68e6d0bba52b22e5c6ed0a8e17ec21184212512014427695490f22250c6c48ced1cea38a42ee83170b9609a24a1c4230dda176c48885fb0842365c2118cdb25120144b298d769223176c1fd8893107a2444672893fa91256b2488c04129a11e466ed8e8f291234021f8c5470f220fc44888e9e87e31e441f88547122239b21f8c7910a8e) (ReplayFast.packedGroup 6 0x108c2e58cdb00a2180a092c099024a352cb728d3b27ea354a092c0990a4e049404c8005108213ac29385cf28ae3674a2b818f1b12336c002884109ce366c01a96af1112224c45e87fb2b9a5424ac345cf9ca6515c6d74527862e001442084eb115102661ac822701321794af682192872064a146c00f051909e66cd84fb2b0d026629386ed000a21042e78daf0132561c2738d9b06b2089c3cc858904321e9c13c872109f61c1c6d98bbe8b9f149c37680051082139c04c83590f32162410c83231d82376ca97827909f63a3c2ef80410806224c44787fb119e5384680851f06c20a6c9328bb08a4f0d6411382190526065a04cc359000a210411387a704e60d5429386ed09ca026419083091abe356c6a386b30602006c6a985cb0bbe01046ab890b135102661ac87a7044e09cc1aa85270132001442086ed0ede13946ce8d9b1a760c2c6bd86b30602006c2f185cb2b7a363438185ce8ddb1bb46d783251a751bb619083231ad1149e149827906b20a4c002884109ce149c6cd8daf0e0e089c10c819b084636342e7c9a91d924aea293c32311510a4e00284eb108109e676583231b3909be18c9312838f47ec45e950682a7179414a826e824b2a0c6bf40b7abda362204cc099016e352c18d8d4c816f0c841938e3c813335fc69d831d1b05001e6cd94f71a75001605b82270b121e9c2c58293000a071c00393070846172c1aa805101320494274827902a6149c2e78041193e2224094807919ea339415795a88b9f33b401980788a4f1fc43fd81291126327cabf8e291cfa0abe199830905e5049600385cb0b9e108c002854709da26c445a81251b62054e6c495872912336a092c0070b96071c05b87a7044e16242c5930706aa02640288423000a0a4c3c88911291a33b204cc5470b12161c2934007838e001405b8547044e16243d385871cda001c0288099250613b413c91db1b1a0d540208c9f00c2224ca758cee813300147368e97038e0a4c05b8e2b024a4fec6c682791d3e1c1c2ed86a71381001e0e38005052602dc00380991c56049618683091d3e09e46c64099800e00147368153038e0a4c09280b70a8e089c2c482190f4e161c12f928309da09e48ed95570d6636341aa8379193e0c6c2fe88891cba17448fc83890c4637ac0cd85fd05360114146802b058202641574007800a39b40e380b70a8e16242c380071c564a0c276827927f63632003c0051cda3a5c0e38293016e089c3d382ed06a64fec6c6827908863a7c6e387070bb60ccc0034153838e001414980b70a8e006c09f81410b9613b47368e2b04f2054c6c641c7800a0a4c2a385890b0e56fc277812b003655242e58e6d1aae38ac18581c68b9716242c582c4800b02dc1138219000a065a221c5fd1331071e01f9562800b0014aa4829309d23a6435181c71cfe38d4765830d0bb60fec44788f30da21d24763952b27f636720e3c0051d321a8c27495490526110c0e395ed0b961c1c2ed83fb111e23cc367830d064635ea2e5ce3b1b5e1c8c9fd41c7838e110c0028e990d4613a4aa484050526109c22e85cb1a023b4c01a966f2525172e38385db07f6223c47994150d9e0c3471c41c78886071c0028e990d4613a4aa482930a8e118c23486ed084a2a3401d88930ff65384a9589a2888700143d380b70f3213a43909549052638a4747830d2971071e0028e990b8e1a8c3d380b70f3213a439082272a920d4c20282930b0a556c22181c71c52379c7478707120e3a2422784271cea12bc2c78dc50666323a0e3c0052a9213a474c86a30b8e110cacf955b08520a4c3768a8d111e224c47985cb1bbe37d41868707038d1bb669a8d13061a1c1c2ed89c08b97201c0028e990b8e567c05b82270a8e086437685cb08d51bb600287a7016e1e642748721044e55241a9840505260864227842724ca57b4376809717551c8e18683091b5d1bb64a194db0c9f4fec6cb4443ab3e556c73f8ecb1bde34b4aaf884f1d8e224c22788071d62536c7084005816e151c27784ed04f200141e2c9831b3900162a384ef09da0a4c00280b704f20f1411387a708860d4caab813f0432066c2fe825b0f5608ac030829b008a00ac14682b105b916b611382190335110e2a384ef09da0a4c00280b704f20f148ed84af0886366c6c48d7b19b6573401a95748887110c73e81531c65110e2218e2919da573402b803329d6230a221c041193e222444988bd0ff65734a708ce4878b02dc11387a706aa372c6b68dc523b6327c6dc8889117a573213cc22704324ccc150819a800b151c27684ef080a02dc11387a704e60d548ed800524860f144d485971cfa0ccc13c884511220fec64f8a8d0bae366c6948db11d790f162a384ef09da02dc3d3822704e60d548ed8e7f1c6a0ccc1e283fb139222221e2ce7f0a8e13b427785df28763672002c54709da13bc44a8889000a39fc1fd8c9f151a175c6ce8d2d1b623b1a002c8951112226c44b80b70f4e089c139835523b610141e285971c5238cc1fd83fd0b52001426643c5913a1fb41998278852702dc11582270432088472583c50886387c2d68dbd052609a47244293816e16b46de83c5052639042748e991ca6171c2ed83fb1112224c44a88070c9e391cac68e452ab6567c6f08d1729b637f2327c0b7044e08642e5c425033516b605b84431c3e089c3d38353078a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3a2468f82550baa18ac32888f711fe23f48fc8895105e20144798b590be2102c20380c30da206944698b0e80a339fc0288d1f078a39c4002884109ca39f400380750b12162c2118e6d09f631fc237852880a3001442084e51cfa13ac6a98131006e08141f9800700ea089c10c819702ae0a744098d89117a09443ee80511cfe001442084e51cfa001c2118e6d2b9a016409242058142027c42c400787e20814003807527f63a3c110800700ea4fec2ee948d2916015cabf4205800a21042728007006601d414993fb00ea39f41028d530fee205ca7b4205aa125384abf4007840a001442080071a7613ac1028cdb1b3a088403a8daf0eaa1c1c1374007840a0014420814d000e1394aa484431b5d001e1028cdb1b3a3624018814d00ea366c00381310802522440985a904f2573a295c105127513360aa8d7a878b001422a88408443088410283c4844308841f8cced040a08ac66d42218442081403a80051082089c10c819509d60fc46d7428b834e4dea110c22100ea16241138219032a13342ee948b0a560a2c5d0452b80ea0a649fd8dc4851701d4110828b0b0a149e5f8851b17451336002884109ce053410282ed0a4e362223ac4270bf61882221cd7b1a7605546c443ef8b721882176c0051082366c2738d3a85171c0c03a871d051600cc45485dd04561464a61428b840a01d46d7875504df5a446c442698a362fc2115c07527f508861028d7f00ea4fec7204205adca16b20b4c61d15e905562ed826e8133196c350407581325b9403a413587da0fbc73641259c5216546e24075878a05a41348155040a01d40928daf1b36362466d85db006a100c4448893111e225445e87fb119e26a42214125844e08640ca812519da39f402b8033026a59b444e413589f6088404c87ab045626a42098dc50bda0d0414c828b2b6a2dd2092c5df0082089c10c81950806222444a822101321eac1158125135a0d045ba8bb90712170414c82dd051504962ef80412cde100a03ac169040a10141e2826902aa04942bd8e3b1af6333c71986cd1c52165c352803300ae5abc4448893111e225445e87fb119e104c20784cd099201d495d851d0bde17c406f8133026a08dc2488705102214ac971420582d20554092820508ea0bb4366893f1c5111d67478d01291254ba176c25f27ea39b41138219032a33b42ee85cb0842006423a80051082351468f95351c0d08160b481551b5e362466d94f12b0d05a6102816902aa026417685551a76108c2b68d571a7e01642fa8d5300825954a0542ed831e0262102c099031e05a46af81550aca13ec2118d5682d305540a6826909e505561108099000a21043b78275024a0554002884109d602641138219040a35ea0aac2ed007a088400288410ede13ac04c84e5024a1c742f182750dc638cc71a81552b8a1a8c2ef81690846165ca8b416984420014420809909d61dbc13a81550bbe05a40928d1319ca54d46fc416985da088400288410ede13ac04c81250b12162c22d82750b9e33940aa8169291256aa2e7c005108208843b782ed007a13ac04c84e5024a1c742f1842304ea1b8c7158e331c6a0554ae286a309f6177ca8b42ed84420014420876f09d6026409282751a8d088611082ed0bd63672176c6ed05da001442080990442180ca8e82750ed6173c21182690e4600f41938e611cba39644d485df12151c8e6cd8d8d1b5236244d485d7007e242a376c0990b9e0884301951d0ada37046b6460385da001442084eb0b9e108c04c822104d2049469d8d5f1aae356c6a38d530082177c2018889112a26a42b68d3e8b9f0bb4002884109d6173a2f5c2ed000a21042758e63064e357a176c2ed044222a46d7456d80c21652176c2ed1cb20bb411093f51b050bb611083291b120cac69d81251af602642f58889112a0bb46b682990bfa0d0496a856c8bd70264b57818f19b50bb611083291b3a0bb42b68423135236322cac2992a3d15b6194822105da362413485950a4f336cb57888f119e224c3fd8889117a225401a95090887333435280050af6561c13c805725761334207851d00ea1c14099813501be124411b933b08650bb611082691b363b041948e6084d3001442084c309ca139c2b24221adca026604c82211ca609a471e8329065635fc5418d4a84d309a404c82ed1afe1e6410c9265000a21041108e53065a352c0f983c285db02640928e1f0f5608ac2f282ed0712481c8f7829500220b7c15b42ed813217940258de10132345caf68ce70f5608ac10c9207052a36f416f8dfd02420b0c136c103159d09a600285731081088604c81251c3e001442085e3044215ccade42218132161c2c481251c3e4a0c72482931a96088411582270432392c3818e41007e09a46bf826d0846390cac5940a84db177c67396b3111e233c95d94892b4d09a630f9206840b0a740ca4125824a0c5418c82ed013208ac113821904421e9c29383531ca635fc2f58e4b040a36f414a826d0885081604c95ed19ce001442084e51c92015410282691c85081604c95ed19ce552c68b85cb1c8210840078e47040a0414a2d8e508a4f0494b728315029a0bb400288410aaa13942b68d9b1b12149c685860308463634ae68897111e2a32301c14d0b9f089c10c81948a4f00144208d89007e13946cd845f1b52175c2018889112622f43fd95cd1b1a) (ReplayFast.packedGroup 6 0xcb487d465f8cb2197c397895293db40549fd91048d6b00fc7bc41e783ce1ad41918fe893d3258c2f649e7880e53d24f2c6f906a5278e37c93de93c3088c10a819693bf0f4c046819107ae102a4eec2230cae0b7a4edc0b12c952766612920a93a31be41ab43c5848a0f3492792ad0789273e15295fd0095273632285d08a270f1415244d789ae144a4d0c6cd1ac51cf612181948e731cf439c89a0939717844d149c9840213ca366c6cd262d27161799260810302049e949c1809206624dec5db0bbe55e483e49b987321ce448849b78bc60fc437149b181d2258a1e2c5fd078926b64d383ba93571e943cb8720934f0f3c0948941843225024ccc739073122a63ce89988a3322a428c49a38a52199a4ccc6450df1263e39f8ff8931b179c5e28666845310f44234121842e08a40904987856e0ae400885b723dd260e2b9846a92c332e41cc495d82f2526c203896292b352cc10a8958823f047c08d812492b358b42df83c492a71be409448178032205a18cd03b203a0c647be494f81e61bf219dc2010675250e0a5802a92831ce42e84817801e205a49fce130df61742494c6e906ba3c4a493c5c70579247e55a9306922b4e3c3cb963292270bec1cc89118e7a1742485c7c710cd1bf64b181948a6f14dcaac46f98dfa1be42e849078582031c1e982b1071e24cc09248fd89d611aa475c1bb0a8518fe31f812891bb1b842e847f78582031c16882b10fed234ea2382da919b18e42e8459b820e042c2cd48c382520e6414e8700916b0e3c058958891530e3c092489b8582031c1e987670cba199420085d0824f085c114812690b3029c06b4845852a481a2f4c5e92af91816302956e9083089c333482f84e6218c14e834d0a52174240dc28929b2211240bc01b12f907ae10e821503f5078e0f581e30249205614c92ea80d302a403481a89027221c93f807a83cf1ad47c240698152077c0f38069052520468aa832d1f79089e37882268fef24cc29047ed8ec60fc213bc055006a01dc3f887fb107e224c13b85a512311f96a7487af8c3a3cda14bc29727851eae0c88189080d1e9e0c8818902491e86192904a8f3325e40924791827e00aa3bec7490e9e43ea340c68112291d8639787728eab19b4a10472b923e2fba391c321064a406a38ac32120211c1649992288ddb18045f08be506be2fc2366c76105e51ae63ca87a50d411ade31494f88d6b0c84192906e8d030cb492a459d8f521e6c39040758b3a01d204cc6730131193e92c844a8c670a7418046038c7e112a238c3cf08e204a22ffd219273a4a0a2fdc32706523eb22f8c5f106420c247db45f19f8a0c5489645ef837a06e401542eb805e0baa2f6c21527e517ae1e881770249174eb0283928b9f0db4a7245cb9dae263c7bf45c5a5c218e4232454589a615122d6c2b1037a508c16e45a987124862170c3d705c101960348065024905260a486bd1da1165e01a85c48b2323ac95496008b1702c409241838dfe060c8369521005625a40de81248b13124448180c8800b00144c64587800a26aa2c2c005125115ee00285fe87d700141f54565800a54122aac0052b2514a600286328a4300149d24017800a005a28cc0050e5514460028680899b0014b754443800a57aa0aec00502b9102e0028bfc880f00149134401800a1ae21f8c0052dbd0f1600291ca87070014a4f418b800a062a179c0052bfd0bb60029238853b001435b4293800a258213cc005129d09be002944280bb001402e41df800a077a116c005124d08ae0029286844f00144a04221800a1c5210cc00524950816002920082af00143be413b800a04ea094c0050f5d0496002822c80eb1bc439040518d16269a003c5c10d6a0d5cb3f93c2800b0014420800700a2049410c8075017200ec21181570252191c1108d3b1b1a139c44f92931b262564444955b00c247e490f8d708253055c003812902ae001c10c807508460144092803b000a210422982211b1a36741768d9307fa13ec050846f111222548fd840d0b560e0a094d5ed1b5101d611381570432014400380750bae176c0948d3b040a3592094c00702520a8499a93331da504a6002884108be36a203ac00708460f140218219024a014403a87ab045612bc030833104de36346c98d3b05da0fec2378889025247ec17994d51af635c409f80a912f909be003829b24ed08ae003842304de08ac1108d8c84df08846b6422b878a088409280511b260fec918958c844f001c0ab95ed1a15086610c888700a1086610c88931036055c028803f00ea001442082211b5e1394a7b8d9a844357b40034219800e57b402881570d8251cc6cd954909990816150933482af08ac028406180c20a6c9df4135875a41ea092c051000e01d4af684250c9d02de24a8bba80a339fc003808500a2172c7364051826a001c04b812500a23a3c28c8075016e148446689130d9e174c2ee938a816f0144747800700ea001442087071c82063c21284f31aa639d4261846f0a2239c40978453078a3a2468f8dab016d04d609280750b0a162c6404125800e055c30c8423084a04d47368e750b22001c03a85850b16024c09289532dea2bca0abc00700ea108c21281351cda39d42c88093024a09a403a85890b1631fa092c0511d1e14646688075000a21042c4857b0b0e123c248846f1ce2556c22983c51bce)) (q (ReplayFast.packedGroup 6 0x20f44d496ad14d12b2e5c88b8106ba2dfa547c21526a1149e2938ba0951747445458a8f21f52b0e3cf879715f64e14acc468582520bcc342491399f61784333891325992b060de83c095675a4c7754aa7a5722bc4872470185e617422bdc5fd1f61147e27984f70aba4a0a0e1c1290af61c02032c01903860192060c0c10a3d2a9601a803f1dc52a8e2f18620953b3fdc2134a9baa4a145a48fc91f1fed28d651a930695330ca48a945ff8bfe13b254bc65d0a012a56337936495270c348024a91828a0e5a408c81120592a3e19190088287050c1814a8ba3a24372544c56b0905292e2e38a4a950f44dc18a8fd094e329c45438b1b092632ea543c48f092a2c32542d14120a52a067ac83171ee129fe8da8317228929f68d98317228521062f0860d108129ee337866d169529e6393853490e70d0c1c581248b9721cc2e54a778ec61d6c4a94a75882e1262109c21b042526860f681e50249244e67d85e113421d9c3334591810250440d141b98372244a0f4cd431c3216446fb41e183d2078409248a98f4a22a2539c5b5263529c658f8ccb092232fa52dca5b1ef113069fa8d088287050c2604a6f990a482ca744a6d8f3a57da535c5e70a521d6c33347238e46401c7cf832d21dd299e1938a6694d3403480995cd2009299e18a90cc94cb4024531d3f521e129869fa8fbe94bf183403a463f8c7618fa52ed2610f9a1d6c1794a45948a00fc01d8f248e471c8c7bc83231f59296e195901a928f251c64147158e2a3e9252cd10120224464b308fa494af44048089119141643924f8c9f12011295680790d1062e4452529c13f24491e067d2832d22311a061e886f50a5110de924843703571a040d544cd8f021332526c0411499254e1e8895294a3591c9cf4a438082290a2e2c5bf0b6e171226bc03b09ad293601c803d1e5510de21b93fb0806406c6e790048a6f119429b846a87df17041f7446f9bba38242378e0a949716e43334a49a0364fec88546f796de2acc2488b78816f2b045de8ac10dee02da523c56b091129167a580371f45290e01d8f32948340548548f4f2522447251fcb3117e60e9c5f14213842607da1e2c061078901a6a598068944f00cca6745358a9614d20e4c2e9039114b6247852c93030af44c0415d847605724acc2d112b1164601f8590800f1af40034139892a04e24cfc55f133d25fea55897e86ff171c1bf4945857a251235dc6bb144d1cee11992448a8b1cec2a245ad81de16b20bdc17b27990fd651d83f4947b124c9b94a3b8102003215ed65b001902561c485b90b6e595c15e408f811e021c04a800d005521b6117886c91ab00d446a488b8f764f72288c3d30a21102e1e9840a8837106c5b846c78f761b1a255c4ab111528e611c8b60946f08ec5cc4a35890e3fda519c32706523f2a518d49501f128b680390ed21be28b484f4a2fa02a441488e90a9145b177c64f92232455214e3538852945710fcadf49a9a11a443c4d4911a94533e8c8058315219d0396040800d01c927a63eb930a87d702b41f549e5a20a3e9c80a967121a917162e385c4939b442c805832d1f45262688e910521521f7c7a74437a216433c80584371f45079e0f394a68a7314e4232493f88ca112c2ae846a927b1f5497a435386a64e0c49e434f93ca096c1a746fda0664fd48ad46718f6626222cec4010a29089e11386d50b3913060a28124837b00840de959689771b844a443f987f231da165c2cb192d0f6651492b481cb25244e6409197220d845bf40818976039404080912ba64c6407380e913d1020625d80e51326090c9e389e10102039c4b14249a2be4fd481b4183927e04a2072c0e5053203942fe8a2a81cb0d6497f818307b252a41b38b7d170212eca54929d16424a541d98b83073609245c88b7f048613045c380e50ce2069417786e91326024c25e93c724ba2e343de82332a660cdc5c58b891d762bb21ecc4bb0c3a060c30580931816184c25e86190f924bfc1ac899306ee2e145c6866307b228b435c808912920d5cac286b32c9113063e492108307060c26094a91326090c04993c70102302c07386fc830712ec30e861917260ddc5c28b9116fe264c12192ff2c8a024c25e8081171a170c5c4949b0092060a516c3d10f92197c3504a1b97e6286c5f24a19ac3e30fa340c14d0d0119f650c867d182d28ae12184c1265a4f1a3bcc7c90ef10a761e8869b0cb60fd437c829d06ad28a63ce893e944f0e3417f4a258c261742327c64f0ba1288e80493fb21e128861ea8a19143f0f0c86e4a1d874e2ffa50dc3ad166128661d583a916890f665c8851b17120f641bb4a17a9fa48aa0c1c3d1030518be31783c2942b146c64d8b88877f25e41df426997da09a45f442198b7e171c380821894270c04b034a118032107a266c4cd2de2174226bc03f1e4505f60be84d6941f437c87190eb2196439c5b1900688e31bc42384a0da02244047d286db21c912de25b900a80d701ac0bc841e893b1274a5a43bf8bde0efa146c26b24fa16d41464539889614e423541bb816606ec22549c1938225ca505c32327f527feb1192928c63556496282d725c111be31880a308de53ecac6413b926600ac09d819693fb190415c43d98dfe0f6410c906c93f302c401549a78692269a2fcc5f90e0125f605882bd057606e433c897c93eb1f243ba49f19f42) (ReplayFast.packedGroup 6 0xc0454882fe97332cbc1738b4096f718dc4d744e383f606c40db84e296f32cdc59f8b410f062aaa519c08905b63cda16ac2d52c5920462bb84f686270c4c80247a187ae257c16e431d90222de418e87a11efd0c7618f831d1f1920464088a3320760cac7be4a99953245cc18f83232085122e210848a953345cc54c9032955b08dc5564b7986420c6c1918fd496ef4374877831321952bde1748af696e715ac4234b6f848e065258bcb1706ed262e4c5894696db0d141c6812896d703c42444b659f9a0cb48c04b07879e0bf2114c02b01e208a207cc0f9160d2d8e7bc93fb1f452d86276850b09c52d5e9fa8a80916f3c7c18b8f0c80f722dc03d4b0592122da2462d48b210d123e9fa89cc81f3123c582406780ce03e2386c5870589142eb4684f682e31ba428d81710a162314386406f80de00aa595c265164f4fd46b94a87950e0c9c1878fb685b30f5c16c4b1f840206aa58ecf0127ea3baa58dc035007e3b8246ac00911a90c461888a6720090f9619483e4962f1be408a4b15a7ea12da588c3e520352c3e80891011e9a429c1b19112961b0b2c4a74b0387ae0b72580d01727ea441a57fc96927c5253e84286a99dfe522487840ef85b2085411180ef129d0fe61888f8485970fe45ab86a90595123e247849516010fe635483f916ad2bc68ed820109dd29c62498ca4931729c43648b0a81e303c44c54a4194824fd457841db8f2e076a557c48f155d045608a837695db0ebc5764afd864e0ca47ef4afba672109a57ac09f11a92bce179931695e340f489a831723012bb682593f523012b0ea02921706ed2b060bc85150f2a1e743d2818295372ee41808173032929a6231847f1a71295e0a3969e94830c3c1948a2fa7ea451a516c6f71562124c5b64a21879a0f4ca748dfa8e9f1d3c59647098f7a589c3de8708812302445c24a15a11253ca495c61d125527062c38125015a00aa495d207125501be499806e93531be49e4492b854a01d22c5c0ad0b151466b16851881ab0354066893291bb101c0d4485da43a3d9242dc0890d411cd64a486a08dab2cfc555849116711a3e87d90f90e9243da318c5931719167619491648a5b230402845278076506a288c735077105662a78158899b175cad79292898f187403a44818db2237221ed2e50ba224242ce43d9a0420c3482b4385a25240bc18b916486a32dc454d42278cf225fa032c01b00c901d603a8dad00ea0fa412084b127fe4ab45478247097a4f1c2f58c85170a2dfcb4d8a20834705e40c184cd0f4a1204b554163920e0f0205bc17916e25bc41474075951e068c03a885d27c501d61a883d9034602dca9494ef03324ab4006822700ea131c11d816303360e1421e8972898f191c6428b8d171e2adc59084c70d1e152c9d88b8a844f178431c957d0de21f1c3908a6b05e61b520d1c3d906a22a3c95682272a5202dc9ae81a30a224f8c5c68b8f156e2e145be8495046e19bc1069537121a243c2a3880d110a4f849cb839b03a6517c5904511816e2a3cb148351016e01d60cc800d0a5a00340d4860d0c2a127c2248e8d0f2e01d205bc3512a520f64547852727c6321405b8b8d171e2adc5c38b850a221f0411b866d01be216caee802f0d2624ac486890f115e221451e939729c254f472a4527951e5974293452d847603344e0452787b20d44a948c8501722e34288cb8f156e14b45c34227833205941a8861503322a3c57881df06a254a41ec825d0a22149c4cb864316261a0c2fe8227098d149e0cc835107b22bc454781df0a22127c2324511aa52183431896b7098f2e345c28b8f156e2c84b7c8b9287b318641a8ca8f2ca206642938aed06a226a4547808126be1a741ec8c9b14d2476428843d98102149c4d48a8f26be53a41a8869d03320f640b284c70a232a3c04086970d3a115c42387ef08f30b1421343d986a21a5c34d85e102f249b49728217010200341fa865b07b10d464d48527255a28541a892cb048605dc0bc851103462bca1a8ca151352149c0cc9343151e4ab46428a2d23b211e452b8b8d17222e145c48b8f156e2c8428d86e71a9e0d445204479990a02e423c8b8d17222e245c78ab70a5a146c6a78b8726ba2df223cc3ef08f2326c91092eb15860b72516cac1142b26a4293819926862a3c343808126be53a45168b8d172228545174a2d8102149c4d48a8f26be53a4343819926862e445c28b8106be28b2579cb8d17222e145c08b8906be146c87449a993522bc612e8a8f03324f8c9658049015224ca4d4c9a90a4e0664576d343151e321456091d914ae2e345c88b8517122c8428d86e706a227b252bc17725fa2dc431084210bc6295a560c527190a06649a18b91170a2e041af81f094af4e6c05b8a56935326a40cc8a8f0102077c259808114d1131eb4d90e91dfa3d1c8728105098d077e12e8049015235ac49981de94d32e345c88b89156e146c76e49a981020664547926d042e08ec2d98a69096626a2534c6130c16097431c869b0d2e17441ecc40107b126a60bc939b0d7214dc95a4527833209149279493033649940ba87930fae1f341f78cc50a4e244e0b28ac112c5149e12292650fae1e5c547924f033605d4b7182df079a244c67d87cd292649bc0cc93430526265cac893e32b4a4c74232842124924d8429384b70a0611a4521840309ce22244498895117a))) (q (q (ReplayFast.packedGroup 6 0x481c339967b129206ac26a826913c9076ea4a812483872dc419d40ef81de0a8c01340ef804e187c0774191861e3e72077c19101de263436c819101de0a3c4c640ef84a2237c077414581123b0c79b40ef8386009c12886170c1e0a64213814503220034a7181db0ece1dc4276836b02ca061c0c682010772089c1e780ef1212143429440ef8ee21d9c3978bfd08c658841be80ee83b70514a71802704a2185c3078427001a259c0c6816702be19742b98909177a076c5d8899f176e21642ff4253963e13d20a2c191004e003452596c10532185c4b6957d2d7e0dac1b787db04a6284c1dd83c32c0e04fc0a282071185094e525957d128a3cdcb5f800d15220e4c4b38b0c84a3094c12886d9051f009c006828e853b022479b83d3025109461288459004e0dac27b84ed2a56080422e82992492108414e84b7029e290c50a429d956647d484494f3118a402a128c0890322070c79b8459004e003427b850b02ce09444bf428f8cba2ef2129c191004e292c129861f190d094e0c884590386292c013800d04a613dc14786170a1655f4b5f836b12ce063454d8a130ba62c32147c299004d094e0c88027001a3cdc044825117360b6a128c3d304fe13dc285818d02ce258c1eb8b030162055a10ccc031865070e1b7802681f303e4653849514e1064630e802682e33e84533900882970034015814b01ad028e5838632804f009c30c87170e3e028c212842302e21c740c794e282e317844d789a32afa18dc1e68c8508dd028e013860d001a178438e87170e3e028c30c849b02e232149de81910cba17443a085730ac61ddc276967b09aa070c21382270432118c534847f1421089e0f785b300920ee442c96dc8387186438e87030842117424f844f03860866595822a83871a8c92492470582070c25b814f14aa140c1f683fb14860284444938d107e444480d90db00ae09443ee82f106c642ac1698289211d070e92481c32216402c78086d1006656c20e1ca43271a4fec80d4191804e1c7438b871f29c6028a0b8c373004d028e30c85e1135e292c4d1957d0c6e1a041e683d3079e218c13287e504a60fb470c8ce11bba382c02a96af006a028c44488930fba20f409583051bee04bc4ac8d432a5635ca027cbe52b0a2fb2013c04f02e2009c3b1875b15e629741e8837682e305c40c794e3009d05c601383df15f5013e6b180278d2e009c00681710eda013a0b8cbc513c5009e3318026809f182c32f942706ed009e0278027031206440b8800d06ee19843058697051e0a72013c171009e0f7c1e683dd031202140468367095e070c94684570cb6009cb748555084659f20e1c04f02e2023404283dd031e0034013899b0781009e330865b06ce1f5c1e683df001a009c100960d07121aec560860b0d2e230a013c18f0cc2196c046808503121f5c1e6800d0c161a5c1fa895b0802009c1f5897d1285009e1cc802720c200aa0b8c04f031e21ac1bb865b0cc205c41a0841b0a3d05c6a9685ca809f0f7c00685e10c161a6c34b8427069210f402781770539013e00683df0c161a6c34b8427069210f49de835906ee0f34122804f030e279c21386970d36182c2f084bd001a05940b3815f0782256c0b8841d0306384c31c891282e30034305895b06f2089c34b869b0c66109c20285e1277a08640e1851905ae2edc4dc8ba50af62c3c9b0826902e2053c08285028af72dfc0b8859b114e2f545ab417195a62b7456d817115c1013e12283cd0d2e00349e592b3032a161c0b9806b19e6115c0278228887b3fbc21e8a7686930f7c21386970c161784006886b06ee05dc14e86970d36182c2f0843d134e247a147c6970d3617841478367069226b2147c697051e4b242bd801917c2562253bc60723c23fdc48f8367078649e4290443d8bc209cc7f78a7710c610f253bc27310c618e429483490af517fe5d2846287bf00341ef84b3181a17fc2f38cfb217a29dc1bb45ff87be12cc006845906ee05dc2f08cfb262e4afc2108b0528b2113c2ff4bfd8802070a366cb8317262e041048b9087bf2ff41ef83cd09661b34606c4b31ac52ffe62b8c2894bb0f3452e8d6297fb12cca138d6297c30a3c007801b01e6241c581446f90c611bc7064bd58206229c9fa8f1c9543459418b912893531574550482f905e26a24d9c0851365289e38e931c93d7404487983271f49278e2f3871d265e1a6c34b86af136e254c1e68376821b08d49c8810c933b12a4679482f905e278a20bc417148d052e4bc814a8c230c248a8459d86361672238c61108e1197e1e8865e921324247a148c7a70e0c720dcc7cb118d009e01381b892b3177451348cd843a256216ac63d05a91e4612f87908f67097446643f3801a02044f540ed87e603b22c4c66d0b111d0e3d98742853b28ec14e48c3879e230a002c3cf000911c63e784708cbf1f2432f482f84be20ba2b1c56313392ede24f8bb6977f161c2134bbd8bc21b2a5dbc41904512dae60b90491871106620c8b6a95b3410456c8add09263072557cbdf15c60b9c61c4a2d83b6579237bc6f7145a125437b8aaf1459234e16f88d3043a4b3a5d8c1db0e5e1ddc3cd85870452107a5d5c3af17252e8e1d18b8295db2bb45bf45cb8b962dfa576cb2117222bb45c94ba1a1ba40248788a0b21f52e765f98b310a9e2fb25cdc639135d2bb63648aec9523) (ReplayFast.packedGroup 6 0x237425983f50c2600144c186e2827301f45a1807100fe2aac09c86ff16660b1c936949b06b20d7c59c834f080a503c4588885104e2cdc1b78b20869f01f45a181390f521bfc59982c700e2526c936835f167219b403f8aab0926160c0bc88dd07921b943dd83b72d962cf427394a101de2cfc1a78469168a30bc2148727293223ba1afc16702be11ec4ba8bb6858f05e403f8aab042a09141238b37167e0ba41af882711020b1c59c849f27350b1e03f8589155504e60bc807100fe2aac93d8b6916721014a0788b1110a04e40ca8199048a0d644138b3682732da4202807f155605e493d8b39281e22ac47088b1110a10746488b3d00fa2d0c038897512c62cc41638b4527da2cfc09c8b2f06e2091459b8361104d0dc61e98b69083a05e403f926d12ba159407796b6858f01fc55595d701d7361c59f407d82f201c403f8aab00fa03ac37994051b2210145a28c9116722cf430c8b41281e22ac47095d7167e4b7c2738b6e81d75014379847b12ea1f1c24d838302522cc41008b33079a0f3c59b8b3519ba0ee41778e2081c32c840708b4129522cdc163837101d51406360870886e3186c5a194a90a022cda163c0e1168252a459b886511ca24743e2807f15560b8c597861b168652a459b82c71666411c37285010e2103861b88b4300fe1a1c2c680e1166e2de4280c3611661038659096e106e22d0c03f8aab046e3cf44768885168a14e45998b3101c22cdc28088751641140603f85008a732d141b88b4300fe2aac11b892916610dc603f8aab046e3cf447688850d0e163429c8b3306e22cdc5bc835b166114ee3f18b3886e309141b845398f82173ca94807f15562cdc17480e92c7514065558d4f165d13d65978b9926790dc61b88b2088f714045a0853b09ea01fc2808b41097a1b5459f8b3908f62aaa280c7970a024cc459f45018a7213d459c807f1556124c23dc0df011208dc280847b022514ee30c8b4289eb11b429c84f500fe2aaa29ccb430a23187c59044f596723e2c59f8b390d062cbc33b8b410f4a1f8c59d84f38a36353a23dc2370172037c23d87bd0cd22eb405c93d511ce240c3de80890cd213d43498b4088f71ef43cf87970cd21e944ba851b16764ad45b4877f09a6101423d95f9115630bc482938509e618ecb55450181be19a43d28809101622ac473847b27aa101428d8b69167513d625984290d2e1192279c0890cd25adc32386630d222d02270c61f1685135e30f807489ab2aac24a8b4108ff1874590446f85fa0bfc0108926889318fc342443d935642f220fca4d09ad0b96ae69355193d083617292d10419106e2148a3c8817022458194e8880f155c26989850b3e1e749ba43f9852a0a84495406985a201a21f3c033298d0f7e04080ee87271ef41c942bb8c820aea1ded1e520310e4e3e08c368717275417283f286fb2d9481e4363981e304a19cc74d0efa4492149d1210e96448a12ec62b2149094643386030ee507f62bc81fc84874fd445b419d8bb24eacb56419b937a0672093cb7f17462c82069c7730a221dea03fc093264a034c049807f09c2049c12180810336059c0af8cc512d253fa0cdc1770329049e8f5807f812601fa08dc5d51a0501fe03f823d04a2090c25a8c0b2632049c0ca8407136103a633e8a1a81cf1b345bf40e38dba5aea065cfa1201243c4b3890cc80ff024c07480e704a2090c06583cd00fe2a3c0cd92ad00ea0a4c9f4891501c6273c3c989610781032e07483b9079e090c073816704a201fc54792ad052618bc0658790823305e40cb40e981260664073c2510102594410e80e701d2046408d836302ce0ce44b1825d0b7a18bc1b7837308e90d8e12896510232088c39e434f96d25b2c27492e886931574220846884a3024c128433b8be216ea128c2512c710bc6280947c84a3024c178825102be059c1b9836f0102331457f42f184a2057c0b3961b15fe097412f862f04790b5e3ca879d289613ac3ba425184865a5a0a3c14704a10a1e3ce879314d50946059853b12dd092e97783e7069d013e134804e83db2a1c81283f9208507961d99426816344249fd9018800f1ba457c4005800a1f24077800d12ee585a002c00501de0034058800714a6542c0f28165031a059c0c783bd0716081407a83d709662efc51841e5800a001ca858a5301621f5c1ee8187031e0d9c180960d0146092c33b84b30e1a109a003c00501de003430c81ed096618743058613031e001c0f28426844f0f3c0e089c1131d07b607780b1000a00341e687d707ba12cc350920f0c16184c3398971129213540b3818f084e107c00c8587251a14e2058c0050c3a18640b2945715d9001e0c7842702be059c0c681870c3a0ddc30586b9000e04543cb8ff7050e24dc58189630162102a0f2c3770d72544c08a86bf1fee32a414385d10892258a002c0ef0966186430e80050f9213cc00686a12476182c3098673051e59ec1138b16800b184c135822706ee00145b884f308464f2c10383c30b96052453795b3129d001607784b30c26089c1bb817709e613dc35c95130c16094416b83c3077607940f68561250600144ec42d784d6172c94192192cf60acca8c425184a20a3e0308a9c84a3147c1ab40078c26182c35c83770d4248ec33989492cf6001c54e8114844f03bc3eb84b310b64a14279800d0c321a8430e860b0c26)) (q (ReplayFast.packedGroup 6 0x9e0b28704800b0014a548b7e800b12cc4358005076646340358b75010227a41e684e7031e5b9401387d70d42216c0a786130295053e2748503029e0cf40cd84b70a5600242cb414b8ce619d4040800d090225c2035c86b000a009ca9487d7231a09141e68081001a01ac3af82f302961a84339848082971a6421283f10252526c2fc406b848a46343eb8027000a21ac1d989e92dca12cc04086a12476483c42d85a1035500162598027000a1f5c4f48189031e1a841e68081001a184c0468085129203ac35886b300d61eac0a5406b804e1f5c3508673241e21ac12283cd127e41840ed4005804e1f5c3508081001a184c4a486730cea544c907886b048a0f3400286b30346109c23c806b001e006400d92990aca089c06b84de8acb109c035929907810016040800513d1009ea5489e90102009a2aac6170d950a1689385d1050a0c0228cc63918f614620c1c6650e5e060a238c097035910de5898607273d0ce62388ee91f5a3f7c19c8feb0bae10dc79881030aa910de21b8f8d0bca15947ef83391fd6175c20188930ff649d42388ee9086e3e342b282952a123e4a2b2cfdf006a11c477443399fbe0ce49fa8f8c86730ce49de4445a4b211122aac8d5127514562eb8a168913015c49c4471886e57b47c64437a7ea3f7a1f5c3090a190ce619c8fe9084a0faa19cc4371f260a6c14c8ee906723f2a21bcfdf086e3f8c02c84710fe220cc2448ee9054232847c64489806a01dc0858fac88e317d402c8895107e56341448fe70582265c7cd95311f5910de21183eb9dd20ce47e583b580fe03ba19cc359292d0c7e0b28ac8860f07fc03e42938d1e0ce414942ff8bae06ca17dd35d012e49b416242d58a2a2b0c3ca930e857f2ddc183831f0a190ad63e78720855b01fc5758ae90a362c22115c265017251a415f41e9957602045ca41bd8f5a1e5c3d28697139506c611d8565032d03c611d807f001a07ec0ff92b3014e06c402185c8804b08ec02e80250e3a065ca94826f055a57c43b783ba804b09e4078823b28da12bc2128423011a4d1c0de8197135605cc244802524fa26ac012807f2a5225fc55c8723128e28320dec07f001a02340428979047651b4012805d038a0dcc0c4812507a6099455c81e906fe0bfa078c9e10e3a590a02ec23b00fe00341e781b502ca51b42aa82b5032a14840cb8d8f00ba57b41b986190c2a109439c808d268e08ac16a83d7005603c41f5924703790b5603f8c8500fe003416a82fb0ad62b6452c42b584f205940b98555047651b40da818924d215ec1d883b5056a0e641bf8a12856b02340b28555031215ec1c4826f076226acb7e8223047601fc00687031266241c15a84711e6e291421b457b8312159603f800d01aa0ab22aac16504761c740cb853980fe00344aa43f5836a0ed4ab8427980fe00344b3426f80fe003406a418580fe003413c89728133187404080ef030a182c040869d0d361a5c2f0800d0131061633185390c16020434d8697001a0f7c03a84af0cb60fd404289e914de53a410e89e1030a5ba41e1826e8a73020407785550c16186429c869b0d2e01d4af68423095e27a41fa84012d36401c87090df21d2420c87388f9193d155630580810d3a1a6c34b85e1001a0f7c04cc099105d14ee11181968a73186430e83d1079a02041bb83cd07a25a6c51042e18042004415882e082b70c840ad451186165172284c5dd006653b2107c0572dfd0276464820f013a1422125c177049514362868a2f2055143628694691eb514368a395ed15063c3c7dd90db0206204a146c295051913d60e7807c818b027c426880111f62d6406283a70ca9139e0f7818d030e2372270c59129d113563e687c91909131e4f885fb14b5126639483a7245904f6050813d120250d2245c857253d11fe245884688f7127c23543f98f7e1c2a1f3d51313e90df657e837c870701541f34371853e0fe21afd6a1080500e601c8dd72c150d3e69e89010ca9094e2518677082a120cb3586130c1612620c2c18502b9084e2dc85b5283d04e63e485e30eb6196434b87ed0e0103ae040800481c3061c10940cf8532181203ec07f155611fc5a0807d091a125446f8b3e80fb2cc42888b43019e2cdc23f8b410f8601fc55582e900fa0d840708609093e2ce2070c07f1556033c59b847f16820ba4872835f00fe2aac0678b37046a11fc5a082e906b20f6c441880d0f8601f40758b3f0272038430484f51676368c59c40eba6620d6403f8aab019e2cdc23f8b4105d201f40758b430f8e0dd43e8836d0e362cfc59880e907863bfc09c892d24b6063c2a3825281d71e5407580cf166e11fc5a087c300fe2aac174807d02720384304853b1675033e0678b2106de504c59f813901c2293c59d42c782fa3aec078407d81d601c4163819900fa0dc459d42c780fa2cec163834f167e0dc609c80e106bf2d0c1ba8b20869f0b1c0c689f2858f03ac038807500fa2cec09c80e109c104e603f84d481c3146c070407d80e201fc09c8b41058e5b2c03e84e9000a131a03ec2c702f22dc409c8b4100fa01c40ca8199048a18741bb42c782f201c41638195048a1d440cc8139168201f43bf807f12ea187456183770c26001428694cd045a1b8a163c139168201c426382c702722d0403f861d158613a400242c7831a04e45a0807d02f24b943bf807f079a) (q (ReplayFast.packedGroup 6 0x2354a2d43d3884207c40a583d102060f4c81790312c6240e21e9d3f522c6455c2ec848887a33c441e7d3f51dd907ee0da83b103f5022e9bb81ac8033003c00c89b2810701fc006808b0106087a18cc093096a2c6218bc5d92756474a118c08905ba3cda031c31900c60ce418a850c80c70c5c031418380fa08c41178ad68017002c0c143cd80161eaa1d0c00b0a050e7e00587a6830b002c0c2437b8016162a09cc00b02710d4e0058448869f002c439433d8016144a19dc00b16d90cce0058af283c7002c0f141438016050a032c00b00c90cb600589a0850f002c14341e180160782195c00b0c7d0c96005833c8277002c09d430b801626da08fc00b023d0c1e00587ec860b002c2c342f38016110a171c00b08010b4e00583f08317002c0c5422180160882102c00b0409055e00581568253002c09441258016049215fc2e9092a4d3215ccc9109a65a92116c00b0102003491b822d09010ade00582d30b0907662a78233285649cc0ec42b586120c847d940278b9e002c745930106da1bd403f800d057e0ad435995572aaa004c01085fd0bc61c642e88027033214a431f95b9084a119215ace8b108a0ae46ec82bf14324c0490c836d0dea1c0c15a82b7151643ec80490f50bba1a943678917112243c40209600857f0ae46ec8e8b06da1bd402e80e9057e211415a82b717410afe98082f905723a2c1b6807f001a1b7c2fe82bf0ba2257c31e943300c24ab215fc00b0bfa244411042b9aa520ae402e85cf07850ae62e783ba856f01fc64296d31e6d09964af938e84571e744a04225801627143af8a26840f0594103421f801608ec3cc421780160664045813a83fb091c4a641e783ce36dc19d401782ee005a09ac54f026907de00982f706a507d621a830683e7002c17941e9a5c210dc4cb41cd88aa403a0e5cb471881064e3b783c282d329d45b940e588a2039208dc32b0e96046a090cfcd02d23dfc0208ca11076224409092931fa505a60b495ed1dc905a67d081211fa6175c48c8893100e05a4794810305d60024a2d416982423f4c2eb891911261fec01a93f51efe0164a848f90827b0a5497541219f9a0ed40cc93f52bda3dfa068c2e9285d016614a927680730b9c06e81508017002c0f9822b0241002e005805904ca218c1e78217043e0f441e98dff1bba535c705941d1ad60ae415b8e151a1e188c2e380210bae0c146fb80d1066637ec01c81f7039a01f201cc3cf079a515c6b98039033a0eb450e40d1879e0f441e68bf517ee0e7c1d0813c8017002c0c9800b00b2218c1398217043e0f4c1e68d37017207dc03e81cd09c204843d7400b8016016413280d1164e08ac43183cf042e087c1e983cd05862f3c5e88169073e0e8403e81fd17bd05a611583d3079a399409080991e6d034602c81692a16218c1e783d11bfe37dc2ad837b01a237ea005c059044a08ac0e5943b2a1607a46ff8e191bee156c15f800a83970164115826510c60f3c1e98b2b05862f3c0e581f51a320dec68841cb879e0f4c43182c3179e0f345e885d700764fd40e58d8107420d3a112c05904ca085c10f81931a6e02e40fb807d039607360e68d428397218c1e783d3079a0b0c5af8bd1179e47e41cf8833194236020c9c55b044a085caf6819281a30ccc5fa405981a201640e582e283d304840f442e39a6e02e409081f387a60f343f241e990c609cc1e983cd09c20dc479b41cb80b205a643182730f461e6c3d483d3079a13841b8807f053901660688d430736218c13983d102d202e40908059039637dc0f4855b1bf657b4185833319c224ac26f810515dd07a66a181cb1bee07cc13241cb84ca0f3c1e68dd32996383c70c81310bb6486c44788f303964c7ca5d968e83970cb41928d730ab637ea02cc1691a86099402c8e15039607a46e9954f1c1d07a66a182651bee07a40f9d6711ae507a66fb8d4302d2072c431822507a2156c6fd830b06662d54af692d280b301640b4cd0f28d234da02ccd4303960f4c10b82250a323774132803f07da218c3ab87fd100e224c90d8e19299637dc097891b00b20154704842319c103465418b2b15061e8c1e7879b079a0b8c068854702d202646e141698f3608ac09083cd0f521e8c14e40d187a60f340b480d10c3a07a2068c2e32a1608ac068416985c608ac090950b07a60f3457280d181a2344468383171a650486049812081a30b8ca858265044a085c1e983cd03e614642b28d9f1d9e38dc6f885df062e03440b481e88acb0f3c1e68e2483e70b8c1e783cd0aca07cc1dc45658f460f3c3cd83cd1b850b8ea85826510c609cc3d483cd27ea35e4171871d022a0a8ca448cd685c7218c1e883d3079a35f41998565172e2ea403f82e315791596431827307a20f4c1e682a501261874573455b844a085ca2b95ed0329137e1e883d3079a30f4639820d18e90aae31182aa841f040c26f95a3041d140e34f8699136d139e28d96a889bf015c2fa95308237137c2d7811a839b07346ff44df8baa1b4498a83fe859f19bc16744ab8456139a188c0352a11094e51d8252803b007418841df80fe077a23cc09309550aee15d893080d71f2c035441987663612204c23900fe2ab2076c40901d90cf630c88408623003c20c4227857a1e820edc39b0621068e11588dc831308ac4f3414f80fe2ada0a5cf3527ea3d72035c7330ab5) (ReplayFast.packedGroup 6 0xd49fa83bc83ff1b7437086b3008607acadc83010fde1dbc3b2875f04be11840ff8cfb090217dc4a941ff84be111c37086b306021d940ff834d04fa0cac14241ff8dc20e243b2875f0d66097c4a289cf03e6155419d843b24cd07e637086b3008607acadc830107660e2405c825f08a222a41af856b03f2548c1a08ac883f30e6c5c78ab7170a37445c341eb80861accadc8302837b4fd480c4161a3da166202fc2c1018e257a021c1bd045a1d7c0fc929d02ca06f436e808b047615dc23986d902c20c64006944b03fe07ac96d8043043e050c0cb805f06ed08b62bb816103f206f420581f30496498c3d2822c881706f40b285770eca03c2125c1bd0dba05940b081f9253a07cc09492630d7210940454161863203bc221823b037a179c3b6876b086a07e418c929d02ca1b6436e811902c24b6c0f592dd09c6115c290814300864f942058227141e092cb4d4443837a1db43b5816503fd0cce3ad876302720cca21bc9770ef110d60fc946b037910c60b292dd25b6020e0f5808282bb061c0ae409da1b2406418a8faa8003000404e442f80021d0a207c001295d103600089ee880f00043f54401800223ba1f8c00110610d7e3b2875f0251099e933846883f30c640fc835f03de099a1c5c38b0d6a402a1c5c041007a3e8a1afc1650af207ac96d8083253107e62bc81db82ca07e20c8c6ed029505c60b881db03223de20fcd5f1047606540fc821d0105078618c800d01aa0782169cfa5220259848084267801a0354238425781222dfc0138b8506b62e020dec165102104ae1c580c68007178c16985d080030004001842108cd00060008e95000706f4001812b084218b20dec26704ad04ae095954b0379000e00084bf0006095c01f812b0b0215f428e88cb119e47ec44784030bae3a6c22184011bd222cc7484257901e0d7c2c0857d2e162292001c0031aa2000c0de84e907e2203c73d835f114a225c21b82571c4d0fc6095845b101d000e00180011aaa108440f40038006099e2c0857d2a82327a001c12b037a000caa5862c8007000400184211b15000ea1d81bc800310d4000835f11421f841334001825610d422884070002225444483f11132228c2c1857f0006169c21743f1aad23aa2000c12b086a11442c1857f0b020fc4207840d001200042d28403111247ec218842519e110d6203880f08ce159c2eb84e0880f04ac2c1857f0b02117422b880f0a7a101c2d385a5085e47dc20644078b0615fc2c080030a06103c004843086bf04ac22e845106be3a1a200c4510255099e226880e8257099c09585830afa100215cc4070f2a0ae2133c4b10255095e0de955723b6160c2bf85810afa13a4a43921719821284659412b837a099c40f84eb04ce207c22481bd0afe16042be93b70ace10d4401952b09d218b42998c9f111222f426484cb04ae1a8c09587452556476caaa88d7242e521c66044358fb21124133881f086a06f42bf857d03a6154c46d888f193e50ec3164267837a099c29984e5086a112401d857f0afa1f640e7855311b65542133c43508925c1445f88971146236444783ff0ace15fc2be82670a7a114cb8387d885731e4c15c4449901e10d42108e6b0892203a226c3f108991126224844d884a33aa224c02f00ae0fc444e87fb29ce381221bc6ab026e134221acd2b0b9a10942108cd31a4216042be913907e10d7e6b38e6e837b113421a84b9006a1464252850d1506125c21b85db089206f42288403112620f4284835f1d9a137c753435f886e176c201888f11b606f42bf857d06be1544727874d0956399a286c44d086a12e401a8519089210dc28684510a25125e0de84371b420d7c6d34435889a112421a81bd092e10da25cc44d089210d40de84370972125e68e8e871d02125c2288e6e897314c42268449037a12e4766855b1ac22a0c6d080410a51156e0de844d1d9a112401f852989be14a225cc449037a12e42128cfc897310dc2ed84b88a6310dc2ed844d086a06f46988d2f09731b4cb8744a58892160c2be84b9094a3072294c4511d4d0d7e2ed835e8a3310dc2ed8435037a34c4697835f86be5c3a270c5830b0215f428e88cb119e225444784e08a2706f47628d5d1d4a00fc26f450d8b0215f4aa096ae89bf55b46b3444d889210d40de843708b611346988d1d1a46359c45291fb112e222490d8d052e36349a224c80f089210dc0de85670baa10d42e6850d0c5a010426f84028a1b10d42e68449086e06f42b38a83103e486c26fc88923f6359c22a853c889310dc0de85670fb2203cb8788db111e327c90d862d1506207a21ac435086e06f42b384670baa203c01d8403111e233c2c0857d0a3910d62c1857f0afa12c424f8cb5196d06f621b84490a1a10d42ed85cd007622ec66c853d0a6618dc22987d909be1d042f089af037a28ec305869b05c61742286c4490b0616044078d1d084a10846758e6b00ae103c44c88a3089e099c73745038b06160445091fb0fc22224270d5b7081d137e2bf857d2d46213a224c4370886117422b864d0a7a203c45991fb1112486c64f881f2a5618b2221c45d2682160c2bf8457090e306c9f2845f273910de29884358b0615f42588401893e30721f8c5830b02386a1e9c08d010a25943824225944e1d94112414b87a62a9c0a583d107e24fd48b185d910410fc681790390bae))))) (q (q (q (ReplayFast.packedGroup 6 0xf4a083c61d00ee1f5c12b407781324c8a02cc3ad0a7d00067cf805900020a54032400180ee3c9c083815d1dc63efc0008fc5089e3f0c05082eb0ffe1fcc081803b2a223e3a083cfbf1f9201dc79380011f8a10942108ee3023e3f0203bcfbf00ee3f2409a95ed154a04aa03bc00108ba3f12000cfbf00b200047e48db100023f240ae8ee31e4e04147cf8065052a3e3c03b950f0bb60ce202cca611ef90006000868b1f3d00060008ee327ea57b47be4001820e3f247cf80011e4e042c9fa96591efa01647c7410780023c9c6d8813481370c1c2aa400180023b8c082803b017212347cf812314c23df404d8fc102723e540838fc913fe59642368f8f0a6e0a546544139a8320b041618f8f052a3fda083c0c30cc62b7a04dc0011dc63e7c5308f7d091a02e4091800d020a015c04d8fc90a56176c19c81071f2a030c09c8ade820f00047718f9f14c23df4a0c820f05820a347c740c38bd21874032409b80023b8c02b810528b5000601d80b9091a35240ae8fc90bae3e7c08385151f2a52d4a0d849d13fe52144448893111a16ac2d886250c4e11b4004809b112a201c47d84230a6e030c3298fc11f8e08cc3db84130a0a100428384fb000105f63b1812882bb3efca338135a7ea3df203bc2a11dc60a547c78f9f0c1e18742f18077026a3f2203bc0551b623c9c017810300ee1fc48fc883f02ba3e542f487b301120c1a0aed531058612b209ac2a11dc60a547c780551f3e3efc552929311261fec03b81032a963c9a095d4691efa3284a3a883a824f08fc0fd40b782162082032c0f72a52057434380f7011205f403f95a517222e34093851b171209140bc812b25fa04d4a4d929902ce057c4bf8b0307ae478405b8351076e1e540328907261d049e07b81271706064c03f8ab702fa2e3411b815d17222dfc24a892917021b240d780f706ce524c133839b0f1201f20d7c1271706057403f8b7f02fa2e3455b8495046e2e4407b8785035e07945c98f1329be0d64133807c835f1e2c3c38785024e2e0c0ae807f156e05f45c6859911ca24744708b9101ee10bc0c9c1e51725049e0ae807f156e05f45c68495046e2e4407b8193024e1e1c394872d17262e2c3e681af0c8e140443341af892a08dc41a41278326049c1e3815d00fe2adc0be8b8d0b322384438868716fe125411b8b910f7656941f886890cda1c244458b87061a0bd49ae4193824e057403f8ab702fa2e342cc88e110e21a1c5c895a501121e1437386e917122e0434a81e9035e523c5c5412786f22dfc09383a5032507a60ae807f17221ba45c087850dca2adc0be8b8d0b32239448e88e116fe08dc07b81e900862e4c36483a5081a0d6438741e986f2238411b812706ce10320c9c043172505f69ed80f682bb03dc0028b8e826b05e42118935011a05f44bf412ba49e108c5b840f780fe32142598017990a005c195885b0faa04d4642832b10b653a40959329273e121c9ae80b50c2607a421180752a262ad452882f90112277407b80eb0d62258c27740f781ee057407584eb03264acc1ca415d865a473a09acb8d0b262ada00bcc8529d2005c04c935a802f0224a74801713ba0d64642812b0132216c26a87d503da2e145c98b8d026a01f40d6815d19460dda0f6cc850132216c26a9513011253a400b89dd240e04ac0c7833b16fe0d042b6914b03da0a141dd9607071e13744ef434181321ae41ab827501d50cee1bb8017990a53a4195935b240e005cb4d86fc802f01d46428613065653a49ad86b910b613540448817240e04ac9ef801707862dfcade8a98865702646424319939206aa189c32906250c0e01d803500823b5217ec51b0b310bdeaf6807485c709140bb95c0853b0c84a524285a65e178c3e481390e69018e12292650f9a0014a94931d050a091493287972a52524c171829d00c60e2429d82dc853b0a14a94829d00c7496c031429d848a0a1414e42e3800a01fc92d95a50e450a7617e8173032d018e5658062850b05dc122819684cf091493287cd292654a41d880e702ee05940cb42658596288a106cc11041a2f6212fcc31269a304a125d20914e508b627682e316c108a61af8e56844f020400684a30451080e34c846a83ff00cc773411f820658c2072c38b1452133404e40918152325202fc76f15e21dbc02f83b32d15017e02f809100ea1b7437086b304be0d141af894921790246021805f0dc21acc101876f0eca1db43af825f2a8e089caa580e501220204132835f0ad607fc0f982a524ce0d2c08f846083ff02040488343023e07fa113c04307720bdcaa386e10ede1db412f822d2872089c37c86ff145622a2113c6e1045a097c359876d0eca0dc43b7875f06be25ac113422d80be1b843b787650eda1d7c359825f01220d7c4b58949044f15ac0f9826681230d141a682a480bf1b743b7876d01260394578968b06f20e241d9805f044e0d1404b94e901224cfa113c6e10dba1acc12f835f1292025c85e405f8ede5a2c1c48af10dc21acc02f8945069a0d7a0ffc35308c107e621d8a8883d7251c585836101f103960f5838903f21d943af86b304be1b844a481f301ca1a820fcc6e10d66010c0f595b906021fbc1d983892a96080c3b2875f04be1d040ff845103f222a40d484ab00920a74052818b279201d411382850c46087e58e821f201644240198316843f) (ReplayFast.packedGroup 6 0xfcc0fe93ed0022008461c8b0303ba0a9c158887b070e301206bc093048230c2049c09301ae0194a948c3702730dbc04b924f01362fbc1ae8bfa81af0194049952906de30dc28d8a4f1845024e6098093041e30dc1b08bee8127062409c807d0a9630ac04982130a9e30e403283f30ac6035c61b409383120f5409c807d0a9e30e42a58c2b00ca0fcc79b8093096a1b5c92e91170aa904e60218c390a9230ac0c091e300ca0fcc2aa40d78a8e026c06b8ac90a360594611807d0272563a0c4c189047e308c28d8c370c3e2e3a11fc58d07e601fc0bc823f125a123456c8415058e4e6a11fc07f047e2fba195c07f15b106265f796370312589211fc58d07aa3cdc11f907b06720eac0218c38831358dc021833881ff2dec241867b135e120c07f8485044608543b893af0312118a07fc00d12da16e452585731459031e16080c712d60d7a068c0d101fe4ed2129c55d1be505be3e98373065504ce2ae80ec8227127c0a940ed8ae62e2c03e8b8d0466151c5c987b70e4e04cc5c4814f01da14d49da849511a22e3c47084e70c322e42076c07d1726053c0998b89171a1edc11989930a8e10a407684950c622e3c4ce816b06b203ac30c86c1068a2e42076c429029e2e343db823300ca151c21988e7101603b408991c701ba2e1ca4e8b7c81db151c5c682330f6e10cc47088d123be239c48188ab0852053c0998b891322019405c80bd017605bc259849f171e2e1ca0796db0856192c076416f8a8e2e3411987b70866238c47a84650c8e583c5e44133971a08cc2a3834d02662adc0408b8f171a019423c8b872d3219b4b4341338266037406f8b7d1b462e1a099cb8d026650ac94b863104a62e3a099c1a7171a08cc4c8899500ca238447388d11016477c9da84c30852485c5c083c9080e04cc0b78de5170e18c421691c724d602f4b6b434d8a8e127c0328b872c2212ccaee8b8e869701fc0c6818703450d1e04b827884a31f3412843458a364f0497684e6803301fc0068018836f06dc09c434382e209d42634341805609fc4bf430182560c0219dc61d24ed0ce61d4807c865b1dec1498bf286270c4c8ea42278cee089a01cc495007108ae3c9822a857b16d415e41ff8dba242a0fbc05f2b79010602081fe827b00840fb401d8bca04f200dc01b00390b560bc82d480171974005411f823e2a82195c61514bd0af62e0841682530af425340a381460d34094432795c20d7456943158ae62542061c0c325590c463e483e70d421b6425d43078446085402789e0860712c40a940ed898a03b217bc3bb00860ee217ac48d08c10a0622e8b22847b057c2b8823d2a565b045258f3700ca059c1eb814513022ee40778a08847b019479b828104fa08f2140c08902ce25fc09f88d2847b19742b8952b1e6e01940448167047a057c4bf8213050209fc24089630b5a231a011c023023e2a4c80d42f3868e0b4409242d384263cda15cc60b14490aae22295be851b0c0c6d291f31de109de21c8b6084cf190c05a933684b3107c5268f39006e3e02059d49501660492124ca6d2c7d08fe24696cd15b1084e03280890532277416f821501e6363c027c2bd02ce258c0af804e841f187c03241fb8f7e1eec60941af8f721cdc42441a180ca054a023c047009a06620b5c0f513c1054e0a9910102d60684872871527f906860b581531f4a068441c416babda3c0c88081fb035e05ac88c946b03f505ae0a982d32bda440478196af11261fec0b58311211505ae0a98fa502aa434c14a927d001e16540cc4153841e44641098f0302d64404b5788930ff60c440a94213abda05aa107d43b02d507ee80891010bbe3c0c64f8893107a54020f6c5dd06461c1ca608508834340440a681a10f0106be14a81ae83d3084c975415382a6422a0d7d48921150686808814d13d60c54869819380be09d20bec75b02f904160bb96188187021404685ee817f10241fb8b66814303a450f409b8492026caf68f148137092404d80a11b6245da050c07100ea457c01a85d70806223447d90e90492026c14a90952a1e042c8b8842108a245a48b786b71035026e12480a122e2457c7b28105035e45dc12c807100ea064c84a950f04ee43a42ed9477011245e40618639013502860d791771eca00bc038885d21d2064c04c87e908b2113c8ba916f0342028403e80bf00861ff4abe89af23f242dca3b82aa835f191c7b2802f00e243a442e81af22d2457c0f490b7084259648b890950d1627fc14a846d0a6e32a20f4c5d715e906be02b807110ba516c8af41a1839e54ac000419d895e06620c9c29505ed05760329006807f010458d403d807e00f4b2741438aae0ae209cc179286104d603281f482570d3c0a1412982520e341794123864e0ca419c411f86460faa083d2831936080206bc097255901de315819c809f0dec58140178c3a001433c8817002e026430c8081001a03dc9038077084a48ec49e87c9011a03ac13a8107009e277c4fc8b02809f063c0b8808d06b2008406b8547009d035e07880d703e9041e04680050cf2205c0c789dd010200341df89df09ba4cba03bc425002e19e44ee80990d722e9a00bc61d00ea0bdc04080770fae1a7c00b80990cf21a1c211939f020e437c80390e521da43842ef8041193e223447d922b213e047c7a3889f2836438c31181a0823f01d400680912bf6)) (q (ReplayFast.packedGroup 6 0x204027800f079a3252007c61d001e020402787ef277e5b94032834b00ee03aa02ec05d01d5013e040800d009e0354070404f8c3a019402196e502ca0d0c04c9441001e0d64040929900e2013c1b68bcb17ca2fc456887bf01ba5b54086848d017257a2027c6190c3a51041bb400f896601a404c95130d72209430e800f009e04cc09a404f8c3a19e404e89dd0c3206341bb8ca3009d01a60b28679002e27740d6400f8cf257ec00b8081134a003c9e5920a801f020433c95fb134a005c00780690151003e04086792bf6269400b800f01534f2c16e409d87be20a2007c3df06760204006800f013901a6168808100d202a491f86570c3a019419d86390c82190c15980b109660d0c41480c704c9003e168808100d202a491f85fd0cae1874032800d2bc2003c2ca80cf02e20bb406b80e50fae20a4001845b0659039630e806502e203a451140d783c6473c001832c801f020400787f70fdd027604e82b8818f078c23040b18f920a04350409d8102003430e85c10b8e16e4ad095e124161864115821d042a0e54a1f82f906ed01de03b834300ba1a1c1da809d071602c480591091e02421c2ec948a81634fec80c941b0c52073204ec077068609d430e83b501962c0404e944116c602c40e8874e813b09d4065861d01e256ca03bc081001a0ed421b805d010200341da845b062101761da805d013a1d7402180770c3a50942af80ec813b01dc040800d086d01deb7287410d0e178c38e876f03ee01dc12c809d018e188c07284cd20164eb47a540c78ede1f243af81f3010200341018002813b44247a990d91f564064890809d025e177c4da40778bc61c743b781f72dca13a403b910921b2406488d911d05ca443c210846a80ef5b940c7871d09d21dbc2f181f70e821a1c14693610ca623dc47f88bd11220ff4883900b1e96433c88186ab026e071cae684cf00ee43fc87e852304ce428a02ed6e5076a017438e932f0d5a1abc30e8bc5074209d4002811507860ddcb03823b13b60bcc147405d8e3a0e8499786af178a09d402e88fd0685017651195e901d228fc4148d0c803f011ca3240158ae61974a25400b9b0e007c005836f171d002e618800b1846017461b851b003e005456482e31596026a02ed529003d009e0b48a46803f0054618800b184600846098bef003e0d640c48547004e30dc1ba8b8e804f035c51c401f97de30c4609800b1846007c61b851b06c2026a00fcbef1862008400f8c132502220c406887f10d2005403f8adf0016308c013819917f601c41ad818901360004a03858f180a044402e84f4803f005400f8c13018e2fba06bc6c109ed031e19c839d075608ec60283f51871007e5f7839b048a005400f92cd18720ebc1d2818100f9007e618839b1bb20e4c61b801500fe2b7c11b800b18460d6400f8c39075e1b2403e83450a8e03c200fc07f0736005400f807d0aee03c200fc3a3018e301200ac07f02ca01f45f78015048a007c1cd83af074630e460292cd018f15cc0778418803f00541228bef02ca01f40a68c310016308c06b8c390a9e046400f851b018d007e03f8adf0a9e08dc1f9873b11c62e3c938894d26d2007c6158c050e7e26a208cc07f15be08dc0058c2306b20dcc61b851b1241035e0058c2307e6035c61b851b02722e3a06bc16f152e15ba00ac16500fe2fbc6098339002a151c06b4015986205345f78c13067201f401092811106208c9b48c2b0016308c1f980150232097c28d8563186d0466246831515b1035e618802118264a0444188e915be08dc0058c2309ce062461b861f04ad0056618802118262fbc19c807d18720f0c2a790f6801701fc56f8021001630c4120807d045e4fb40a18c391856069c2a681fd18260d8c3dc81af10da1b0400a40c7aa5230da005c0d70086035c2b9807d0232035c01081b71856069c00592b50986031ca71814d045219943bd839b26d2207493888d110fa59d49408c050766304a114c1790016145c06b807f15be0fcca64802107e616fc32e87610ef61ec43e6839b10da304a063c1790a2e101495a81190efe035c03f83f30dba1b842748c3717de031c114817d047e1cc49538c1306c2062211fc0d70dc20fcca644229a5ae5aaa063c6dd07261b8456f82370b1a0fcc11480c70cd215ac5ed8c1f15b20374afc400b81ae00841f987950f3a1e9437f86f30df6002c9c28bfb186e512c3b98bef03ee0d740c48c13083213fc60241b787e658fc26986fb2a1a13b421f84808233035c1f9804300fa152c615963f0a8a3bd437d848081af30e406b85470a9e152403e81b71855035e61c858d02f201fc01083f30232035c1ac81fd18260d8c9bc848d15b205ac9cd40d780fa30e406b8c1303fb09145c781dd86de025c936411982ca04641ac818918260dcc1b38c3717de2fec1048181980a049e2ba8126823308ec0b2811881af153c0c4409380fe3cda010c021012630c475c80648043024c61893ed17de060406b8021012630c496f8c3918260d645fd8c370d92082403f8241048e30140c1807d078652c443e859f11ea326427e8c2a8303035c049824d1861035e010854718720d640498c3100ca01fc120837506de060c1b18c3718262fbc36486710e4e1562010cbfb012630c41f48c1300420d6c5f74021812630c41f4807f1e6e035c03e809318620fa460980650112) (ReplayFast.packedGroup 6 0x1fc0a2400780fe001a0eac07f0e2507460068bb6839f01fc55741a380fe068a0e6c00d14e9072e0068480838f01fc2d941bf801a0c920ddc07f29e906de03f87e481eb003407a41af80fe0fda0d6c00d088d06a6006849a834f0034378419f801a25b20cbc07f269d065603f8c94832701fc0d44189801a258a0c3c00d1299060603f8aa882fb01fc55f417780fe2b8a0b9c07f15a105c603f8adc82df01fc56b416b80fe2b820b4c07f15a9056600685d082af01fc567414380fe2b1a09dc07f15b504e603f8acc826f01fc558413580fe2b12006c07f0019035606a8bc302b22f02099cf1b02664fd4777413395065bec903412f87da4d12094ccab285100868b1802121bd04669ce82bb13fa2a7a040c23b02ca02040068955032d045e00688eb27761fba08acabf26f22b1a088c09700c9028e54587230146008a086c61d0341028e09f80a2820b443c208908c81f30ebc14540f384422a8a078cb53039503ae36c8a4a81c33c5c78880e11db1035629196b502b2152c59640ad8f8607ec60a407380e60024175408b800a03aa025c15300ca187403f808b00960a641e28f368117012c0a9806505360a64044808b151e0b72045c04b02a6019414d827f0532096c168808b056202b412280d48117012c0a9806504fa0a648ad8295209e022c18481e716ea44f2045c04b02a6019414d8f1d0116465402b8295209e00cc91e82628117012c0a980890116085416e8245015b019413e807f0532456c14a904f0c3a1bb42b882b7064646a2045c04b02a6019413f829b0532096c04580ad02a6022416e8487016a035609d8167033102b6025815300ca0a6c14c926d260d022e025815300ca09f413f8299119a0bea025c15300ca022402580d505b60b7c10a822301e602b410982c100fe0034827909b22b60a9421191950512210c41f886110660a747ec81670116045c89e82af234503560a98065009632b40a980650c3a01fc1b78f368097187415085e5009651a406a8f6d0b8a469c33380430ae601f48d281cf2a563f62025cf1d0bca426c0a98089217e0b6c161804b02a63db403f826c81ab0a8478e85e5052a51a47b680d528723f6206ac14d02a6040c038802f21360354b5887f5011217b440082df29ba265c8cd40d582a6040c84d8055053e413c2ec8938819728f445692968167037417388f0811704fc3c8837b05b100ae0fb97032b79006639981be802f0354b6040138cf611fa002c01700561c7400285e3003242f4009836f0aea0f0a015c0190f3e1c7400285e3217a0a8c00984eb256609d41ca836f2dca01fc006896705960b4c0654019802e361c08240178ae6004e01592af0e3a004c021932e8027004c01583b50422086c10e92b30032363c212801708c1004e04585e30e3a001403f800d0dc6004c11282a306de1554169810c802701fcadc93ed002600ac00283b52896509c16980b308a22b640a940b3a6d61184adf808d88422da2045c02b000a01fc006871d0bc6022c151836f03b6155495983b505a607d40fb862f0c8611a2009c013042a00ac03f85e3255e0034013c49f004d004e2f1802b00fe00340598013011a3aeca4d92b30556127c15e40b38056178c38e8005102a01fc00680b301e2363c0ca82250c4233ec98e842525364bf418a84ef25062c5a078c07f001a178c10d822302e605e449980ab08fe19fc15540b38056178c03f800d01160a8c3078d8f29364acc0b982aa811700ac0028225026900ae2f1871d000a205403f800d076a063c0c3818d005603d4164815712c6029c23d402b82ce057c0c684e90bc61c740028815011624bc01580b3044a0fbc98e82d5253604a415640b380560014037c07f01e100ae497816702be05940c68187031e0534002807f001a1c741da83590bc601bc213847502a60dbc17a894701f22c2c37b80b308d6598c01580b9060a067c0ea406f82ca0d2c0374105800a1c7498e830b06de1f6a037c07f000a10840b3815f031a063c27485e30e3a205400683b508d20434082834900de0874125864e821b5b9438e83b50c462f143a0821e820b2e9422580af02ad022e497807f2dca1c74002936101164c74078c36f05a5022e0b3815f02ca178c38e8005102a1b0436c812901160dbc1129426811701fc0788ab915d62c241b5840919621c2200bc00500fe003438e85e307de33ec23a8027011a06ec1cf400f87f22d6c68a4005800a064c0074005800a187438e837702ee01fc00685e30c16003c0828bc513a20434088808b002e0a5a088c005001e04141e1410d800a05941e141058e3a01fc00686d909660a12078c1eb128e2c2c07c86f70e1e598c49140ef8cda47f49dc403d807a3e02076cab902a5039633787bb0d25038602d8ef881af0f44a1d819880431a2c01040d5998a0cca067c2370f1d031e9ce93bb0771030e04b82068163124c93540a982ca28da04ec3b5048a49943e987d700ee5b0404e8ac9262d027612292650fae01dc52596c10f261e541f0807f001a05941e080c3013a2e6c1cc409d9772041409f8355249e17ac04b808d126d01de3e6930a802b1e4c1f140038c3a187c03f898d0ec656ec006860f00ee05f400a800280ef01fc30e861f131a003436c896c80d305ac523405d904621e4aea86eb276900960b28024809f16dc2e386371511003e30e806500ba))) (q (q (ReplayFast.packedGroup 6 0x51a40ed8193038e01a403b80ab2bf6008c06981070d7a1e4c32281e6805b00342b9846b00c200b4026928316c216e4a1c80690045013600692e9011900b6026806900590136030806b0ae60034aef846b2d6e019c5b0822d0f9a0bdc02681472ab22662026c00d08f500b62b983b508f6018403583b50ae6577c23596b700ce4ba45b483b50086143c20e802d05ee295c1ee80c504a100b6aac801d0e825b745d281e30c4600b402691e5096d019e0a092830b52052435e81c305b611f40c68067060101ae00f96ba80c3157c3998061037200343bd4061803e006c04084d909a61ccc2af81ff00d6219caef87b10f9a0bdc063809904520184036808b131d026643387cd05ee0704399855f018e4ba404084d900d201840368099131e08545dc818b00ea05fc22081888133219c3e682f703821ccc2af80c70102136426d806100da263c5dc85eb02ce02bc0c2408b977210a417b8379008600a41cd814903b6063409582db1312006c06c800b01ea0cac10680ef1842146c60c40818e66157ca43854105ee08443e69265076a219a036c0610abe01b40408a8b076a1dea040c7330abe02042a180c7116a1f34433408180c201b4021855f0102546c32180b5258a008c4ed83b3076a034c0c691cd031101b62af80810e6601349a194392a5655142db961d0ef61f344ed80c70a8202d426d821e80c3157c27b4035803607a2018cb11240e57b4784910b052a423c02a801f05fe007600e8a8301d9007600e96e52032001489291092cc23eaa00ed11d00c23c1c7d58031003a4234a8487fb1126026200ec01b006a443c7d590ed22121b6c80c801d0e063eac0308f070842054c884851121b201b401880c1052213e42c782c52242147c1bf85e309ca073488d8a3502b60a5480c403580c200d478340618036025c00591091f56108c2128153110e1a3444481090116225403081048133221c8844035a21200d489285db00ae06ca01ac057006a4474a7081b30fe21fec2d288951126531444384fb1f5613a488d401b8036187404c84bd017d02561cd8094818b02bc09240a98dba047204fc3c301d204ca04ac0e301d1019e057806680430004212804b21be019430e801f004100067888001003e3c5a000c00115060f3a000c0a907a2000478880d70266031404f81551e160e242378987012a09ac43a82f681af0004788811b1db20316a3483d0813f027c054c0d71e31027e0548ef91e223b64aaf809f0c56095401d85d70c8e0ffc29387df01c2520c444888d045e06948fc88fb018a075cb018655103a0b9c06e866f0f6a040442a840f0d4e0b3c2f9812e81533b6477c809f0c563c4490d8527290622248fc832f2c0501be2bb806f0151047600f81a92d9d045e97e81cb1de904463c6811c807f2fb401f8172821b4a9421940ff8f7a0d12056c687015903ee0b2847081e705940d8407f821a01fa06bc00501ad03ae0b2834a814716dc05140e3803e038a05fc631029d028e2e381f88143127c101409989660432049c00502ca590a037c26f253101a6032861d00ca01bc03280692dfa024c1e28cac81270264050806500d2524c03b808904460b7c14d8093033102860348245292602240328099044605d416e82b1120e059c0f9409980d201941228db2812705941e0406980d20444547406980ca1874049808905be0a54032861d03ea024c04482df053606640ef8145041e007c0c84049892a05840a8403f892a002a014c1af081200fc05f401f9b0e003200bc49500521662006c00d0006005c32e83b50ae61994024801f001a13b430792490e820564b3d86a3004627b452486d1122e22441fd900b21be07b404b8f008093005c0068099011215cc32e809d0126183c0e584ed113604da00fc3b5003d005e0248017013a02240068099076a024c0fd81f504fe0c1a024c0991735005e04c8017173601a200bc017013226341da845d02a60284024809d014608940f590ee8147117c28584570132117452580ff082a07445b0879f022d028604c845f002e263427b4069802e02644c68a4b001a0ed404e87db00d2054c05090ef221642ac7aa81eb151a11b407f84151112028c8fd845329aa4452050c153013a005c04c898d14960ed411280ff082a028c2ba80e9078602848788a0b003e4022051c27708c501a604c898d076a178422c95e509ee54ac07d81f1014629245f8870713d9005e30f800d813200340758099050e067c0798221002d00360328099076a178403a843d084a108c0a98069037e0034b4c406980ca0ed403a842502a602642f0842307de01a419540ff81fe003431a413780ca0ed404c809d043a2b2208cc097249d02064cb8118804b0204012401b8952006a045c48d273e5a6200dc1370036022c21189e12a4d04de00d808b0331006e0b386770036057c1134041848a077201fc235026d00f601f8041007903b60de910880ff01fc076411780fe045a08ac07f0229013e03f905a801b0034027406780fe019a034c00d00d108a603f82d2844b01fc4c5421f801a0d0207fc07f01fd087603f823c83d701fc0f5421780fe0c9a0fcc00d03f1080e006831483fb01fc5b540bf80fe02fa0fdc07f1465024603f809083ef01fcae4418380fe060a0fac07f046107ce0068216804f003401341e7801a15520f1c00d0bdd076e03f84aa828b) (ReplayFast.packedGroup 6 0xec0348011009a016424a823716fa0d6400c86c910ee003c0618c52801f1b2424a8237001d01665be806d0032170c04b820700cd00ee01d8010809b0c7c5be403b807605940938bcf179a082400c403b82ca0b8a008c01116a202ac02d803b009a239c48184950f6e1a4c0898a7a809b016c5be82fd00822d3201dc7411692016c57b849501e21634006815300ba127c5a540118b1a00340348011009a01b402c848d007601aa026c01100d25be462d8495140e153c070929711c221c447188f5009a312c502823700320ebc36494df025202bc32587250162032c19a8c508023004400c404d8a9e1edc39483a703b2472424c94610ea61b1c429401180d201345ee82370a9e12541d781290e4a537c325810f0022280450180b102a6032c24f8c4c80232df411b854f092a0ebc094872529be192c3648b5d0b1a003400889bf13762f5c05880cb17a6127c21c8464809b153c11b80610d922df4020809700ce03fc1ae924f009902be03680af18a901ae24a849100d5017694082831ba2220c2a380b9115e106c234403ba85e0eb4441805d04a600ea012c61f2a520092009c43b0025029e1919180814b0c24786400f8222003a04ec1b70039024607e8407025a1b1202bc48b0b31014eb6b805300ae518a027c385023e0f62018c3210241005600a81b5014e0654108821b03464aca00ac031009e03cc0278011006201d40488014809f00440188075009e0064052818b00c500c60089529013a01941b380eb003249dc00284c724ee0064032801d03560e24100803109e102be24a8b5c80233a1404a83b106de09140dd80a7014a062c2f58a8300220cf204ac36f159100c6018845b08aa15a40a9825d0716273404086c923c9023e0b28126802b00541cb401b863a006600c84b1003203440b98019015e006c17483028117151408b40398cde00e4406890d0191020e0769296806f0b9c33793a08033023c045803717d601a400c81730016006c5f6800d0106158406b80948107022c0418be500222dfa04ad40917cd0046122836f030e4fa404b8a8f00ee524c008879702c60b72045c06917e22fb40b9800b00324a5c4738903003603945e5403781062f945f88095006e1f349f48b7e806f2fb4005801b00d2006403e80e102e64a5c47188f524e2238446882371386271c0068bf323be00dc51f801d17da05cc11b800b0036271c4e18019252e238c93888f500d2038447088d123be00dc1cd87c1021a2f2c26187270d8e4ed405886a3098a2fa495a92170f3a3d84158808a8163192407087c1105a20ac3fd884b0162471c06780db242902c694b88e7101623844558237017a540ca0794e1016100de39386c726d257549e292b7006e04c432486c326b102565f681730016006494b88e311ea2384468808317ca05940218bf30e4e02541cd83b1256e2f8c36096750aea560a04ac08317ca524c0418be506de2dfa00cc019012a010c4a54095811e0064034817300162fb43ac87e7049202e4134804901b20782047c08301a500665f6807d173a152c5f580190117020c5f2824516fe0dbc0c3408396fe002c0b982e907aa006c5f6800d01060a0c496808b07360d645e580bf012a03a466e86ed208e09f43d282d705c205ec04791c4817f0d6406f408396fe2fb42a380f5017e2fac2a5807d0a7205940418278817f151c05f800d01ea1dec360944b01de2fc45bf83d517da05cc11b800b003658fc3ac8be904d221dc15f86ed19ba411c90640f581de2dfc1ea817300162fb41cd82bf04d205e407d807d0772152c2978bea817f03bc0b9800b17da252c5ce82490eb209a405f40ef8c3e2dfa076c36911cd022e5f6800b00362f9411c866f0582022cb4340e18cd6550a06fc5750861035e06f87c101964e2406740d3aa522f92062c0c50001006e6c3801a810b0b8c9278085031103469428be4818f11840d6846a818b01c401093f5012e57b40ae40c18aba30b205fc39b057d02d60d990f08153493c051c023078501fe0028022807f152c12740278016055c24a8bd8804b002c03280271b5a2e3401280a901c6151c1cd811505062e12012c0251725009e012801f091a480c05f803f178e1b7405480e30ed21c8430a86ef034e009c0518423151d00fe005849505e204e2012c0250016007c6d6803f016a2ed424a817c807f009403e800b00ca00fc02c817d01822ebc00587b5093e01fca048487176610a453c40c18a9e577201fc0251b5a01940058bb5075a1d5401f40b58016019424680bf016a0eb49cc8883171a0eb400596f904a6017409a40b580162ca424a8180807f1d04032803f16522c9424f807f28120354ad99378807f002c02c81431776127c03f9409090e2f0421480d08037006c01f400b8036002a057c01b17dd02ae00d8b988133006c98e408d80360caa045c01b0e55020600d819680db006c62c406b80363182033c01b18c9018600d8c7080b7006c5a7404d8036312201dc01b18cd00260048069151601f401180e906de2eaa016c5ad043d002600480690059002600d80430012073c0fe821325810026545801d1622175419483131e6615d400e81c520164f3c23483ff0076016ca3f91e5040205244448ffb001216ac1988fed107e265c160827a805b15d41494023a7da008c2b984ec804715cc00695df00d6018402194e3005a)) (q (ReplayFast.packedGroup 6 0x2400a40138032001c008824280130ed41308005033600cc8e9883b11222464009800903ee00141da8019000e098425b802108b61154296804a8043001c1308a85096e066c01991d3107622e453e8021091257bc210804b0d165672010c03323a620dc47d883323f207dc085804b08a22304328831705ce1d248d0885f218500569fa800714fd004e00c8005000e00441218019076a00140098261033600649fa80111b4a474c41d88050ff2005400dc10300e500560038a808027001c1308b14801300640038261000a4fd45cf4007802a00140048015000e09840098165003600d40718dd900ca56cc532401b8026002400a83b504c2066c00c800700ca03ac0134013802a0ed400380128013001c1308015076a006414c801301d60024010401384c2066c00c8011007a048c00991d30266048441d88912d650056008807504c2001c00c801500220a9413e801b23b6067200dc01b1516231c09f8167011200b2013c009002204cc1c19084802b009c0328019002a001c00283e514c5009e00c8015076a001c0088261000a066c14c93f500420ca478f8383213900869fa83b504c200140cd801102660e0c84b4015800e524c0038019036e09840f8831b14c5001e0138007002a0084b06813f02ce0f5c1024027802201d4003801500422dd41c491db003200441308a8f00d20b743cb89ab27d218040f84021802a059401080050032004405440218042004403a40218042059400a40218022098401082a5004b09f4003402180320d9403f83c2802b0054002802f0029007e0088198802b098400c8069091d00460138011004200149fa80148023009c00c80710042004409f8005003e13ac06293f5063643c401284250bc600ac063808701ed004600c8027002200840388005018900869fa8029031e009c00c8071004216740534029804e00649fa8012804f00a40c793f5004e006403880c5061200c400f9145084a012c345800a80634fd48674029804e00a400284c1003100a601393f50051009e0348026805f017c3598025265d009e00c8071004e4fd4017910b0646063c062402f804e4fd409f801f003a13a402f955709d655dc1bc9487220e428c0178f4b03de025c49780d4805f1764b05928f16b1009e1308019003e00742ec838b23a620ec448802f000a4fd4013402f8716100c4e64029803201c415a8020804f0064038802106423e8a00ac01900e2008418d83092269004e130837c80230c6c0184007800e003c0db800b00224fb4021800d00fa004c5c2814f171a12540d0849f170e020c01c81d300b9004e30f8011000e002c056809700864fb4014800f0cde06dc00c80230db20054002943b151e0a940f38273004e1a4c009808c804f19bc482890f10aa2214492816f02d60d841ed40158032008c0028ac88023001c00a83470021005e24a80170b3100460038015012e002c007807d0306027c07483c3004e00bc4eb816f13a600446c38c10805f003c003800b0cde06dca17887b10aa00bc006809d0c9600ec4928055016900ee7f990f0805f19bc2c686a9124a393403d8302804f001c1e180e9002a025c00381b7001e002c3378177182e1f0cb1d887b10aa1aa4492401791d200da00ac00b001e2e140a782351726006412b94b10392361c5c64007801e4f6c003806500162e344c88995029e08dca9480151726004419f807d0a8e255c0478ef301ce03340424015829e037411b800b03ca01dc0218b8306b20d9c03e8019034a2e0401f82ef1716022c19b8b88800f5b84003401185ce153c00883a7004d004624a87c105ce03741e5854f2856009c05980cf11c2069405e80bb01220e42003d52900164f6c0038011186a023c03e801506de09140b8822f186600345648187029a00641a48bfe8023001c1bc804106de01a40078011002e0c7c03e854f004e05ac28d813a804f19bc06e897b0166578c94b8649005e238442a82cf059a01542d1966900f1005e1bc800f00d2009c06e8237092a16640248057002e2a54470862b0b4600bc42a885119160b3a013c09706de493c04d8217003100460208c27187613cc0bb4007801e19bc020806927b60f2c00887c1000e302461389f7187627ec0bb86e70a36037411b849505fa012402b801711c20aa401783f100a60e040b68406800f003c9ed80110f8219bc02080690796001c6008169180e146c17e8237092a1b9c4708a9507e21d1c1274007801e0dbc003831f00f9001e08c87c10cde01041b782330a9e0e9c0d28ac9029a075c1c8881d092a0204003840e8023025c9278c3504320062007c00f27b6009a007c00f17a2016c0084027801e2f42008c04d17b1003e6c38027001e31b4008803a801f003c00c8bd906c2002c0ab878305d2125428d8113001a002c0138157104e220c47482e900760184045805908ee2d2a02cc00b02ae0ba424a87c307524fac02c40618016055c1748b4d18ba0ea402e400f804e09040078043007631ba007c241004e003c5ec402780c2006403380e3003e2f7c1d5802680cf0e6c030801f004f163400583d5036e055c013805d02a6127c5e940619b5a2f6202dc61f16f9004600881d518b6055c030849527da00345be8097003201bc5a883a926f2152c02e8c690142318a02cc05d18bd0136008803b801e2f7a008c7cd27d22df2007c15717ba) (q (ReplayFast.packedGroup 4 0x1ec41cd836f048a01a42a7942b072223a4105803711e201c454780030022061a00bc095000d004e005800727d21ec41b7806901364d8400d80172bda0c34009819927b24352004c00727d21f341b7952900d2006461a8c330d92007c5fc835d03e20024877401f8232001a00dc06926c2002488f4015a1de50ec0f84009808e09c2003c007240e001c032801904ae07c45c2800501260ce40518a64800f01a400480972dfa001414c9249000d002600c8069012e0024b7e81f1054a00943004009812e135a003c009163a2064003400180024c9a007cb03001d004e43a800e80230ac400740098002402a003c0011fd9000e16e800e80030004032800900324fd400f40018032002400093f500060c3c3084003800e44d418d91288003002400c80130006005400d81f727ea006400d80070022009c01080a50001009e003916306124512010c019003e00cc2ec91d3106647ec0108309216218ac028804b08b611448b09159261a1494274915c804300cc2ec91d310761fe400394e1016e44ec210804a8037008418493f500223694003801f1e1a45147ac96ad003620ea010c01104c2052a00dc8050ff2006c7ac401f800e433c18490de802b002400f40138032001c13093f5009d002600c800704c200240028a4080130ed400c80050026) (ReplayFast.packedGroup 3 0xd870002053c00380012a5205ac03493e906de1f340bb80190d92007c10b8015002d000600c8009000a008c003800b0022059403e80690012000c9a18005029a003c24a800d003a54a400c8b9300162c443e080010d9203e40604011801200140018009003200440118b9280235b94003874106ce54a403480990631003e0018b8c8013001c0058003048a54a40348019292601dc93280750f2a1e5c03895ed00c6059402281f100fa0f045c68b931596153c437813d0166003a001c0072a5200649f487cd0012004c0018c3b0a36010461340038016001c74293e90f9a002400b8165078201f40a684950f2e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32036 : (runProg 6 (evenMask 217) (s32036,get4 s32036 0) p32036).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1.H2 := by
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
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
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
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
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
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
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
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
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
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
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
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
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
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
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3910 := (m.poolC true [21] [16, 32] 0 1 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3918 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4181 := (m.poolC true [13, 59] [16] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4253 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4257 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4269 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4305 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4309 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4311 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4321 := (m.poolC true [22, 28] [16] 0 0 (by decide))
  have Z4323 := (m.poolC true [22, 28] [32] 0 0 (by decide))
  have Z4325 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4327 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4505 := (m.poolC true [28, 59] [16] 0 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [28, 59] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4721 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5902 := (m.poolC false [24] [30, 46] 0 1 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6121 := (m.poolC false [9, 27] [30] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6315 := (m.poolC false [20, 34] [46] 0 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6497 := (m.poolC false [29, 34] [30] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 40] [30] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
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
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [20, 27, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [23, 24, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  intro h20 h22 h76 h86 h88 h90 h100 h102 h106 h116
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u98 := (R u106 (R u102 (R u100 Z1749 100) 102) 106)
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u108 := (R u106 (R u100 (R u76 Z2283 76) 100) 106)
  have u49 := Z2507
  have u113 := Z2508
  have u52 := (R u116 Z2647 116)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s32036 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3375,Z7196,(R u1 Z3 1)⟩,⟨Z723,Z4321,Z723,Z723⟩,⟨(R (R Z1736 u36 36) u42 42),(R (R Z5357 u22 22) u86 86),(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨(R u113 Z2633 113),(R Z6359 u88 88),(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u100 Z174 100),Z3617,(R Z7307 u88 88),(R u100 Z174 100)⟩,⟨Z950,Z4676,Z950,Z950⟩,⟨Z2016,(R Z5562 u90 90),Z2016,Z2016⟩,⟨(R u127 Z2850 127),(R Z6555 u98 98),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z363,Z3817,(R (R Z7524 u88 88) u98 98),Z363⟩,⟨(R Z1285 u90 90),Z4851,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2197,Z6028,Z2197,Z2197⟩,⟨Z3068,(R (R Z6796 u88 88) u98 98),Z3068,Z3068⟩⟩,⟨⟨(R u79 Z556 79),Z4168,(R Z7696 u98 98),(R u79 Z556 79)⟩,⟨Z1467,(R (R (R Z5195 u20 20) u22 22) u86 86),Z1467,Z1467⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6190,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3234 63),(R Z7043 u98 98),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3454,(R Z7217 u98 98),(R u65 Z28 65)⟩,⟨(R u79 Z750 79),(R Z4420 u90 90),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u116 (R u100 Z1850 100) 116),(R (R Z5395 u22 22) u86 86),(R u116 (R u100 Z1850 100) 116),(R u116 (R u100 Z1850 100) 116)⟩,⟨(R u116 Z2695 116),Z6406,(R u116 Z2695 116),(R u116 Z2695 116)⟩⟩,⟨⟨(R u1 Z201 1),Z3663,(R Z7400 u88 88),(R u1 Z201 1)⟩,⟨(R u116 Z1012 116),Z4723,(R u116 Z1012 116),(R u116 Z1012 116)⟩,⟨(R u102 Z2058 102),Z5704,(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨(R Z2909 u88 88),Z6603,(R Z2909 u88 88),(R Z2909 u88 88)⟩⟩,⟨⟨(R Z400 u88 88),Z3863,(R Z7562 u88 88),(R Z400 u88 88)⟩,⟨Z1302,(R (R (R Z5057 u20 20) u22 22) u86 86),Z1302,Z1302⟩,⟨(R (R (R Z2268 u12 12) u36 36) u42 42),Z6067,(R (R (R Z2268 u12 12) u36 36) u42 42),(R (R (R Z2268 u12 12) u36 36) u42 42)⟩,⟨(R Z3120 u108 108),(R Z6864 u108 108),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u15 Z619 15),(R Z4206 u20 20),(R Z7747 u98 98),(R u15 Z619 15)⟩,⟨Z1504,(R (R Z5229 u20 20) u90 90),Z1504,Z1504⟩,⟨Z2504,Z6219,Z2504,Z2504⟩,⟨(R u127 Z3255 127),(R Z7084 u88 88),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3500,Z7240,(R u1 Z45 1)⟩,⟨(R u79 Z788 79),Z4492,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u102 Z1906 102),(R Z5420 u90 90),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u113 Z2744 113),(R Z6456 u98 98),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z3703,(R Z7447 u98 98),(R (R Z270 u22 22) u38 38)⟩,⟨Z1129,(R Z4776 u20 20),Z1129,Z1129⟩,⟨(R u100 Z2075 100),Z5853,(R u100 Z2075 100),(R u100 Z2075 100)⟩,⟨Z2965,Z6672,Z2965,Z2965⟩⟩,⟨⟨(R u65 Z441 65),(R Z3918 u90 90),(R (R Z7592 u98 98) u108 108),(R u65 Z441 65)⟩,⟨Z1369,(R (R Z5085 u22 22) u86 86),Z1369,Z1369⟩,⟨Z2344,Z6112,Z2344,Z2344⟩,⟨Z3177,(R Z6912 u108 108),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4256 u22 22) u86 86),(R Z7833 u108 108),(R u79 Z660 79)⟩,⟨(R (R Z1551 u86 86) u90 90),(R Z5303 u20 20),(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,⟨(R u113 Z2531 113),Z6252,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3272 63),Z7109,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3559,Z7263,(R u65 Z117 65)⟩,⟨Z864,Z4540,Z864,Z864⟩,⟨(R u102 (R Z1971 u98 98) 102),Z5485,(R u102 (R Z1971 u98 98) 102),(R u102 (R Z1971 u98 98) 102)⟩,⟨(R u102 Z2791 102),Z6512,(R u102 Z2791 102),(R u102 Z2791 102)⟩⟩,⟨⟨(R u15 Z314 15),Z3758,(R Z7503 u88 88),(R u15 Z314 15)⟩,⟨Z1181,(R (R Z4797 u22 22) u86 86),Z1181,Z1181⟩,⟨Z2125,(R Z5974 u88 88),Z2125,Z2125⟩,⟨(R u106 Z3008 106),Z6731,(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R u106 Z492 106),Z4028,(R Z7648 u98 98),(R u106 Z492 106)⟩,⟨Z1407,Z5133,Z1407,Z1407⟩,⟨(R u106 Z2381 106),Z6155,(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨Z3212,Z6975,Z3212,Z3212⟩⟩,⟨⟨Z705,(R (R Z4292 u22 22) u86 86),Z705,Z705⟩,⟨(R Z1653 u88 88),(R (R (R Z5327 u22 22) u86 86) u90 90),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u116 (R u113 Z2568 113) 116),Z6304,(R u116 (R u113 Z2568 113) 116),(R u116 (R u113 Z2568 113) 116)⟩,⟨Z3320,Z7137,Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3392,(R Z7204 u88 88),(R u1 Z8 1)⟩,⟨(R u15 Z731 15),Z4328,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1783,(R (R Z5362 u22 22) u86 86),Z1783,Z1783⟩,⟨(R u116 Z2678 116),(R Z6366 u88 88),(R u116 Z2678 116),(R u116 Z2678 116)⟩⟩,⟨⟨(R u76 Z178 76),Z3632,(R Z7311 u88 88),(R u76 Z178 76)⟩,⟨Z964,Z4688,Z964,Z964⟩,⟨Z2028,Z5605,Z2028,Z2028⟩,⟨Z2863,(R Z6564 u98 98),Z2863,Z2863⟩⟩,⟨⟨Z370,Z3829,(R (R Z7529 u88 88) u98 98),Z370⟩,⟨Z1290,Z4857,Z1290,Z1290⟩,⟨Z2212,Z6035,Z2212,Z2212⟩,⟨(R Z3092 u52 52),(R Z6805 u88 88),(R Z3092 u52 52),(R Z3092 u52 52)⟩⟩,⟨⟨(R u76 Z599 76),Z4181,Z7706,(R u76 Z599 76)⟩,⟨Z1478,(R (R (R Z5202 u20 20) u22 22) u86 86),Z1478,Z1478⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6196 u98 98),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3239 63),(R Z7048 u108 108),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3462,(R Z7222 u108 108),(R u65 Z32 65)⟩,⟨(R u79 Z754 79),Z4446,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1871,(R (R Z5408 u22 22) u86 86),Z1871,Z1871⟩,⟨(R u49 Z2706 49),(R Z6412 u98 98),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3670,(R (R Z7406 u88 88) u108 108),(R u65 Z226 65)⟩,⟨Z1037,(R Z4751 u20 20),Z1037,Z1037⟩,⟨(R u100 Z2062 100),Z5738,(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨(R u49 Z2929 49),Z6623,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R Z405 u88 88),Z3873,(R Z7568 u98 98),(R Z405 u88 88)⟩,⟨Z1306,(R Z5069 u20 20),Z1306,Z1306⟩,⟨Z2304,Z6080,Z2304,Z2304⟩,⟨(R u63 Z3128 63),Z6890,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z630 15),(R Z4230 u20 20),(R Z7753 u98 98),(R u15 Z630 15)⟩,⟨Z1512,(R Z5236 u20 20),Z1512,Z1512⟩,⟨(R u49 Z2511 49),Z6228,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3259 127),(R Z7091 u88 88),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3517,Z7246,(R u65 Z66 65)⟩,⟨(R u79 Z792 79),Z4502,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1913,Z5440,Z1913,Z1913⟩,⟨Z2755,Z6472,Z2755,Z2755⟩⟩,⟨⟨Z275,Z3722,(R Z7482 u108 108),Z275⟩,⟨Z1141,(R Z4781 u20 20),Z1141,Z1141⟩,⟨(R Z2104 u42 42),Z5869,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨Z2978,(R Z6687 u108 108),Z2978,Z2978⟩⟩,⟨⟨(R u65 Z452 65),(R Z3984 u20 20),Z7604,(R u65 Z452 65)⟩,⟨Z1376,Z5091,Z1376,Z1376⟩,⟨Z2351,Z6121,Z2351,Z2351⟩,⟨Z3194,(R Z6948 u88 88),Z3194,Z3194⟩⟩,⟨⟨Z680,(R (R (R Z4260 u22 22) u86 86) u90 90),Z680,Z680⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5310 u20 20),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2535 113),Z6264,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3292 127),Z7116,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3575,Z7272,(R u65 Z128 65)⟩,⟨(R Z889 u22 22),Z4628,(R Z889 u22 22),(R Z889 u22 22)⟩,⟨(R u102 (R Z1975 u98 98) 102),Z5501,(R u102 (R Z1975 u98 98) 102),(R u102 (R Z1975 u98 98) 102)⟩,⟨Z2806,Z6532,Z2806,Z2806⟩⟩,⟨⟨(R u79 Z331 79),Z3762,(R (R Z7507 u88 88) u108 108),(R u79 Z331 79)⟩,⟨Z1202,Z4807,Z1202,Z1202⟩,⟨(R u106 Z2172 106),(R Z5990 u98 98),(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u63 Z3025 63),Z6747,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u106 Z503 106),Z4038,(R Z7655 u108 108),(R u106 Z503 106)⟩,⟨Z1427,Z5146,Z1427,Z1427⟩,⟨(R u106 (R u102 Z2385 102) 106),Z6168,(R u106 (R u102 Z2385 102) 106),(R u106 (R u102 Z2385 102) 106)⟩,⟨Z3219,Z6986,Z3219,Z3219⟩⟩,⟨⟨Z711,(R (R Z4300 u22 22) u86 86),Z711,Z711⟩,⟨(R Z1657 u88 88),(R (R (R Z5334 u22 22) u86 86) u90 90),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u113 Z2574 113),Z6315,(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3326,Z7157,Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3403,(R Z7208 u88 88),(R u65 Z20 65)⟩,⟨(R u79 Z742 79),Z4360,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1788 u36 36),(R (R Z5369 u22 22) u86 86),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u116 Z2684 116),(R (R Z6384 u88 88) u108 108),(R u116 Z2684 116),(R u116 Z2684 116)⟩⟩,⟨⟨(R u76 Z184 76),Z3639,Z7320,(R u76 Z184 76)⟩,⟨Z969,Z4700,Z969,Z969⟩,⟨Z2039,Z5650,Z2039,Z2039⟩,⟨Z2883,Z6571,Z2883,Z2883⟩⟩,⟨⟨Z376,Z3842,(R Z7538 u88 88),Z376⟩,⟨Z1294,Z4891,Z1294,Z1294⟩,⟨(R Z2236 u108 108),Z6050,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R Z3096 u52 52),(R Z6819 u98 98),(R Z3096 u52 52),(R Z3096 u52 52)⟩⟩,⟨⟨(R u76 Z608 76),(R (R (R Z4189 u20 20) u22 22) u86 86),Z7722,(R u76 Z608 76)⟩,⟨Z1494,(R (R (R Z5206 u20 20) u22 22) u86 86),Z1494,Z1494⟩,⟨Z2471,Z6203,Z2471,Z2471⟩,⟨(R u63 Z3247 63),Z7057,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3467,Z7229,(R u1 Z37 1)⟩,⟨(R u15 Z761 15),Z4456,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z1893 u38 38),(R (R Z5412 u22 22) u86 86),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u49 Z2719 49),Z6424,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3688,(R Z7424 u98 98),(R u65 Z237 65)⟩,⟨Z1063,Z4764,Z1063,Z1063⟩,⟨(R u102 (R u100 Z2067 100) 102),Z5750,(R u102 (R u100 Z2067 100) 102),(R u102 (R u100 Z2067 100) 102)⟩,⟨(R u113 Z2946 113),(R Z6636 u108 108),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u1 Z415 1),Z3879,(R Z7573 u108 108),(R u1 Z415 1)⟩,⟨Z1341,(R (R (R Z5074 u22 22) u86 86) u90 90),Z1341,Z1341⟩,⟨Z2317,Z6095,Z2317,Z2317⟩,⟨(R u127 Z3152 127),Z6900,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4242 u20 20),(R (R Z7762 u98 98) u108 108),(R u79 Z645 79)⟩,⟨Z1529,(R Z5262 u20 20),Z1529,Z1529⟩,⟨(R u49 Z2520 49),Z6234,(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨Z3264,Z7096,Z3264,Z3264⟩⟩⟩,⟨⟨⟨Z88,Z3524,(R Z7251 u98 98),Z88⟩,⟨(R u49 (R u1 Z821 1) 49),Z4508,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u102 Z1954 102),Z5456,(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R (R Z2776 u22 22) u38 38),Z6488,(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩⟩,⟨⟨(R u102 Z286 102),Z3733,(R Z7493 u88 88),(R u102 Z286 102)⟩,⟨Z1167,(R (R (R Z4785 u22 22) u86 86) u90 90),Z1167,Z1167⟩,⟨Z2109,(R Z5914 u98 98),Z2109,Z2109⟩,⟨(R Z2990 u42 42),Z6710,(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨Z476,(R Z3996 u90 90),(R Z7633 u98 98),Z476⟩,⟨Z1389,Z5100,Z1389,Z1389⟩,⟨(R (R Z2369 u38 38) u42 42),(R Z6131 u98 98),(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨Z3198,(R Z6955 u88 88),Z3198,Z3198⟩⟩,⟨⟨Z690,(R (R Z4268 u22 22) u86 86),Z690,Z690⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5316 u22 22) u86 86),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2540 113),Z6280,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u127 Z3296 127),Z7121,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨Z141,Z3589,(R Z7278 u108 108),Z141⟩,⟨(R (R Z915 u86 86) u90 90),Z4636,(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨Z1980,Z5506,Z1980,Z1980⟩,⟨(R u63 Z2826 63),(R Z6540 u98 98),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u79 Z341 79),Z3769,(R (R Z7512 u88 88) u98 98),(R u79 Z341 79)⟩,⟨Z1241,(R Z4815 u90 90),Z1241,Z1241⟩,⟨(R (R u106 Z2185 106) u108 108),Z5999,(R (R u106 Z2185 106) u108 108),(R (R u106 Z2185 106) u108 108)⟩,⟨(R u127 Z3049 127),(R Z6754 u98 98),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u15 Z531 15),Z4048,(R Z7668 u108 108),(R u15 Z531 15)⟩,⟨Z1438,Z5170,Z1438,Z1438⟩,⟨(R u102 Z2389 102),Z6176,(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨Z3223,(R Z7000 u98 98),Z3223,Z3223⟩⟩,⟨⟨Z715,(R (R Z4306 u22 22) u86 86),Z715,Z715⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R (R Z5338 u22 22) u86 86) u90 90),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2608 49),Z6334,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3351,Z7177,Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3418,(R Z7213 u88 88),(R u65 Z24 65)⟩,⟨(R u79 Z746 79),(R Z4400 u90 90),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u100 Z1798 100),(R (R Z5391 u22 22) u86 86),(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u116 (R u100 Z2690 100) 116),(R Z6398 u88 88),(R u116 (R u100 Z2690 100) 116),(R u116 (R u100 Z2690 100) 116)⟩⟩,⟨⟨Z194,Z3645,Z7352,Z194⟩,⟨(R u116 Z1005 116),Z4712,(R u116 Z1005 116),(R u116 Z1005 116)⟩,⟨(R (R Z2052 u36 36) u38 38),Z5685,(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨(R u116 Z2891 116),Z6588,(R u116 Z2891 116),(R u116 Z2891 116)⟩⟩,⟨⟨Z380,Z3854,(R Z7551 u88 88),Z380⟩,⟨Z1298,Z4899,Z1298,Z1298⟩,⟨Z2241,Z6058,Z2241,Z2241⟩,⟨(R u116 Z3108 116),Z6828,(R u116 Z3108 116),(R u116 Z3108 116)⟩⟩,⟨⟨(R (R u76 Z615 76) u108 108),(R Z4196 u20 20),(R Z7740 u98 98),(R (R u76 Z615 76) u108 108)⟩,⟨Z1499,(R Z5211 u20 20),Z1499,Z1499⟩,⟨Z2479,Z6210,Z2479,Z2479⟩,⟨(R u127 Z3251 127),Z7076,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3493,Z7236,(R u1 Z41 1)⟩,⟨(R u15 Z768 15),Z4468,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u102 Z1899 102),(R (R Z5416 u22 22) u86 86),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u113 Z2733 113),Z6444,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨Z247,Z3694,Z7443,Z247⟩,⟨(R Z1071 u86 86),(R Z4769 u20 20),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u102 Z2071 102),Z5833,(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨(R u113 Z2955 113),(R Z6655 u108 108),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z429,Z3885,Z7587,Z429⟩,⟨Z1356,(R (R Z5080 u22 22) u86 86),Z1356,Z1356⟩,⟨Z2330,Z6103,Z2330,Z2330⟩,⟨(R u127 Z3163 127),(R Z6907 u98 98),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4252 u20 20),Z7786,(R u79 Z656 79)⟩,⟨(R (R Z1547 u86 86) u90 90),(R Z5266 u20 20),(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩,⟨(R u113 Z2527 113),Z6244,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3268 63),Z7101,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3543,Z7257,(R u1 Z104 1)⟩,⟨(R u113 (R u65 Z847 65) 113),Z4530,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u102 Z1964 102),Z5461,(R u102 Z1964 102),(R u102 Z1964 102)⟩,⟨Z2781,(R Z6496 u98 98),Z2781,Z2781⟩⟩,⟨⟨Z300,Z3745,(R Z7499 u88 88),Z300⟩,⟨(R Z1176 u88 88),(R (R Z4791 u22 22) u86 86),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u106 Z2115 106),Z5963,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u106 Z2997 106),Z6719,(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R Z484 u42 42),Z4006,(R Z7644 u98 98),(R Z484 u42 42)⟩,⟨Z1394,(R Z5104 u90 90),Z1394,Z1394⟩,⟨(R u102 Z2376 102),Z6143,(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨Z3203,(R Z6961 u98 98),Z3203,Z3203⟩⟩,⟨⟨Z695,(R (R Z4272 u22 22) u86 86),Z695,Z695⟩,⟨Z1630,(R (R Z5323 u22 22) u86 86),Z1630,Z1630⟩,⟨(R u49 Z2548 49),Z6291,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u127 Z3300 127),(R Z7130 u98 98),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨(R (R (R Z165 u12 12) u20 20) u36 36),Z3613,(R Z7285 u108 108),(R (R (R Z165 u12 12) u20 20) u36 36)⟩,⟨(R Z941 u20 20),Z4644,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z2001,(R Z5531 u90 90),Z2001,Z2001⟩,⟨(R u127 Z2841 127),(R Z6546 u98 98),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z349,Z3811,(R Z7520 u88 88),Z349⟩,⟨Z1274,Z4832,Z1274,Z1274⟩,⟨Z2189,Z6015,Z2189,Z2189⟩,⟨(R u127 Z3057 127),Z6781,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R Z4136 u90 90),(R Z7681 u108 108),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1447,Z5187,Z1447,Z1447⟩,⟨(R u102 Z2394 102),Z6182,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨Z3227,(R Z7039 u88 88),Z3227,Z3227⟩⟩,⟨⟨Z719,(R (R Z4310 u22 22) u86 86),Z719,Z719⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5348 u22 22) u86 86),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u116 (R u113 Z2622 113) 116),(R Z6352 u88 88),(R u116 (R u113 Z2622 113) 116),(R u116 (R u113 Z2622 113) 116)⟩,⟨Z3357,Z7187,Z3357,Z3357⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3376,(R Z7197 u108 108),(R u1 Z4 1)⟩,⟨(R u15 Z726 15),Z4323,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R (R Z1737 u38 38) u42 42),(R (R Z5359 u22 22) u86 86),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R u113 Z2634 113),(R (R Z6362 u88 88) u98 98),(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u76 Z175 76),Z3618,(R Z7308 u88 88),(R u76 Z175 76)⟩,⟨Z951,Z4678,Z951,Z951⟩,⟨Z2024,(R Z5563 u90 90),Z2024,Z2024⟩,⟨(R u127 Z2852 127),(R Z6556 u98 98),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z365,Z3823,(R (R Z7525 u88 88) u98 98),Z365⟩,⟨(R Z1286 u90 90),Z4853,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2198,Z6030,Z2198,Z2198⟩,⟨Z3071,(R Z6799 u88 88),Z3071,Z3071⟩⟩,⟨⟨(R u79 Z557 79),Z4172,Z7697,(R u79 Z557 79)⟩,⟨Z1469,(R (R (R Z5196 u20 20) u22 22) u86 86),Z1469,Z1469⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6192,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3235 63),Z7044,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3456,Z7218,(R u65 Z29 65)⟩,⟨(R u79 Z751 79),Z4422,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u116 (R u100 Z1854 100) 116),(R (R Z5405 u22 22) u86 86),(R u116 (R u100 Z1854 100) 116),(R u116 (R u100 Z1854 100) 116)⟩,⟨Z2700,Z6408,Z2700,Z2700⟩⟩,⟨⟨(R u1 Z213 1),Z3665,(R (R Z7401 u88 88) u98 98),(R u1 Z213 1)⟩,⟨(R u116 Z1016 116),Z4724,(R u116 Z1016 116),(R u116 Z1016 116)⟩,⟨(R u102 Z2059 102),Z5705,(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨Z2912,Z6608,Z2912,Z2912⟩⟩,⟨⟨(R Z402 u88 88),Z3864,(R Z7563 u88 88),(R Z402 u88 88)⟩,⟨Z1303,(R (R Z5059 u20 20) u90 90),Z1303,Z1303⟩,⟨Z2295,Z6071,Z2295,Z2295⟩,⟨Z3124,Z6884,Z3124,Z3124⟩⟩,⟨⟨(R u15 Z620 15),(R Z4210 u20 20),(R Z7748 u98 98),(R u15 Z620 15)⟩,⟨Z1506,(R (R Z5231 u20 20) u90 90),Z1506,Z1506⟩,⟨(R Z2505 u108 108),Z6220,(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨(R u127 Z3256 127),(R (R Z7085 u88 88) u98 98),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3503,Z7241,(R u65 Z62 65)⟩,⟨(R u79 (R u76 Z789 76) 79),Z4494,(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨(R u102 Z1907 102),(R Z5428 u90 90),(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨(R u113 Z2745 113),Z6460,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z3706,(R Z7452 u98 98),(R (R Z271 u22 22) u38 38)⟩,⟨Z1130,(R Z4778 u20 20),Z1130,Z1130⟩,⟨Z2083,Z5855,Z2083,Z2083⟩,⟨Z2966,(R Z6675 u108 108),Z2966,Z2966⟩⟩,⟨⟨(R u65 Z446 65),Z3978,(R Z7593 u98 98),(R u65 Z446 65)⟩,⟨Z1370,(R (R Z5086 u22 22) u86 86),Z1370,Z1370⟩,⟨Z2345,(R Z6114 u88 88),Z2345,Z2345⟩,⟨Z3182,Z6916,Z3182,Z3182⟩⟩,⟨⟨Z669,(R (R (R Z4257 u22 22) u86 86) u90 90),Z669,Z669⟩,⟨(R (R Z1552 u86 86) u90 90),(R Z5306 u20 20),(R (R Z1552 u86 86) u90 90),(R (R Z1552 u86 86) u90 90)⟩,⟨(R u113 Z2532 113),(R Z6254 u98 98),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 Z3273 63),Z7110,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3560,Z7264,(R u65 Z118 65)⟩,⟨(R (R Z885 u20 20) u22 22),Z4542,(R (R Z885 u20 20) u22 22),(R (R Z885 u20 20) u22 22)⟩,⟨(R u102 (R Z1972 u98 98) 102),Z5486,(R u102 (R Z1972 u98 98) 102),(R u102 (R Z1972 u98 98) 102)⟩,⟨(R u102 Z2793 102),(R Z6516 u108 108),(R u102 Z2793 102),(R u102 Z2793 102)⟩⟩,⟨⟨(R u15 Z317 15),Z3759,(R Z7504 u88 88),(R u15 Z317 15)⟩,⟨Z1190,(R (R Z4798 u22 22) u86 86),Z1190,Z1190⟩,⟨Z2135,(R Z5976 u88 88),Z2135,Z2135⟩,⟨(R Z3013 u90 90),Z6736,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u76 Z496 76),Z4032,(R Z7650 u98 98),(R u76 Z496 76)⟩,⟨(R (R Z1418 u12 12) u20 20),Z5136,(R (R Z1418 u12 12) u20 20),(R (R Z1418 u12 12) u20 20)⟩,⟨(R u102 Z2382 102),Z6163,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨Z3214,Z6976,Z3214,Z3214⟩⟩,⟨⟨Z706,(R (R Z4294 u22 22) u86 86),Z706,Z706⟩,⟨(R Z1654 u88 88),(R (R (R Z5328 u22 22) u86 86) u90 90),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u116 (R u113 Z2569 113) 116),(R Z6310 u98 98),(R u116 (R u113 Z2569 113) 116),(R u116 (R u113 Z2569 113) 116)⟩,⟨Z3323,Z7144,Z3323,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3395,(R (R Z7205 u88 88) u98 98),(R u1 Z12 1)⟩,⟨(R u15 Z732 15),Z4340,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1784,(R (R Z5365 u22 22) u86 86),Z1784,Z1784⟩,⟨(R u116 (R u100 Z2679 100) 116),(R Z6370 u88 88),(R u116 (R u100 Z2679 100) 116),(R u116 (R u100 Z2679 100) 116)⟩⟩,⟨⟨(R u76 Z181 76),Z3633,(R Z7313 u88 88),(R u76 Z181 76)⟩,⟨Z965,Z4692,Z965,Z965⟩,⟨Z2029,Z5607,Z2029,Z2029⟩,⟨Z2875,(R Z6566 u98 98),Z2875,Z2875⟩⟩,⟨⟨Z372,Z3830,(R (R Z7530 u88 88) u98 98),Z372⟩,⟨Z1291,Z4881,Z1291,Z1291⟩,⟨Z2214,Z6036,Z2214,Z2214⟩,⟨(R Z3093 u52 52),Z6806,(R Z3093 u52 52),(R Z3093 u52 52)⟩⟩,⟨⟨(R u76 Z602 76),Z4183,Z7712,(R u76 Z602 76)⟩,⟨Z1479,(R (R (R Z5203 u20 20) u22 22) u86 86),Z1479,Z1479⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6199,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3240 63),Z7051,(R u63 Z3240 63),(R u63 Z3240 63)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3463,Z7226,(R u65 Z34 65)⟩,⟨(R u79 Z755 79),Z4448,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1885,(R (R Z5409 u22 22) u86 86),Z1885,Z1885⟩,⟨(R u49 Z2707 49),Z6416,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3680,(R Z7410 u88 88),(R u65 Z227 65)⟩,⟨(R Z1046 u22 22),(R (R Z4752 u22 22) u86 86),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u100 Z2063 100),Z5740,(R u100 Z2063 100),(R u100 Z2063 100)⟩,⟨(R u49 Z2932 49),Z6628,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z406,Z3874,Z7569,Z406⟩,⟨Z1307,(R Z5071 u20 20),Z1307,Z1307⟩,⟨Z2312,(R Z6083 u108 108),Z2312,Z2312⟩,⟨(R u63 Z3138 63),(R Z6891 u98 98),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u15 Z631 15),(R Z4232 u20 20),(R (R Z7754 u98 98) u108 108),(R u15 Z631 15)⟩,⟨Z1513,(R Z5245 u20 20),Z1513,Z1513⟩,⟨(R u49 Z2514 49),Z6230,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3260 127),(R Z7093 u88 88),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3519,Z7247,(R u65 Z67 65)⟩,⟨(R u79 Z793 79),Z4505,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1923,Z5443,Z1923,Z1923⟩,⟨Z2764,(R Z6474 u108 108),Z2764,Z2764⟩⟩,⟨⟨(R u102 Z277 102),Z3725,(R Z7489 u88 88),(R u102 Z277 102)⟩,⟨Z1142,(R Z4782 u20 20),Z1142,Z1142⟩,⟨(R Z2105 u42 42),Z5870,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨Z2983,(R Z6688 u108 108),Z2983,Z2983⟩⟩,⟨⟨Z455,(R (R Z3986 u22 22) u86 86),Z7617,Z455⟩,⟨Z1381,Z5094,Z1381,Z1381⟩,⟨Z2352,Z6124,Z2352,Z2352⟩,⟨Z3195,(R (R Z6949 u88 88) u98 98),Z3195,Z3195⟩⟩,⟨⟨Z682,(R (R Z4262 u22 22) u86 86),Z682,Z682⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R (R Z5313 u22 22) u86 86) u90 90),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2536 113),Z6272,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3293 127),Z7117,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3578,(R Z7273 u108 108),(R u65 Z129 65)⟩,⟨(R (R Z912 u86 86) u90 90),Z4630,(R (R Z912 u86 86) u90 90),(R (R Z912 u86 86) u90 90)⟩,⟨(R u102 (R Z1976 u98 98) 102),Z5503,(R u102 (R Z1976 u98 98) 102),(R u102 (R Z1976 u98 98) 102)⟩,⟨(R u63 Z2811 63),(R Z6535 u98 98),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u79 Z334 79),Z3763,(R Z7508 u88 88),(R u79 Z334 79)⟩,⟨(R (R Z1203 u20 20) u22 22),Z4809,(R (R Z1203 u20 20) u22 22),(R (R Z1203 u20 20) u22 22)⟩,⟨(R u106 Z2181 106),(R Z5991 u98 98),(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u63 Z3036 63),(R Z6750 u88 88),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨Z512,Z4040,Z7659,Z512⟩,⟨(R u76 Z1428 76),Z5147,(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨(R u106 Z2386 106),Z6170,(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨Z3220,(R Z6992 u98 98),Z3220,Z3220⟩⟩,⟨⟨Z712,(R (R Z4302 u22 22) u86 86),Z712,Z712⟩,⟨Z1659,(R (R (R Z5335 u22 22) u86 86) u90 90),Z1659,Z1659⟩,⟨(R u113 Z2576 113),Z6316,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3327,Z7172,Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3412,(R Z7209 u88 88),(R u65 Z21 65)⟩,⟨(R u79 Z743 79),Z4364,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1789 u36 36),(R (R Z5370 u22 22) u86 86),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u116 (R u100 Z2685 100) 116),(R Z6387 u88 88),(R u116 (R u100 Z2685 100) 116),(R u116 (R u100 Z2685 100) 116)⟩⟩,⟨⟨(R u100 (R u76 Z185 76) 100),Z3641,Z7321,(R u100 (R u76 Z185 76) 100)⟩,⟨Z998,Z4704,Z998,Z998⟩,⟨Z2040,Z5658,Z2040,Z2040⟩,⟨(R Z2884 u52 52),Z6575,(R Z2884 u52 52),(R Z2884 u52 52)⟩⟩,⟨⟨Z377,Z3843,(R Z7539 u88 88),Z377⟩,⟨Z1295,Z4892,Z1295,Z1295⟩,⟨(R Z2237 u108 108),Z6052,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R Z3097 u52 52),Z6822,(R Z3097 u52 52),(R Z3097 u52 52)⟩⟩,⟨⟨(R u76 Z612 76),(R (R (R Z4190 u20 20) u22 22) u86 86),(R Z7733 u98 98),(R u76 Z612 76)⟩,⟨Z1495,(R (R (R Z5207 u20 20) u22 22) u86 86),Z1495,Z1495⟩,⟨Z2475,Z6204,Z2475,Z2475⟩,⟨(R u127 Z3248 127),Z7067,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3488,Z7231,(R u1 Z38 1)⟩,⟨(R u15 Z762 15),Z4460,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z1894 u38 38),(R (R Z5413 u22 22) u86 86),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u113 Z2727 113),Z6428,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3689,Z7425,(R u65 Z238 65)⟩,⟨Z1064,Z4765,Z1064,Z1064⟩,⟨(R u102 (R u100 Z2068 100) 102),Z5823,(R u102 (R u100 Z2068 100) 102),(R u102 (R u100 Z2068 100) 102)⟩,⟨(R u113 Z2947 113),Z6639,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u1 Z421 1),Z3880,Z7577,(R u1 Z421 1)⟩,⟨Z1343,(R (R Z5075 u22 22) u86 86),Z1343,Z1343⟩,⟨Z2318,Z6098,Z2318,Z2318⟩,⟨(R u127 Z3153 127),(R Z6903 u88 88),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4244 u20 20),(R Z7765 u98 98),(R u79 Z646 79)⟩,⟨Z1530,(R Z5263 u20 20),Z1530,Z1530⟩,⟨(R u49 Z2524 49),(R Z6238 u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3265 63),(R Z7097 u98 98),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3525,(R (R Z7252 u98 98) u108 108),(R u1 Z90 1)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4512,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u102 Z1958 102),Z5458,(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R (R Z2777 u22 22) u38 38),Z6492,(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩⟩,⟨⟨(R u102 Z288 102),Z3735,(R Z7494 u88 88),(R u102 Z288 102)⟩,⟨Z1168,(R (R Z4786 u22 22) u86 86),Z1168,Z1168⟩,⟨(R u106 Z2110 106),Z5955,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R Z2991 u42 42),Z6712,(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨(R (R Z481 u12 12) u42 42),Z3998,Z7636,(R (R Z481 u12 12) u42 42)⟩,⟨Z1390,Z5101,Z1390,Z1390⟩,⟨(R (R Z2370 u38 38) u42 42),(R Z6132 u98 98),(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨Z3200,(R Z6957 u88 88),Z3200,Z3200⟩⟩,⟨⟨Z691,(R (R Z4269 u22 22) u86 86),Z691,Z691⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5319 u22 22) u86 86),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2541,Z6286,Z2541,Z2541⟩,⟨(R u127 Z3297 127),Z7126,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z3591,Z7281,(R (R Z162 u12 12) u20 20)⟩,⟨Z917,Z4638,Z917,Z917⟩,⟨Z1981,(R Z5510 u90 90),Z1981,Z1981⟩,⟨(R u127 Z2834 127),(R Z6543 u98 98),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u79 Z343 79),Z3773,(R Z7515 u88 88),(R u79 Z343 79)⟩,⟨Z1259,(R Z4818 u90 90),Z1259,Z1259⟩,⟨(R (R u106 (R Z2186 u98 98) 106) u108 108),Z6007,(R (R u106 (R Z2186 u98 98) 106) u108 108),(R (R u106 (R Z2186 u98 98) 106) u108 108)⟩,⟨(R u127 Z3050 127),Z6757,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R Z4124 u20 20),Z7672,(R u79 (R u76 Z539 76) 79)⟩,⟨(R u76 Z1439 76),Z5178,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u106 (R u102 Z2391 102) 106),(R Z6178 u88 88),(R u106 (R u102 Z2391 102) 106),(R u106 (R u102 Z2391 102) 106)⟩,⟨Z3224,Z7008,Z3224,Z3224⟩⟩,⟨⟨Z716,(R (R Z4307 u22 22) u86 86),Z716,Z716⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R (R Z5339 u22 22) u86 86) u90 90),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2609 49),Z6343,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3352,Z7181,Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3420,(R Z7214 u88 88),(R u65 Z25 65)⟩,⟨(R u79 Z747 79),(R Z4404 u90 90),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u100 Z1799 100),(R (R Z5392 u22 22) u86 86),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u116 Z2691 116),(R Z6399 u88 88),(R u116 Z2691 116),(R u116 Z2691 116)⟩⟩,⟨⟨(R u1 Z195 1),Z3647,(R Z7355 u98 98),(R u1 Z195 1)⟩,⟨(R u116 Z1006 116),Z4716,(R u116 Z1006 116),(R u116 Z1006 116)⟩,⟨(R (R Z2053 u36 36) u38 38),Z5693,(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨(R u116 Z2896 116),Z6595,(R u116 Z2896 116),(R u116 Z2896 116)⟩⟩,⟨⟨Z383,Z3858,(R Z7555 u88 88),Z383⟩,⟨Z1299,Z4900,Z1299,Z1299⟩,⟨Z2248,(R Z6062 u98 98),Z2248,Z2248⟩,⟨Z3110,(R Z6829 u98 98),Z3110,Z3110⟩⟩,⟨⟨(R (R u76 Z616 76) u108 108),(R (R Z4198 u20 20) u90 90),(R Z7741 u98 98),(R (R u76 Z616 76) u108 108)⟩,⟨Z1500,(R Z5219 u20 20),Z1500,Z1500⟩,⟨(R Z2501 u108 108),Z6212,(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨(R u127 Z3252 127),Z7081,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3495,Z7237,(R u1 Z42 1)⟩,⟨(R u79 (R u76 Z785 76) 79),Z4470,(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨(R u102 Z1900 102),(R (R Z5417 u22 22) u86 86),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u113 Z2738 113),Z6448,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨Z249,Z3696,(R Z7444 u98 98),Z249⟩,⟨(R Z1072 u86 86),(R (R Z4770 u20 20) u90 90),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u102 Z2072 102),Z5834,(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨(R u113 Z2956 113),Z6667,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3886,(R Z7588 u98 98),(R u65 Z434 65)⟩,⟨Z1361,(R (R Z5082 u22 22) u86 86),Z1361,Z1361⟩,⟨Z2339,Z6104,Z2339,Z2339⟩,⟨(R u127 Z3164 127),Z6908,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4253 u22 22) u86 86),Z7807,(R u79 Z657 79)⟩,⟨(R (R Z1548 u86 86) u90 90),(R Z5288 u20 20),(R (R Z1548 u86 86) u90 90),(R (R Z1548 u86 86) u90 90)⟩,⟨(R u113 Z2528 113),Z6246,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3269 63),Z7106,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨Z113,Z3546,Z7258,Z113⟩,⟨(R u113 (R u65 Z853 65) 113),Z4534,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u102 Z1965 102),Z5462,(R u102 Z1965 102),(R u102 Z1965 102)⟩,⟨(R u102 Z2782 102),Z6497,(R u102 Z2782 102),(R u102 Z2782 102)⟩⟩,⟨⟨(R u15 Z302 15),Z3746,(R Z7500 u88 88),(R u15 Z302 15)⟩,⟨(R Z1177 u88 88),(R (R Z4793 u22 22) u86 86),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u106 Z2116 106),Z5964,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨Z3002,(R Z6721 u98 98),Z3002,Z3002⟩⟩,⟨⟨(R (R Z485 u12 12) u42 42),Z4008,(R Z7645 u98 98),(R (R Z485 u12 12) u42 42)⟩,⟨Z1395,(R Z5114 u90 90),Z1395,Z1395⟩,⟨Z2377,Z6148,Z2377,Z2377⟩,⟨Z3208,Z6970,Z3208,Z3208⟩⟩,⟨⟨Z696,(R (R Z4282 u22 22) u86 86),Z696,Z696⟩,⟨Z1631,(R (R Z5324 u22 22) u86 86),Z1631,Z1631⟩,⟨(R u49 Z2549 49),Z6292,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3316,(R Z7131 u98 98),Z3316,Z3316⟩⟩⟩,⟨⟨⟨(R (R (R Z166 u12 12) u20 20) u36 36),Z3614,Z7289,(R (R (R Z166 u12 12) u20 20) u36 36)⟩,⟨Z943,Z4646,Z943,Z943⟩,⟨Z2002,(R Z5539 u90 90),Z2002,Z2002⟩,⟨(R u127 Z2846 127),(R Z6547 u98 98),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z353,Z3813,(R Z7521 u88 88),Z353⟩,⟨Z1280,Z4835,Z1280,Z1280⟩,⟨Z2191,Z6016,Z2191,Z2191⟩,⟨(R u127 Z3061 127),(R Z6793 u88 88),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z550 79),Z4148,(R Z7688 u98 98),(R u79 Z550 79)⟩,⟨Z1452,Z5190,Z1452,Z1452⟩,⟨Z2401,Z6184,Z2401,Z2401⟩,⟨Z3228,Z7040,Z3228,Z3228⟩⟩,⟨⟨Z720,(R (R Z4311 u22 22) u86 86),Z720,Z720⟩,⟨(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R Z5349 u22 22) u86 86),(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R (R Z1733 u36 36) u38 38) u42 42)⟩,⟨(R u116 (R u113 Z2623 113) 116),(R Z6354 u88 88),(R u116 (R u113 Z2623 113) 116),(R u116 (R u113 Z2623 113) 116)⟩,⟨Z3359,(R Z7188 u88 88),Z3359,Z3359⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3378,(R Z7202 u88 88),(R u1 Z5 1)⟩,⟨(R u15 Z728 15),Z4325,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1765,(R (R Z5360 u22 22) u86 86),Z1765,Z1765⟩,⟨(R u113 Z2635 113),(R (R Z6363 u88 88) u98 98),(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u100 (R u76 Z176 76) 100),Z3619,(R Z7309 u88 88),(R u100 (R u76 Z176 76) 100)⟩,⟨Z952,Z4680,Z952,Z952⟩,⟨Z2025,(R Z5581 u90 90),Z2025,Z2025⟩,⟨Z2855,(R Z6562 u98 98),Z2855,Z2855⟩⟩,⟨⟨Z366,Z3826,(R (R (R Z7526 u88 88) u98 98) u108 108),Z366⟩,⟨Z1287,Z4855,Z1287,Z1287⟩,⟨Z2203,Z6031,Z2203,Z2203⟩,⟨Z3083,(R (R Z6801 u88 88) u108 108),Z3083,Z3083⟩⟩,⟨⟨(R u76 Z593 76),Z4176,Z7699,(R u76 Z593 76)⟩,⟨Z1470,(R (R (R Z5197 u20 20) u22 22) u86 86),Z1470,Z1470⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6194 u98 98),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3237 63),Z7046,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3458,Z7220,(R u65 Z30 65)⟩,⟨(R u79 Z752 79),Z4426,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u116 (R u100 Z1863 100) 116),(R (R Z5406 u22 22) u86 86),(R u116 (R u100 Z1863 100) 116),(R u116 (R u100 Z1863 100) 116)⟩,⟨(R u49 Z2701 49),(R Z6410 u98 98),(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3666,(R Z7403 u88 88),(R u65 Z221 65)⟩,⟨(R Z1017 u88 88),Z4728,(R Z1017 u88 88),(R Z1017 u88 88)⟩,⟨(R u102 Z2060 102),Z5728,(R u102 Z2060 102),(R u102 Z2060 102)⟩,⟨(R u49 Z2920 49),(R Z6611 u108 108),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R Z403 u88 88),Z3866,(R Z7566 u88 88),(R Z403 u88 88)⟩,⟨Z1304,(R Z5065 u20 20),Z1304,Z1304⟩,⟨Z2300,Z6075,Z2300,Z2300⟩,⟨(R u63 Z3125 63),(R Z6887 u88 88),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4222 u20 20),(R Z7750 u98 98),(R u15 Z621 15)⟩,⟨Z1507,(R (R Z5232 u20 20) u90 90),Z1507,Z1507⟩,⟨(R u49 Z2509 49),Z6226,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3257 127),(R Z7088 u88 88),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3505,(R Z7243 u108 108),(R u65 Z63 65)⟩,⟨(R u79 (R u76 Z790 76) 79),Z4498,(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨Z1911,(R Z5430 u90 90),Z1911,Z1911⟩,⟨Z2750,Z6464,Z2750,Z2750⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z3716,Z7460,(R (R Z272 u22 22) u38 38)⟩,⟨Z1133,(R Z4779 u20 20),Z1133,Z1133⟩,⟨Z2095,Z5856,Z2095,Z2095⟩,⟨Z2972,(R Z6683 u108 108),Z2972,Z2972⟩⟩,⟨⟨(R u65 Z449 65),Z3980,(R Z7595 u98 98),(R u65 Z449 65)⟩,⟨Z1371,(R (R Z5087 u22 22) u86 86),Z1371,Z1371⟩,⟨Z2347,(R Z6115 u88 88),Z2347,Z2347⟩,⟨Z3184,(R Z6946 u88 88),Z3184,Z3184⟩⟩,⟨⟨Z671,(R (R (R Z4258 u22 22) u86 86) u90 90),Z671,Z671⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5307 u20 20),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2533 113),(R Z6256 u98 98),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u63 Z3274 63),Z7111,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3566,Z7266,(R u65 Z126 65)⟩,⟨(R (R Z886 u20 20) u22 22),Z4544,(R (R Z886 u20 20) u22 22),(R (R Z886 u20 20) u22 22)⟩,⟨(R u102 (R Z1973 u98 98) 102),Z5496,(R u102 (R Z1973 u98 98) 102),(R u102 (R Z1973 u98 98) 102)⟩,⟨(R u102 Z2796 102),Z6526,(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨(R u15 Z320 15),Z3760,(R Z7505 u88 88),(R u15 Z320 15)⟩,⟨Z1191,(R Z4799 u90 90),Z1191,Z1191⟩,⟨(R u106 Z2168 106),Z5980,(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨Z3018,Z6737,Z3018,Z3018⟩⟩,⟨⟨(R u106 (R u76 Z498 76) 106),Z4034,(R Z7651 u98 98),(R u106 (R u76 Z498 76) 106)⟩,⟨Z1425,Z5137,Z1425,Z1425⟩,⟨(R u102 Z2383 102),Z6164,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨Z3216,(R Z6977 u108 108),Z3216,Z3216⟩⟩,⟨⟨Z707,(R (R Z4296 u22 22) u86 86),Z707,Z707⟩,⟨Z1655,(R (R (R Z5329 u22 22) u86 86) u90 90),Z1655,Z1655⟩,⟨(R u116 (R u113 Z2571 113) 116),(R Z6311 u98 98),(R u116 (R u113 Z2571 113) 116),(R u116 (R u113 Z2571 113) 116)⟩,⟨Z3324,Z7146,Z3324,Z3324⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3397,(R Z7206 u88 88),(R u1 Z18 1)⟩,⟨(R u15 Z735 15),Z4348,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z1786 u36 36),(R (R Z5367 u22 22) u86 86),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u116 (R u100 Z2681 100) 116),(R Z6374 u88 88),(R u116 (R u100 Z2681 100) 116),(R u116 (R u100 Z2681 100) 116)⟩⟩,⟨⟨(R u100 (R u76 Z182 76) 100),Z3635,(R Z7318 u88 88),(R u100 (R u76 Z182 76) 100)⟩,⟨Z966,Z4694,Z966,Z966⟩,⟨Z2030,Z5638,Z2030,Z2030⟩,⟨(R Z2880 u52 52),(R Z6567 u98 98),(R Z2880 u52 52),(R Z2880 u52 52)⟩⟩,⟨⟨Z374,Z3831,(R (R Z7534 u88 88) u108 108),Z374⟩,⟨Z1292,Z4882,Z1292,Z1292⟩,⟨Z2229,Z6042,Z2229,Z2229⟩,⟨Z3094,(R Z6808 u98 98),Z3094,Z3094⟩⟩,⟨⟨(R u76 Z603 76),Z4184,Z7717,(R u76 Z603 76)⟩,⟨Z1480,(R (R (R Z5204 u20 20) u22 22) u86 86),Z1480,Z1480⟩,⟨Z2454,Z6200,Z2454,Z2454⟩,⟨(R u63 Z3241 63),Z7052,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨Z35,Z3464,Z7227,Z35⟩,⟨(R u79 Z757 79),Z4452,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1886,(R (R Z5410 u22 22) u86 86),Z1886,Z1886⟩,⟨(R u49 Z2712 49),Z6420,(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3684,Z7412,(R u65 Z232 65)⟩,⟨(R Z1048 u22 22),Z4757,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2065,Z5747,Z2065,Z2065⟩,⟨(R u113 Z2940 113),Z6631,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3875,Z7571,(R u1 Z408 1)⟩,⟨Z1308,(R Z5072 u20 20),Z1308,Z1308⟩,⟨Z2313,(R Z6084 u108 108),Z2313,Z2313⟩,⟨(R u63 Z3140 63),Z6892,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z632 15),(R Z4238 u20 20),(R Z7758 u98 98),(R u15 Z632 15)⟩,⟨Z1516,(R Z5256 u20 20),Z1516,Z1516⟩,⟨(R u49 Z2515 49),Z6231,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3261 127),(R Z7094 u88 88),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3521,(R Z7248 u98 98),(R u65 Z69 65)⟩,⟨(R u79 Z794 79),Z4506,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u102 Z1952 102),Z5446,(R u102 Z1952 102),(R u102 Z1952 102)⟩,⟨(R Z2774 u38 38),(R Z6476 u108 108),(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u102 Z282 102),Z3726,(R Z7490 u88 88),(R u102 Z282 102)⟩,⟨Z1153,(R Z4783 u20 20),Z1153,Z1153⟩,⟨(R Z2107 u42 42),Z5886,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R Z2986 u42 42),Z6695,(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨Z459,(R (R Z3988 u22 22) u86 86),Z7622,Z459⟩,⟨Z1382,Z5096,Z1382,Z1382⟩,⟨Z2358,Z6128,Z2358,Z2358⟩,⟨Z3196,(R Z6952 u88 88),Z3196,Z3196⟩⟩,⟨⟨Z688,(R (R Z4264 u22 22) u86 86),Z688,Z688⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5314 u22 22) u86 86),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2537 113),(R Z6276 u108 108),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3294 127),(R Z7118 u98 98),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3579,Z7276,(R u65 Z130 65)⟩,⟨(R Z913 u86 86),Z4632,(R Z913 u86 86),(R Z913 u86 86)⟩,⟨Z1977,Z5504,Z1977,Z1977⟩,⟨(R u63 Z2814 63),(R Z6536 u98 98),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u79 Z335 79),Z3764,(R Z7510 u88 88),(R u79 Z335 79)⟩,⟨Z1235,Z4811,Z1235,Z1235⟩,⟨(R (R u106 (R Z2183 u98 98) 106) u108 108),(R Z5992 u98 98),(R (R u106 (R Z2183 u98 98) 106) u108 108),(R (R u106 (R Z2183 u98 98) 106) u108 108)⟩,⟨(R u63 Z3037 63),Z6752,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z525 15),Z4044,Z7661,(R u15 Z525 15)⟩,⟨(R u76 Z1430 76),Z5168,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u106 Z2387 106),Z6172,(R u106 Z2387 106),(R u106 Z2387 106)⟩,⟨Z3221,(R Z6994 u98 98),Z3221,Z3221⟩⟩,⟨⟨Z713,(R (R Z4304 u22 22) u86 86),Z713,Z713⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R (R Z5336 u22 22) u86 86) u90 90),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2594,Z6323,Z2594,Z2594⟩,⟨Z3328,(R Z7174 u88 88),Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3415,(R (R Z7210 u88 88) u108 108),(R u65 Z22 65)⟩,⟨(R u79 Z744 79),(R Z4378 u90 90),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u100 Z1796 100),(R (R Z5371 u22 22) u86 86),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u116 (R u100 Z2687 100) 116),(R Z6394 u88 88),(R u116 (R u100 Z2687 100) 116),(R u116 (R u100 Z2687 100) 116)⟩⟩,⟨⟨(R u100 Z186 100),Z3642,(R Z7338 u108 108),(R u100 Z186 100)⟩,⟨(R u116 Z1000 116),Z4708,(R u116 Z1000 116),(R u116 Z1000 116)⟩,⟨Z2050,Z5661,Z2050,Z2050⟩,⟨(R Z2885 u52 52),(R Z6583 u108 108),(R Z2885 u52 52),(R Z2885 u52 52)⟩⟩,⟨⟨Z378,Z3847,(R Z7545 u88 88),Z378⟩,⟨Z1296,Z4896,Z1296,Z1296⟩,⟨(R Z2238 u108 108),Z6054,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u116 Z3099 116),(R Z6824 u108 108),(R u116 Z3099 116),(R u116 Z3099 116)⟩⟩,⟨⟨(R (R u76 Z613 76) u108 108),(R (R (R Z4191 u20 20) u22 22) u86 86),(R Z7734 u98 98),(R (R u76 Z613 76) u108 108)⟩,⟨Z1496,(R (R Z5208 u20 20) u90 90),Z1496,Z1496⟩,⟨Z2477,Z6207,Z2477,Z2477⟩,⟨(R u127 Z3249 127),Z7070,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3489,Z7232,(R u1 Z39 1)⟩,⟨(R u15 Z766 15),Z4462,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z1896 u38 38),(R (R Z5414 u22 22) u86 86),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u113 Z2731 113),(R Z6432 u108 108),(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3690,Z7428,(R u65 Z239 65)⟩,⟨Z1069,Z4766,Z1069,Z1069⟩,⟨(R u102 (R u100 Z2069 100) 102),Z5824,(R u102 (R u100 Z2069 100) 102),(R u102 (R u100 Z2069 100) 102)⟩,⟨(R u113 Z2952 113),Z6647,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u1 Z424 1),Z3881,(R Z7578 u98 98),(R u1 Z424 1)⟩,⟨Z1350,(R (R Z5076 u22 22) u86 86),Z1350,Z1350⟩,⟨Z2319,Z6100,Z2319,Z2319⟩,⟨(R u127 Z3154 127),Z6905,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4246 u20 20),(R Z7768 u98 98),(R u79 Z647 79)⟩,⟨Z1536,(R Z5264 u20 20),Z1536,Z1536⟩,⟨(R u113 Z2525 113),(R Z6240 u88 88),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3266 63),Z7098,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3536,(R Z7255 u98 98),(R u1 Z91 1)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4522,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u102 Z1959 102),Z5459,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R (R Z2778 u22 22) u38 38),(R Z6494 u98 98),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩⟩,⟨⟨(R u102 Z291 102),Z3739,(R (R Z7496 u88 88) u108 108),(R u102 Z291 102)⟩,⟨Z1171,(R (R Z4787 u22 22) u86 86),Z1171,Z1171⟩,⟨(R u106 Z2112 106),Z5959,(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨Z2992,Z6714,Z2992,Z2992⟩⟩,⟨⟨(R (R Z482 u12 12) u42 42),Z4000,Z7642,(R (R Z482 u12 12) u42 42)⟩,⟨Z1392,(R Z5102 u90 90),Z1392,Z1392⟩,⟨(R (R Z2373 u38 38) u42 42),Z6135,(R (R Z2373 u38 38) u42 42),(R (R Z2373 u38 38) u42 42)⟩,⟨Z3201,(R Z6958 u88 88),Z3201,Z3201⟩⟩,⟨⟨Z692,(R (R Z4270 u22 22) u86 86),Z692,Z692⟩,⟨Z1606,(R (R Z5321 u22 22) u86 86),Z1606,Z1606⟩,⟨(R u49 Z2546 49),Z6288,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 Z3298 127),Z7127,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z3595,Z7282,(R (R Z163 u12 12) u36 36)⟩,⟨Z934,Z4640,Z934,Z934⟩,⟨Z1989,(R Z5518 u90 90),Z1989,Z1989⟩,⟨(R u127 Z2837 127),(R Z6544 u98 98),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u79 Z344 79),Z3774,(R Z7516 u88 88),(R u79 Z344 79)⟩,⟨Z1260,(R Z4823 u90 90),Z1260,Z1260⟩,⟨(R u106 (R Z2187 u98 98) 106),Z6008,(R u106 (R Z2187 u98 98) 106),(R u106 (R Z2187 u98 98) 106)⟩,⟨(R u127 Z3051 127),Z6762,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R (R Z4126 u22 22) u86 86),(R Z7678 u108 108),(R u79 (R u76 Z543 76) 79)⟩,⟨(R u76 Z1440 76),Z5181,(R u76 Z1440 76),(R u76 Z1440 76)⟩,⟨(R u106 (R u102 Z2392 102) 106),(R Z6179 u88 88),(R u106 (R u102 Z2392 102) 106),(R u106 (R u102 Z2392 102) 106)⟩,⟨Z3225,(R Z7017 u108 108),Z3225,Z3225⟩⟩,⟨⟨Z717,(R (R Z4308 u22 22) u86 86),Z717,Z717⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5340 u22 22) u86 86),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2610 49),Z6348,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3353,(R Z7183 u108 108),Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3451,Z7215,(R u65 Z26 65)⟩,⟨(R u79 Z748 79),(R Z4408 u90 90),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u100 Z1800 100),(R (R Z5393 u22 22) u86 86),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u116 (R u100 Z2692 100) 116),(R Z6400 u88 88),(R u116 (R u100 Z2692 100) 116),(R u116 (R u100 Z2692 100) 116)⟩⟩,⟨⟨(R u1 Z199 1),Z3651,(R Z7361 u98 98),(R u1 Z199 1)⟩,⟨Z1010,Z4720,Z1010,Z1010⟩,⟨(R (R Z2056 u36 36) u38 38),Z5700,(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,⟨(R u116 Z2897 116),Z6596,(R u116 Z2897 116),(R u116 Z2897 116)⟩⟩,⟨⟨Z392,Z3860,(R (R Z7559 u88 88) u108 108),Z392⟩,⟨Z1300,Z4901,Z1300,Z1300⟩,⟨(R (R (R Z2264 u12 12) u36 36) u42 42),(R Z6063 u98 98),(R (R (R Z2264 u12 12) u36 36) u42 42),(R (R (R Z2264 u12 12) u36 36) u42 42)⟩,⟨(R u116 Z3112 116),(R Z6841 u98 98),(R u116 Z3112 116),(R u116 Z3112 116)⟩⟩,⟨⟨(R (R u76 Z617 76) u108 108),(R Z4202 u20 20),(R Z7742 u98 98),(R (R u76 Z617 76) u108 108)⟩,⟨Z1501,(R (R Z5222 u20 20) u90 90),Z1501,Z1501⟩,⟨(R Z2502 u108 108),(R Z6216 u108 108),(R Z2502 u108 108),(R Z2502 u108 108)⟩,⟨(R u127 Z3253 127),(R Z7082 u88 88),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3496,(R Z7238 u98 98),(R u1 Z43 1)⟩,⟨(R u79 Z786 79),Z4482,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u102 Z1901 102),(R Z5418 u90 90),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u113 Z2739 113),Z6452,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨Z258,Z3697,(R Z7445 u98 98),Z258⟩,⟨(R Z1074 u86 86),(R Z4771 u20 20),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u100 Z2073 100),Z5835,(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨(R u113 Z2958 113),Z6668,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z3910 u22 22) u86 86),(R Z7590 u98 98),(R u65 Z437 65)⟩,⟨Z1364,(R (R Z5083 u22 22) u86 86),Z1364,Z1364⟩,⟨Z2342,Z6106,Z2342,Z2342⟩,⟨(R u127 Z3165 127),Z6910,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4254 u22 22) u86 86),(R Z7808 u108 108),(R u79 Z658 79)⟩,⟨(R Z1549 u90 90),(R Z5289 u20 20),(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u113 Z2529 113),Z6248,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3270 63),Z7107,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3547,Z7259,(R u65 Z115 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4536,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u102 Z1966 102),Z5482,(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨(R u102 Z2787 102),Z6500,(R u102 Z2787 102),(R u102 Z2787 102)⟩⟩,⟨⟨(R u15 Z308 15),Z3749,(R Z7501 u88 88),(R u15 Z308 15)⟩,⟨(R Z1179 u88 88),(R (R Z4795 u22 22) u86 86),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u106 Z2119 106),Z5966,(R u106 Z2119 106),(R u106 Z2119 106)⟩,⟨(R u106 Z3003 106),(R Z6726 u108 108),(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨(R u76 Z486 76),Z4018,(R Z7646 u98 98),(R u76 Z486 76)⟩,⟨Z1398,Z5125,Z1398,Z1398⟩,⟨(R u106 (R u102 Z2379 102) 106),(R Z6151 u108 108),(R u106 (R u102 Z2379 102) 106),(R u106 (R u102 Z2379 102) 106)⟩,⟨Z3209,(R Z6972 u98 98),Z3209,Z3209⟩⟩,⟨⟨Z697,(R (R Z4284 u22 22) u86 86),Z697,Z697⟩,⟨Z1644,(R (R Z5325 u22 22) u86 86),Z1644,Z1644⟩,⟨(R u49 Z2550 49),(R Z6294 u88 88),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3317,(R (R Z7132 u98 98) u108 108),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R (R (R Z167 u12 12) u20 20) u36 36),Z3615,Z7292,(R (R (R Z167 u12 12) u20 20) u36 36)⟩,⟨Z948,Z4648,Z948,Z948⟩,⟨Z2004,(R Z5541 u90 90),Z2004,Z2004⟩,⟨(R u127 Z2847 127),(R Z6548 u98 98),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z354,Z3814,(R (R Z7522 u88 88) u98 98),Z354⟩,⟨(R Z1282 u90 90),Z4836,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2192,Z6023,Z2192,Z2192⟩,⟨(R u127 Z3062 127),(R Z6794 u88 88),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z551 79),Z4158,(R Z7691 u98 98),(R u79 Z551 79)⟩,⟨Z1464,(R (R (R Z5193 u20 20) u22 22) u86 86),Z1464,Z1464⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6186,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3229,Z7041,Z3229,Z3229⟩⟩,⟨⟨Z721,(R (R Z4312 u22 22) u86 86),Z721,Z721⟩,⟨(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R Z5350 u22 22) u86 86),(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R (R Z1734 u36 36) u38 38) u42 42)⟩,⟨(R u116 (R u113 Z2624 113) 116),(R Z6356 u88 88),(R u116 (R u113 Z2624 113) 116),(R u116 (R u113 Z2624 113) 116)⟩,⟨Z3372,Z7191,Z3372,Z3372⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3380,(R Z7203 u88 88),(R u1 Z6 1)⟩,⟨(R u15 Z730 15),Z4327,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1782,(R (R Z5361 u22 22) u86 86),Z1782,Z1782⟩,⟨(R u113 Z2636 113),(R (R Z6364 u88 88) u98 98),(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u100 Z177 100),Z3620,(R (R Z7310 u88 88) u98 98),(R u100 Z177 100)⟩,⟨Z960,Z4684,Z960,Z960⟩,⟨Z2027,Z5596,Z2027,Z2027⟩,⟨Z2859,(R Z6563 u98 98),Z2859,Z2859⟩⟩,⟨⟨Z369,Z3828,(R (R Z7527 u88 88) u98 98),Z369⟩,⟨Z1289,Z4856,Z1289,Z1289⟩,⟨Z2204,Z6034,Z2204,Z2204⟩,⟨Z3087,(R Z6804 u88 88),Z3087,Z3087⟩⟩,⟨⟨(R u76 Z594 76),Z4180,Z7704,(R u76 Z594 76)⟩,⟨Z1471,(R (R (R Z5200 u20 20) u22 22) u86 86),Z1471,Z1471⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6195 u98 98),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3238 63),Z7047,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3460,Z7221,(R u65 Z31 65)⟩,⟨(R u79 Z753 79),Z4438,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R (R u100 (R Z1866 u98 98) 100) u108 108),(R (R Z5407 u22 22) u86 86),(R (R u100 (R Z1866 u98 98) 100) u108 108),(R (R u100 (R Z1866 u98 98) 100) u108 108)⟩,⟨(R u49 Z2705 49),(R Z6411 u98 98),(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3668,(R Z7404 u88 88),(R u65 Z225 65)⟩,⟨Z1023,Z4732,Z1023,Z1023⟩,⟨(R u100 Z2061 100),Z5729,(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨(R u49 Z2921 49),Z6615,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R Z404 u88 88),Z3868,Z7567,(R Z404 u88 88)⟩,⟨Z1305,(R Z5068 u20 20),Z1305,Z1305⟩,⟨Z2303,Z6079,Z2303,Z2303⟩,⟨(R u63 Z3127 63),Z6889,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4224 u20 20),(R Z7752 u98 98),(R u15 Z622 15)⟩,⟨Z1510,(R (R Z5234 u20 20) u90 90),Z1510,Z1510⟩,⟨(R u49 Z2510 49),Z6227,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3258 127),(R (R Z7090 u88 88) u108 108),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3506,Z7244,(R u65 Z64 65)⟩,⟨(R u79 (R u76 Z791 76) 79),Z4500,(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨Z1912,Z5432,Z1912,Z1912⟩,⟨Z2753,Z6468,Z2753,Z2753⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z3719,Z7478,(R (R Z273 u22 22) u38 38)⟩,⟨Z1135,(R Z4780 u20 20),Z1135,Z1135⟩,⟨Z2096,Z5866,Z2096,Z2096⟩,⟨Z2976,(R Z6684 u108 108),Z2976,Z2976⟩⟩,⟨⟨(R u65 Z450 65),(R Z3982 u20 20),(R Z7596 u98 98),(R u65 Z450 65)⟩,⟨Z1375,(R Z5088 u90 90),Z1375,Z1375⟩,⟨Z2348,Z6120,Z2348,Z2348⟩,⟨Z3185,(R Z6947 u88 88),Z3185,Z3185⟩⟩,⟨⟨Z679,(R (R (R Z4259 u22 22) u86 86) u90 90),Z679,Z679⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5309 u20 20),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2534 113),Z6260,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3291 127),Z7112,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3572,(R Z7267 u108 108),(R u65 Z127 65)⟩,⟨(R (R Z887 u20 20) u22 22),Z4546,(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨(R u102 Z1974 102),Z5500,(R u102 Z1974 102),(R u102 Z1974 102)⟩,⟨(R Z2801 u86 86),Z6527,(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨(R u79 Z328 79),Z3761,(R Z7506 u88 88),(R u79 Z328 79)⟩,⟨Z1192,Z4800,Z1192,Z1192⟩,⟨(R u106 Z2169 106),Z5984,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u63 Z3024 63),(R Z6738 u98 98),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u106 (R u76 Z500 76) 106),Z4036,Z7652,(R u106 (R u76 Z500 76) 106)⟩,⟨(R u76 Z1426 76),Z5144,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2384,Z6167,Z2384,Z2384⟩,⟨Z3218,Z6983,Z3218,Z3218⟩⟩,⟨⟨Z708,(R (R Z4298 u22 22) u86 86),Z708,Z708⟩,⟨(R Z1656 u88 88),(R (R (R Z5332 u22 22) u86 86) u90 90),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u113 Z2572 113),(R Z6312 u98 98),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3325,Z7151,Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3399,(R Z7207 u88 88),(R u65 Z19 65)⟩,⟨(R u15 Z741 15),Z4356,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1787 u36 36),(R (R Z5368 u22 22) u86 86),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u116 (R u100 Z2683 100) 116),(R Z6378 u88 88),(R u116 (R u100 Z2683 100) 116),(R u116 (R u100 Z2683 100) 116)⟩⟩,⟨⟨(R u100 Z183 100),Z3637,(R Z7319 u88 88),(R u100 Z183 100)⟩,⟨Z967,Z4696,Z967,Z967⟩,⟨Z2038,Z5648,Z2038,Z2038⟩,⟨(R Z2882 u52 52),(R Z6568 u98 98),(R Z2882 u52 52),(R Z2882 u52 52)⟩⟩,⟨⟨Z375,Z3832,(R Z7537 u88 88),Z375⟩,⟨Z1293,Z4889,Z1293,Z1293⟩,⟨Z2230,(R Z6046 u88 88),Z2230,Z2230⟩,⟨(R Z3095 u52 52),Z6817,(R Z3095 u52 52),(R Z3095 u52 52)⟩⟩,⟨⟨(R u76 Z605 76),Z4188,Z7721,(R u76 Z605 76)⟩,⟨Z1481,(R (R (R Z5205 u20 20) u22 22) u86 86),Z1481,Z1481⟩,⟨Z2465,Z6202,Z2465,Z2465⟩,⟨(R u63 Z3245 63),Z7056,(R u63 Z3245 63),(R u63 Z3245 63)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3465,(R Z7228 u98 98),(R u1 Z36 1)⟩,⟨(R u15 Z760 15),Z4454,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1892 u38 38),(R (R Z5411 u22 22) u86 86),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u49 Z2717 49),Z6423,(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3686,Z7416,(R u65 Z233 65)⟩,⟨Z1049,Z4760,Z1049,Z1049⟩,⟨Z2066,Z5748,Z2066,Z2066⟩,⟨(R u113 Z2943 113),(R Z6635 u108 108),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u1 Z414 1),Z3878,Z7572,(R u1 Z414 1)⟩,⟨Z1311,(R (R Z5073 u22 22) u86 86),Z1311,Z1311⟩,⟨Z2315,Z6087,Z2315,Z2315⟩,⟨(R u127 Z3151 127),Z6895,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4240 u20 20),(R (R Z7759 u98 98) u108 108),(R u15 Z634 15)⟩,⟨Z1519,(R Z5260 u20 20),Z1519,Z1519⟩,⟨(R u49 Z2518 49),Z6232,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3263 127),Z7095,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),Z3522,(R Z7250 u98 98),(R Z87 u98 98)⟩,⟨Z811,Z4507,Z811,Z811⟩,⟨(R u102 Z1953 102),Z5452,(R u102 Z1953 102),(R u102 Z1953 102)⟩,⟨(R Z2775 u22 22),Z6487,(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨Z284,Z3729,(R (R Z7491 u88 88) u98 98),Z284⟩,⟨Z1154,(R (R Z4784 u22 22) u86 86),Z1154,Z1154⟩,⟨(R Z2108 u42 42),Z5902,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R Z2989 u42 42),Z6698,(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨Z465,Z3992,(R Z7626 u108 108),Z465⟩,⟨Z1388,Z5099,Z1388,Z1388⟩,⟨Z2364,(R Z6130 u98 98),Z2364,Z2364⟩,⟨Z3197,(R (R Z6954 u88 88) u108 108),Z3197,Z3197⟩⟩,⟨⟨Z689,(R (R Z4266 u22 22) u86 86),Z689,Z689⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5315 u22 22) u86 86),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2538 113),Z6278,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u127 Z3295 127),Z7119,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨Z139,Z3585,Z7277,Z139⟩,⟨(R Z914 u90 90),Z4634,(R Z914 u90 90),(R Z914 u90 90)⟩,⟨Z1978,Z5505,Z1978,Z1978⟩,⟨(R u63 Z2815 63),(R Z6539 u98 98),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u79 Z340 79),Z3765,(R Z7511 u88 88),(R u79 Z340 79)⟩,⟨Z1236,(R Z4813 u90 90),Z1236,Z1236⟩,⟨(R (R u106 (R Z2184 u98 98) 106) u108 108),Z5996,(R (R u106 (R Z2184 u98 98) 106) u108 108),(R (R u106 (R Z2184 u98 98) 106) u108 108)⟩,⟨(R u127 Z3045 127),Z6753,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u15 Z529 15),Z4046,(R Z7662 u108 108),(R u15 Z529 15)⟩,⟨(R u76 Z1437 76),Z5169,(R u76 Z1437 76),(R u76 Z1437 76)⟩,⟨(R u102 Z2388 102),Z6174,(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨Z3222,(R Z6995 u98 98),Z3222,Z3222⟩⟩,⟨⟨Z714,(R (R Z4305 u22 22) u86 86),Z714,Z714⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R (R Z5337 u22 22) u86 86) u90 90),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2606 49),(R Z6332 u108 108),(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3347,Z7175,Z3347,Z3347⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3417,(R Z7211 u88 88),(R u65 Z23 65)⟩,⟨(R u79 Z745 79),(R Z4392 u90 90),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u100 Z1797 100),(R (R Z5372 u22 22) u86 86),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u116 (R u100 Z2689 100) 116),(R Z6395 u88 88),(R u116 (R u100 Z2689 100) 116),(R u116 (R u100 Z2689 100) 116)⟩⟩,⟨⟨(R u100 (R u76 Z187 76) 100),Z3644,(R Z7343 u98 98),(R u100 (R u76 Z187 76) 100)⟩,⟨Z1004,Z4710,Z1004,Z1004⟩,⟨(R (R Z2051 u36 36) u38 38),Z5662,(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨(R u116 Z2886 116),(R Z6584 u108 108),(R u116 Z2886 116),(R u116 Z2886 116)⟩⟩,⟨⟨Z379,Z3848,(R (R Z7547 u88 88) u108 108),Z379⟩,⟨Z1297,Z4898,Z1297,Z1297⟩,⟨(R Z2240 u108 108),Z6056,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u116 Z3106 116),Z6827,(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R (R u76 Z614 76) u108 108),(R (R (R Z4192 u20 20) u22 22) u86 86),(R Z7735 u98 98),(R (R u76 Z614 76) u108 108)⟩,⟨Z1497,(R Z5209 u20 20),Z1497,Z1497⟩,⟨Z2478,Z6208,Z2478,Z2478⟩,⟨(R u127 Z3250 127),Z7073,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3491,(R Z7233 u108 108),(R u1 Z40 1)⟩,⟨(R u15 Z767 15),Z4464,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1897,(R (R Z5415 u22 22) u86 86),Z1897,Z1897⟩,⟨(R u113 Z2732 113),Z6434,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨Z244,Z3691,(R Z7429 u108 108),Z244⟩,⟨(R Z1070 u86 86),(R (R (R Z4768 u20 20) u22 22) u86 86),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u102 Z2070 102),Z5828,(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨(R u113 Z2953 113),Z6651,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u1 Z426 1),Z3882,Z7581,(R u1 Z426 1)⟩,⟨Z1355,(R (R Z5077 u22 22) u86 86),Z1355,Z1355⟩,⟨Z2326,Z6102,Z2326,Z2326⟩,⟨(R u127 Z3162 127),Z6906,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4248 u20 20),Z7775,(R u79 Z648 79)⟩,⟨Z1542,(R Z5265 u20 20),Z1542,Z1542⟩,⟨(R u113 Z2526 113),Z6242,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3267 63),Z7100,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3542,(R Z7256 u98 98),(R u1 Z92 1)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4524,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u102 Z1960 102),Z5460,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R (R Z2779 u22 22) u38 38),(R Z6495 u98 98),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩⟩,⟨⟨(R Z294 u86 86),Z3742,(R Z7497 u88 88),(R Z294 u86 86)⟩,⟨Z1174,(R (R Z4788 u22 22) u86 86),Z1174,Z1174⟩,⟨(R u106 Z2113 106),Z5962,(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u106 Z2994 106),Z6718,(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨(R (R Z483 u12 12) u42 42),Z4002,(R Z7643 u98 98),(R (R Z483 u12 12) u42 42)⟩,⟨Z1393,(R Z5103 u90 90),Z1393,Z1393⟩,⟨(R u106 Z2375 106),Z6136,(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨Z3202,Z6959,Z3202,Z3202⟩⟩,⟨⟨Z694,(R (R Z4271 u22 22) u86 86),Z694,Z694⟩,⟨Z1629,(R (R Z5322 u22 22) u86 86),Z1629,Z1629⟩,⟨(R u49 Z2547 49),Z6290,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u127 Z3299 127),(R Z7128 u98 98),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3596,(R Z7283 u108 108),(R (R Z164 u20 20) u36 36)⟩,⟨(R Z940 u20 20),Z4642,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1990,(R Z5521 u90 90),Z1990,Z1990⟩,⟨(R u127 Z2840 127),(R Z6545 u98 98),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u79 Z346 79),Z3810,(R Z7518 u88 88),(R u79 Z346 79)⟩,⟨Z1273,Z4827,Z1273,Z1273⟩,⟨(R (R u106 (R Z2188 u98 98) 106) u108 108),(R Z6012 u108 108),(R (R u106 (R Z2188 u98 98) 106) u108 108),(R (R u106 (R Z2188 u98 98) 106) u108 108)⟩,⟨(R u127 Z3056 127),Z6763,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R (R Z4128 u22 22) u86 86),(R Z7680 u108 108),(R u79 (R u76 Z544 76) 79)⟩,⟨(R Z1442 u90 90),Z5185,(R Z1442 u90 90),(R Z1442 u90 90)⟩,⟨(R u106 Z2393 106),(R Z6180 u88 88),(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨Z3226,Z7026,Z3226,Z3226⟩⟩,⟨⟨Z718,(R (R Z4309 u22 22) u86 86),Z718,Z718⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5341 u22 22) u86 86),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u116 (R u113 Z2621 113) 116),(R Z6350 u88 88),(R u116 (R u113 Z2621 113) 116),(R u116 (R u113 Z2621 113) 116)⟩,⟨Z3355,Z7186,Z3355,Z3355⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3452,Z7216,(R u65 Z27 65)⟩,⟨(R u79 Z749 79),(R Z4412 u90 90),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1817,(R (R Z5394 u22 22) u86 86),Z1817,Z1817⟩,⟨(R u116 (R u100 Z2693 100) 116),Z6404,(R u116 (R u100 Z2693 100) 116),(R u116 (R u100 Z2693 100) 116)⟩⟩,⟨⟨(R u1 Z200 1),Z3661,(R Z7399 u88 88),(R u1 Z200 1)⟩,⟨(R u116 Z1011 116),Z4721,(R u116 Z1011 116),(R u116 Z1011 116)⟩,⟨(R u102 (R u100 Z2057 100) 102),Z5701,(R u102 (R u100 Z2057 100) 102),(R u102 (R u100 Z2057 100) 102)⟩,⟨(R u116 Z2902 116),Z6600,(R u116 Z2902 116),(R u116 Z2902 116)⟩⟩,⟨⟨Z394,Z3861,(R (R Z7560 u88 88) u108 108),Z394⟩,⟨Z1301,Z4902,Z1301,Z1301⟩,⟨(R (R (R Z2266 u12 12) u36 36) u42 42),(R Z6064 u98 98),(R (R (R Z2266 u12 12) u36 36) u42 42),(R (R (R Z2266 u12 12) u36 36) u42 42)⟩,⟨(R u116 Z3115 116),(R Z6847 u98 98),(R u116 Z3115 116),(R u116 Z3115 116)⟩⟩,⟨⟨Z618,(R Z4204 u20 20),(R (R Z7743 u98 98) u108 108),Z618⟩,⟨Z1503,(R (R Z5224 u20 20) u90 90),Z1503,Z1503⟩,⟨(R Z2503 u108 108),Z6218,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨(R u127 Z3254 127),(R Z7083 u88 88),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3498,Z7239,(R u1 Z44 1)⟩,⟨(R u79 Z787 79),Z4490,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u102 Z1905 102),(R Z5419 u90 90),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u113 Z2743 113),(R Z6454 u98 98),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R Z268 u22 22),Z3701,(R Z7446 u98 98),(R Z268 u22 22)⟩,⟨Z1075,(R Z4773 u20 20),Z1075,Z1075⟩,⟨(R u100 Z2074 100),Z5836,(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨Z2961,Z6669,Z2961,Z2961⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z3911 u22 22) u86 86),(R Z7591 u98 98),(R u65 Z440 65)⟩,⟨Z1366,(R (R Z5084 u22 22) u86 86),Z1366,Z1366⟩,⟨Z2343,Z6108,Z2343,Z2343⟩,⟨(R u127 Z3166 127),Z6911,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4255 u22 22) u86 86),(R Z7811 u108 108),(R u79 Z659 79)⟩,⟨(R Z1550 u86 86),(R Z5301 u20 20),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u113 Z2530 113),Z6250,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3271 63),(R Z7108 u98 98),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3553,(R Z7260 u108 108),(R u65 Z116 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4538,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u102 Z1970 102),Z5483,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨Z2790,Z6507,Z2790,Z2790⟩⟩,⟨⟨(R u15 Z309 15),Z3756,(R (R Z7502 u88 88) u98 98),(R u15 Z309 15)⟩,⟨(R Z1180 u88 88),(R (R Z4796 u22 22) u86 86),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2122,Z5968,Z2122,Z2122⟩,⟨(R u106 Z3005 106),Z6730,(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨(R u106 (R u76 Z489 76) 106),Z4020,(R (R Z7647 u98 98) u108 108),(R u106 (R u76 Z489 76) 106)⟩,⟨Z1401,Z5127,Z1401,Z1401⟩,⟨(R u106 Z2380 106),(R Z6152 u108 108),(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨Z3210,Z6973,Z3210,Z3210⟩⟩,⟨⟨Z702,(R (R Z4290 u22 22) u86 86),Z702,Z702⟩,⟨Z1645,(R (R Z5326 u22 22) u86 86),Z1645,Z1645⟩,⟨(R u49 Z2551 49),Z6300,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3318,(R Z7136 u98 98),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3616,Z7296,(R u76 Z172 76)⟩,⟨Z949,Z4674,Z949,Z949⟩,⟨Z2015,(R Z5560 u90 90),Z2015,Z2015⟩,⟨(R u127 Z2849 127),(R (R Z6552 u98 98) u108 108),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z356,Z3816,(R (R Z7523 u88 88) u98 98),Z356⟩,⟨(R Z1283 u90 90),Z4847,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2193,Z6027,Z2193,Z2193⟩,⟨(R u127 Z3063 127),(R Z6795 u88 88),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z555 79),Z4160,(R (R Z7692 u98 98) u108 108),(R u79 Z555 79)⟩,⟨Z1465,(R (R (R (R Z5194 u20 20) u22 22) u86 86) u90 90),Z1465,Z1465⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6188,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3233 63),Z7042,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z722,(R Z4316 u90 90),Z722,Z722⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R Z5352 u22 22) u86 86),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u113 Z2632 113),(R Z6358 u88 88),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3373,Z7193,Z3373,Z3373⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32036 ok32036)
