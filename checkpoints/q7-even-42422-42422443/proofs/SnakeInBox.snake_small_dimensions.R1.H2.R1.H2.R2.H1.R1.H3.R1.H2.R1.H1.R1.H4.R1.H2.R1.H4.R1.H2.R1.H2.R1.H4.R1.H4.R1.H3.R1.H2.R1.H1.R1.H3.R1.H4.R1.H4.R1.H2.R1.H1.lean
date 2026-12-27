import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1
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
private def s33278 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195219) (lf 8560235097389424853030) (lf 57349)) (node (lf 1564815) (lf 9150449837458353291292) (lf 1564815) (lf 1564815)) (node (lf 7181393995) (lf 1004403881369075724) (lf 7181393995) (lf 7181393995)) (node (lf 111225898279995991999184976) (lf 9002641686692668473352) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 5033271307) (lf 878301992559493136) (lf 1098981670956531760) (lf 5033271307)) (node (lf 61026184060971) (lf 16107044904) (lf 61026184060971) (lf 61026184060971)) (node (lf 12470512453668838203410) (lf 891803992060379174) (lf 12470512453668838203410) (lf 12470512453668838203410)) (node (lf 13872496543863466164280) (lf 846751503984590856) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 936836693155217544) (lf 702640709391581200) (lf 8560136028093227171896) (lf 936836693155217544)) (node (lf 101717107957911) (lf 12482838586) (lf 101717107957911) (lf 101717107957911)) (node (lf 121510733373595) (lf 909832140035276850) (lf 121510733373595) (lf 121510733373595)) (node (lf 2105567) (lf 8560181039900245147660) (lf 2105567) (lf 2105567))) (node (node (lf 10268876937) (lf 7084333434206809341976) (lf 990906274479308880) (lf 10268876937)) (node (lf 16980123837) (lf 138554572243056) (lf 16980123837) (lf 16980123837)) (node (lf 6912794663) (lf 1098987173548294214) (lf 6912794663) (lf 6912794663)) (node (lf 3211559) (lf 7453331363877431509012) (lf 3211559) (lf 3211559)))) (node (node (node (lf 73733) (lf 3260771) (lf 7453286339975785627690) (lf 73733)) (node (lf 864779649611399312) (lf 864786790262095912) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 893009) (lf 1044912086343999500) (lf 893009) (lf 893009)) (node (lf 7852679219) (lf 8117315064743311228936) (lf 7852679219) (lf 7852679219))) (node (node (lf 1946263563) (lf 107212853280796) (lf 1098992666072973360) (lf 1946263563)) (node (lf 62125695688721) (lf 105564793733166) (lf 62125695688721) (lf 62125695688721)) (node (lf 8929206034056095482002) (lf 860288695306485802) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 9445854497302812360888) (lf 990866692060708872) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1220629) (lf 6862972500923845558288) (lf 9002956965054864048184) (lf 1220629)) (node (lf 35737953443865) (lf 1080969471201968192) (lf 35737953443865) (lf 35737953443865)) (node (lf 6241869853) (lf 1099000916571226162) (lf 6241869853) (lf 6241869853)) (node (lf 8658034801) (lf 1098955282677858316) (lf 8658034801) (lf 8658034801))) (node (node (lf 14698111123) (lf 7822284261949826400280) (lf 14698111123) (lf 14698111123)) (node (lf 1581121) (lf 1004379691844468744) (lf 1581121) (lf 1581121)) (node (lf 66527500509225) (lf 1098989372571549770) (lf 66527500509225) (lf 66527500509225)) (node (lf 3211569) (lf 8560226080294565445652) (lf 3211569) (lf 3211569)))) (node (node (node (lf 13355835527) (lf 3457393) (lf 8560226092389193351210) (lf 13355835527)) (node (lf 126456052375686) (lf 1116992771199516712) (lf 126456052375686) (lf 126456052375686)) (node (lf 131405532717199) (lf 1004400583371014164) (lf 131405532717199) (lf 131405532717199)) (node (lf 13724936103172250681428) (lf 846751500763267080) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 9731956871) (lf 107214061240366) (lf 8560136024794692288562) (lf 9731956871)) (node (lf 12550856883) (lf 9298239972726016966702) (lf 12550856883) (lf 12550856883)) (node (lf 16443482325) (lf 1098971775352168490) (lf 16443482325) (lf 16443482325)) (node (lf 68727732084845) (lf 8560036924712169029644) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 14295441557) (lf 8855301925681393827856) (lf 9002920938456868274236) (lf 14295441557)) (node (lf 33539064487979) (lf 9298239982621621616704) (lf 33539064487979) (lf 33539064487979)) (node (lf 778331) (lf 105015709368376) (lf 778331) (lf 778331)) (node (lf 3293443) (lf 765693307761541140) (lf 3293443) (lf 3293443))) (node (node (lf 121506572230797) (lf 8855419023669752184856) (lf 121506572230797) (lf 121506572230797)) (node (lf 598021) (lf 891817738707189768) (lf 598021) (lf 598021)) (node (lf 16040943787) (lf 1098993770618060882) (lf 16040943787) (lf 16040943787)) (node (lf 3326269) (lf 801731996492890150) (lf 3326269) (lf 3326269)))) (node (node (node (lf 40134926016521) (lf 3187075) (lf 846777889042399280) (lf 40134926016521)) (node (lf 10994736881380318601250) (lf 116553870278696) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 62127843385361) (lf 990896931314827284) (lf 62127843385361) (lf 62127843385361)) (node (lf 7986667575) (lf 9002812823478508863496) (lf 7986667575) (lf 7986667575))) (node (node (lf 82208726765350394861289480) (lf 963883583041880142) (lf 8560226096787239862322) (lf 82208726765350394861289480)) (node (lf 16443220153) (lf 113261912113206) (lf 16443220153) (lf 16443220153)) (node (lf 14430150809) (lf 122610311200816) (lf 14430150809) (lf 14430150809)) (node (lf 1153060609606975676) (lf 9002812825677532119052) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 7896026202252887867526) (lf 702645109585575960) (lf 9002920943954426413126) (lf 7896026202252887867526)) (node (lf 68723839311931) (lf 136353267253326) (lf 68723839311931) (lf 68723839311931)) (node (lf 1990851) (lf 103361341284412) (lf 1990851) (lf 1990851)) (node (lf 3277077) (lf 7674647256766074994708) (lf 3277077) (lf 3277077))) (node (node (lf 778267) (lf 95667980976156) (lf 778267) (lf 778267)) (node (lf 1035945575395639430) (lf 1098953083654496264) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16175194347) (lf 134153237332076) (lf 16175194347) (lf 16175194347)) (node (lf 3211591) (lf 8117396146029278461990) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 155655) (lf 3342675) (lf 9003001991155533185062) (lf 155655)) (node (lf 2214830105) (lf 113260167282716) (lf 2214830105) (lf 2214830105)) (node (lf 1053962173398212802) (lf 1004411577950584844) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 111225898279994892218925104) (lf 6789068426640514777096) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 9597722763) (lf 13087408144) (lf 1044943972181000240) (lf 9597722763)) (node (lf 96218744414351) (lf 1135039055815114792) (lf 96218744414351) (lf 96218744414351)) (node (lf 118211795902611) (lf 1004417077253636134) (lf 118211795902611) (lf 118211795902611)) (node (lf 16712130805) (lf 891787500258377736) (lf 16712130805) (lf 16712130805))) (node (node (lf 5570207763) (lf 85771570872336) (lf 7674737348549831868472) (lf 5570207763)) (node (lf 7010591510958326464662) (lf 8855392020763685584954) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 138003407855771) (lf 1004417078058942514) (lf 138003407855771) (lf 138003407855771)) (node (lf 2056415) (lf 8117477196528920117260) (lf 2056415) (lf 2056415))) (node (node (lf 12416393353) (lf 7084369463003828371480) (lf 9003002015344788996178) (lf 12416393353)) (node (lf 1548445) (lf 105013293342740) (lf 1548445) (lf 1548445)) (node (lf 15638257831) (lf 1004417079669555274) (lf 15638257831) (lf 15638257831)) (node (lf 3326247) (lf 846758101054357524) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1105927) (lf 3211625) (lf 7674674290458467172394) (lf 1105927)) (node (lf 1368103) (lf 1080959575597105192) (lf 1368103) (lf 1368103)) (node (lf 892941) (lf 122604942622732) (lf 892941) (lf 892941)) (node (lf 16443662547) (lf 765686706665242632) (lf 16443662547) (lf 16443662547))) (node (node (lf 9731940491) (lf 1135014318951071772) (lf 1098993765584617520) (lf 9731940491)) (node (lf 62126769446929) (lf 11677532206) (lf 62126769446929) (lf 62126769446929)) (node (lf 7852433491) (lf 909820588183773226) (lf 7852433491) (lf 7852433491)) (node (lf 8255135803) (lf 1098953083654602760) (lf 8255135803) (lf 8255135803))) (node (node (lf 83418980732527781374738436) (lf 95667175669776) (lf 1044936275868319800) (lf 83418980732527781374738436)) (node (lf 11511056563710617518104) (lf 8855365002464456196160) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 68725718556701) (lf 1004411580903374904) (lf 68725718556701) (lf 68725718556701)) (node (lf 17249050865) (lf 7748380189865518874644) (lf 17249050865) (lf 17249050865))) (node (node (lf 8043618171440365453450) (lf 9298023787849274884120) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 96718788228421268288176160) (lf 860278797419986952) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 136905372803303) (lf 1004418179583852624) (lf 136905372803303) (lf 136905372803303)) (node (lf 3277107) (lf 8560235087493820203028) (lf 3277107) (lf 3277107)))) (node (node (node (lf 7305658333200028598407) (lf 3178869) (lf 9003056036550084984874) (lf 7305658333200028598407)) (node (lf 57727649128487) (lf 954865381221548072) (lf 57727649128487) (lf 57727649128487)) (node (lf 8781650092566125297806) (lf 860290892853379092) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16712114419) (lf 990866690986606600) (lf 16712114419) (lf 16712114419))) (node (node (lf 13892706443) (lf 927848737836482614) (lf 7674737345251296985138) (lf 13892706443)) (node (lf 16308986035) (lf 9297996782744185028662) (lf 16308986035) (lf 16308986035)) (node (lf 1761367) (lf 108864469516336) (lf 1761367) (lf 1761367)) (node (lf 68727329366109) (lf 846753699786522636) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 3691192343) (lf 1134986279256653840) (lf 8560235109484052758588) (lf 3691192343)) (node (lf 94905178124558541550665754) (lf 14227767368) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1827031) (lf 1099000916973879352) (lf 1827031) (lf 1827031)) (node (lf 3211529) (lf 846758097833033748) (lf 3211529) (lf 3211529))) (node (node (lf 121506572181645) (lf 9150666008041444212760) (lf 121506572181645) (lf 121506572181645)) (node (lf 56630687899719) (lf 1004413776705437704) (lf 56630687899719) (lf 56630687899719)) (node (lf 1126030764498567338) (lf 1044956066809110620) (lf 1126030764498567338) (lf 1126030764498567338)) (node (lf 3440961) (lf 936839987327270950) (lf 3440961) (lf 3440961)))) (node (node (node (lf 79791760605864921497911300) (lf 3416479) (lf 945857082320945200) (lf 79791760605864921497911300)) (node (lf 11745452171) (lf 136347495497768) (lf 11745452171) (lf 11745452171)) (node (lf 131955422773392) (lf 105013293449236) (lf 131955422773392) (lf 131955422773392)) (node (lf 16712130743) (lf 7674674271766769500168) (lf 16712130743) (lf 16712130743))) (node (node (lf 82209907429036952849055752) (lf 14228676692) (lf 945853785531105330) (lf 82209907429036952849055752)) (node (lf 1548437) (lf 119858981978166) (lf 1548437) (lf 1548437)) (node (lf 14363033752) (lf 7248535600) (lf 14363033752) (lf 14363033752)) (node (lf 1153060609204125884) (lf 7674674273965792755724) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 18143619751945) (lf 819738698689347608) (lf 9003056051943247773766) (lf 18143619751945)) (node (lf 1423205656064114716) (lf 131955623329876) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 860261) (lf 1098983325056270396) (lf 860261) (lf 860261)) (node (lf 3424537) (lf 801722104780570644) (lf 3424537) (lf 3424537))) (node (node (lf 1319067) (lf 100066027552796) (lf 1319067) (lf 1319067)) (node (lf 4899528713) (lf 1004384090159480844) (lf 4899528713) (lf 4899528713)) (node (lf 16040943823) (lf 6124949611188743929864) (lf 16040943823) (lf 16040943823)) (node (lf 3342663) (lf 8117414160427787976742) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1204359) (lf 3391835) (lf 828755793683021866) (lf 1204359)) (node (lf 4362346521) (lf 119857237147676) (lf 4362346521) (lf 4362346521)) (node (lf 8634058124478159274122) (lf 936825694683004940) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 140753663541480) (lf 666607518889443336) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 11476787339) (lf 878301993096364056) (lf 990902974870536240) (lf 11476787339)) (node (lf 1071961176664260750) (lf 100067235512366) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 133605361377491) (lf 105014501408806) (lf 133605361377491) (lf 133605361377491)) (node (lf 141303956283625) (lf 909801898767892488) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 12013707411) (lf 837748699420753936) (lf 9002902921859335503928) (lf 12013707411)) (node (lf 9076653868811560468630) (lf 119859250413626) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9224371956933029675162) (lf 990889780932476978) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2023615) (lf 8117504218126684389388) (lf 2023615) (lf 2023615))) (node (node (lf 6107144219) (lf 100065759117336) (lf 9003056064037875679324) (lf 6107144219)) (node (lf 532543) (lf 105015709261880) (lf 532543) (lf 532543)) (node (lf 16577781927) (lf 1004423676739420234) (lf 16577781927) (lf 16577781927)) (node (lf 3195179) (lf 891794097328144404) (lf 3195179) (lf 3195179)))) (node (node (node (lf 4764803079) (lf 3178861) (lf 7453376411968333201450) (lf 4764803079)) (node (lf 88859811120682653817520134) (lf 864791188308672552) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 100949364644900102929432590) (lf 747678908379611156) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16846315731) (lf 7674611221371986198536) (lf 16846315731) (lf 16846315731))) (node (node (lf 1171471) (lf 13086818344) (lf 127550597431344) (lf 1171471)) (node (lf 11216124835161333628944) (lf 8855392014166615818286) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 6241820693) (lf 990896932791222314) (lf 6241820693) (lf 6241820693)) (node (lf 16980598971) (lf 6789068428839538032652) (lf 16980598971) (lf 16980598971))) (node (node (lf 10182981046451145187332) (lf 7084369458605781860368) (lf 8117459208518689669180) (lf 10182981046451145187332)) (node (lf 16711622839) (lf 9298113881832055013440) (lf 16711622839) (lf 16711622839)) (node (lf 139103053766813) (lf 936849883938816056) (lf 139103053766813) (lf 139103053766813)) (node (lf 17248952513) (lf 6567806583544469602324) (lf 17248952513) (lf 17248952513))) (node (node (lf 33537050976269) (lf 1080947480969412632) (lf 33537050976269) (lf 33537050976269)) (node (lf 9445602264933595545760) (lf 765686709819359240) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 16644907238) (lf 1098992666073096272) (lf 16644907238) (lf 16644907238)) (node (lf 3424567) (lf 990873289130475540) (lf 3424567) (lf 3424567)))) (node (node (node (lf 40133315338247) (lf 3342709) (lf 891810587452260400) (lf 40133315338247)) (node (lf 31339370061833) (lf 105557948629032) (lf 31339370061833) (lf 31339370061833)) (node (lf 5436465225) (lf 909832138022010900) (lf 5436465225) (lf 5436465225)) (node (lf 16980582645) (lf 6936777487219280986120) (lf 16980582645) (lf 16980582645))) (node (node (lf 7600842263877932630150) (lf 1135014320695902262) (lf 891810590002561074) (lf 7600842263877932630150)) (node (lf 1515699) (lf 7896071254737473241142) (lf 1515699) (lf 1515699)) (node (lf 16577650899) (lf 114354578513968) (lf 16577650899) (lf 16577650899)) (node (lf 114852675792889672658288700) (lf 990868890009862156) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 10268893319) (lf 117657408552976) (lf 990895279363031100) (lf 10268893319)) (node (lf 138001260109979) (lf 14630469704) (lf 138001260109979) (lf 138001260109979)) (node (lf 942183) (lf 909830485197799484) (lf 942183) (lf 942183)) (node (lf 3178765) (lf 945837291111579668) (lf 3178765) (lf 3178765))) (node (node (lf 8117414157133615939724) (lf 864776894657396764) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 12027736550504451858438) (lf 990866691188293640) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 1957999) (lf 1098999268176199772) (lf 1957999) (lf 1957999)) (node (lf 3547567) (lf 1098969576328527910) (lf 3547567) (lf 3547567)))) (node (node (node (lf 84122371432583) (lf 3383707) (lf 1098979471933243440) (lf 84122371432583)) (node (lf 1053944579064422538) (lf 1117005965339246632) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 1728595) (lf 1099000914557960212) (lf 1728595) (lf 1728595)) (node (lf 16577781943) (lf 828737105475076104) (lf 16577781943) (lf 16577781943))) (node (node (lf 88520417976457) (lf 16644595832) (lf 9003001997752602951730) (lf 88520417976457)) (node (lf 1499191) (lf 9150666024534118629430) (lf 1499191) (lf 1499191)) (node (lf 1794139) (lf 134155384815664) (lf 1794139) (lf 1794139)) (node (lf 1007727) (lf 9002839847275296391180) (lf 1007727) (lf 1007727))) (node (node (lf 10330428900450345598996) (lf 927825091356852248) (lf 936859780415881290) (lf 10330428900450345598996)) (node (lf 139101174472891) (lf 131955757547606) (lf 139101174472891) (lf 139101174472891)) (node (lf 1892455) (lf 1004417079401119814) (lf 1892455) (lf 1892455)) (node (lf 3490077) (lf 7453313349478921994260) (lf 3490077) (lf 3490077))) (node (node (lf 1826977) (lf 102265050841116) (lf 1826977) (lf 1826977)) (node (lf 5436416009) (lf 765688908842614796) (lf 5436416009) (lf 5436416009)) (node (lf 16040714415) (lf 6936606350433440595976) (lf 16040714415) (lf 16040714415)) (node (lf 3490121) (lf 891803992932794406) (lf 3490121) (lf 3490121))))) (node (node (node (node (lf 1597587) (lf 3318163) (lf 1044928579018031146) (lf 1597587)) (node (lf 12953329821) (lf 9298239962830412316700) (lf 12953329821) (lf 12953329821)) (node (lf 614413) (lf 990896930777956364) (lf 614413) (lf 614413)) (node (lf 140753663492304) (lf 6789149491433807593480) (lf 140753663492304) (lf 140753663492304))) (node (node (lf 13624500363) (lf 13087473688) (lf 945870276460675120) (lf 13624500363)) (node (lf 26941189333009) (lf 8855274920576303972398) (lf 26941189333009) (lf 26941189333009)) (node (lf 8929206034056162730178) (lf 1098969576328912934) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 17249018089) (lf 9002947931467330224136) (lf 17249018089) (lf 17249018089))) (node (node (lf 12013756563) (lf 9664004112) (lf 909828287046959160) (lf 12013756563)) (node (lf 66524816023607) (lf 9298239979323086733370) (lf 66524816023607) (lf 66524816023607)) (node (lf 6241869909) (lf 105015306715186) (lf 6241869909) (lf 6241869909)) (node (lf 2105473) (lf 9002956940865608237068) (lf 2105473) (lf 2105473))) (node (node (lf 10537361547) (lf 7084387477402337886232) (lf 10537361547) (lf 10537361547)) (node (lf 1581247) (lf 127556167467103) (lf 1581247) (lf 1581247)) (node (lf 66527500754985) (lf 1044957722653294666) (lf 66527500754985) (lf 66527500754985)) (node (lf 3359023) (lf 909808495837659156) (lf 3359023) (lf 3359023)))) (node (node (node (lf 10134560903) (lf 3211631) (lf 8117477213021594533930) (lf 10134560903)) (node (lf 127005875298439) (lf 963870381587218472) (lf 127005875298439) (lf 127005875298439)) (node (lf 131405666967751) (lf 105013292957716) (lf 131405666967751) (lf 131405666967751)) (node (lf 2007157) (lf 765686710691774472) (lf 2007157) (lf 2007157))) (node (node (lf 5301723147) (lf 1597480) (lf 7305757427780161077298) (lf 5301723147)) (node (lf 11289668611578869858322) (lf 131953073193006) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 16443416787) (lf 105014769844266) (lf 16443416787) (lf 16443416787)) (node (lf 16846250171) (lf 8117234002149041668108) (lf 16846250171) (lf 16846250171))) (node (node (lf 10537312403) (lf 837748700360425488) (lf 7674755365147364638780) (lf 10537312403)) (node (lf 16711622809) (lf 131954281152576) (lf 16711622809) (lf 16711622809)) (node (lf 1135028616763703452) (lf 990896933730746424) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 3195139) (lf 7674611227969055965204) (lf 3195139) (lf 3195139))) (node (node (lf 85837127663781805736280084) (lf 116558433779736) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1663171) (lf 801715506838388744) (lf 1663171) (lf 1663171)) (node (lf 7315742795) (lf 1044950575089516626) (lf 7315742795) (lf 7315742795)) (node (lf 3391803) (lf 1098959680724369428) (lf 3391803) (lf 3391803)))) (node (node (node (lf 22541129293829) (lf 3449251) (lf 990889780730806320) (lf 22541129293829)) (node (lf 10920940892388331929608) (lf 12885426216) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 62127843434513) (lf 1004417076045676564) (lf 62127843434513) (lf 62127843434513)) (node (lf 2023543) (lf 7748434226463977652232) (lf 2023543) (lf 2023543))) (node (node (lf 44531361882121) (lf 113262784528456) (lf 909824988512075826) (lf 44531361882121)) (node (lf 1466517) (lf 954863182198407222) (lf 1466517) (lf 1466517)) (node (lf 135804116164807) (lf 115455096930352) (lf 135804116164807) (lf 135804116164807)) (node (lf 141304224719069) (lf 6936777489418304241676) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 14429642899) (lf 9298239956233342550032) (lf 1098981670956924988) (lf 14429642899)) (node (lf 9224227824150620029082) (lf 116562057658446) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1990887) (lf 1004418178241675324) (lf 1990887) (lf 1990887)) (node (lf 3522833) (lf 1098959680723877908) (lf 3522833) (lf 3522833))) (node (node (lf 270351) (lf 1116978477548240924) (lf 270351) (lf 270351)) (node (lf 127007486173319) (lf 74774039224328) (lf 127007486173319) (lf 127007486173319)) (node (lf 7449960495) (lf 127550597431391) (lf 7449960495) (lf 7449960495)) (node (lf 3260741) (lf 6936804525309719674918) (lf 3260741) (lf 3260741)))) (node (node (node (lf 10201669766) (lf 13086818339) (lf 945859281344233520) (lf 10201669766)) (node (lf 1548429) (lf 1135023662652096552) (lf 1548429) (lf 1548429)) (node (lf 63227757748243) (lf 1004400584578973734) (lf 63227757748243) (lf 63227757748243)) (node (lf 70926621122665) (lf 7674692286165279014920) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 720655664502898824) (lf 7084234350616960499728) (lf 7305757431078695960632) (lf 720655664502898824)) (node (lf 93694038668630720082395158) (lf 105565599039546) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 121510733439179) (lf 860290894866645042) (lf 121510733439179) (lf 121510733439179)) (node (lf 115457138689183988937637950) (lf 8560136003903971360780) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 10268893321) (lf 10200875032) (lf 1044946171472969802) (lf 10268893321)) (node (lf 12685107357) (lf 136354072559706) (lf 12685107357) (lf 12685107357)) (node (lf 7047274535) (lf 1044943978019749958) (lf 7047274535) (lf 7047274535)) (node (lf 3473695) (lf 8560117993903508357140) (lf 3473695) (lf 3473695))) (node (node (lf 1826971) (lf 7822284264148849655836) (lf 1826971) (lf 1826971)) (node (lf 1663051) (lf 860285394758287372) (lf 1663051) (lf 1663051)) (node (lf 62129722695761) (lf 7748263089678137262088) (lf 62129722695761) (lf 62129722695761)) (node (lf 3440975) (lf 9002920926362240368678) (lf 3440975) (lf 3440975)))))) (node (node (node (node (node (lf 90117) (lf 3227987) (lf 9002956955159259398182) (lf 90117)) (node (lf 1826959) (lf 9298023790048298139676) (lf 1826959) (lf 1826959)) (node (lf 12175328519692063694858) (lf 860290892316508172) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 111225344864161882050265136) (lf 6124985639985762959368) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 2885804043) (lf 107212047974416) (lf 909835981346619440) (lf 2885804043)) (node (lf 25841409253391) (lf 16643981352) (lf 25841409253391) (lf 25841409253391)) (node (lf 12470512453668972421138) (lf 1004411579695415334) (lf 12470512453668972421138) (lf 12470512453668972421138)) (node (lf 13872528070710259417144) (lf 9002857859474782650376) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 1204243) (lf 6420169578360718196752) (lf 846777892263657528) (lf 1204243)) (node (lf 101717107859607) (lf 1135009369000837178) (lf 101717107859607) (lf 101717107859607)) (node (lf 138003542139035) (lf 909824987639660594) (lf 138003542139035) (lf 138003542139035)) (node (lf 2105535) (lf 891789699281633292) (lf 2105535) (lf 2105535))) (node (node (lf 12416393365) (lf 7822203197156533583896) (lf 1044949470007853136) (lf 12416393365)) (node (lf 12953559197) (lf 138555109113976) (lf 12953559197) (lf 12953559197)) (node (lf 16040927463) (lf 1098987168514957382) (lf 16040927463) (lf 16040927463)) (node (lf 3227943) (lf 7674692292762348781588) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1409392645) (lf 3309923) (lf 801734199408476202) (lf 1409392645)) (node (lf 319523) (lf 95662343831592) (lf 319523) (lf 319523)) (node (lf 663565) (lf 1044957718492545036) (lf 663565) (lf 663565)) (node (lf 7718199347) (lf 8560036922513145774088) (lf 7718199347) (lf 7718199347))) (node (node (lf 1946296333) (lf 927848736091652124) (lf 990907372917112880) (lf 1946296333)) (node (lf 35737416572945) (lf 8855301942174068244526) (lf 35737416572945) (lf 35737416572945)) (node (lf 1744981) (lf 860290894329774122) (lf 1744981) (lf 1744981)) (node (lf 2056315) (lf 9003001974662858768392) (lf 2056315) (lf 2056315))) (node (node (lf 15944596496403) (lf 7084333429808762830864) (lf 8560280143281303289912) (lf 15944596496403)) (node (lf 66524816023593) (lf 1116998268757803072) (lf 66524816023593) (lf 66524816023593)) (node (lf 68725718605853) (lf 860290895269298232) (lf 68725718605853) (lf 68725718605853)) (node (lf 8658034753) (lf 747678905225494548) (lf 8658034753) (lf 8658034753))) (node (node (lf 12550627467) (lf 105563317338136) (lf 12550627467) (lf 12550627467)) (node (lf 35738222010417) (lf 860268901815189512) (lf 35738222010417) (lf 35738222010417)) (node (lf 108807751488355205487820872) (lf 1098989367538212938) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3244337) (lf 936830093601931284) (lf 3244337) (lf 3244337)))) (node (node (node (lf 11208417415) (lf 3482023) (lf 9002947950159027896362) (lf 11208417415)) (node (lf 1035927981531652230) (lf 1135007169977434152) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 131405532684431) (lf 860288693830090772) (lf 131405532684431) (lf 131405532684431)) (node (lf 13724918087124272316500) (lf 891787497708060680) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 11745239183) (lf 13087653934) (lf 846774593728774194) (lf 11745239183)) (node (lf 12282388627) (lf 7084387493895012302902) (lf 12282388627) (lf 12282388627)) (node (lf 14832803989) (lf 105015306240048) (lf 14832803989) (lf 14832803989)) (node (lf 68727732084797) (lf 9002758782482003574796) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 14295474325) (lf 9150449830861283524624) (lf 8560226102284798001212) (lf 14295474325)) (node (lf 33539064487963) (lf 9298276011418640646208) (lf 33539064487963) (lf 33539064487963)) (node (lf 778327) (lf 101162318291000) (lf 778327) (lf 778327)) (node (lf 3326211) (lf 9002776801278559600660) (lf 3326211) (lf 3326211))) (node (node (lf 88521223348365) (lf 131951596797976) (lf 88521223348365) (lf 88521223348365)) (node (lf 1459221260487163908) (lf 891787499385962504) (lf 1459221260487163908) (lf 1459221260487163908)) (node (lf 16846250187) (lf 1098993765584724050) (lf 16846250187) (lf 16846250187)) (node (lf 3350935) (lf 828753594659766310) (lf 3350935) (lf 3350935)))) (node (node (node (lf 40134926082057) (lf 3219847) (lf 891813885987192880) (lf 40134926082057)) (node (lf 10994736874783047434250) (lf 117653516124200) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 132505178595473) (lf 990873288258060308) (lf 132505178595473) (lf 132505178595473)) (node (lf 16712130803) (lf 6936804508817045258248) (lf 16712130803) (lf 16712130803))) (node (node (lf 82209907429028706310520840) (lf 13826023502) (lf 936846586276347954) (lf 82209907429028706310520840)) (node (lf 1515669) (lf 116560447045686) (lf 1515669) (lf 1515669)) (node (lf 16711868569) (lf 127556167467056) (lf 16711868569) (lf 16711868569)) (node (lf 9445872513900345000124) (lf 6936804511016068513804) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1253401) (lf 85772107743256) (lf 8560226107782356140102) (lf 1253401)) (node (lf 68723570860061) (lf 138552290541646) (lf 68723570860061) (lf 68723570860061)) (node (lf 133056612319426) (lf 105015977803836) (lf 133056612319426) (lf 133056612319426)) (node (lf 3293461) (lf 7748434233061047418900) (lf 3293461) (lf 3293461))) (node (node (lf 188431) (lf 8855220867485170778140) (lf 188431) (lf 188431)) (node (lf 8486466157489704943750) (lf 1099000913752653832) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16175194343) (lf 134148204101727) (lf 16175194343) (lf 16175194343)) (node (lf 3227975) (lf 8560118003799113007142) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 155659) (lf 3359063) (lf 1044926380263669798) (lf 155659)) (node (lf 2214830097) (lf 116558702215196) (lf 2214830097) (lf 2214830097)) (node (lf 981897982089117834) (lf 909832137485139980) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 132507192074449) (lf 6936642379230459625480) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 10403029131) (lf 878287699444989976) (lf 108858899480624) (lf 10403029131)) (node (lf 131403384971431) (lf 1135043453861691432) (lf 131403384971431) (lf 131403384971431)) (node (lf 133605361361107) (lf 1004418176765280294) (lf 133605361361107) (lf 133605361361107)) (node (lf 16712130793) (lf 9002902895471056437256) (lf 16712130793) (lf 16712130793))) (node (node (lf 5570453523) (lf 8855139796094808195088) (lf 8117459206319666413624) (lf 5570453523)) (node (lf 9076653869361651925158) (lf 9150539925943575281722) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 138003407790235) (lf 945860937054306354) (lf 138003407790235) (lf 138003407790235)) (node (lf 2056383) (lf 8560199054298754662412) (lf 2056383) (lf 2056383))) (node (node (lf 6789122479188201341064) (lf 819738699897421848) (lf 9003056058540317540434) (lf 6789122479188201341064)) (node (lf 2072765) (lf 122606687084582) (lf 2072765) (lf 2072765)) (node (lf 16040911047) (lf 945866978798223434) (lf 16040911047) (lf 16040911047)) (node (lf 3424553) (lf 9002857866071852417044) (lf 3424553) (lf 3424553)))) (node (node (node (lf 1006706695) (lf 3260777) (lf 7453331375972059414570) (lf 1006706695)) (node (lf 30239724216359) (lf 1116988373152940072) (lf 30239724216359) (lf 30239724216359)) (node (lf 1695823) (lf 1098983321835044876) (lf 1695823) (lf 1695823)) (node (lf 16443662515) (lf 6936741458422261956616) (lf 16443662515) (lf 16443662515))) (node (node (lf 10537246859) (lf 107214061027368) (lf 1044956066809086000) (lf 10537246859)) (node (lf 11216124835161333678120) (lf 113261375242286) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 5704933397) (lf 909820589593149482) (lf 5704933397) (lf 5704933397)) (node (lf 16980599027) (lf 6272559594774731063308) (lf 16980599027) (lf 16980599027))) (node (node (lf 10182981046451145187346) (lf 8855220860888101011472) (lf 9003056044246666379320) (lf 10182981046451145187346)) (node (lf 11511308765289750265880) (lf 116561118134336) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 8389369885) (lf 909832140437930040) (lf 8389369885) (lf 8389369885)) (node (lf 17249050817) (lf 747678909252026388) (lf 17249050817) (lf 17249050817))) (node (node (lf 1286173) (lf 954846689523990552) (lf 1286173) (lf 1286173)) (node (lf 96718788228421268019740704) (lf 747672311309844488) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 136355549880550) (lf 990906273606893648) (lf 136355549880550) (lf 136355549880550)) (node (lf 3309875) (lf 945837292856688660) (lf 3309875) (lf 3309875)))) (node (node (node (lf 1122313) (lf 3228021) (lf 1098971775352274986) (lf 1122313)) (node (lf 31338833174537) (lf 12482723880) (lf 31338833174537) (lf 31338833174537)) (node (lf 8781650092566125265038) (lf 891817739512496148) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 139104664576213) (lf 1044909887320358920) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 11745222791) (lf 13087719478) (lf 7748524321546269409330) (lf 11745222791)) (node (lf 16308920467) (lf 864791188845625398) (lf 16308920467) (lf 16308920467)) (node (lf 12618104422856248672278) (lf 108858027065392) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 68727329366077) (lf 891789696731316236) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 5838675991) (lf 113259361976336) (lf 945859283089244220) (lf 5838675991)) (node (lf 94905178124558541550600218) (lf 1080980466318344264) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1827023) (lf 891817742196850748) (lf 1827023) (lf 1827023)) (node (lf 3260681) (lf 891794094777827348) (lf 3260681) (lf 3260681))) (node (node (lf 121508719730829) (lf 783712100156768284) (lf 121508719730829) (lf 121508719730829)) (node (lf 12027736550504854519879) (lf 936823495659749384) (lf 12027736550504854519879) (lf 12027736550504854519879)) (node (lf 8389501035) (lf 120959097733212) (lf 8389501035) (lf 8389501035)) (node (lf 3473729) (lf 945847186716229670) (lf 3473729) (lf 3473729)))) (node (node (node (lf 79791760605869319544422404) (lf 3506557) (lf 990893079265738800) (lf 79791760605869319544422404)) (node (lf 15772016811) (lf 138546787188776) (lf 15772016811) (lf 15772016811)) (node (lf 131955422773392) (lf 81371108990996) (lf 131955422773392) (lf 131955422773392)) (node (lf 16577880279) (lf 7748461248061741924360) (lf 16577880279) (lf 16577880279))) (node (node (lf 79724190736521) (lf 14362894422) (lf 9002956961756329164850) (lf 79724190736521)) (node (lf 2007229) (lf 131953610063926) (lf 2007229) (lf 2007229)) (node (lf 136353804877976) (lf 14966161456) (lf 136353804877976) (lf 136353804877976)) (node (lf 1056887) (lf 8117396131735627300876) (lf 1056887) (lf 1056887))) (node (node (lf 31337759285257) (lf 837753097467265048) (lf 1098987168515063878) (lf 31337759285257)) (node (lf 1423205656265465884) (lf 138552693194836) (lf 1423205656265465884) (lf 1423205656265465884)) (node (lf 7852630117) (lf 1099000917242314812) (lf 7852630117) (lf 7852630117)) (node (lf 3490073) (lf 9002812830075578630164) (lf 3490073) (lf 3490073))) (node (node (lf 1319063) (lf 9150404801462079504412) (lf 1319063) (lf 1319063)) (node (lf 57729796874311) (lf 860278797688422412) (lf 57729796874311) (lf 57729796874311)) (node (lf 16040943791) (lf 6272523563778688778248) (lf 16040943791) (lf 16040943791)) (node (lf 3375433) (lf 8560136018197622521894) (lf 3375433) (lf 3375433))))) (node (node (node (node (lf 1597575) (lf 3440987) (lf 909820588183650346) (lf 1597575)) (node (lf 4362346513) (lf 131951865233436) (lf 4362346513) (lf 4362346513)) (node (lf 663627) (lf 945860934504169484) (lf 663627) (lf 663627)) (node (lf 132507124957392) (lf 9002677715489687502856) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 13624270987) (lf 107212584845336) (lf 1044946171204288560) (lf 13624270987)) (node (lf 1071961176664227982) (lf 7084387489496965791790) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 120410953375891) (lf 91266713640998) (lf 120410953375891) (lf 120410953375891)) (node (lf 17249018101) (lf 9002920909869565952008) (lf 17249018101) (lf 17249018101))) (node (node (lf 14161191059) (lf 864770297587630096) (lf 7674755362948341383224) (lf 14161191059)) (node (lf 1515577) (lf 131953878499386) (lf 1515577) (lf 1515577)) (node (lf 9224371956933029609626) (lf 1044940128856637490) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1958111) (lf 8560226075896518934540) (lf 1958111) (lf 1958111))) (node (node (lf 3959644179) (lf 8855256894083166552088) (lf 1098999263142969436) (lf 3959644179)) (node (lf 516155) (lf 105015977697340) (lf 516155) (lf 516155)) (node (lf 15503777959) (lf 1044946171204288575) (lf 15503777959) (lf 15503777959)) (node (lf 3244331) (lf 9002902902068126203924) (lf 3244331) (lf 3244331)))) (node (node (node (lf 2617368583) (lf 3244397) (lf 8560181056392919564330) (lf 2617368583)) (node (lf 100617059360903) (lf 100060390408232) (lf 100617059360903) (lf 100617059360903)) (node (lf 114912858300615) (lf 1004393986301149204) (lf 114912858300615) (lf 114912858300615)) (node (lf 16846315699) (lf 7748398197666958622728) (lf 16846315699) (lf 16846315699))) (node (node (lf 1140973579) (lf 113262784528424) (lf 1099005860212703280) (lf 1140973579)) (node (lf 1466419) (lf 9150539919346505515054) (lf 1466419) (lf 1466419)) (node (lf 64327672045589) (lf 1004423674591936554) (lf 64327672045589) (lf 64327672045589)) (node (lf 16846315739) (lf 6936642381429482881036) (lf 16846315739) (lf 16846315739))) (node (node (lf 86321931657363) (lf 8855256889685120040976) (lf 8560181066288524214332) (lf 86321931657363)) (node (lf 136901614297241) (lf 117660629778496) (lf 136901614297241) (lf 136901614297241)) (node (lf 139103053717661) (lf 1004417078461595704) (lf 139103053717661) (lf 139103053717661)) (node (lf 1157563659344281792) (lf 6936741465019331723284) (lf 1157563659344281792) (lf 1157563659344281792))) (node (node (lf 51129237020685) (lf 1116976278525247512) (lf 51129237020685) (lf 51129237020685)) (node (lf 1153027620231151776) (lf 105012487651336) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 16644964585) (lf 1099000918584492112) (lf 16644964585) (lf 16644964585)) (node (lf 3506487) (lf 9003001981259928535060) (lf 3506487) (lf 3506487)))) (node (node (node (lf 22541666164743) (lf 3252619) (lf 909824986230177840) (lf 22541666164743)) (node (lf 57728186064937) (lf 927847081589604392) (lf 57728186064937) (lf 57728186064937)) (node (lf 7583965263) (lf 909808494965243924) (lf 7583965263) (lf 7583965263)) (node (lf 16712114389) (lf 7305712368694143107080) (lf 16712114389) (lf 16712114389))) (node (node (lf 1187857) (lf 13087752250) (lf 9002902918560800620594) (lf 1187857)) (node (lf 12416606357) (lf 105565330604086) (lf 12416606357) (lf 12416606357)) (node (lf 14430134423) (lf 114362027737136) (lf 14430134423) (lf 14430134423)) (node (lf 114852675792889672121417788) (lf 1044912086343614476) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 12282175639) (lf 119856431841296) (lf 9003002003250161090620) (lf 12282175639)) (node (lf 138001260044443) (lf 16107044936) (lf 138001260044443) (lf 138001260044443)) (node (lf 942187) (lf 936852082962071612) (lf 942187) (lf 942187)) (node (lf 3375377) (lf 990873288056373268) (lf 3375377) (lf 3375377))) (node (node (lf 8117414155484147122316) (lf 85766739132444) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12027736550504854511622) (lf 1044940126038065160) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 7584211023) (lf 1098999263142862940) (lf 7584211023) (lf 7584211023)) (node (lf 3178821) (lf 6936777503711955402790) (lf 3178821) (lf 3178821)))) (node (node (node (lf 83572548509830) (lf 3408255) (lf 891816085010481200) (lf 83572548509830)) (node (lf 1548459) (lf 14227767336) (lf 1548459) (lf 1548459)) (node (lf 63227757764691) (lf 860280998456541222) (lf 63227757764691) (lf 63227757764691)) (node (lf 16577650871) (lf 9002839845076273135624) (lf 16577650871) (lf 16577650871))) (node (node (lf 114908697043081) (lf 16913031292) (lf 1044932977333436466) (lf 114908697043081)) (node (lf 31339772796967) (lf 9298276005921082507318) (lf 31339772796967) (lf 31339772796967)) (node (lf 51133398278219) (lf 860288695843356722) (lf 51133398278219) (lf 51133398278219)) (node (lf 1007711) (lf 7305757406889440149516) (lf 1007711) (lf 1007711))) (node (node (lf 10330428900450345598984) (lf 954846689523728408) (lf 8560235117180634153034) (lf 10330428900450345598984)) (node (lf 1548475) (lf 136353804124246) (lf 1548475) (lf 1548475)) (node (lf 7449944167) (lf 945864779774967878) (lf 7449944167) (lf 7449944167)) (node (lf 3522845) (lf 7674674278363839266836) (lf 3522845) (lf 3522845))) (node (node (lf 1269911) (lf 8855274910680699322396) (lf 1269911) (lf 1269911)) (node (lf 7047028745) (lf 1004396184787566604) (lf 7047028745) (lf 7047028745)) (node (lf 8855513644349823500462) (lf 7305541231908302716936) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3539273) (lf 9002902911963730853926) (lf 3539273) (lf 3539273))))) (node (node (node (node (lf 106662426919046) (lf 3514795) (lf 1098971775351783466) (lf 106662426919046)) (node (lf 10805780625) (lf 9298275991627431346204) (lf 10805780625) (lf 10805780625)) (node (lf 7315628107) (lf 990868890211549196) (lf 7315628107) (lf 7315628107)) (node (lf 1990771) (lf 6936723444023752441864) (lf 1990771) (lf 1990771))) (node (node (lf 7453250302387237781643) (lf 1080971123154092056) (lf 990906273405468720) (lf 7453250302387237781643)) (node (lf 62125695688745) (lf 9297996778346138517550) (lf 62125695688745) (lf 62125695688745)) (node (lf 8043744303020015894674) (lf 1099000915765919782) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 141303956185273) (lf 945830695786921992) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 14161240211) (lf 1080943082922639376) (lf 8117504242315940200504) (lf 14161240211)) (node (lf 31339772715033) (lf 9298276008120105762874) (lf 31339772715033) (lf 31339772715033)) (node (lf 68725718605909) (lf 97863783407666) (lf 68725718605909) (lf 68725718605909)) (node (lf 8658067577) (lf 990868891083964428) (lf 8658067577) (lf 8658067577))) (node (node (lf 12550643867) (lf 837753098406936600) (lf 12550643867) (lf 12550643867)) (node (lf 1564859) (lf 12818677855) (lf 1564859) (lf 1564859)) (node (lf 66528037642313) (lf 111063493083210) (lf 66528037642313) (lf 66528037642313)) (node (lf 3440943) (lf 9002920916466635718676) (lf 3440943) (lf 3440943)))) (node (node (node (lf 11208302727) (lf 3285391) (lf 8560199070791429079082) (lf 11208302727)) (node (lf 100067236438150) (lf 981884780365135912) (lf 100067236438150) (lf 100067236438150)) (node (lf 114912858267791) (lf 81370236190740) (lf 114912858267791) (lf 114912858267791)) (node (lf 68727597867093) (lf 9002776794681489833992) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 5301723143) (lf 131954482479144) (lf 7674692309255023198258) (lf 5301723143)) (node (lf 11289920815357227327522) (lf 136351119769646) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 14295916693) (lf 93465736896554) (lf 14295916693) (lf 14295916693)) (node (lf 16846119099) (lf 666609717912698892) (lf 16846119099) (lf 16846119099))) (node (node (lf 14295408787) (lf 864770298124697616) (lf 8117477222917199183932) (lf 14295408787)) (node (lf 136902151184537) (lf 136352327729216) (lf 136902151184537) (lf 136902151184537)) (node (lf 138553297944732) (lf 990893079467360312) (lf 138553297944732) (lf 138553297944732)) (node (lf 3219847) (lf 7748398204264028389396) (lf 3219847) (lf 3219847))) (node (node (lf 85837127663781805736280076) (lf 9150539907251877609496) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1728707) (lf 860288693024784392) (lf 1728707) (lf 1728707)) (node (lf 7315742763) (lf 1044950569250971730) (lf 7315742763) (lf 7315742763)) (node (lf 3440955) (lf 7453250308979743342630) (lf 3440955) (lf 3440955)))) (node (node (node (lf 22541666164741) (lf 3473785) (lf 1044932977064558640) (lf 22541666164741)) (node (lf 89464347826477860678582280) (lf 1080969471201902632) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 7583965257) (lf 945860935041040404) (lf 7583965257) (lf 7583965257)) (node (lf 8121147479) (lf 8117369107938839773192) (lf 8121147479) (lf 8121147479))) (node (node (lf 44533509398541) (lf 589859) (lf 9002920932959310135346) (lf 44533509398541)) (node (lf 2007219) (lf 12214403126) (lf 2007219) (lf 2007219)) (node (lf 118211661586583) (lf 122609640030256) (lf 118211661586583) (lf 118211661586583)) (node (lf 141304224522429) (lf 7305712370893166362636) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 12282159239) (lf 702645107438092312) (lf 7674755370644922777670) (lf 12282159239)) (node (lf 9224227824150619963546) (lf 117661569302606) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1892547) (lf 990896933999181884) (lf 1892547) (lf 1892547)) (node (lf 3178773) (lf 6936777493816350752788) (lf 3178773) (lf 3178773))) (node (node (lf 778273) (lf 1134992876326158364) (lf 778273) (lf 778273)) (node (lf 1035945575865442498) (lf 122604674187272) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 7449927759) (lf 127558314983528) (lf 7449927759) (lf 7449927759)) (node (lf 3293509) (lf 7305739406784581795878) (lf 3293509) (lf 3293509)))) (node (node (node (lf 10201727113) (lf 878285499884830736) (lf 990895278289027120) (lf 10201727113)) (node (lf 12617859212) (lf 14362001448) (lf 12617859212) (lf 12617859212)) (node (lf 12470512453668972429395) (lf 860288695038050342) (lf 12470512453668972429395) (lf 12470512453668972429395)) (node (lf 66528306077753) (lf 7748479262460251439112) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 936828446616682632) (lf 83572547584016) (lf 7453331383668640809016) (lf 936828446616682632)) (node (lf 93696104730989123407855638) (lf 8855301948771138011194) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 138003542139091) (lf 846774592856358962) (lf 138003542139091) (lf 138003542139091)) (node (lf 2105595) (lf 846753703007846412) (lf 2105595) (lf 2105595))) (node (node (lf 12416393367) (lf 1080947480969150488) (lf 9003056054142271029322) (lf 12416393367)) (node (lf 139100906021021) (lf 138553095848026) (lf 139100906021021) (lf 139100906021021)) (node (lf 7449927751) (lf 1044943972181205062) (lf 7449927751) (lf 7449927751)) (node (lf 3490079) (lf 828743702544842772) (lf 3490079) (lf 3490079))) (node (node (lf 1237135) (lf 8043645193033766928412) (lf 1237135) (lf 1237135)) (node (lf 6107553867) (lf 801717705861644300) (lf 6107553867) (lf 6107553867)) (node (lf 62129722695729) (lf 8117197971152999383048) (lf 62129722695729) (lf 62129722695729)) (node (lf 3490127) (lf 8560226090190170095654) (lf 3490127) (lf 3490127)))))) (node (node (node (node (node (lf 155653) (lf 3277139) (lf 8560280133385698639910) (lf 155653)) (node (lf 8191210140627507527822) (lf 10469572636) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 129207314800843) (lf 846753702135431180) (lf 129207314800843) (lf 129207314800843)) (node (lf 111225898279995991998988336) (lf 666607514862911496) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 2885902347) (lf 927848735286345744) (lf 936857579513495600) (lf 2885902347)) (node (lf 61026049777679) (lf 16912449576) (lf 61026049777679) (lf 61026049777679)) (node (lf 120410953392339) (lf 909818390569893926) (lf 120410953392339) (lf 120410953392339)) (node (lf 13872528070710125199416) (lf 7674737322161552801800) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 1812111379) (lf 6862891436130552741904) (lf 9002857885863061717048) (lf 1812111379)) (node (lf 135802102669479) (lf 113262180548666) (lf 135802102669479) (lf 135802102669479)) (node (lf 138003407855819) (lf 1004413779524010034) (lf 138003407855819) (lf 138003407855819)) (node (lf 2056439) (lf 9002902897670079692812) (lf 2056439) (lf 2056439))) (node (node (lf 10805780617) (lf 8855220865286147522584) (lf 9003056057440805912656) (lf 10805780617)) (node (lf 16980123837) (lf 105012488036360) (lf 16980123837) (lf 16980123837)) (node (lf 16577798375) (lf 1099000917913403462) (lf 16577798375) (lf 16577798375)) (node (lf 3260711) (lf 8117414150532183326740) (lf 3260711) (lf 3260711)))) (node (node (node (lf 106501) (lf 3342691) (lf 9002812842170206535722) (lf 106501)) (node (lf 352291) (lf 954858784151683112) (lf 352291) (lf 352291)) (node (lf 893021) (lf 105012756578316) (lf 893021) (lf 893021)) (node (lf 16577896691) (lf 747672312182259720) (lf 16577896691) (lf 16577896691))) (node (node (lf 9887580933094851559428) (lf 13087506460) (lf 1044950569250865200) (lf 9887580933094851559428)) (node (lf 62126769446953) (lf 9298023799943902789678) (lf 62126769446953) (lf 62126769446953)) (node (lf 6241820755) (lf 846770194809847850) (lf 6241820755) (lf 6241820755)) (node (lf 8389615707) (lf 1044909887589253128) (lf 8389615707) (lf 8389615707))) (node (node (lf 46731190542357) (lf 783705504831881232) (lf 990893080339775544) (lf 46731190542357)) (node (lf 66524816023577) (lf 1135012667535720512) (lf 66524816023577) (lf 66524816023577)) (node (lf 8389369941) (lf 891817741928415288) (lf 8389369941) (lf 8389369941)) (node (lf 8657969217) (lf 6789149498030877360148) (lf 8657969217) (lf 8657969217))) (node (node (lf 14698111115) (lf 8855301930079440338968) (lf 14698111115) (lf 14698111115)) (node (lf 96718788228421268288241712) (lf 666607518017028104) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 108807456308923179341512744) (lf 1099000918181838922) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3162419) (lf 9002947938064399990804) (lf 3162419) (lf 3162419)))) (node (node (node (lf 13355901063) (lf 3506545) (lf 990885383758381098) (lf 13355901063)) (node (lf 31339370061863) (lf 864793387331960872) (lf 31339370061863) (lf 31339370061863)) (node (lf 8781650092566125297862) (lf 828743701672427540) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 13724936101522781798484) (lf 909801896485978120) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 13892722831) (lf 1080971124630487086) (lf 9002857882564526833714) (lf 13892722831)) (node (lf 16308953267) (lf 102266795671606) (lf 16308953267) (lf 16308953267)) (node (lf 16443416725) (lf 105015708942384) (lf 16443416725) (lf 16443416725)) (node (lf 70926889558125) (lf 9002776796880513089548) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 954848893111279762) (lf 9298023783451228373008) (lf 936852083834486844) (lf 954848893111279762)) (node (lf 67624059232307) (lf 13825065032) (lf 67624059232307) (lf 67624059232307)) (node (lf 778319) (lf 1098983324787834936) (lf 778319) (lf 778319)) (node (lf 3350935) (lf 801722100888240148) (lf 3350935) (lf 3350935))) (node (node (lf 121506840682645) (lf 136349643374616) (lf 121506840682645) (lf 121506840682645)) (node (lf 1630279) (lf 1004411577682149384) (lf 1630279) (lf 1630279)) (node (lf 16846250155) (lf 1099000918718709842) (lf 16846250155) (lf 16846250155)) (node (lf 3375425) (lf 846767993437683750) (lf 3375425) (lf 3375425)))) (node (node (node (lf 79790579942186610048679940) (lf 3375485) (lf 909828284765110320) (lf 79790579942186610048679940)) (node (lf 10994736881380117200906) (lf 589864) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 16107839694) (lf 1004423673115541524) (lf 16107839694) (lf 16107839694)) (node (lf 16712130791) (lf 7305739390291907379208) (lf 16712130791) (lf 16712130791))) (node (node (lf 82209907429036952849072140) (lf 1080977173353726030) (lf 9002947954557074407474) (lf 82209907429036952849072140)) (node (lf 2007225) (lf 9150539923744552026166) (lf 2007225) (lf 2007225)) (node (lf 16711852185) (lf 127550328922160) (lf 16711852185) (lf 16711852185)) (node (lf 1153060609606779068) (lf 7305739392490930634764) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 13745439023113) (lf 9297861658262689251352) (lf 936857581392625734) (lf 13745439023113)) (node (lf 68723839311901) (lf 117661971955796) (lf 68723839311901) (lf 68723839311901)) (node (lf 7315726437) (lf 103361341546556) (lf 7315726437) (lf 7315726437)) (node (lf 3326229) (lf 8117369114535909539860) (lf 3326229) (lf 3326229))) (node (node (lf 778263) (lf 9297942725255005323292) (lf 778263) (lf 778263)) (node (lf 5436416071) (lf 860268902083624972) (lf 5436416071) (lf 5436416071)) (node (lf 16175194319) (lf 134155384815724) (lf 16175194319) (lf 16175194319)) (node (lf 3260743) (lf 828753598149492774) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 9518673074317735018500) (lf 3424599) (lf 9003056034351061729318) (lf 9518673074317735018500)) (node (lf 4362346525) (lf 9298113862040845713436) (lf 4362346525) (lf 4362346525)) (node (lf 1053955576127045770) (lf 909804096918732812) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 141303419314385) (lf 7748299118475156291592) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 11476770955) (lf 107212584583192) (lf 1098987168514752560) (lf 11476770955)) (node (lf 855780147877691534) (lf 7084369475098456277038) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 120410819158163) (lf 990883183862710310) (lf 120410819158163) (lf 120410819158163)) (node (lf 136905775456441) (lf 7674755336560062316552) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 10134659219) (lf 783705503087001616) (lf 8560181064089500958776) (lf 10134659219)) (node (lf 9076653869361651925142) (lf 9298113878533520130106) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9224371956933029675210) (lf 1004418177570586674) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2023663) (lf 909804097791148044) (lf 2023663) (lf 2023663))) (node (node (lf 1269787) (lf 7822239225953552613400) (lf 1098993765584830546) (lf 1269787)) (node (lf 16980091037) (lf 105014769737770) (lf 16980091037) (lf 16980091037)) (node (lf 16040911015) (lf 1004418179181199434) (lf 16040911015) (lf 16040911015)) (node (lf 3522857) (lf 7453376399873705295892) (lf 3522857) (lf 3522857)))) (node (node (node (lf 1543577607) (lf 3309929) (lf 8117414162626811232298) (lf 1543577607)) (node (lf 56628540203047) (lf 1135002771930857512) (lf 56628540203047) (lf 56628540203047)) (node (lf 44535523106831) (lf 1098955282677751820) (lf 44535523106831) (lf 44535523106831)) (node (lf 16577880275) (lf 7305676339897124077576) (lf 16577880275) (lf 16577880275))) (node (node (lf 10537279629) (lf 107214597963816) (lf 120953527566384) (lf 10537279629)) (node (lf 11216124826914795094032) (lf 8855364992568851546158) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 64327135158293) (lf 936842187357421610) (lf 64327135158293) (lf 64327135158293)) (node (lf 16980599019) (lf 666609713886167052) (lf 16980599019) (lf 16980599019))) (node (node (lf 10182981044251920580612) (lf 9150368766067990708240) (lf 1098979471933669432) (lf 10182981044251920580612)) (node (lf 12953526455) (lf 8855392024062220468288) (lf 12953526455) (lf 12953526455)) (node (lf 139103053766869) (lf 909828286174543928) (lf 139103053766869) (lf 139103053766869)) (node (lf 17249018097) (lf 9002758786880050085908) (lf 17249018097) (lf 17249018097))) (node (node (lf 33537051025429) (lf 981868287690866712) (lf 33537051025429) (lf 33537051025429)) (node (lf 869299194305118368) (lf 1004393985495842824) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 136355549880550) (lf 1044949469739343952) (lf 136355549880550) (lf 136355549880550)) (node (lf 3326259) (lf 9002956945263654748180) (lf 3326259) (lf 3326259)))) (node (node (node (lf 13745036271623) (lf 3277173) (lf 828760191729549360) (lf 13745036271623)) (node (lf 57728185999399) (lf 1080966172666970152) (lf 57728185999399) (lf 57728185999399)) (node (lf 8781650092016033906830) (lf 891794096455729172) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16980549875) (lf 74774038839304) (lf 16980549875) (lf 16980549875))) (node (node (lf 13892706439) (lf 1080971125167358006) (lf 8117459203021131530290) (lf 13892706439)) (node (lf 133602945163411) (lf 7600923349557583544374) (lf 133602945163411) (lf 133602945163411)) (node (lf 12618104422856248573974) (lf 111057050353712) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 68727329235005) (lf 909804095509233676) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 5838921751) (lf 116557896908816) (lf 9002956967253887303740) (lf 5838921751)) (node (lf 102816351084699) (lf 1117009263874179144) (lf 102816351084699) (lf 102816351084699)) (node (lf 843877) (lf 891816086688284732) (lf 843877) (lf 843877)) (node (lf 3293449) (lf 909808493555744788) (lf 3293449) (lf 3293449))) (node (node (lf 6936696433977169445004) (lf 819740897712603164) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 12027664488512367419398) (lf 1004417075240370184) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 8389533805) (lf 120953527591004) (lf 8389533805) (lf 8389533805)) (node (lf 3506497) (lf 1044926379994775590) (lf 3506497) (lf 3506497)))) (node (node (node (lf 79791760605869320014209030) (lf 3539325) (lf 1044936275599491120) (lf 79791760605869320014209030)) (node (lf 12550758539) (lf 13825065000) (lf 12550758539) (lf 12550758539)) (node (lf 131955422773392) (lf 122605479493652) (lf 131955422773392) (lf 131955422773392)) (node (lf 16577880247) (lf 8117396129536604045320) (lf 16577880247) (lf 16577880247))) (node (node (lf 114908697059469) (lf 14631329882) (lf 8560280139982768406578) (lf 114908697059469)) (node (lf 2007189) (lf 136351656640566) (lf 2007189) (lf 2007189)) (node (lf 16644751512) (lf 134153237332016) (lf 16644751512) (lf 16644751512)) (node (lf 1056879) (lf 8560117989505461846028) (lf 1056879) (lf 1056879))) (node (node (lf 31338296188937) (lf 864774695634141208) (lf 8117504252211544850506) (lf 31338296188937)) (node (lf 12953559227) (lf 9150666041026793046100) (lf 12953559227) (lf 12953559227)) (node (lf 893029) (lf 909835982755938374) (lf 893029) (lf 893029)) (node (lf 3522841) (lf 6936804515414115024916) (lf 3522841) (lf 3522841))) (node (node (lf 1319055) (lf 837755297430192156) (lf 1319055) (lf 1319055)) (node (lf 57729259986953) (lf 747674510333100044) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040911055) (lf 6567671468958578475016) (lf 16040911055) (lf 16040911055)) (node (lf 3424585) (lf 9002857875967457067046) (lf 3424585) (lf 3424585))))) (node (node (node (node (lf 1204363) (lf 3490139) (lf 936842186350526506) (lf 1204363)) (node (lf 10805813401) (lf 136349911810076) (lf 10805813401) (lf 10805813401)) (node (lf 761931) (lf 945832893937762316) (lf 761931) (lf 761931)) (node (lf 140753663541456) (lf 747672308155727880) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 11476885643) (lf 927848735823216664) (lf 111057922768944) (lf 11476885643)) (node (lf 8781505959233624260750) (lf 837765193034842158) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 133605092909203) (lf 122606687453222) (lf 133605092909203) (lf 133605092909203)) (node (lf 16712114409) (lf 8560226073697495678984) (lf 16712114409) (lf 16712114409))) (node (node (lf 12013723795) (lf 79169669365776) (lf 8117477220718175928376) (lf 12013723795)) (node (lf 35737953558569) (lf 136351925076026) (lf 35737953558569) (lf 35737953558569)) (node (lf 9224371956382669815962) (lf 1044932977064927282) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1958079) (lf 936825695555420172) (lf 1958079) (lf 1958079))) (node (node (lf 6107389979) (lf 9150404799263056248856) (lf 1099005860212736104) (lf 6107389979)) (node (lf 516151) (lf 122608834625599) (lf 516151) (lf 516151)) (node (lf 9076870068535266164902) (lf 1044946177043005514) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3309867) (lf 7748542319452104507412) (lf 3309867) (lf 3309867)))) (node (node (node (lf 4765048839) (lf 3260781) (lf 891806191956049962) (lf 4765048839)) (node (lf 127005875364007) (lf 927841584031383592) (lf 127005875364007) (lf 127005875364007)) (node (lf 131405666967755) (lf 860280997248581652) (lf 131405666967755) (lf 131405666967755)) (node (lf 16309182643) (lf 8117333079141820743688) (lf 16309182643) (lf 16309182643))) (node (node (lf 3154255887) (lf 116561319460904) (lf 134148204101680) (lf 3154255887)) (node (lf 32439284424723) (lf 119858445107246) (lf 32439284424723) (lf 32439284424723)) (node (lf 7852433429) (lf 1044940128319766570) (lf 7852433429) (lf 7852433429)) (node (lf 16846315707) (lf 7453151215494289850380) (lf 16846315707) (lf 16846315707))) (node (node (lf 10268876947) (lf 9150404794865009737744) (lf 891816087560699964) (lf 10268876947)) (node (lf 12953526425) (lf 119859653066816) (lf 12953526425) (lf 12953526425)) (node (lf 138553297944788) (lf 945860937456959544) (lf 138553297944788) (lf 138553297944788)) (node (lf 3162371) (lf 7305676346494193844244) (lf 3162371) (lf 3162371))) (node (node (lf 51131384569877) (lf 1134990677303164952) (lf 51131384569877) (lf 51131384569877)) (node (lf 1153027620231119008) (lf 74773166424072) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1925227) (lf 990907379560972370) (lf 1925227) (lf 1925227)) (node (lf 3277113) (lf 1044916484659019796) (lf 3277113) (lf 3277113)))) (node (node (node (lf 40133852209159) (lf 3375481) (lf 936846584397054000) (lf 40133852209159)) (node (lf 57727649128457) (lf 954868679756480552) (lf 57727649128457) (lf 57727649128457)) (node (lf 5436465169) (lf 1004413777510744084) (lf 5436465169) (lf 5436465169)) (node (lf 16980549845) (lf 7453286321284087955464) (lf 16980549845) (lf 16980549845))) (node (node (lf 26939175854089) (lf 13087801408) (lf 8117477217419641045042) (lf 26939175854089)) (node (lf 16443187379) (lf 9150449851752004452406) (lf 16443187379) (lf 16443187379)) (node (lf 16577650887) (lf 114355585286192) (lf 16577650887) (lf 16577650887)) (node (lf 139105067245789) (lf 76973062094860) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 14429659287) (lf 131951059927056) (lf 1044938474891575356) (lf 14429659287)) (node (lf 7010609527555859234970) (lf 16643981384) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 13060808272824844976162) (lf 945860937725395004) (lf 13060808272824844976162) (lf 13060808272824844976162)) (node (lf 3457297) (lf 1044916484390125588) (lf 3457297) (lf 3457297))) (node (node (lf 8117414157133615890572) (lf 10469310492) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 127008023109831) (lf 1044909887320743944) (lf 127008023109831) (lf 127008023109831)) (node (lf 7584210991) (lf 1099000919389798492) (lf 7584210991) (lf 7584210991)) (node (lf 3195205) (lf 7305712385186817523750) (lf 3195205) (lf 3195205)))) (node (node (node (lf 83572548509830) (lf 3441023) (lf 909830483788398640) (lf 83572548509830)) (node (lf 1400973) (lf 1080980466318344232) (lf 1400973) (lf 1400973)) (node (lf 63228026216531) (lf 105014500917286) (lf 63228026216531) (lf 63228026216531)) (node (lf 9150697582724241866934) (lf 7305757404690416893960) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 114909770817677) (lf 684626310882066448) (lf 9003056040948131495986) (lf 114909770817677)) (node (lf 31339772796951) (lf 864793387868880954) (lf 31339772796951) (lf 31339772796951)) (node (lf 104576584825608357357961242) (lf 1004403883919212594) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 974959) (lf 7453331359479384997900) (lf 974959) (lf 974959))) (node (node (lf 84122774184073) (lf 963853888912687128) (lf 8560280153176907939914) (lf 84122774184073)) (node (lf 12685107357) (lf 138552827412566) (lf 12685107357) (lf 12685107357)) (node (lf 7986815079) (lf 1004418178912763974) (lf 7986815079) (lf 7986815079)) (node (lf 3359007) (lf 7748461254658811691028) (lf 3359007) (lf 3359007))) (node (node (lf 1269903) (lf 9150422815860589019164) (lf 1269903) (lf 1269903)) (node (lf 57729796874249) (lf 105012756086796) (lf 57729796874249) (lf 57729796874249)) (node (lf 1974385) (lf 7453115184498247565320) (lf 1974385) (lf 1974385)) (node (lf 3244363) (lf 7674755353052736733222) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 872488965) (lf 3162467) (lf 6936777505910978658346) (lf 872488965)) (node (lf 12953329817) (lf 819750793317302312) (lf 12953329817) (lf 12953329817)) (node (lf 7315480589) (lf 1004423672578670604) (lf 7315480589) (lf 7315480589)) (node (lf 7986913395) (lf 7305658325498614562824) (lf 7986913395) (lf 7986913395))) (node (node (lf 1155085) (lf 107212853018652) (lf 1044949469739221040) (lf 1155085)) (node (lf 35737416622097) (lf 864786790799114286) (lf 35737416622097) (lf 35737416622097)) (node (lf 8929188018558074372242) (lf 105014769352746) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 17249018041) (lf 9002956938666584981512) (lf 17249018041) (lf 17249018041))) (node (node (lf 14161436819) (lf 1116971880478474256) (lf 8560226100085774745656) (lf 14161436819)) (node (lf 66524279136297) (lf 954868679756546112) (lf 66524279136297) (lf 66524279136297)) (node (lf 51133398294557) (lf 122607492759602) (lf 51133398294557) (lf 51133398294557)) (node (lf 8658067569) (lf 1044912086612508684) (lf 8658067569) (lf 8658067569))) (node (node (lf 14698127515) (lf 9297996766251510611992) (lf 14698127515) (lf 14698127515)) (node (lf 1564855) (lf 860264503768612872) (lf 1564855) (lf 1564855)) (node (lf 66528037642281) (lf 111057922941002) (lf 66528037642281) (lf 66528037642281)) (node (lf 3506479) (lf 7748569341049868779540) (lf 3506479) (lf 3506479)))) (node (node (node (lf 13355786375) (lf 3375473) (lf 909820590465564714) (lf 13355786375)) (node (lf 126456052433063) (lf 12214255656) (lf 126456052433063) (lf 126456052433063)) (node (lf 131405532717255) (lf 860285395295158292) (lf 131405532717255) (lf 131405532717255)) (node (lf 112434676557187077582389332) (lf 801715503818473480) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 5301985295) (lf 878301994572759086) (lf 7748479285549995622450) (lf 5301985295)) (node (lf 11289920813158002606098) (lf 138550143057966) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 134705007206611) (lf 122606955888682) (lf 134705007206611) (lf 134705007206611)) (node (lf 9298289549712696230074) (lf 9002677717688710758412) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 10537345173) (lf 7822284257551779889168) (lf 8560199080687033729084) (lf 10537345173)) (node (lf 1116998273120780440) (lf 138551351017536) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 138553297895580) (lf 1044940129259290680) (lf 138553297895580) (lf 138553297895580)) (node (lf 3260675) (lf 8117333085738890510356) (lf 3260675) (lf 3260675))) (node (node (lf 86322065875085) (lf 117657945423896) (lf 86322065875085) (lf 86322065875085)) (node (lf 696393) (lf 1004403881100640264) (lf 696393) (lf 696393)) (node (lf 7181262891) (lf 115455969452114) (lf 7181262891) (lf 7181262891)) (node (lf 3506491) (lf 765703203366191142) (lf 3506491) (lf 3506491)))) (node (node (node (lf 22541666230281) (lf 3506553) (lf 97863783039024) (lf 22541666230281)) (node (lf 1400875) (lf 1116998268757737512) (lf 1400875) (lf 1400875)) (node (lf 5436416017) (lf 945837291984273428) (lf 5436416017) (lf 5436416017)) (node (lf 8121147447) (lf 8560090965708674318344) (lf 8121147447) (lf 8121147447))) (node (node (lf 26940249612297) (lf 1597512) (lf 7748569357542543196210) (lf 26940249612297)) (node (lf 16443138197) (lf 1080963973643829302) (lf 16443138197) (lf 16443138197)) (node (lf 9076798001593970114710) (lf 120959097602096) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 139104664395965) (lf 8560090967907697573900) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 14429642887) (lf 6862891440528599253016) (lf 7748542346939895201862) (lf 14429642887)) (node (lf 1548349) (lf 119860592590926) (lf 1548349) (lf 1548349)) (node (lf 1990891) (lf 990895278490615868) (lf 1990891) (lf 1990891)) (node (lf 3195157) (lf 7305712375291212873748) (lf 3195157) (lf 3195157))) (node (node (lf 221207) (lf 6862972507520915324956) (lf 221207) (lf 221207)) (node (lf 963883583311200390) (lf 1098953083654234120) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 7449731119) (lf 1099005865245966440) (lf 7449731119) (lf 7449731119)) (node (lf 3342661) (lf 7453313359374526644262) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1138699) (lf 107212047712272) (lf 1044938474622779440) (lf 1138699)) (node (lf 1433647) (lf 1117010363385823272) (lf 1433647) (lf 1433647)) (node (lf 12470404365078758055954) (lf 1004403883113906214) (lf 12470404365078758055954) (lf 12470404365078758055954)) (node (lf 13872528070710259515496) (lf 8117414143935113560072) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 936836693155233932) (lf 8855121781696298680336) (lf 7674692312553558081592) (lf 936836693155233932)) (node (lf 93696104730989123407757334) (lf 9150449853951027707962) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 121510733439131) (lf 891817741525762098) (lf 121510733439131) (lf 121510733439131)) (node (lf 2105591) (lf 9002857861673805905932) (lf 2105591) (lf 2105591))) (node (node (lf 88520954912905) (lf 1116976278524985368) (lf 1098989367538319434) (lf 88520954912905)) (node (lf 1581245) (lf 9298239996915272777818) (lf 1581245) (lf 1581245)) (node (lf 7449927719) (lf 108858899685446) (lf 7449927719) (lf 7449927719)) (node (lf 3522847) (lf 9002839851673342902292) (lf 3522847) (lf 3522847))) (node (node (lf 1564823) (lf 105563585773596) (lf 1564823) (lf 1564823)) (node (lf 7181295691) (lf 1004400582834143244) (lf 7181295691) (lf 7181295691)) (node (lf 62129722499121) (lf 8559919828922833928200) (lf 62129722499121) (lf 62129722499121)) (node (lf 3539279) (lf 936839989206581286) (lf 3539279) (lf 3539279)))))) (node (node (node (node (node (lf 90119) (lf 3293523) (lf 990883184735125542) (lf 90119)) (node (lf 1318945) (lf 1134992876326420508) (lf 1318945) (lf 1318945)) (node (lf 120410416439435) (lf 891789698409218060) (lf 120410416439435) (lf 120410416439435)) (node (lf 111225898279995991730552880) (lf 6567707497755597504520) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 5033517067) (lf 963877532305375248) (lf 990900775847247920) (lf 5033517067)) (node (lf 91277957943850287122137102) (lf 1117024657037197352) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 133605092925651) (lf 936839988334166054) (lf 133605092925651) (lf 133605092925651)) (node (lf 136905775554793) (lf 8560181037701221892104) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 3422724115) (lf 7084252365015470014480) (lf 7453376419664914595896) (lf 3422724115)) (node (lf 100617327796375) (lf 116560715481146) (lf 100617327796375) (lf 100617327796375)) (node (lf 120410684874907) (lf 936846585403932722) (lf 120410684874907) (lf 120410684874907)) (node (lf 2056431) (lf 7674755338759085572108) (lf 2056431) (lf 2056431))) (node (node (lf 12416458905) (lf 6863008534118911098904) (lf 1098992666073202768) (lf 12416458905)) (node (lf 139101174472861) (lf 105012756471820) (lf 139101174472861) (lf 139101174472861)) (node (lf 15638257863) (lf 936859779543466058) (lf 15638257863) (lf 15638257863)) (node (lf 3309863) (lf 8560136008302017871892) (lf 3309863) (lf 3309863)))) (node (node (node (lf 172037) (lf 3178857) (lf 7453313361573549899818) (lf 172037)) (node (lf 417827) (lf 11677319208) (lf 417827) (lf 417827)) (node (lf 761869) (lf 76973062479884) (lf 761869) (lf 761869)) (node (lf 16846332147) (lf 9002758780282980319240) (lf 16846332147) (lf 16846332147))) (node (node (lf 86321394720907) (lf 1080971123422527516) (lf 115455969345584) (lf 86321394720907)) (node (lf 62125695639569) (lf 954858784151896110) (lf 62125695639569) (lf 62125695639569)) (node (lf 51132995624981) (lf 891806191083634730) (lf 51132995624981) (lf 51132995624981)) (node (lf 8389615675) (lf 9003056017858387312648) (lf 8389615675) (lf 8389615675))) (node (node (lf 10182728842672787832836) (lf 7822203192758487072784) (lf 9003002001051137835064) (lf 10182728842672787832836)) (node (lf 66524279021593) (lf 113262583201856) (lf 66524279021593) (lf 66524279021593)) (node (lf 6241820701) (lf 891813887665029176) (lf 6241820701) (lf 6241820701)) (node (lf 17249050873) (lf 6936723450620822208532) (lf 17249050873) (lf 17249050873))) (node (node (lf 14698373275) (lf 9150449835259330035736) (lf 14698373275) (lf 14698373275)) (node (lf 96718788228421268288241696) (lf 1004384089891045384) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 108807751456828358694338600) (lf 945870277333106768) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3227955) (lf 8117513229723985657876) (lf 3227955) (lf 3227955)))) (node (node (node (lf 13356032135) (lf 3539313) (lf 1044928579286925354) (lf 13356032135)) (node (lf 26940786663433) (lf 102259413696552) (lf 26940786663433) (lf 26940786663433)) (node (lf 8191291231262545068174) (lf 1004403881905946644) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 13724936103172250566740) (lf 936823494652854280) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 11745222795) (lf 107214598111286) (lf 7453376416366379712562) (lf 11745222795)) (node (lf 12550824083) (lf 9150422830154240180278) (lf 12550824083) (lf 12550824083)) (node (lf 1098999269653364884) (lf 105015977410608) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 70926889558077) (lf 828739301008605196) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 1237015) (lf 9664266256) (lf 9002947960054632546364) (lf 1237015)) (node (lf 32439015923739) (lf 981901273039798344) (lf 32439015923739) (lf 32439015923739)) (node (lf 1827035) (lf 1098979471933562936) (lf 1827035) (lf 1827035)) (node (lf 3178761) (lf 828743699055116308) (lf 3178761) (lf 3178761))) (node (node (lf 121506840682637) (lf 138548666662936) (lf 121506840682637) (lf 121506840682637)) (node (lf 47834058006599) (lf 909801897895477256) (lf 47834058006599) (lf 47834058006599)) (node (lf 15772246187) (lf 1044956072647655516) (lf 15772246187) (lf 15772246187)) (node (lf 3408193) (lf 891803990382477350) (lf 3408193) (lf 3408193)))) (node (node (node (lf 79791760533807327459983364) (lf 3391869) (lf 936849882931986480) (lf 79791760533807327459983364)) (node (lf 12550791339) (lf 131948912115752) (lf 12550791339) (lf 12550791339)) (node (lf 14027440272) (lf 1044916484390510612) (lf 14027440272) (lf 14027440272)) (node (lf 16712130775) (lf 7453313342881852227592) (lf 16712130775) (lf 16712130775))) (node (node (lf 82209907429036952849072136) (lf 1117005970372755534) (lf 8560235103986494619698) (lf 82209907429036952849072136)) (node (lf 16443187349) (lf 117659958689846) (lf 16443187349) (lf 16443187349)) (node (lf 16644751572) (lf 12818677808) (lf 16644751572) (lf 16644751572)) (node (lf 1139548161054572732) (lf 7453313345080875483148) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 31337759301641) (lf 783709901133512728) (lf 1044943972449714246) (lf 31337759301641)) (node (lf 1423205656265465914) (lf 119860995244116) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 7852597349) (lf 122608163848252) (lf 7852597349) (lf 7852597349)) (node (lf 3375385) (lf 8560090972305744085012) (lf 3375385) (lf 3375385))) (node (node (lf 86441664369572614215221262) (lf 7084369465202851627036) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 7047028807) (lf 666609717040283660) (lf 7047028807) (lf 7047028807)) (node (lf 16175194287) (lf 5460866824533992112136) (lf 16175194287) (lf 16175194287)) (node (lf 3293511) (lf 7305757421183091310630) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1138823) (lf 3490135) (lf 1098969576329019430) (lf 1138823)) (node (lf 2214797329) (lf 117658213859356) (lf 2214797329) (lf 2214797329)) (node (lf 1053962173196812426) (lf 1004413776973873164) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 1153054011731804368) (lf 8117233999950018412552) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 13624254603) (lf 878297595049787416) (lf 936859778536783920) (lf 13624254603)) (node (lf 1071961176664260774) (lf 7822239238048180518958) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 133604958691475) (lf 1044926379995160614) (lf 133604958691475) (lf 133604958691475)) (node (lf 16712130745) (lf 8560199052099731406856) (lf 16712130745) (lf 16712130745))) (node (node (lf 10403094675) (lf 819734300642836496) (lf 891813888537444408) (lf 10403094675)) (node (lf 9076653869361651826838) (lf 117660227125306) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8191345281055680184474) (lf 990896933328093234) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2023647) (lf 9002920912068589207564) (lf 2023647) (lf 2023647))) (node (node (lf 3959660571) (lf 8043600154838469885976) (lf 1044956067077619804) (lf 3959660571)) (node (lf 16980091037) (lf 105015306608690) (lf 16980091037) (lf 16980091037)) (node (lf 16577781959) (lf 990902975072010314) (lf 16577781959) (lf 16577781959)) (node (lf 3162411) (lf 7748524305053594992660) (lf 3162411) (lf 3162411)))) (node (node (node (lf 2617319431) (lf 3342697) (lf 846770195682263082) (lf 2617319431)) (node (lf 88859811084653856798556166) (lf 837769590141796392) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 100949364644900102929465358) (lf 1099000914021089292) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16577880243) (lf 7453250292487068925960) (lf 16577880243) (lf 16577880243))) (node (node (lf 85771571798154) (lf 107215269134376) (lf 1098999263142838320) (lf 85771571798154)) (node (lf 11216124835161333678096) (lf 116559910174766) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 7852499029) (lf 945860936517435434) (lf 7852499029) (lf 7852499029)) (node (lf 16980599003) (lf 6567707499954620760076) (lf 16980599003) (lf 16980599003))) (node (node (lf 10182981046450943836164) (lf 9297942718657935556624) (lf 7674737350748855124028) (lf 10182981046450943836164)) (node (lf 12416639129) (lf 9150539929242110165056) (lf 12416639129) (lf 12416639129)) (node (lf 121510733455517) (lf 936853738202202168) (lf 121510733455517) (lf 121510733455517)) (node (lf 17249018049) (lf 765693303735009300) (lf 17249018049) (lf 17249018049))) (node (node (lf 33537319477269) (lf 10201137176) (lf 33537319477269) (lf 33537319477269)) (node (lf 1153027620231151800) (lf 860280996443275272) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16108036326) (lf 114356457824336) (lf 16108036326) (lf 16108036326)) (node (lf 3359031) (lf 8560280123490093989908) (lf 3359031) (lf 3359031)))) (node (node (node (lf 22541129293831) (lf 3309941) (lf 846774590507466800) (lf 22541129293831)) (node (lf 57727112241161) (lf 1135009369000722472) (lf 57727112241161) (lf 57727112241161)) (node (lf 1712209) (lf 1004411578487455764) (lf 1712209) (lf 1712209)) (node (lf 16443662549) (lf 1098953083654111240) (lf 16443662549) (lf 16443662549))) (node (node (lf 13892968591) (lf 1116999922186387510) (lf 8560181060790966075442) (lf 13892968591)) (node (lf 1089973376620322962) (lf 7822284278442500816950) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 14430134471) (lf 122609103093808) (lf 14430134471) (lf 14430134471)) (node (lf 68726792364093) (lf 936825693676109836) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 10268893331) (lf 8855391997673941401616) (lf 8560280145480326545468) (lf 10268893331)) (node (lf 138001260109995) (lf 14362001480) (lf 138001260109995) (lf 138001260109995)) (node (lf 942181) (lf 1004411581171810364) (lf 942181) (lf 942181)) (node (lf 3326217) (lf 936830091722620948) (lf 3326217) (lf 3326217))) (node (node (lf 8117414157133615939732) (lf 837755296490520604) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 12027736546106405347334) (lf 945830694914506760) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 13429788193594314408036) (lf 122610311331932) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3522881) (lf 91266713255974) (lf 3522881) (lf 3522881)))) (node (node (node (lf 79791760605869320014209028) (lf 3359103) (lf 101162317971504) (lf 79791760605869320014209028)) (node (lf 129204361715851) (lf 1080977167783411752) (lf 129204361715851) (lf 129204361715851)) (node (lf 16107839632) (lf 1098983322371915796) (lf 16107839632) (lf 16107839632)) (node (lf 16577781975) (lf 8560117987306438590472) (lf 16577781975) (lf 16577781975))) (node (node (lf 114908697059465) (lf 16107724912) (lf 990889781804892210) (lf 114908697059465)) (node (lf 1098981675520901268) (lf 138550679928886) (lf 1098981675520901268) (lf 1098981675520901268)) (node (lf 16644735128) (lf 134148203995184) (lf 16644735128) (lf 16644735128)) (node (lf 1056863) (lf 828739304498331660) (lf 1056863) (lf 1056863))) (node (node (lf 10330320810210796666888) (lf 83567715876888) (lf 8560226109981379395658) (lf 10330320810210796666888)) (node (lf 106115557187741) (lf 119861129461846) (lf 106115557187741) (lf 106115557187741)) (node (lf 958565) (lf 936857580520210502) (lf 958565) (lf 958565)) (node (lf 3375389) (lf 7305739396888977145876) (lf 3375389) (lf 3375389))) (node (node (lf 1564833) (lf 7822257242551085383708) (lf 1564833) (lf 1564833)) (node (lf 7047094345) (lf 1004393985764278284) (lf 7047094345) (lf 7047094345)) (node (lf 16040911023) (lf 6789032397843495747592) (lf 16040911023) (lf 16040911023)) (node (lf 3457353) (lf 8560181054193896308774) (lf 3457353) (lf 3457353))))) (node (node (node (node (lf 1597579) (lf 3539291) (lf 990885382684278826) (lf 1597579)) (node (lf 10805813393) (lf 138548935098396) (lf 10805813393) (lf 10805813393)) (node (lf 893003) (lf 1004418175020449804) (lf 893003) (lf 893003)) (node (lf 1153054011731804368) (lf 6567788562548890320904) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 13624369291) (lf 963877532842246168) (lf 1098989367538040880) (lf 13624369291)) (node (lf 35737416622121) (lf 102266258800686) (lf 35737416622121) (lf 35737416622121)) (node (lf 133605361344659) (lf 1098983323579875366) (lf 133605361344659) (lf 133605361344659)) (node (lf 16712114361) (lf 936823496532164616) (lf 16712114361) (lf 16712114361))) (node (node (lf 14161207443) (lf 954842291477217296) (lf 8560199078488010473528) (lf 14161207443)) (node (lf 35737953558553) (lf 138550948364346) (lf 35737953558553) (lf 35737953558553)) (node (lf 1810525) (lf 97863783145522) (lf 1810525) (lf 1810525)) (node (lf 9445859000902036996286) (lf 9002947933666353479692) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 10537361555) (lf 9297978751853001097240) (lf 10537361555) (lf 10537361555)) (node (lf 516143) (lf 115461539487826) (lf 516143) (lf 516143)) (node (lf 1908841) (lf 1044946171204460618) (lf 1908841) (lf 1908841)) (node (lf 3326251) (lf 8560199058696801173524) (lf 3326251) (lf 3326251)))) (node (node (node (lf 9597689991) (lf 3309933) (lf 9002902914162754109482) (lf 9597689991)) (node (lf 127005338427527) (lf 954863182198259752) (lf 127005338427527) (lf 127005338427527)) (node (lf 114912858300559) (lf 765693306889125908) (lf 114912858300559) (lf 114912858300559)) (node (lf 9224480056519836713138) (lf 8560054936911655288840) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 5301739535) (lf 117660831105064) (lf 9002839868166017318962) (lf 5301739535)) (node (lf 63225878470707) (lf 9298140893534214635566) (lf 63225878470707) (lf 63225878470707)) (node (lf 14832804051) (lf 1044928579018416170) (lf 14832804051) (lf 14832804051)) (node (lf 16846250203) (lf 7748299120674179547148) (lf 16846250203) (lf 16846250203))) (node (node (lf 117108257235091) (lf 7084387473004291375120) (lf 9002902924058358759484) (lf 117108257235091)) (node (lf 16711688377) (lf 9298140903429819285568) (lf 16711688377) (lf 16711688377)) (node (lf 121510666338460) (lf 1004418177973239864) (lf 121510666338460) (lf 121510666338460)) (node (lf 3187075) (lf 7453250299084138692628) (lf 3187075) (lf 3187075))) (node (node (lf 51131384569869) (lf 113259898847256) (lf 51131384569869) (lf 51131384569869)) (node (lf 1630403) (lf 860285394489851912) (lf 1630403) (lf 1630403)) (node (lf 7449976939) (lf 990907373118521426) (lf 7449976939) (lf 7449976939)) (node (lf 3359035) (lf 9003056024455457079316) (lf 3359035) (lf 3359035)))) (node (node (node (lf 13745036271621) (lf 3424633) (lf 945853783786012720) (lf 13745036271621)) (node (lf 57728185999369) (lf 981890277923356712) (lf 57728185999369) (lf 57728185999369)) (node (lf 62127843434569) (lf 936830092729516052) (lf 62127843434569) (lf 62127843434569)) (node (lf 1135043461982863572) (lf 7674647250169005228040) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 26939175837705) (lf 1080971125838446656) (lf 8560199075189475590194) (lf 26939175837705)) (node (lf 1548467) (lf 9298023804341949300790) (lf 1548467) (lf 1548467)) (node (lf 14430036119) (lf 115461539381296) (lf 14430036119) (lf 14430036119)) (node (lf 139105067049149) (lf 1098955282677366796) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 12282159251) (lf 9150666003643397701648) (lf 9003056046445689634876) (lf 12282159251)) (node (lf 9224227824150620029098) (lf 16912449608) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1925351) (lf 945859282216828988) (lf 1925351) (lf 1925351)) (node (lf 3490065) (lf 81371108605972) (lf 3490065) (lf 3490065))) (node (node (lf 270359) (lf 1080949679992406044) (lf 270359) (lf 270359)) (node (lf 118211393151111) (lf 105012488142856) (lf 118211393151111) (lf 118211393151111)) (node (lf 7449960527) (lf 127556167499880) (lf 7449960527) (lf 7449960527)) (node (lf 3227973) (lf 9002812839971183280166) (lf 3227973) (lf 3227973)))) (node (node (node (lf 9664798854) (lf 3506559) (lf 936852081955274800) (lf 9664798854)) (node (lf 12684976269) (lf 1117009263874179112) (lf 12684976269) (lf 12684976269)) (node (lf 50033618214931) (lf 860285396503117862) (lf 50033618214931) (lf 50033618214931)) (node (lf 2039929) (lf 7453331357280361742344) (lf 2039929) (lf 2039929))) (node (node (lf 114909770817673) (lf 6420151563962208682000) (lf 1098976173398786098) (lf 114909770817673)) (node (lf 65424767508531) (lf 7822284280641524072506) (lf 65424767508531) (lf 65424767508531)) (node (lf 104576584825608357357895706) (lf 846774590708875314) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 974943) (lf 7674692288364302270476) (lf 974943) (lf 974943))) (node (node (lf 10268893333) (lf 981868287690604568) (lf 990902975944425546) (lf 10268893333)) (node (lf 16980091067) (lf 131956025983066) (lf 16980091067) (lf 16980091067)) (node (lf 7047274567) (lf 990900776048754758) (lf 7047274567) (lf 7047274567)) (node (lf 3440927) (lf 8117396136133673811988) (lf 3440927) (lf 3440927))) (node (node (lf 1564827) (lf 864776895194464284) (lf 1564827) (lf 1564827)) (node (lf 12101532530700077023240) (lf 122604942131212) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 62129856946281) (lf 7674476113383164837896) (lf 62129856946281) (lf 62129856946281)) (node (lf 3408207) (lf 8560199068592405823526) (lf 3408207) (lf 3408207))))) (node (node (node (node (lf 1409359877) (lf 3195235) (lf 7305712387385840779306) (lf 1409359877)) (node (lf 12953329809) (lf 837765192095219752) (lf 12953329809) (lf 12953329809)) (node (lf 761937) (lf 1044940126306500620) (lf 761937) (lf 761937)) (node (lf 7852679251) (lf 7674593206973476683784) (lf 7852679251) (lf 7852679251))) (node (node (lf 1140957195) (lf 878301993364799516) (lf 114356457701424) (lf 1140957195)) (node (lf 62126769446959) (lf 7822284274044454305838) (lf 62126769446959) (lf 62126769446959)) (node (lf 8929206032956583854226) (lf 860285396771553322) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16712016057) (lf 8560280116893024223240) (lf 16712016057) (lf 16712016057))) (node (node (lf 7748434236364146507923) (lf 1134986279256391696) (lf 936849884811231288) (lf 7748434236364146507923)) (node (lf 66524279136281) (lf 12885491776) (lf 66524279136281) (lf 66524279136281)) (node (lf 8389369947) (lf 1098983324385181746) (lf 8389369947) (lf 8389369947)) (node (lf 8658067521) (lf 9003056020057410568204) (lf 8658067521) (lf 8658067521))) (node (node (lf 12550627475) (lf 864774696171208728) (lf 12550627475) (lf 12550627475)) (node (lf 1564847) (lf 630578720997998600) (lf 1564847) (lf 1564847)) (node (lf 62129453998121) (lf 122609103372362) (lf 62129453998121) (lf 62129453998121)) (node (lf 3178801) (lf 8117504222524730900500) (lf 3178801) (lf 3178801)))) (node (node (node (lf 11208351879) (lf 3441009) (lf 9002920928561263624234) (lf 11208351879)) (node (lf 126455515504774) (lf 1080963973643681832) (lf 126455515504774) (lf 126455515504774)) (node (lf 113813078204559) (lf 801722103908155412) (lf 113813078204559) (lf 113813078204559)) (node (lf 13724936103172250681444) (lf 828737101985349640) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 9731956875) (lf 878307492130979886) (lf 8117414167024857743410) (lf 9731956875)) (node (lf 11289920815357025861650) (lf 9150666020136072118318) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 121510330785941) (lf 1098983323848310826) (lf 121510330785941) (lf 121510330785941)) (node (lf 2072701) (lf 6789149493632830849036) (lf 2072701) (lf 2072701))) (node (node (lf 117108525703317) (lf 105562780467216) (lf 909830486070214716) (lf 117108525703317)) (node (lf 1531963) (lf 9150666030031676768320) (lf 1531963) (lf 1531963)) (node (lf 1826911) (lf 1044936275599810616) (lf 1826911) (lf 1826911)) (node (lf 3285391) (lf 8560054943508725055508) (lf 3285391) (lf 3285391))) (node (node (lf 121506572230805) (lf 119856968712216) (lf 121506572230805) (lf 121506572230805)) (node (lf 827465) (lf 860290892048072712) (lf 827465) (lf 827465)) (node (lf 16040943819) (lf 122609640243282) (lf 16040943819) (lf 16040943819)) (node (lf 3178813) (lf 9002776811174164250662) (lf 3178813) (lf 3178813)))) (node (node (node (lf 40133852274697) (lf 3539321) (lf 1098976173398310960) (lf 40133852274697)) (node (lf 32438747488267) (lf 1135012667535654952) (lf 32438747488267) (lf 32438747488267)) (node (lf 7583965201) (lf 1004418175557320724) (lf 7583965201) (lf 7583965201)) (node (lf 7986798647) (lf 801715507710803976) (lf 7986798647) (lf 7986798647))) (node (node (lf 44533509398537) (lf 131954482479176) (lf 8117504239017405317170) (lf 44533509398537)) (node (lf 1548473) (lf 1116992771199664182) (lf 1548473) (lf 1548473)) (node (lf 16711868629) (lf 120952655151152) (lf 16711868629) (lf 16711868629)) (node (lf 1153060609606975708) (lf 801717706734059532) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 14429905047) (lf 7084252369413516525592) (lf 8560199086184591867974) (lf 14429905047)) (node (lf 35738222026781) (lf 131955220676686) (lf 35738222026781) (lf 35738222026781)) (node (lf 1925315) (lf 1004423675799896124) (lf 1925315) (lf 1925315)) (node (lf 3227925) (lf 7453286327881157722132) (lf 3227925) (lf 3227925))) (node (node (lf 221199) (lf 7084333436405832597532) (lf 221199) (lf 221199)) (node (lf 1035941177349128326) (lf 1098983321566609416) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 110620845065368920025317422) (lf 1099005860212703327) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 3162439) (lf 7674674288259443916838) (lf 3162439) (lf 3162439)))) (node (node (node (lf 2885787659) (lf 878297594512916496) (lf 103361341259824) (lf 2885787659)) (node (lf 26941189349415) (lf 14630469672) (lf 26941189349415) (lf 26941189349415)) (node (lf 12470512451469814947858) (lf 860290894061338662) (lf 12470512451469814947858) (lf 12470512451469814947858)) (node (lf 13872528070710259515448) (lf 8560136001704948105224) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 936836693155233928) (lf 9150269686876188377104) (lf 8117414170323392626744) (lf 936836693155233928)) (node (lf 101717107957927) (lf 9298023806540972556346) (lf 101717107957927) (lf 101717107957927)) (node (lf 138003542139083) (lf 1004411580500721714) (lf 138003542139083) (lf 138003542139083)) (node (lf 2105583) (lf 7674737324360576057356) (lf 2105583) (lf 2105583))) (node (node (lf 10805780629) (lf 1134990677302902808) (lf 8560280156475442823248) (lf 10805780629)) (node (lf 12953559197) (lf 136355548954736) (lf 12953559197) (lf 12953559197)) (node (lf 7986798663) (lf 122608834936902) (lf 7986798663) (lf 7986798663)) (node (lf 3162407) (lf 7305757411287486660628) (lf 3162407) (lf 3162407))) (node (node (lf 1826967) (lf 8855301932278463594524) (lf 1826967) (lf 1826967)) (node (lf 5302214667) (lf 860288693293219852) (lf 5302214667) (lf 5302214667)) (node (lf 62129454063665) (lf 630578721870413832) (lf 62129454063665) (lf 62129454063665)) (node (lf 3162451) (lf 9002947947960004640806) (lf 3162451) (lf 3162451)))))))
set_option maxRecDepth 524288 in
private def p33278 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x47561cf91d4a3930e6c8e451b18a6246c2147c39f051d0a561cf8294889b152c226450d8a8e1432208c3b90821102e1dc840a88130ee420444478a96111a222c54b0889112e2a5844a86170e74185430f873a0c3a188c39d062112661dd849886af0e6c1ab435587360d52250c3bb0941126e1dd849a87c30edc1f044dd8a921372184c39d06110c361ce830c87c70edc1f143df876e0f7a1edc3b707b50f761db83dc881b0ee4206440f8772103a24fc3bb093d0ebe1cc83ae87630e641d843ad87320eb228ac5470a2914462a385108a1f151c28745138a8e144a8d5c3b923554a2e1db928aa50b0ccc942526187764982911c219244547861ce91e0a55f041c15e921b025d4ab607f803f047d1da642c8768852308ec120858d05214aae14680cb018601ca954c02707854a9e56a812ea54b042493a478b90b21e2a407c81b101d1ec642c87b0a54741bc3659070a543179c308529f80ba38fa94ec21b01fd4a6e02e8e40a533190c94bc3c3252b1f6c4274f2d820e49d2794cf291e594a4e10c83b2a5231d8c427528f807e4a2411f528d8b221624350528b808e164c1f152898196031c00d52878ab6004c11f5285873a19a40a9830c9da33d4c83d81b11da14946942925112de0c5c519525186424942942c99f15960c6c528449d87761272794c4a9096a3ca2941c39f01864752940c1a5017e08123b9c7d10ee549fe10d818aa4fb1ac41ab527b8a92139a93bc5890b61383e2f185e10ac537ee1ce81530611215e42c8856931326246fd896d063225a26fdc325063e28c24c4c327063a0c8c4c44de7a4ee37ec0da81b71bcd37ee70781b11bf549e62c485aca4ef382c6f881b31cf93c3e20b84291e1d46267d984ab231149d6013812d15ab48a41e1449d8c6a12724cacad5132949ce0cc80ab0399453639486e09e5b3cb425590029f173e2c255914ca4e33d6425590a8893b047424e526f8ab6004c120435987360d62936c1e903e6062a935c03b00e51e5e3e1879695ab2b54190831714812b5652e831b15a9269e0f881ff031526564ca897d062a269a934c113093d499e0098072a4cb497c931c03b048149862a385490931497e2c8858d0e2d49761338356857b089c15e525b842a062a92cc3bb0226127292bc6b106b1495639583b0a4a70eec24e525193160c544cf524f8aee00c42d3924d80d6492e416874d90321d32924c18100f1491e187815302b601e2922c3b70b0e0f7a921c589047949061cc821d07020ec21adc39b06b548fe1cd86b106b548f610b80ad01f90a4e1cf8292a4770e6410c83aca47315a42d35237851e48d62f785eb0ac548ce112807f04c93c267849233082e3c6a919c4151e1148c61f9856907853c2678684251e1148be9178e3f01b23b1a917c0db01be37ba916c225010e09923edc8190fb51d8e40c8762a4570c9c32152298fba1d963e18764a44f155c2ac86bca35f164c8d75225818603f2911c38724431cac1d9521f8e3e0e9a90ec21f07651ba605680ab0dd200fc00d521b82021d6a90cd20d0e4e1c5a90bc68d0d361c5a3d2c08704c5040643087a481f704040f680fa92470a6c1528922a42b047425042fb872a0bea909c7490fa90b3600d91b3059a0c32908c08f0815483e0ce819908151e664388798a41b1ab43558562a417030c07f5209811e103278ad09f082e423a783cf070832105c78a4f07a2e210a478352078b86102435985629d1b3a5c20b8e8c876b0e641da52058d5e14c43725203832213da224c54b019e1122900c08f081d47fe29891fd871e1b9a8fdc5c30ac547e621284271e293c467888429230147de10f80fea3eb0e6c35c85e10e2d47ce2a3839b0d761c5a0eac0c3043e03e20e9c1d303d207528f8c4b5020e04ba8f7c581006a0f428f6c0950ab6155c138819f00351d264318748a3d7179c30a51e98d621c5a8f3c7370fa547962aa883110c22072259c6c9096619123ebc7d71067214c41951e38d96191239fc73f109a19128f0c67302be0c328efc4ad021204ba3b0c61f02121202348c83b0ec11a1e34386910e2d47760a5865b23b705cc34191d98ed6206c42e51d78bca18528eac5e70525474e34591d18d321c5a8e6c3b92399473e2c483030c33010c12046138c261bfc30c51cd8b8e026420651cba3963e2c1728f6ca3970bac16f8f7ca3931ae41ab51c7821e043410251bf8f4a2184424477fa37e1dfa224c5f1089147161cf8290a32f152c2f8844c8dd306f40e180ab040a04348cb46e78dce1bec3745197815e006c0de81c3232d470e022801a8fcf054c197818a8f13152c22447458e8a1e223efc8190fcd1cde39b87dea3831f7c8dfc861104d1e3e430878ea37b055410248058e7e2012414c577079d1cee39d88288f531cfc3d447e18e761f823c0c8630f010a361cf828ca37721843bf51b98f4e1e4e4298792a36f15e42d3475590861d528dac15902ba006a8d9c15b02ae006a0a8c151029e006a1d9c399076546c6357819d0a2146be023824090cb1edc438886487530e441d451ad8bfe17f489451ab8332067420751a9883210a488c51a787721064214913ea34b1c0c37d819b06b1468e8d185fd0bf241f28d1d07f0bfe45528d0d1a120ba17fc87951a18bfa17e482d519fa3362d4c8cec45d08a2252a8cdc45b08a62d128ccc7030e0200fc8cbc0430409) (ReplayFast.packedGroup 6 0x9444a28b4117532ea4079861497d72fac64853ad86320c5c9d54beb88522faa915c621020e4eb415e87ab02021d8c424922b02594eb618d831d275704b49488642a7530d0415f53a787da15dc9d2c03107a14e8e26793a18b0e0f829cfc623021611fa9cec6210c854e6e1ce839f273300ec11d492388c6248a972c72504260aa49725397892a1372317c6330c5d4e5635386d2a667006c9449332a727192c91a5315817a4c529c8c6fd0e1a18429c7c21d0759470e102811723854e360d386bb0a214e2e05f80c100354e260cc8197270f01c400d52c1a5820eaa9c2c18f0d4e0d229c1c67106210e0e1c183b2a6cf19840a682fc83ab087c06181d526ce47129c0c14b0cb6132a9bfc3e921114dd610f9374a6fb0cdc39783b4a5b70d8c96d537b86fa4c8a9a4c36326914de68d9801b05860c329b3c6ff26cd075613a81d4a6ef0c7c0a4865d05f94dd61be83aca6e7166c54052d9831e0d8c35392d8a6d3057c26e41d583aa4da406186ff052600ec10f837d075a0cd403c5371832e07328bbcf09083210a48bb41178236045c102536f890a13b29b6c44d08c94dae0a181cca6d3087c9b3c37d07654d960078078a6c70e043bc536183360dd40e6535f83360d6a9aec6b50d72158a9adc05f24414d662f880cf08954d5e1a593558f721f1a91fc37b247d4b663db834a8d531aa496c5353819608cc1494137826e006a3aac75501c94d062f89340a6a34a04234534f80be05ca9a6c1dd06954d2e35286d2a66b4cd40dc53498b9a4b6a9a3c52b14294d169448292a6870eec1dc850ea683033c149533f8336073a97cc77502e51fe697c87f88ffb1ddc3fe533d8342081299dc513267307d43c453378ee606ea99ac7710f794b6e0c786a725b606ea3bac7690ee94cce13491c4a66307d4289532f8e76207a981c36d26054a060679280a65b1d043ca532b83ea03fa994c0bf01f94c9e10a81d087530ea4992c1bb0ee21f32788c5cd1e214c1639491eaa6074c1413383b303d207b498152df8e0e4b7a991c73124394c863d4873ca603063c980531f832e066400d530186c64c02910c14902e51de610f92208eab1d543bc47f790221fda98ec59f00c2265291fc19b247d4c6e37e87050dc94c663358716a62f0fec98ac5dd085d18be3178716a6270864988c73107654c3e37f8292a61b00f403a530b8b8a09c2788c0b50baa3c42984c18f06be06ea983c3650e3e0ea2982c2670df61bfc1ad81f525bd4c0e96f870706b54c06353834aa37b15248de52ff8e3e4bf61d486d310761f1a97dc13300354be640684cca5ef017c07346098162077c30452f583f6062a27bc6a907f613da979c26b0b914bc68d9830ea5df1aec28a52ed8152006a975c21b01f14ba60a9830ca5cf0a7405a92e587524b0407252e3818203fa970c0c325bf099c8e252dda572181296dc6d30ee71dcc43652d9832a13da91ec0c324794b5e0a9830ea5ab00ec11f52d38b1208fa968d2c107514b3e0ce8512a59b164c1f052cb8322148c35284f6a593069c35d8512a58f04940dc46ed8eda205a304c34b04ba4712301c6090dda180a962c20d25871c941d452c18eae1f3295fc0c323894af606192b0a577210430352b98f9e211a95bc3c707ed4ad69018076a567030c13392b18bce4712940c5f1238949762ee8286a49f162493152478b0e16c24cac0e7132a181a91bc8050fb148c63ed877aa43f1e5c3be520784320ed2901c037007208128fcc7410ef547c610e83b4904b079c4124f1181ca18144cac759108d248e2f2844a80e7003c03948778ade4a6243ac6a5103121ce14991d50bde16b2438c5e7051d0b361ce82cc90df0e749234869873e48da433c3ed249d12ce2b584b290c747e478848618a8e4a0242cc0212461214e1cf925c909b26244ca4843854e248a40dc391243d1e962de87a49033150490148158772481a3e8c02723e10ae611382b887570e441d54261844a0982132c22504c9098e112826285fb0e5417e4231844608c2117c223045d0a1e1cb828685f30e5417c42bf844e0afa15dc22705750e9e1c883a6874b0e441d244f78a8213da217c545085d1dde3e887768f9f1f443e7478d8fa21e323b6c7d10ed91d663e8875883cf206c0f3477190361dc23fdc81b0ff51fc640d88148eaf206c3ab47c390361fc23b5c81b0ed500363e1800c8f831f0c3e0474f8f861d3a3d6c7c30f591d0640c8740900f20644034841908621023f7c8430fdd203642c880c8fdb21643f6483b90d2219a408c86910211ee643487b8904321c4410474390e21d0a405c87110151ede43887b68f5f21c43d74839907621323dac83b0f691fd642987f48f47214c3d145df90c6177a3d0c8630f412076430881c8e6b218439a47ff90c21ffa37cc8730df1209643b86f8904721d437c482190de1be22efc8390bbd15564108554903f207c2aa481d903a15523bec8250aa91dee411855483cf1dec0f347798ef2079a3bbc77d03cd1dd63bb81e68e871dd40f3400d8e8600323a0c74100191cf639e800c8e731ce400647358e6a00321a4c39306910d2e1c9834a89eb150427a44cb8a86132a266c543099910c62a28430a4fb0e6c93e52558732495292bc39b24ad49a61dd9268a4830cd4920522d8b7a48b2907c3b9241d48461dc9210a42b18d490a520187724802904c3b92411)) (q (ReplayFast.packedGroup 6 0x212e084861f096a009c12f839f0732212c663824504fe32bc9d68a20995f0e741cf8a1c909716ec08484b5004e1b2c6dc8c75109e212c3b18833025a173c0b584210bea2ecc9ea8cd29827304c6aa827519ae31d46574c2b85a20b5c16d8c2b1ad2351413a93a9197d487e0b5921ea75331d46764cb9984a0b446a082d71ac609d465c8ce718eb0e8c12f8245073e0e6463a5233848a09fc1d18a20a43f0fcc93a52138ade15b416d8de0a3c700540574dc78a2a14ea6e0c36315850196017816b00c936e62568da18c3e478a6c0c27f055535e625486429a1719ec32146ed8dda05ca63ac27f144111a6219846898c30f9c6644c5180d2492c2d24bc1868231d25d4c5770b492e8e01d93e2973b18a49294867821204b212fcba9073a0e7c921825e8f2f1574138477b8d2a16aa15bd21307850ad601083c3242601a212fcba904be35e49f2939b27860e741cf823b047a4f14014800f0022155c2ac8571056a2eec5db8bc105c60b945d18bdf004e041c25a8c5102c649d215ac39b073e0e7411e85570476003c13885710ab20044014825f1af24f949cd93c31782008415b88671a1631443bd85530c4631846928ca11886351469a82eb1a460d0415a87e90e6e1e5c3e99233245a0f0c5ff8d2b09622e749004c6187360e7c1ce823d0aae08ec00782710ae21564008802927860b9416f8c6f1b0232fc6b48dc106820ad43f487370f2e1f4c919922d078630ac6d084b1240213e46e842b58e1607dc1e783d10856132420682b48ef7089c1cd839f073a08f42ab823b001e09c42b8802927861dec1e187d30e6e040440e8c6105ca0b7c6378cbf1ad2041c9d44c6187360e7c1388d2519420f3c2de842b081a34aa3bdc22707360e7c1ce823d0aae08ec00782710ae2156400880292786128c6308d251942310c25884ab1a7234d4929849f09f2132469583d10b7a1f7c3bd4c618946089c1cd839f073a08f42ab823b001e09c42b8855900220b9416f8c6f197e35a425884ab068237446e08cfd093e13e46d04c519a16089c1cd839f04e20e741cc86211b720b7c19e86772532128c25a84af095231246308c5b093e13e46288c35068233f26dcc39b073e09c46928ca1188612d41e193cb0fa5342e113839b073e09c417182ed05d234946508d451a4618841a08cfd1a561034207842b10521fa439b87ad0fa60afc1e1810b095e34d45cec4f91a71219e113802127864e6c5e0839b073e0e7411e85570476003c1388571005207f40f7816310ce3494650818b05da0ba46a28d230c420d0467e8d2b081a10ac41487e90e9e01ac12a8cc490cf058c9e1939b17820e7c1ce823d0476003c01482e305ca0b7c4338c4b27b63602433c22700420e6c2ab839f04e215c44338c35189231bc1a08621173a042c62d8cfd18a2103420784f90856318441484af0d9a340639f87e499fb16f490f922c973b0e6c1cf8271186a089c15f87ab0fbe1d041e7808708561034628486782c60e6c0839275096a32fc6b4834116010ade01093c3273635e45e0839b073e0e7411e85570476003c13885710ab2004401493c504be4f9438581f719fa33cc64f82e305ca089461e8d1f096a0f0c3e98737079e0f4421584c9081a34042de8087103a1cd423c8d0b056b494c25084b70a25097e6bc93e527364f0c381839d0e220e7c1cc8313047608f49e28029001e155c2b8825f19fa2edc0108257056a219c0b1816b109a36e461e42b5862607f40f7839d073219ec4c48dc71a3d097e1cd839f04e22f0418981fd03de0e741cc8227173a008412b93e704be01ac3a3874f105e48e433d89890632062c52282ed056e36049e58cbe84bf095c010822706260e6c381839d0e220e7c1cc816302d60c7c18b884d2472288452286a1104e0ad4176873504be30d29f3c39d14652e765d793e7173a10a45eb53e787361c5438182790c222f5c5df8bb30bf60d041298a4c9b8f0bb40c54db985da1a825e0c3e707e62f026bccdd727ca4f9c65a8225278635e49cd8bd307d200c41ce839f0b7608ec11e93c5001e155c2b88d13082e3654206840f08560f3c3f0881f0c4610946dc84f91b8d4f9e9e88d95082e375a9f2c5690ada375a9f1c18100e94f868ec817095cb0c5457253df8c4220e432153dd89f212629edc4b51e591d46018806a814b1d4405253c587360e741cf823b047a00449e253d9806205ac03553d78aae15c4904842b079d4f56079846ea7a710ac41453d187360e7c9e7c5c7013209c29e6c5fb0b494f2e2bb8737103a20a42de85bb085610346cd53c98aae10329e3c39d073e490a9e2c559059d1ce63f08738a33b46745a28455128d4f0e1ce839f2783164c0238242a77f01d49dec00f015d4eee35f853ca77310cc8e643cb8aee0f2a9dbc4f924014ed626793b3807a0f829d8c7b30ed605c29d7c1830679325e314865699230e6c1ce8c7f823a18d41674c7b830213ba63bc8330b9d31d6001800504ca46e415f4c7388c603fa5f5c16b12d92ea6385839b0e060e7c1cc8beb04ea09e463a8c73192231fc5d48c7b05ca0b4464b86e118ee1b2c1a08a4f15360a5c57f4ba997d609e463f827518e631d41cd87150e060e7c1cc83a3275e0b6c63b83411526291414c829b04a224dc5d48afaa75f31fc63a83a319221c2c38a8703073e0e6464b86e10d962a9452f82990536) (ReplayFast.packedGroup 6 0x19e4a28869710462e2c945943f175a1ecc16a8c789717333c013854d0ffa15dc2bc867928a21a5c41183c30fa6040418985750aa215c46418b8b24c62eb43d982d519fd1ece01383c30fa61ffc0808549020e49d415e816302ca0bf427587b30972203c64584cd08fd2e2e17882ff19fe041c15e48238aee15e43fe83f328aa2eb233cc5770af21ff42b885490a9619e41f983db175a320c0c494528cf3333c01385770af21ff42ba85730a9a15442b885490a964a6433c882307b6320a411c02707861f6441c864525322e2c2a4853f0a964a2c5ca88230f622f141688cfe978b009c1e187d30202041c15e937724e92e562a5854925161b0c16f8d4e971715242a58b9525162e2a3fec5790aee31f42a48bc528561ff45d68ccf0242269c645810919d5322e2a4854b19164a2c6ba4ccf8b2e1dd23fec7010a921c3c2cb87fd28621ff4659c54909da194c27447fd978a50ac2bb943f1aea32cc3fe84ab199e04242bc8c7d02c604b43b1884f19c20b6ca284ce18a9a15446854cb3830232ca667c597004e1dd25e2c5790aee2f1464181ff0e1e0c342b89263199e33843fe85770af231f45e28cff020e15245d68ceb89d21534251921e978b15c45e24ce183fe1c3c18685770af215c44d3943f24c6320a667c5970837048420d4bc58a92152c1ed4bad8a92152c5e2928b175932ce2a48cb3098a13a2659c5970e021524387943098fb15242a58d29251631f2632d1bb0e8d31063a787e88eeb106c636841b0a961dd42a39211082e3152600cc5f283631025fbc4c30a6d106e20d87750392151c29b84c308352df6370853a956f184423247758eea2fa41718c011852308c38987010e1e2fdc12986110bf60bb43508c2f0cf62a1a20dc7090e023194a1c8c6508360bb455b8de51baa1b3c6b54ab7956e1b2436682e91acd2ade6e786cb05d2357a20dcc650eea308c38987090e0207c40fc861108362adc6678c1d1b9e09e413a85fb0766357c659835b16822c641d1834119e92ade38982030e0207c42a38b7d0bf630a413c82750766471455b8b36999f106c2a48547170217ec614944f04f209d4a258d67197a367ca2b822507764854a0f8d1d0c360d042b48cfc8837151c2a58bf719d6338420d9211199d515e6cf84f31b7d31966328c6d0eea2fa42a3854b2422106c62a54438216188c3be5429897a50723bac429184615a4611877518da50f46df9435197a50a4a2785470a9610242da802528861f4c1e184a928bd510e11294428f0709fc3c1544f8a92152c2bc857728ad510e40e86230c3e347416e8de4a85350a41f38d7ea883130ca2747758eea510ca30863909865102a31c10b057d5186a21842928bd35ae1748d6aa8bf0bb46f2545d835614daa26d44d0fa9516e2bc802f049e08baa2cc62305e60af2a2bcd7f251632525e6c3f307ce0fbc6b8943f179951562a4818909d9510e20c8c548ffb15242a585790aee30cc9458c4e8eeb109ca21442f8ffa10ba0b7c77502dd33d616c82e319e9514e01d8078a8a315242a58c9b25163612a0fc5490a8e507aa21c4191b215106380870f2882510aa27c549030213a2a26c73b0b45512e2a3854b24210f3e01a8581079d512630f929123bd511e0798466a88b201439e54438a9213a2a18c6a109d9376e0d594309b330c9c8ee4c239846366420b8ddaa883060c350927aa87f15242a594188e7f1cfc3ec543d8a92151c2a5840b08120054a1dc55d09412ade14f8ab6a8730ba437254378a8e14d2a1ac5470a9650ce04c85c7082150c635f853a81770e3437040b9817202ec39a542f90ae1a0aa16c67709d950ae2a48547283550a62a485470a960f6c1ee8557001e1042a13c54909d950960969291a5221912611c5470a96484461184291bb54aee1d592bb0f95508e069846ca84309fc117541f822612825fec5490a8e040c0848107182e2ff431a84a0a83b18a493053e78c42041c1e187d30fba1f64080876527cd506e1dd9214a83300f41ee54178d76069c1ad541586ca0d8c4cc52fd8e3e1a9497e5413843a0cec1da52cd808e4b32a08c37724ad47a639491e8a437486c15f540f84aa4f32a06c035045d502e34f85b0a8131abc28654078aae08faa02c5c7081d500e06b90b4a80317d423753ff89de4fcc9fec72d0e2d061e0c3817b04094fee2fd8f4ca7f314d40ce853ca7ef14d429e93f5833a14529f9c4ef0cce13a29f8c57707da00c41e753ef8aee0fb42d353ed90121d9409653eb8ce64da29f4c00f081909b613681a306a91e0e11782ad0f461e0a9f3c83927cb0afc3e883630c894f2e36086c5278b20849d6c8550d054ea600a8270a427105c61243a9841a0ea26aac10b0c46120269ac00b057d34963e7885e997320e441a477d857e1eb43be4caf8e460eaa019c223010600cc0064c2b8aba195a609c107004e04b490d82bc97cb161c9da496982d625a2425ccb905b2484c648825f04460b5c1688c2b1096310c69a8bff1a4612d430f810904ea36e465088490b761ffc40e847f0ae216042648d250842105c1ed8d2f086634aa425cc2b05ae32e416d82d9242632444258be5189209d461a8c751871212e381870b0dc2304c42581090c3e12d401381ef03ee300c0e68db91092213c3ff87630902477c27881b50a763062425c25f073209d44258ca3193a1b2c12283a314bd))) (q (q (ReplayFast.packedGroup 6 0x47424f555387d239caaa8c13d24b519f641086c10cf9553e5a082a11549553632e8319285d52de01a94b68ff309fc3fc554b87ae0122aa4c92f053e25629a4c71d2691518e3109462aa8f0e2409c81cc88631c1c3868430aa8b26bc22889b6aa870f9c5d45541823a4faaa9fc373058209b2a3bc19b28ee0d62a9ec7150e2604548d4553ba25210a477655398e4a0e9aa9bc0952a4154d639183a68be70edc2f9553393fa2be41b18b3ca68f4d1c5c1553189721442a97c11302890be60a482f893db0d844f6552da28a17ec8a15527aa4e14522f9c3b90be654ae0628446aa531c8c59c46858d0a4e02a17c723285d549e289848d0a7954960608048aa4715dca0755218b8209c2a8fcd4f08c9547610b80ad01f1546e2c583daa8ff07aca3f4afb968227fc1b18afaaa330eec6755517871619348a654ef83d653baa8ac9a3041227f2a86cb1f2a1a2d4aa89c27b06b209c2247c7070e1a158431b848f003517ce2ad85f2aa2316fc206550f818a1192a86c29f1551542e29d84c6aa131c54389950781160224102550583120ed2a81c04107bd53ce0a894f300354cae0f4932aaa0316fc90454ff964e114458f40198032044c90a54fd802a0512a7dc4c1096e4852a76c1eb29d953e64329394a8df0c7ca37547386ea0b24a3954f78c9a18daa43c58b290d53d62c185aea9e704d40c546eb865e1baa33fc20d06ca206c692867e82e3049410883650a52206c3e487cd0ed21dc40b854f1861a0c2c0ad823ea9df07ec07f54ed83f603f2a75c1e9076553a60aa84e68be7157c2f95443844e510aa73c74d0f5553960cd837503bb0b041ac417183ba05c205dc7070dfe02eaa71c2d70dc1538629494dfa70a0d8c0c79334a9bb160c2d54ceb8bda33aaa6dc2c906b119fe38d863b0cfd519ea33913ea9b3066ca0854d785ca1b82a6ac3bb0c6a158aa0ec2c506194eb619792e88dd70b14974468590164eb2340c6850dd61a0298bd41d14411fdea6686128ee7034410244f789ee19863fb9316886314540f984dc829b02f40a6843083731dcc0dc4431878e198421854d3896e1452a67c4ed299e13baa68c4011039442688e83e72211533e24293eaa55b4b5495652cf8a624b3a9f0d3e10cfd53362f28466a9970fcc82054c982be0c42a63c515096e14f2989c37f2625531619a91f0a987083c48c546f8b3651baa44cdf707e63c4a3fcd489281910c63fc84308f87115c390859b0c021f0c95b5479863251e2a60c3c70cb61332a36c72128d952fe2328d66a97b00c49258ba882c3471c0b054bb8cba0c7c34151a982320812773d1a91dde105c77354b98d9e1b2c893536fa6de13baa5bc58107a552d60d3819f093d47660b991d90cfd52ce41391bb281952c63b58172908b057c18747c38f8621128b3cea507d2459aa06c581281952be73483e9221152b619b947ca95745e420c8f1ca95308341b2881aa94f119407d481190221f1aa52c117093d4cde0c89337269507760ee81b8a947516c02385f12275528626484eca93f13bc27684b709b9527652d8319147d46b68d6911f0bf64472a4dc32713495266a4c8e6f04923862a4cc255048e3f8aa4bc97b14b60c5c51f5495a2520fcc738549380721372a2dc047047d1dfe2bc945b0efe1692745ce8b07ce3a9aa47c04509ae0f827d1d48f1f4552466b58fb6a91f17fc2fe8fb49f473e8c2fd8fa0a3cb47942e7548d8cba0524412548b807600e418854898f0e1f7c8f754878872521602383dea9071ec49b3548190aa217c3d787cf05fa075c1d3542f874e50bc3e4547f83f603e2925d24b00d151f610f83b4a8f7130427754798cba1a0aa3bc2d3039951d601e9244a8e7066c1ac546f8e4251baa38c65d278951be32e946d8c021a0c42b883ea8d7030c14654698d3e16ca77ac4171de9519e20c8efaa8cb07a40fa80f8a8c345f420c8f2098cb00841f9802f28b63194034545f842e0732a2bc435241151463108876a89f00f41ef54498c42041c15f5447842e03e2a1fc10718f150e615085a4a863065c08f521f895a5122685c569243d0b362b082cc8aeb159c68544a7894e15d2032c24b00c9503e2b2940ea6b7083c9ad52e784264b9a932d39b24c92eb62b48baca3d30e6c8f45317817a4c5a27bc19509ed507e39883b49a3b19cc68e53978cd64e5a9c2c36327094c1e10693068f4b08943d24923818a248a920c72b248146c62a391b0a83b410413f8ffaa82707a40fa80fca7b313e420753698d2a49da99ec5830b0a1c5a1c1c21907050bee32e82faa613023404491c4a533005407a81c7015d485638687070c6e383a8b1c55b0b5544ee2c583de9f5f01041024e8588ba116c4aa4d6b895e12d47d74d679ad6359a6eac331047935ae1f88d6a845f15e41174d6b87e60fa48b14d679ace3a541f38e849acf0fbc1f28e869abf0fcc1f48fee9a9f152c06282049a3b12e49b44897912e158a67fc425082e44ea67ac5c7013214c42074ceb8bd2158a670c0970a02103a430c21b10c24e1c667c5472679322e3979412990708641d84c7d841a4c2263cc62105792eb61f392a8972b04240838d0c97170a9c07348238a96511a3fec45314d91ece00f93d88cf312b43214575836a1b34a24454d8aee15e4667854d094612d42559451283a322a2a6cccf0aee15e43fe83130aea15342a885490a96) (ReplayFast.packedGroup 6 0x22fe46b88bea10f42ac1f39086a35b2d5c58f8365140929be12282531fd517ceb12959d02f217cc37f870707161b8432686550dca535cade957b00e2086c38a87130e1a09eca7185c114de03bcb10820509ce56b46709591294929be07e9413018602fca894a4182a221822f9d5a32b3a03cc054838b2b7a586c07586ff0e0e1b8432694d72af65894038821b24aa1c5438985d10e1a05e410291ad2bde4994afa90892a4e17ccacb8a6f003609d408d84dd1481549ea6b838b2b7a1bfc38386e10caa55ec38696292a4d57be37f8707071657f437051ada21246b2ad1d59d076e565cb0b51adac3a46b4ad1950c9653086c09e938903992ab67698419212529067fd949d148257bc2cd8319262d29be228845b155a2ca414b8a6ea2134424ac783e522193fee12282531ff5019600f80649b7315ac6dc555f8392570aa94c20f2abd545e3909528a8e71aaca8b541d8cda5072375c66d0dd5516e35a9472a59f1abc96748458ce62112a2bc59328b54e5e2df945682b305649cb51c3876e470a217c545085d1df6113877ca63b118498e4f1188be3c42b14c3bb076e56b2b12c38b2c4a56f638386ff0b0656f437056258716535cace957b2c49589e83683e720c5589638386ff0e1a56cc27784ed0dc612dcb11c079292700f4a4955f5abea588c18e83231595528e2c694a2ac472b7c18a8b22ac4310e489d561f86420c8c4dd4f0da0de10a47634f079e0e10847864ee9ac3e10842148ee8ac3f447c2118eeeac3b41bc2109066ac3703cc309478b802201e212dc25b0f161f22786c42308263c32b0cc1190351585e01e913aac2b49a4298952eac27116c5404b5f88b611445af55cd80765732ae0c52116cd55fe04b85070351462e8c584ab1f6d4a5e2b78027096a4a5c3235271ab8255fc93847fd8ffa2a02b08c4b1095e3d62b07c297054a2ac2b06c3812645582e30580faac130e2c8a656078646271253ec319146d29065388a4114fa05345155605841a1812b01c2d106215796af28aed862a0c8c5765601818603e2affc58d047957f638682db061957ee133955aabf32b4c18d89a291af235c14b82a5157157de517835f139957d65288a69063228caaf9ca5114d20c944b7551f81f65194a3f951e917f22fc52c55f192f625b414f8966abdf28c450e829f147d18163029580abdb231452d55eb9c7e41b41278fc29bd337f41268de8abd357a4752824d1c4957a612b824b2015538e38386ff05b6538aa6bc7070dfe0b7ca6b52c38c0a4b0aaf3c3f31bdd579659d831d15a5578e52c8a3d06322a0aaf0d06d07e638faaefc06302e537ce6f983e71bf945a61f983e922d12db62d0859f16d9181695c8604abbb12bc43b5255843e0e0492a55db806a47e2632c27f18c957660a8927eabaf289452a829f14e94a962b792a4abab04242b784a924e93dd67be84a91ee9574e08484ab24e957462548876ab9f3a3420984211d2157362c6823eab97008443b55c9897654ba632c24f18c9448625a84ab2241571e30f86211cb13836ae38e0d0952384aae3c4b509563a72ae2c4dd09d5570e25f952eab8312d493855bf8c3e1912adec6510b61566eacd83f107ca390aacdd59b1c8d56ce32a95b2ab771674692559d8e0e1bfc1c586e10ca2195417282ed2b39565e1c59596ab730cbc0a9927eab6f0a6c4c048d796720a6c55048c5949a0d7c4eb48bf95020a7c51348af915e231446b829b117d23161528297118922be45d88ab053e22baadad5b51c8e0fcc84e55b587de0fc472555b38ca213baad8c4dd09d156bea77932b01fe353ca81537fa6fe392c1f38e42a6ff0fcc9bf55ad89de139c0aa84dcab571c1c37f86e10c9a383aac9c35f2b255276a4e8a86ab5329644ea835f1495569e2f492012a55569673483f32239568e46f9234a997532c71b83ef1c61532e1f894caab43568473f83ef1cf156861f983f122853fc6018802f1fe1567e01384b510ed5676277821b29d1555631a9554ab370fa48425599a0c60fa471f5577a1160fa47265089aaee0fbc1f29088aaef42141f3909caa2b55dca8a55978e0e1bfc370864d19d5565659c845b163d564e0c783a8ab231c548de84fd086153a6a74818aab1f0fbc8844d258e4634941d5558d822e126aac5c65b285d56262cd8606ab0f08444d7519ba3362d4aac2c211041a25827d3c4a91f4d560e1e39062a9ef1c1c38694f6ab031c941d546058e4a1812abfc4a91ea155f608881449e030fa4780557b8dfe1c34abcc6510d4155de108820d12c527c6abb836106ca27c2abbcb1706be285a369c4ef091213b21bcc19b06f20d6a0dcc6a7031e06e227ac6a50322148c27a41b983721b4aabac1130c6d549e1c587070dfe1b8458dc64d2469286e0d0952693eb286c1b0836513e9286e50d835f1635122e245853ca40b0e3c9025573926e2512ab8c1f303f6026c0a8555d8b7e10d420455378e2a1c4c2e082712a6e0244102554faaba0aa4aa74f099e12109c8bb4d259a4a1a02ab7c035046155b626184eeaad7050c0e952c78a524b1a49bd563120e0d8c49b54f9a9f24c02ab4d103082e43eaab3c88911860a7446a55658a562cf2ab1c36106ca2412ab0c5ff0bfa4652aafc2110412241aaaed54f053a2b02aadc37306b55526aa48944aab31c1c37f82790dc154f6a9e801aaaaf1c1ca8b8e0eaaab)) (q (ReplayFast.packedGroup 6 0x1acc28a443188621112359c6b30d6e158a000c41f00024f662108dcca46f0f946bd4b8780c62e1a8edc0c5089547462578dc8970f0c9c8ed48678ade48da000c00110ce2e162a2854316b62d3c22d845d16e2248c4a8486780020ee42ff85450a7e150c5c384f909fe14049ec8b5b169e10fc21e845d12a22e148e88dbb10ce4ff622d8b7090cf14fc433866327f9219e2ff968709da219cb2651d18b0e523c102821b09da198c8e8564d8a862d3c21083f117b12e162ff96870e062e649d9964d00422e125ccc53f0b0e163c5cc8716a7b3155c20283da970f0004b484b478bca2d4431ec45b16ed000631e8001170e2d1c610c097081d2e1e31e83b92d0e15142a0853f089e07ac0f681ef16ba2e1c8d8844b09aa0f545a883f118422d9c25a84a9179e31740c081c527b1308631e854103da15145ae844f03d62e1c8d8844b07aa000426f85b11841476e37b81db03ca1bbc8ed53d98a72486427751b18e1a10f426e4b878c7a15142a08b5d03da113c26784b7089617945bb853708be085c4a94b478c7a00042048b47099e113c5c382010e2a112a5c3cb4709a6000429f820501264f625a3c63d00025a1c2a0853f2d4a130c9008409236212a42118b47170e0f9460396a989ae10fc10256a5ad0e18f40009201081e024c8d884230ade14fc5f38b87004e081491b84d707ca301a610c5ff08464804610568b87e22f52b26c56f172e2e141f892368c7b18f4261964d084231aab26d68b07720004b4396a50c7a138426f96a92c9a14bc2b78027246e108c1f283f1248e248c60393bf17855a2eb43863d2d5214bc26196a50bfe00042b7853f1732319c013923708460f941f88c211af62f5426b968aac9b17fc227964d08423762b26c5ab29ba19acb2656a989f25aa2b26c5872c9918f6b4384f90c7a12a4b54c4211b7946c62118c148c7b17fc2108b9b1bb2108427c8dbd07720004335968708461084b52968f10121d94613863d0a7a06ac0e48c6b004e477a31ec4230842309cb4787ff1092187c2b784f90a7e1afc8d8863d0cee2d241f884ef2b5a2f640aa968aad4f2da422d8b48ad4b000490484210846309a335c5850cd55936b26949e8cd719ac2b140018aae5a9427c8405084217fcb4385450a8637646de856f09525a3c40087e12d4e48dc0008021079a2f64a278d7cad4f0f941f88d7d28ea2f62b52c5ff08423764b5284df2ccd5a96b43854116ce14dc21184b5184e072463545ff884217fab51c45d12a55a462a0854316dd33a626784b709f24f642ae84988bff108c1f796870ace165c2279691095248dc0138c6b19d2184c20f85ff1b9a130c5a55691ad225a562098d9cad23107c1fc8dbd1b9a5a4427c855d2d265a5463556a1900e213a2dec5450a82021c2de8402ad3f187cb4787ff109215d2b4ec4cf16c95a6e2678d8aad3300440a25697883e3732b4ac4b5096e15045a35693897e49a291bc4a9078648dcb4756919b9a309c6ce93b71b795a3e2a085430c3e11ea433c5430c3e1504254847b10121d940b1818118ce009c433568d81e2353ab45d201087e023c280820501e202bab44c08f00355a1e2108de2ad0b094403643cb8a8a150c1e55683a46e59fab40c4e300f159fe2a08543021211f2b3ec737274d59ee01883cc810b1e3c042826503261cd2b3cc623057959de39583aeaceb007403456738d9615ac2e74287817a0a1ab38c03b00ed59be1ce86690e2d3666107805d1b31501604c9404acdb118c06191d52cd3011cb34566b8b52158ab34c59307bd599e2ab85b0a66b063c99a9300a3bb083c02e91dcaccb003c063824123a918b6318862d0e2d598e33587170c621372b30d2450b0e540c02391d4acbf162412048658d4e4c0443286d0acbb1a7c923565b8c4e189438b565982724a22b2bc72d23d559565ba8361161d497605e925caca71e7437a86828cc719943318562aca31cbc19b9206ac9f0ce42d9433386664b5ab26c1fb08954b06109805d05464b04073564b8e5e51f29a7c20f269d592619b83aeac8f1bd43034387870e4c8a26dc4db008a0f82037c29706ca0ea2036c06f000201b2b22c56f0fa2188494856438baa02d498e4a29921a28a448d829d14b55896b128a60ac83163c38b563fa67a16aaaa9d55322212436b1f82a9053e2432b1fca210542244ab1ed2cd052617c4a8d419982660e7c944820503324beaac4c01b251200ec149531594ba24741548a868f3b1c84ac442878bba4c543ce8286ac774b04072563982a6062ab1bc70d061d4b461098d2481c3084c96880e0ac6b426c2588f4eac6715642d556318ab2540ab08d611215e12d47a9562f80ee00dc01e844aa5cb1164972562d87c201043c4562b807a01dab14c3f31c91589653b859b14e931866308ce2a14b42942558f54abfb428c2558f52abdf07b40fa80ad2a8e4e2a641c37f066a320aae6c5330dcd568e38386fb0c2156768d19076ab2f1944ac8c38b0dcd4b7638386fb0c291fee2d4920c8f3b1fec3ce41318e4a4b741d2412b82620014095557b8b0e16ba628c0310bf6159412a857707da31424ebc9cb13ae0a7c4e8477b8b061deaa99c361139d06de9fc945f0a7906ce0d981b71e91549e52389d306be2942a71c321062a2642a6bc9d114be0d8c5224a1986c228624f8c9f12a650a2e14595cca94b29fc542852313a9) (q (ReplayFast.packedGroup 6 0x150c5b782e716a21574381853f08ba116c4a98b77018a1cb43c4840f012e5aa410d843d09dd0b861708b46887b193c00042e1800213040f080010db21bcc0ed86ef0a860b8429e89c116ea2d9431c872d0e622dcc599945b2caa136443687cf2a6a0c9418c89bd0dd62b9a218c44509221e22170c1e1000218a437f86fb0dfa14fc22782e709221e2428086d90e061a4c170853c85cf26fc22542e1ad52085427741e180020b9c0f0844105c218f42608b8685c3000422082e70a82136c00084410982000421882e72d4e1894315853f2cb647cc1ce825f27a22e345c78b0715c60d0417982e08863078422786d1086233acb2684050ac619bc21e898e88630eec1dc83b708611b4622082e70c7b00042a084db89822d9a220c541089e11049648b508883078422784412672133c998444183c2136c0fa8441087a1c14268851089b710140f08001089e263c26d86270c79136e29f800103c2136c227898f0c97101431e44db8c5214440f981f72362596a0f0c2e7000215042a1844f16de23ac5b281e109b62dd432586af19d64cec20285630da2112c5cc83ef169d1b462a182e716ca000426d8b750a822dbc0f086af03ea54c226dc1e105ce150c5b2854116de1b44507819d0286136c1c481ce89b7150c10b84da8da300040f085430a822dbc36882eb0a5635720f0c2e70a862d942a08b6f000214b42978b75141e0784368c35d06ca0d8c5998b0f034e1aec1ac82d5075d078600082e70a862d942a08b6f0a5a14bc5078b750a2e18e437981e103b61bbc368886b0ee2108c0dd42e197220b845c9467f863219fa4e0c9c116e12ba60d386bb06b10b9e1738543077a2d3a4e0c45b169d183e2558dbc89b3149436844078b0e4eca173c541080e2d4420382e70a822e12221c3ef2d15101e203844f05ce10f42218445080a0ee433782010a7e0004b2d856288bf251c22f8b5288871c1426c8490887b08040fd853f089e1c5c21e83b707aa1aca21ec4dd0a0a1112203c70d05ce07ec22184dd000218a4a8c42e785ce113c21e8447080e112a21ec2e70c1e1abc1db84cf09aa0f5c4e0843d23a1270622789c10f1128ee18f91d88c1f0b9c000860f15d21a2420389c18a7e107c51d871709fe4f62203c4070772107c21089c095d3128c30782e709de055457491b109f22d1a574c2e70c1e101c1dc84a3000214fc227844b099e0f5c32b86272cb607dc5cb8511095614f497d8b88947710845cd49c19b9a13e48da91b08c1f1084b4a42e7889e263c173860f0f12111c2f483b70ac5183e1dc82e7089e183c2678ceb0895263e2f683d5089525de1f792368c7b0ee42b1460f89460b9c30780010c7215040ed8b5116f213bc31e8399073e0e7412f93d1171a2cd455a8ae904fe0fbc18c8d248c7b0b9c22781552362112c1ea84d5077214fc8fd87168c1f00042a0844f0d2a2d444bb860f0c7925de1dc8cea85cf00049da86490a822de437781e503b6150437b800116a218a431586390a7e263c9dd82e72cb6179421e93eb12ee4f8422d89c092ef25dc193831f14750b9e314862b0c3615042a1825f172e2e3c5c4810b09060b9c4048b910f5a51629ddc6290c56150429f81552362596c1ce825f171e2e2457482f303062e424c7c0010c5214fc4c781552362596c2558b96931f128c2774977862647844c7831d12ed4ed62a0844f0f1217945a885410c794b2622d91d716ed2d1e2109696892307d421f85148003113c00085450a8212445ae8b51168e1e245c2c0c52d452d1e24885410a8a2d1c5ae49bf83f613724a8c1f50a291246b52800109224b241dd89512d222e124a8c0012d4a124496485e50bda1c544df84a30a86113c26793b509d22d3c5b8846112a2086cad752c98a86113c3c48445018a133c26dc95108ba2d3a248c4912d4a000422784db08620edcb2696a50002124426d844f08620f5c1db870723a314542ffc1a50342006a26dc44f0a862dd45a786af0a2a07d422d87890bca2dc2248d6a5137e128c00081db0a86113c24892ef09b623ac27384e9169e2c3c19c85ff0e1a1c1c2f685e519d64fd428a8b710c6e283c0f981f508c20acc223895129c24ecc090927e8bff1e2422281f5019a14541f087050df6161c35044db8002124422796a508620edcb2689bf2d4a5a1c22785ff00024744248870727ea128c9dd4491889e5a1c2ff8001137e5a948e886bf09460eec26d84cf092233ac22244db8a86113c5a784db088a54ac2f2895108c22dc226dc54309ce13a424e928515ce0ce496684db0b0e345469f82f3191d136e27484e706724ed426d95510a79474625181db0a864b248e8933907764cc426792cd0b0e139c2748b0f276a136c359868b06720cccaa8851324da2b9c50781210a52538469d82f319194cc622284470e0e4cc299cc50d0a1e1c1c99c52ef834e4bbab52c9bf27fb15141de8b44970f113c5a488e92c9a1794b5249bf8bfe15049fe96ab16ce2d4427084df137e2de45c38a7ead574ff42ff85452d562d145ac84e109be26dc5b08b8714d95aae227800127fa5aac22283b72c995aae00093fd0bfe14fc37f87070e2a1794b5384df2c7e365c20b8dd8ad4f1794b5356a588b62da2b48c49119d54ff62a1844f000215145ad8b4f27fa1e24062845d12a14ff62a1854516b617949fe564d888a1e2426783d503ea) (ReplayFast.packedGroup 6 0x8641bf8b90ad675acc44456c9991621eab59c8d52d66488cb6456cb91e21c8447751dd917223c4477889911d616748ee56c9a6265af445c846b11e623bc15394eb0b9a427a8b6c41722d95ace00b80af2d655926397837d2c915b1e37d83b29b3316746cc540987720eeca0454eb88aa238a1b8c72b06e253ac92b56c584ce09eab61c143098d5b068a484a5229d5afe1b19394ad7b17c41db83b9019e1132b5dd6bb05460a5c43f56bb90fa0a7445556b9876e0ee4b5bc5e5089945de1dc9176888b179422256b5877a23a29a1c19d26855ace1dc8f08a32f033c8cb51a5a34a4a4ab58c215027a073ab57c2c114755ab62ac85a9136d4a36334830b251a53c2b55c1970272073ab54c63109315a9e1be832d18395a960f291c4ac2f4d54a54458f8b1e585ab51ce8514c9163e01e962b0186163c9a0913b0525163e1cf803d00f258ac061963d043646f41db9669235e4a042c7832f012a4de2b4bc7170a0a5a42a7cc36329f15a561988a3aac2f00f4b0b8076a3631cc48d856918c5a127ab45ca51053a288ab40ca27053a2962b26d64d1501585e01e961700f1595623186128b1f163c33993b2a6e74dcc5415617ac2e532445f5617807a5a2c23183df0aae50640aa80f301de585c10d9655076e184438187292d0246f2b45d6550c255a1e062846301f95a06430931f081214ec7845679877a29cab2ad655248d366e21484191b355956b2a803d00f2322ca86967909ca0ef454f5679acaa322ca8683bd09ca575ab2ad67908c65952b3cc03d2cf21cb4b0b86170b0e5a049d95679807a22fc6458078acef14142635655807a5a04a0c56178bca585ab26c9190542289a3b9d5070ee5591ea0b853aac1f07ac0fd930f076554b6a9682a7054a23e25a0c95905462d0249ec2a5127956be1518b3896330e240e94afbab5e25ea50cc6fb0c6d27ce57d8a1913e60d9458c4a1986be2862addd3412a2256ea137c26f0bd64afaaedc1ed0dfe4712889c417222556ee8e6828eab5f23f415189a4aa5b23d44b682a912f54c56314849e94eb4c5453a82a7054a250a53ac95705462cfa4a7c94f2a5a29d2a98d341239954b61518b2caa330a9c1548a54aa0b0b7c13d54e1a34654b2117ca2b05422472003c27f0b7608bc00382629e2710ac8e64b7596ea3c745ba84211e25536e27c853aa9930cd4a644a9fac1e2a7c14d8b2c924f249c14c82971279249e54f82a3124d286e50d853aa76b11545934aa38aba4ed2495c84312560a6414b8940925724ac1518aa2a9930df49c7549b88aa29b2a2dc37f2475516606280bf0819501e1248fdea7fb02aca7e49bb92260c644874105835a041409749a19376268269ac3411a6a09929fad457235e4a048f0928aa7c3030c14953d9818a1794231878895ab1ca495042318c4208c2095cad502554f4633994c8a77713e4aaa53b584d621a29d5c2e505b6478223cc0310e6e1cd423c93a6a71b0ba413d52e5897a4b929abc0f7030a01ca9a6c40f266e501a31ec01d0c794cee2e184ff081d4ce62199668a66f5014940840aa663024c21b840aa6330904921803f23894b9631492c989f2127a962c4b522a50cce3348332a46f0b049425221831e0d8c0dd45238a464cda8fdc317244147668ec891f0552297a8ecc2a5054e25128e8c55d093d46c610e9504a353152498c51218ab216c2875c46323993dd631782ce83b3187c08493aa81d34044826834120c1038e07181d901d13dae39087c90f96215c42096470d053c6e1ca81490eed373e0f9835887531c7c0c885230751364605b92e49a4b0d7c962818f26ad34761be83ae93770df468e89bb0e5e592268ec67709dd307639883ae97371ad4a6d4b99870a59da5cbc21f26f92e4e398947c97230cb41d64b8f8ad20fcc15a42fda69a0bf25c6d1211ee92e165c28f2108423c5a5c4d55527d52e1e0859678970b108c214918696eb108c214918290db0a5c436416182c208124bbc42112ed2dbe2b685690ade46525aec32329352d664e48321167d2d1e2ab85aa95570e740ab91a9147719a41864a0f85860c224e0d31f039926f615295ba936f383c308498f886651d24bbc8630846107c78d49538d2a16c24a5c211042623ea2eec32f25ad05362ee814c90db0c541158fc2836706cc75681b51d9108c62bc82f3049a169c41391bb020208c400482bc8def089403f87348de7131c27446ef8dde3644a258c1d0852373a377c4171b9d1b4611195da8c7b035c628450d8a92152c0ed44d9821212b4240c61f0901110e2218f6b09523d8a221c4b5095643aa0d0c1a1023d1106398861083cb515c067966883c3085c05681d083b7161c1ed40018882150c2a281e116b6000431c86f703b60794377844f168a59a426784d90982138426f89b716c21434221804b23b20c4c18f884515c114362a2854116ba4e34b348b4511c651d42c386b30b561444286932b2cc2252c55593cf00be2ec45d5827f176914fe34a924689b307842a293fd16b111062a281e10882150c5ad84e116b207849fe444183c215145a2854316b6000431c86f703b6079437789b708822d842778d1d07e228ec570444183c215145a280010d2a25da170c72d05c1078600081e109822d1a170c7290cad078600081e10d260b845a386d90cad10f610f83ac85c30b842a0844f03c21bf437f80010c52))))) (q (q (q (ReplayFast.packedGroup 6 0x592c00b485b9722226241ed0ad082e4242410c7050dc51fbe91d843d015d1dae19189bc8ecf17cc30a47439e1e5182352d37f116119f667f913f082a454223ac2a311710e9e15482a510f90e1e057827a802f005c1c0c8e9077a237217dd1c127dd07862548fa4802f005c47841958be64f820c8c7290be6184205ec569175a15dc91840178702005c1db83bb22ee23ac9f584e11196226418f82fb017a5b2c477867d114a06443b5885d0d06166c46e419189c2226410483b707764fac4658149002e05cc02585f311ba458c40d94be817b02f41048211114a0e1c46a40bd87724f64471831f02921a9447685411b9e0e9c3d7937704524a0c46180bd0e8606440ca88a511a614cc0f043a78f8a0e9c46984750cfa229223ad60d11aa0d7ca9a43a78d621954b0442fb89c222641db83bb27d6232c18f81490d4a23b4444820f05f61d9c9ad88dc85f7222405a85411b9e1ebc3a187ef05f6065415994d911a50e0600b86a5076e0ee423a88ed1112208441e83a70702238c1fd915b078e23721d3c83d08ea005c3948467074e11da41ec83d08ea11ba41ec47500260edc46e916300ee359a410d30311de118446e44778bca184223ac8dd002e1a94a5088ed02c61afc25183b707720eec32a81410be6206c47183c707f645748b08f8d08ea11dc01383bf2849206e1db83b91dfd1fbe4528dcf1112064405a87428f87159c68088288d4b14b4a04467d8a660eec32a96c2874f156c2d840178d4a0e9c27088eb11e6050446e8543114a23c48bb871b1b9e156c45c85b10b42005c4778d9910362224410804b107a238c22b92b70f861fac3f7885b0cf920f61db83b92d7a54ac46180f305362ab2410c21b1b3216848bb83b71ace113c3f388cb063a1734a36481b9b32082c05a87cf854e4c7200bc8dd117216844528017076e1f3c6b3844f103622240308e87078e238c5c580af1bf9206e1dc821b27b21f9c47188cb24de053494188c28f9f237445c85a100260edc1dc818900ee4f6447183c7221a0c8c5c988d48d4b23c41d388f3115223b4352854122ee1c6c6e787cf11de36642e6882111ba20f42cd845b0c011f3e3e788d50e62320a3e7c8a911da45dc479871b0772138447588dd240e22e42d0868310ba217c40787cf1036075c10994c111124f64471481b91ba0e840d583ab10360d845c880ad1112559c98196bd1af2238a903c323117135e61db83b908560fec1e3846722b522a62979342874f0e9c452814311e235e44778389114a22a444c8013240e02b4a2f807928c9481e452920711e61c6c44480b526064b0445c5303889e0e04a75522180c622e2903c313064a23548eec731240d45de1db83bb0cb61974b674d7991e223746cc88f311320edc1dd845b0b9a51bc27693eb119531f61ba933e874f0e9c47940b5816e02d46bc43a7a2ee23541b2871f041a14ac0d583b9113223c419283a70f9a1f1c3b8883b2442234c63e91dd013a0b7c773522187720eec97783730a7623b467f934aa2ef23c438d8899041206ac1dd83b90a5645dc29d92ef11a6005c1d0837f0abe09c41be922104f54a4e8d38efaa44314ac0d58017013a02bc96d93230b9a23ba8bbc3a106fe230c00b837d22ee02bc99188ef0b9a42b414d88b8a3bb0d8c8d39220a373419420b906e98fb229463e88d291c3188c47051a588ca11bc77fc0c50899373e1c8839706fe230a303c725053e181a6ccc5d30baa35e647196bd11852e4645288d3042a04f49b04b8b876e248c051888890eb0fec43a49bfa6aa4e124cac1f90e2d239e2b78621170e1eb44288d7891cb19a418548e1821623461a082bf237248b245ec3151179233e0cd8354919b0df460e44838a86150424148c98e5e4872454d31311a9229e2f992be91470d741d188d511431cbc1d7489f916e0f1c459489d85820c2c18487051b9d222eb3e87d28ea71604ab747198e0a1b821bdc3e91dfd07861bd819b03c111664df844c870b19543734381876e0ee4222437f86fe075446a437f91aa0e141bf871886df0dbc8d2437f86fe4c4c452437f87022224b5e875306fe228c45488a70e3a116444e437f91120dfcb28816305e2004c2ad83b7077648ec94996cb06261bf4120960f09ba47723a9c88b171622621c0c3810e5623241d94719870a235444488e50e321cac1c08753065a23241d84719876e0eec44f93eb065a5a9c47796bd0e32228445188e1116659446cc88e691431c6422c945b11391166107805d08b11c6638c871d240e22a222cc2a7016e174c98e84591142594447848c98432229244fc20f2d7a227c46488d1043259441bf88cf0e3622b402e84592622233222cc0b708b2174c153859d1329239646a838511ca227c4488b8b86fe0cd491d48e591aa0e14472888ba992222a472cb9111a91d4e911889e870b2354b598889070a5b34b6988f306fa058cb5e930306c61d4c46496a724ce22cc472805d054e39023a9d303031e0e4c1058545016e232cb6896a70e8622e4477875300ba11645c55303a606234ab69d6cd260622241be88f311a6145cb5e88e3031e05241ca820b0a8a02dc3a181e70ede1ef49109301013a097413d56cda99222621c2c8d50e560e145cc83b303da5b348ea832d24dd5b360d58017015e5b32b68c3b7077605240a596cf91964fac47556cdad7a0ee42358f069723) (ReplayFast.packedGroup 6 0x1e223efc14b25f11e1e9e884ec8f0b00046a94753842a04fc0e745d78946127a22ac28d0dfe07b41da43fda0aa0d0480a43cf86aa07a4b6383568577004c10d82bb00e24e1c97693288577004c07d929d01824bb20c9d53128d505b62f8951082cf18841f485810ade0084017822305e61d4c3c387850f021f7c3a687a9103e0f3c3a8806918f20aec2eb83fd08aa02dc0b68167032610ba42dc4cf2599206e013856f24551e6e0628c728e5f1a2434987168da3072435cc08f015d185e0188581048e1e0a2afc6650b29156e2f2872d0d3e185a294c529083e104c8484529a11e105484d451d80261ad435c966a88f3571c73086231d3911d62c086d088af14742948b7a836706cc768420b841a082c49f43ff925628a21ddc5150a1e1abc29e43b982be19cca4f43b79d9a10a484a43a7929e0e06a8c893d122d0dfe39292ba816b54b457d40539c360fa47f3401787d20f9c73f401386fe004c00b82a51171005e46e801306fe0e0400b889904225b44ac087c90ed248840b9401780a6238c1c08017076e138c19c958311d5014e05a837f00260e0440d80531b3217cc47985cd2c0a181409888a504220d84056885a816b0dfc00983a700260dfc3928d99016a23721bfc8d52c92005a19dc56f0785014e46e801308c2115c4444013877211d402988b9067623bc009855b04820eec440837f10fa220c009807708ce0ffa1ddc0170e5a004c2ad824125060eec45e88d4877752b400b437f8702005c1bf88d510fe322c1159267066e386219dc8ef077222e4029801308ea005c1db833b11ba0eec03b872e8777004c2ad8241076e248c94188cb118608ac4618381002e0edc1dd88e324ba1e6c3b487b126ce23ac271866709ba22640a3821102e50cee009855b0482005c1bf88d508f2231c44188c1067608ac03c8e1488f323541bf80130ab6090400b83b70abe220403b887f08f208ac34f8e1d07ce388a2afc0170e5a004c1db947d067601e42af472f88f2157e34f937e88f30e0471f43b991ba004c06980771172005c1db83b90d3e4dfc00b82a3066e23521dcc0530026034c03b83810772399c20b8e7087ff0e0400b83b71ace1a7c2af8e6480a722e402988dd00c22222029c05308ea1cbc1ff8339002d0ffe009855b04820edc025838107fe11e4123959886771cb419d947c8e5f012c00984750ab609041db88df0b5e357c123937e80a711d41c083b707721cbc029885d07fe0fa4556910688f30e041db83e91fb50ffe00b872d28fa2354009855b04824a0c45888c710da2302029c72f002611d42ad8241002e0edc34b869f10f6237c4588893118e4a0c02d8053118208ac1ff8fef04aa3f1a1ffc8df250623041db892311b211d4463822b10f20ffc23a88c70456005c33b83bb0ade11e444b900088f308ac1c080170cee15dc2d18255104e497439b879b29060f421ffc0170cee0ee41dd8ff9200640341fe83ff0aee15a42d1882708f2207243dc0170d3e004c23a855b04820edc1f8887b12464a0c6af8885116622b4455814d116e137c1de88b4910b018c447822b112121ee44d8063117511d600b833108e91cbe397888d10f6224a43ec3b92d7a4f64b5d472f8e5e220c02e88b08e5f018c02f887c88eb11d4397885d9176226c1c080130ab60edc46f80790b5e018c352472f90ba11d400b83b707764fac469888511524a1cb5e872e90f7018443d488583f65ae41db83bb27d61cbe9338381076e2e44397888d10fa22c444f88948e5f0e041db82a3110e21ec442872f11052e469338381076e566471f88831162017444948d390ba11d4469838107723b9c00b88a917164a1a469c01300f251fc4698b8b84ea4af2556c417221d234e45c801300f223741c083b72b3222f614b88c28e5f018c39748a38042225e30f95d0912b017c732472f878e3992352ce6507ce39ba2b0c3e907e644322afc3e51cd111d646e801709ca5ad205ac889042602d498e88b88703005c23a84e5070111d623a88dd0026156c1db80790abe16bc9bf455f8d4a1cbc4468315112223741db83bb27d6157c2ad8561112e004c03c8475077255dc451806110f6248c44a83c7082e420a451c3b711ba11d4abb83b9082e3912397c01711aa1cbc352831328fa5b2400b88d519160dfc46a92870626005c397947d0026237403b86a5111e223403080170e5e11d43528313076a38540f5822b1152224223ac31308ea217664188d488eb11d444488b910ba4a1c00b86a511460ccc14b88bc9147223414b888e90bb1a9444c831310ba005c45192bf28d61c3437f926f0d420b6c94248a390ba22e4189801711460ee41298273227a105c8aa485d802e156c2d792bd0626228c13a827325260ee48d38ef48d4b1a94189885d11a6235222bc3b70772113c22b952b11c522be39395788d4b22bc35288d5064221f402f88b08d4b005c352869906263472352c313002e1a945c888d48d4b2ab4009816300ea0edc19096bb0d4922be556801302c601d42ad83b7171616bc67f88d5115e0c843524cff8626320e00b8b918e5e34725c5c313002e1cb45c58d1d11a92e2e55692870026058c03a8313002e0edc1dd831706425aec45688b11c864fac454889f03f65ae2556c8d306fd26f62c081090da123c638386e291db0fcc81948e9853a4972469c321117122a6334830e90bb)) (q (ReplayFast.packedGroup 6 0x7e42a6870f0e0225d40c084e50d42058c33b854b0a9250640ff8547134e50ac24d8499061a040c00a861b0aba493c20882bd18e240cc6278c590a1a30cc62a8823044e0bcc01a8be918f2009404042bd8a9615240fc9419004e567c6c28db31a92348464d8da51046089c1798035185e0af4040c0812641269e80186ef0a8e371462f856f252e009c25a86bf134e04aa4bac54d02c61a5461185690eea2adc4ba454d996619dc80186ef0a92153427484a3098612dc5f18c5918be31c4600c8230c3e2fa4012887697c707e40ff870103e21c3c600959f0c3e2f8c69b4c0183f207fc38081f10e1e35245f1c3b524a2514c187454d862619dc0fc804b0a9213a434f84a318461dd42a68569004e0f0c3ea873b2472168c19b89af163e561c39282a507561f345a7814b29612f6e2a581f928ea208c60484291afd2f2639b87d317592ef601d92d2974f08ac1434ba183f2400ca2086ee956f1c4c380854b156d281e2ac85ae9047208c0fc49a7835614e24bad0030dde574c6d49429285636cc20d8d088a1b15242a38c00883715bc9ed41f9883607e44ba8a07134e2ef46a490030dde1c042a4870f096e130c2768d37188e19dc350861f0a1a567c1f48d2892eb281c251841b03f2400c37787010e1e2e8425b84c3174e2f24350850d12ea0944678867717b6317c627861f07d221da5edc67704a215bc43a8cda92eb106c38781f90e022f24350850d140e19dc5ed90030dde130c5d384b7134e128c2a4854b12ea25c44b78be3078e313c6ba856f03b146d662c8db3254a36a28bbc56f24e92f6e50390030dde130c5d384b71742269c251841b03f215240b591770eea317c286861f236a313a5e4c9a7284d2e865ed841708522f24a258ba0a36b0fa4a16887696fb1884179943f237e15d24d3ca0703f2400c37784c3134d281e80186ef0a92151c5be8a0709d12df60fc81ff0a9207c40c584e8940f04f429b441b8836420c6114709864627d220dc1f90b2e106c0f881ff031632ca0fcc1f90eea308c80186ef0e121c042a3854b004e2df416f82e50dc246d425184b7242214ec0d58a07025e1a443ec885917b6105c5e44a07820e042450384171b7d46d680194370ddd07e616882df05ca0b8c5be82750e021c2437090030dde1c4c10181ff03e207e438785470a96484429d85350b9249cc25b8637023e469a5bec2df05c60b945be51b38ade0fa49ed4b7da0061bbc2a381f103f20734380870916f9252649d95631291469e6d8856297c72f8c1f48d84a107400c37784c1210545de6a4917718e1466e01d927709ca01e28bbc16b17c52e9e0138021174d458e1798b86a2bb50ec208510d8aae4b52883c0270255424634f93ae9b1b06242a48d058d3e13b2503c5490a8e3414a0d8d8c93db27b45034ae586462b92841c69524f5343630d861f0c4249846865033988e1a7c3ba500d801e01da801d003084a10546cf50038a8e152c9088425084e30a2800c49f0c521aac3714fc789fe59da4fbc7290c2927b64f689f692bf50544ae836112bd3ebe49e8d529f1b0624b134f118c92158a787c72918e61852768c31317262132743c29d0546289a732c6210ad61b2c2dd864510921e3c0808d3485f74e9c12b82fa90eb05ac0ec447f821212ac23f46058b9a1812330c66110e939160228fae83bb069c35d837303b921e6a7282c111be21e2721c40f0b861b9270cc21524da0732707c0cd003537f61c6819d0a625ac23a9c52f033a1d4a6e7d457089259a26d8c5890b0e36be024801a9b5b147435981a89b571abc370487b942a21ec4f44da7964e2a84569814d16652dce56d954d16a92b86570954d16c12b9e5b9954d15cd21ee391887b06321974a404d998c22361e38686ff0d4135e61c781d29adf16242d74a418b165902009c0131481357e00996ac9aa7004c9a24b1b80262c6a551c013154534c600996888d67004c359466b802619aa4dbc013136d17fe00985fe9383004c4e04d1d80265622683c013263d340600995ee8ff7004c3fd46638026198a67fc0132cb10666009819899fb004c9784ceb802659aa594c0131651335600995d8995b004ca9e4c87802656aa641c0132ae131ce009955698af004ca794c11802633aa5e5c01329f5218600988609723004c90a4afb80264e4a556c013270d28a60099388941f004c999499580264e2a4bbc01326f1253e00992fa826f004c09b493d802648d2495c01326b9243600992ec91e7004c94748ef8026383a434c01310d11ba600986e891d7004c90c48e38026483246fc01323650546009815091bb004c8da401b8026006a2b1c0130ac5236631884fb094123562ce8f6a91a7041c310877c919707dc4ca488f8e3a223a43ac51f10e9181e2ea860687530d941d448c7889e25da421c8431219230e19896ae91831cc48f548bd82ae283a000c00118ad22ee0008cd4917300045e548b7800236b245ac0011b5522ce0008c869163000468348ad800234c2455c001195922960008c10913f00046d7489b8002361a44cc0011b4d225e0008db0912b00046b7489380264a22448c395291906e61b181b8911f0a84788488d96be466a444c4bf2c29221ead391da910b165cac7488384124b1a1bac37528ed22061128cfc859b19b4166487f8a4e570243ec1972a8d21ee391947890f31c14188485d818a) (q (ReplayFast.packedGroup 6 0x3b410152b586623c443505033807e0902780c00f206537ce6f983f31e014aa604083dca54b14f429d84b725dd4a4694888f4a527179c1cf872d0cc60812948c317121d290e18b8a42a51f1534120528b8da6006a5f1c4b117c546265f184b5231146a635a85628cdf46a43378562a51319ec17d52879f6a0fcc7084f19895612d478c527b822e494a937cebd09523ada933c6db0409499620c8f989d6b3aec20b8eb4a397472c893c4b1096a449a8e5d1cb24c312bc7bb43df94820f7a338c6710cda158a92fc151040549762e18204a46b045c26352318d1e1a741024dad9b5a0fc41f28e74a45304d44ca4c5983da07ec62c818aa443238c8cd5219937a0bba87cce6307d243e2772cdef07d23b9290bd0fd07e2398a90ac1ef040203fa907c84509d936369ab8d8ca41b08540e651678e061c543084e89a52204ba71bd16707e60f9c7444e2d804215a4a5e48ed9c6e23b47164e3787ce0fa471b482f905e440a6dfc17702fe080a00bc0171b7d481eaf38eeca4070eb41d781ed261d43ee87d841321f940a68138413205108c633d8567046147d6a32945ea3d3473478351c3a3863bda8e9d19b238f1c1445751c381b6035c73c51bf83ea07b467f81cca37b1ca46438610a36f14ec29e86b329a520be4179154a36b0eec29b519b8ca244be39386e0a107090468388df040540ce0088d1ca007137c9664fa783ea3dd60f681ce9e2b1c1437d86a09c8b071c0e082029bcb133c9454dc587da52f26dfd13307e639d26d9c215237936b689783e91cf136a610f80fc9b4b086c07e407380e6367e0bc8185040524ae495835a9b1b05e41014d899a0e080a6c2c6c90d9e4202573cae716652b865708b269aff35641874d7591ba13726b8c1ef040203f26acc6fd0e1a18522d5c8a9061e16142d54d4992520a5c49f4adb963e0c6456d4d37854a0a6c5524d3397221852694c5b319160ffa49dc73129892496492893b052e2452690d2d7066634362c285b09a13004400785a91b59142628488ca99e30ccc2d885850bb9336e0a082ee997b0d3c13d4cb387462b5a1a9c35304e114761cd851d0409326e16882df2a25068e0d1894f833e006a0bec5e529e905d60ba817d0eea253c05781bd0d0d325678a842108264252644c46323ad31e60ab811e98e307b497a4c6d873a054c1014c5fa82e555262cc1351125315610d80c30405313e8ed962e92a3101435b8951089905be1ca814902dd253e3ba894f015d311e10280812c4130ce021803f040530be0fa920f235630a62f4844a984713f498a4c178c3e11fa417cf891d02095c189913500620fb460487470e9e1cdc3ee882f10524e9c264842b0aee3a041f681210ad22eb491c8ba9094612d425586770bea114c8ac914b228a18a4275846b24a6053c93f4c098062095c1f68c08981f159c8db4c0982d6007c0354c01908a12725fec56f25512fce25a87d124520cea43bc33b0faa1cec91c855110ed2fbea5196a528ad2fa60de820297c72f8c25284af1f592f8e7d38fb297b7025410147cf816e174c3e74bcd834e0d6c1ac91cd29aa4bba5d0c65717421894313860b0c1a08125d0d6330cad02060408e4494830204520472f81021cba3b9c0810ee52e560409696956f0204b48416181020582555c08123a5061e0408186937b02047ba49a781022aaa4bac0812b1923ae040966290470204b1f4199810206623bac0812a0d18b6040862c8e2f0204b2d471381024ad2387c0812cdd1c06040933c8ddf02048f446ed81024ffa317c0810c5d1ba604091c2822f020408b46878102480a2a6c08124bd152e04092648a93020437445478102485a286c08111d511d60408686880302048fa42bd8102471a102c0810e2d080e040820483ff0e3c0ce8531264d07e60408e4507bd07c6a0886568257052c3764081810210842098d9f0102108c210944b18510206095808118462adc5e6412b9742152c2a481f90102506480186ef0a8e04ac6b88c59210636cc2b784b503e212dc6d4861f021207fc27686770c8621243ff919b26ca11fc2408c890792088c40e840b080236220ffc12b1742316480186ef03e212dc6d4810903f2420c6d9861f096a15bc01385470a96058c272812d0eb61ffc8cd96670b62120464484090ae2088ca688d8883e32e8462c81f91b1a420c6d984b50ade009c69981ff0a921c3c274927b02c619dc0ec8da9285634241868d0d1826493c1798c88825707e42a587130406151c4118ba121062f6c09581f11b3e30a46368de5286a00942b78cbd238a50f4204807f177a36fc2da8c950c3e26f20f8cba1210604ac4118bdb085215b40fc87130406151c2a58c2f17d22ff46078027286a2fcc8e2943d081616ec5de8c1700fa2fbc30f84748257105c4118419185102060fc90030dde152404082bd0256139c27681810946130425b8163236904ae80186ef0a92208c27384ed098212dc0b1854d03e204ac60b95d5185d07c669b95d51a9104ae012854d0a9213b427384a320061bbc25b816303e2308c2b495d324ea04ac5ca81b105ae35620f8c1f90a92139c0ff81f10e1e14322a6c1f90a9213b40c084e703fe07c43878775188e14362d9919b061e507cafa42bd810251540fc408183f215340c4854d02c619dc0fc89750302020415e95d30ada15bc6f242bd98e231642548c008103) (ReplayFast.packedGroup 6 0x290e276866f0e0a4cca51cd4992bd528265378fc5049a41f24eec24d19c521ee4ee887a93d33f6483082492201279688e940720cd156e10d931d25d50dd62ad837493c3014c9c543fba8aa26a21efc3212a3e267216aca4312fd083605f93da829b5104562405380a61ca46449363062627842cb869f2a5a0e2c3b3844f07be02b416a827505ca4af43738dab0a2e14dc2708da7029a0fec1af8b61041a562c57343df93c21a7c02993632cce0e2ca96821b07be424497594652a8e580413d80bf2ac927860c8805293bb0a5c1b2835f153521ee14b89dd06c227923cdc20d2a9a50bc32d8a388ab7535c1b2835f149d0dd64ed953313a1014e9bd8aef07be1a7c1ba833d02f6282413a82d1257a490c2d885872a4a2434029819f06a9014e577837507be1a7c50485b10b0e09d495e9243015a27c42ad8aa114b22b4c58f822b00a5156e1ba8a0915de0f7c34f833d04ea4af42d8858704361e6cb339209015a27c42ad844f0b2e0274189887b041a2b845b989e109c229ec0a68ae7031e0f1c587907293c302b429e867c90f727a44ea89e1045621ea898c5270a562daa577c3750c2603b4227961b2b46459cb2a80ad013a0c4c504932315de061c0c68275257a01bc19c82d106ae27c49bc80172262138426791b7150a1c7c52c51b78a7a2c3c59d8b2b0b425b02898ca7b1b4e2c3e38f95a695df282499183750c26568c8b380ad2a5a1cb434b9231272e09d41688357136e2e444f8848b0cf9282613c83748e3f5694a54820d0a564c92163c2c706a9156e6d6855a80df2d5c5548a65163e281438f852b00dd0a1e1fd836515de2a145b18abd16f608ac14b828687f727a44ea8a0913c256941fd8a10960b0b241ab455b9552299458f829728d90f7e0c4869f2a590dd61ba821b0312060c97596872c02519405f82df23ea09ec8e68f09298e4a949854375aa5a1cb434f92a1160a519496a952d0ab60b7c99183750d3e1cb418986112b4609ec16885e1193609741ac800f2b2627c41ef8016960b54b434f872d25424d94a96855b05be0dd434f872d0c2209ec8e691312a41156e231855a94f729ec5324ac5950a25e45398a5902e2275254bd1b72af2232a1bad52d0d3e1cb410b83891a024d941ba414d96022c145628a97029a2c3a6d3cda7163d569e14b8abcab4b278414b89d4ab272d5c5028b1f2c2e28149808b00ab1f1b9c6d58536ab1b1c2c1015589950a275452c83650cf9561e68492b6ab07142426355798a0614ea656c715195955c64f683652adf0d7c58152358bfe006c29d9234a65323bc9945567a4ee4a0aab2c2d504e1558e0798766aaaf294454e822b1595554e1c5865103221fec8a65131a54a3c22816d02d1bea105c6ff502d885210647484fe9812a09c230bd07b226239f47f486172059551e1c4920caa7b045c486553587122ca2a96d37b0679531ea63853aaa5723742678048aa3f0d7c4b24d019a0254721bac6112b464a8413d85e106ea09c2a8cd3650d66103aa89c2b327094b8e922947525c5541e16288eea82303dc07782028cdf19bc10243778e5a357a16ac72906ee1ac48a686e505aa1954a0881a70a6d53ee314811ea9e7179caff54eb8ff62aaaa72c0970815535620082cea9a712dc2618c78a83f507c78454d1a1f21b2caa954c58d3e3f0aa60c20d075552fe3fd8695229952f6358914ca9631c1c37254ad8272006a77bd14508523bda1d2c7230749523608b849ea90731b404b8aaca9030e6ca3054798f160512a3bc229047a153612f854ca7634ec44cf8323136551be73f8feb04964402a36d077082641d2a30c0790346367aa2fc5ff0a1d0d461a88119059d30862ff8c20a8ab297c18d8ad6a8970f54491544192f2296418b8a3c946f295418b8a36a87b0af40a24a7b947a289c53d8a6d08a20532a1dc7232b2550de29589d48a27144c28a84b724a532b6656801b022e2e42a1ac2c318f150b6271951aa85727644e6831913a1509ead283f1284d50a6b01830ea84f0fbc737541f877213b2a0dc2570569505646f8151067950262ac8656a7ff45941f39182a7b702546cf936490eb007c43a4ff5882e3fd29d8c32706422c8a6fbc14119a90dee1bd8df69fcf00c40178fe6a75f10347835393ac0e268a6d2cda526c92e9e198938a87f70fec5d34ef588523bd29c5c72d1abe4e4430886a10bc23c429c4ce8107e645529c3cdab0a790a1e1fd8286a6f341f41f98e40a6ef0b5c16f830ca6bb51fc17482df24fe4d6e4268ee6a6af161433a53558436315a4b2c95f12c93b2e5d983f319c52de676983e71d952d865bc8b61162a13dc55d47678e521d9a766c42308263b329a5d56513f926b64da899f12c20ea44d65345864e0c7c48753438ce20c3299fc67125d14cf60a493b126ed4cce913936f09b94ca62e48562a64f07bc0fe818a8917122c29d5321a4ee4e0a98fca4b0d4e2a1298ec0c1261f02fc62b53038e421a0a97dc21f0732547a97cce5f07d243428d4c08f089910061cd8205080246a297ac13b0035497e38292f4a21f39c41f4910e814f03ac0788a29014e497a247c48f09d1128608b84a0a5eb172433852f198fe131a977c7290c214bb631692529b331cb46cc52d583de080407c52c793c214ac55e52c181020f8295dcc330475499e95b8775035119fe32e867e8daf1b5c93352b781ea)))) (q (q (ReplayFast.packedGroup 6 0x466a00cc01300a6006414380a9081229ec0d2815119aa1d9c0768aed8b6204d46d841a594f600642048287015206940768a97891216c2204c013050e00642d4840894f7004cab18286881309e49104287850e014c2ad8a7b050e0064b33960b25aa004c3948c8900a62a5c10286af08123b9a54bc4ed2cce19aa53dc2870032582c96a94eb00250a1e00c801300a6493c94181a50c1603dc077820d2cce34343778a4f050e367c7f4838b04f50a1e9b28ad304e20e3c13d420d8ff61a54b0441a58ece004a00cc191002706945c58013050e178c00c85b080270a1c921801900a62e4c10695e300a62e4c00c884d043606940548287002603cc076848f19aa054415e8a439b6216c2009c053172600640d2884d01520a1c30a87032cce0aec008935501d6004c90093d915da2e6a50dd103084243f2106c287248600640d280a900a6083407980ed0b62161c244815100924d52244c5850b0e13bc27688dd09ba12246d8420d834a0a1c13a9243003202b402992dd2cce16c42c38a4312460aec9048a1b0419290e14380190b62161cb3381a51ab209d492180a9015a014c276944b11ba4824a4f820d841a4b1c376d1250842446a0dbc119040500660d280ad050e1cb42d48019073e179c94181b70c2a597c30c95872525006639680531726322437680192882138c53d4019834a0064143860b17961bb43968c890b5202b40298b93091e1a2c555881504f2100454b89f10cf90f7e190895f07bd123e12f824b048a2eca00ccbcb0dda1cb4143805317261854247869528824a7463882bb02220062247c1a501521cb464486152a2217845e586ed050e490c2d48053172623bc788848f0436290a247c0ff25c603044ca8c5702b20b2c2474bcb8dda1cb40d282870152014c5c980f101e603ac30a8695195a01c45e594409b4b451420b91389797069407880a9050e1cb4079861501d6014c5c98c890dda1a5465680712a22490c521ca43173732541228ff51ff9290ea7f83212a891bb63968c89050e490c0d285a9015a014c5c98a4304f21bb4305868b08022e6c1ba95691a4620545554b9b93e224aa537c25f198a091c5dd492ba0c2398c1238fd88ddb0694143827504f2290c3968c890b5202a4056805317261854995951112561bb2521c72d19120a1c0d285a9015202b40298b9301e64b7430a85e12a2209e413a8563160a1bb64f890fa841b40a464a827f1fbe10847f241a5850e1bb4ab382872486069407d86ed2cce1834b05947f25aa014c2d885870b0a1c04a928b9b09de13b45218a6f09ba083413d4b9b84364c3c9754a6f834a4b5414380fb0c1a1bb42d885872cce582ca3f837314851bb614381a501f6118c2d4960b25aa2aac40a860d0d16340454b8f0886b339b483582471fc106de13592bc834b0a1c0298b93249e4a0c537827b036e599c2d88587124647340d2884d043601c4a9a81790dda3c248f680ef2b1a531a106c4bb069e12e417741b7850e014c927928314de16a4106860b04f61cb43458401036e09c42e28aab119603dc1ac8c89239a2e4c7848c25152e2e6c9b59251077a28de51b8972836f29bc13d872d191247340079365249213940db8f0897372ab4a9a8a1a86b3014c1ac420d8e5a09ec6b894130c2a23bc5cd820d2a412bb657694fe94df0694143805317262f2c426837304365a1cb3386ed0c1a03bcaf181790b6230945378700984b097c12289e08ddb1bb47834bcb850e16a439683890d162f2c7848f070c162a5a5e5c28705ae0e243968c890b5206949279283102a2f2c6d2860b1556306660c8425084e309260ccdcb085230626d2cc890c2a17843764bcb8d1614f47688bcb1556097c4f0824514f52786673842917e92636190831513190696143805313c2118c0778da52cce0692768c53d0a7612142709622834b3b9c206840926ca06945278d8c9b4b0a1c2d489e10c16118c0298ee7102a2aac527cd4108522ffa4f0c0531dd11bb6a2c8da508190d6677490eb1dcd0a1e0298b930dda4acc1ac80ad0152586c52789e10c265954ad1844f04ea505c1ab9211050e213416c8cd4850f14ec143958895df105c88a435980a6293c57794652b461bb41ac827b271603ec23191cd28fe0b6493f8ed11dcd0a1e29d8b0f1b4e0a1c9a54da79cda41ac12a91229653274c535836514a12bbe376839b00a62e4c577861301de4e2c426807128c12bbe0299655149e09ec8e68ee6949f0dcc376caef0dda02b44f080531726293cafa95e304f227c45944b7394020c744f34b29941246bc00b4a4f8dda2bbc0568053172609e452791af16522d861ba801714c92ca64f88b0fa202418412a8e6295df586c3764a6f90c2489a376c9e100a62e4c3768a6f15c3156c4264a6f8dda51fc0298a6f13c21bb40298ae114ca481ca9d83f315cf10a47384ae189de13b4a3f939122ce014c5c98a39235e137436984b926de31fc25d899505de09cc95e8291047a003c2ab840f26b91bb630991672caa27840298b9301de1bb4426953502f2367c430853b29ca3c22376c9e10dda184c07780f72722459cb2a805315a605e46cf886129ca3b9a569d3650f1601e4276868729262b169b781a88ddb568c9c8916707122ca413d936528a601e4941803d00725484376949f2ad529be10d92eb2452062a527ca3906ea299488083f31cc5) (ReplayFast.packedGroup 6 0x3dc7f089e326fa3c341b883b71daa01e4a298039115249445c98c610d0e1194a2993651daa1e2c21a855f1fea171c202827b06e60e240d44ff580f6514c0c99365081e198c78885632a32141c0d38637279e13da7f4c6f125fd278e7f0936500f601e4a29803906e23c341db937513c621327f0c371076e4d9416f82d128a6277ca824fdf836229ba576c33d15da487276ac4332792513a4f1cba70612171c27b499786420c544cb4317862e525a4efd5bb15e90dc620b84191da90dbe574837106de14ea40ac8150409275e4f189df054a275a7ecc53103a53f2e7e590b31eaa206c82d42d585aa0fea7e8c4fd093d1e5e1a68797059d2f2e1358bca83430b5c17481a09b970e2c8e94d098cd225da5aec203051222a24fccd1d13f2357a5acd06f20ce41b46e5906092f72d644bd8d0914b52d665ae8b589f9709347e0cfc11e46206c7e84ed18aae16ba767c2db14ed25661538958953f2a7caeb4ecda6ca1e2c68e950c9c5b1b2c84b4c9b85be09ec64d819b1fd1372e2fc89f294a7294c9e74d8d88ca113457ad40515d24f3a4f1c9e313fd294e5749432862f0a7c50e831712cd28d66c385ef1e2125c64b88a35062e294a51bca3714bd2b3e1b08a4a958325ac1b0897e946f0a7c516498d946e2634567831b1341118e2318a60957f41c425a8f4694f3292452a836114f128361b28af493f319246c349ef93de27e412690a493f33c8c2558fca93df3d1c255906892b30a9449f495793de28341b089f8925b07bc0e6422f925a08ba497c95705360a9c497495792b20a64560492d92ae0a6c153892c92af2afc14c8956845f08bc5434d7f9822112a6afc93d052534363c588df28a658dc68e4d09864a2a1a65cd3b12be532b69a98a0e9913167c2cd8a5c93c7275c14b89e293bf275c14d89de98ab419c209906497e74e6c01d939901860a425e5c2350ac52e9e3388cfc9737237c1844b93802601ea5c5c569289a0f0a582d39119f92bb61be833c95cb07ac0e64ae187ce38b228ec72d0a3921d62568874833308540cc4ad9804e2fca40dc4b5103529be25a9644891f123c53746b58d6a2c124a8c5e912a12a761cf8c5486a318cc1a8454d845215320ecc4ad03b1021611280849487004ca534a29854e590a512c36326691dfe127877e91a70d044694927a262282a492cecd211e10647674923864e250a068c0d10405245e0f593108ddb1bb421091128ddb4464209911e80330064376486d95ca2b3c18e8b2e8faf1cc48f8462b924e18ac52a4787a28e12d47c1462b922e0a745124463954e2c744368ad888a3249414c82a315390a1e80680ae832318aca7d415f94ae2884522819114a5056e03c878b03521a1a009c01302be19a40ad828701520cc453b428782be004c143815b28fe5a52143c01302be19a40ad92851245057e009815f02b6290c514415f88a2004c3eb878708c6056c143815e890f182c30688ca82bf0e7405488df256e02b427684ef02be4f440cf9669121a4fac11c848704ea47242b1428780261e1c2f393532cda0a1c50747878026114405488df02b61e1c30947d788a209dc95e80ad02b6004c521861306e6057e07a839d09da057c9e89457050e1f5a53bc8df0619290e22880a902b6004c46f87868faf533c93347678fae1d9a38fc71f1509248ea45807888a3248c009845102b628a69c893ac9247248c07d8463002651fc0ad845127220c44b34830d05be2bb2491c923002611440ad939103124ba2491c45102b6004c03c939129151f9e39a87d3078511460ad801308a251fc3c3d3210b61114600984512ace2ef4678445182b6004c2288bbd0f0d114622880130c164d4c03c4451a9da056c0099567177a4e0c2d8415b80260e740ad866908a21f9c05680a901da03d446f8203023224345d3872d0c16342410247e788a2056c0098669073a2e9c3968d5f0c16081431785630b8a13de16b827a88a3056c39680132a0e1852180ccb90b9d056e009815b060213dc9c882c10436114407982d90fcd114610d845125d6030405f82d118ad11460a9839d08a24ddc13d44f782b6004c93b8cf088a303bca088861012a28a4b0c430182b60aec16180128323114427b415b8322248c009965508c63564180815b28ae4a04134804712ed0c3e1878ed508423b3a187c4230852427a0adc587061e21140ad83e086030bfc1809428832329dc00982c3132a02a446f82d10322290c570471fa86e2a0c4ea8a59149650ec0c7871e8033107c00c41918152237c1ce80f3032235fa570c2d1002629dc05488df015a0e743099391256e0c3c08c966905822b8253bc01305a229dc93b920e94ef0b44009939114ee51fc187966905ae2bb613d91cd283d29dea298a7695c3533c0d44a7780260b449c8936519f925ce53b8a55064a25ca53ec8612539064607880eb007606441014a7b95262a941b189de8faf4e4c190832716751d9e52c8a83064a25e2369ce7d20f609548a7428789da1b4c9f5419182322432029c7d70b9d006688f84252235004e00982870322559c00980531726006414381910ece213453d80a901e603b40a88aed19a929ee00980531726006414381910ece599cafa838b0be651cc4268ae104f601c40778d0d0b621bbc8f68271002a0b3c0c08d8d05de309432a83bd081329dc53e8a54850f554c00941a58716)) (q (ReplayFast.packedGroup 6 0x4c46680192722184c51c845908ce4d0422894950cd610a4903466b94721164233934108a213b4335808f08662374173928b09b919aea4a84172201171e0e480ae88b357845324019803223342d885871dd63c3454b8ee50852443a00cc2790026006413d84590c1a182c276846726823b9c2e39405279e19ac8f94a9789da004cb3385b108a219ac2c391d503f6527a22cc0191dd10b9e066954a80330064009846705ce023c21b8a9685cf004c27784672cce13b430585a5096e16c4335858708b100666ac92dd119a004c27784ed2cce006437684b719c24804904852f0bca475c11082e70e06135c24882029efb449c9308f7ca2130fc48334ae795ce37ba880d11707e6399a87ec45d123127662979200939b276418f89cc9ddf18bc38b82ee8eff15a43bf4eeb9dd6109c21491249dd73bbc2128eea9a83130c29e4aef8a7a14422d2c5a5084a2bba695cd41082e34aa2d2d125082a446218cc29d06322872116ca39002617d42288a23146638fc7e1906d045a2b94010802f249a169287dc0ab19f943ae3ba80ae9fbb238cb044ac1958225b2228c4511fb9425602f8ecc935326a44cb497392e6587c4d08327165d248e84a83211245425647c832311fd3f962f38cac9fc310948814fddad1624524d4c41713513b364b6829d12cd37a609c85489b5f297414e8a2a99cf011c67e40538ada014c1e149f58356441a4d4d0651fba091c733499d8bce354a4cbce711fca091c8374965a4ee34820edd62d03b5026e04d8c831b5d257ea4d891887f7257c4b289a906be26720adc9f502b50b561fd899705a932e620a90948763171435e421d843a1cc41d84bc98026119a4ddc9bb12392d7e226846696b3112c06692d296871c042b14b31966225ba56fc31b064e2b7a47ac8f5123a0c944894b3194660c7c5344ad395a637a412b824b1d812c362c493189317262c18e89b28ce308145208674861719c41854afda9e2490a576c42b2845019e010806695cb15a42b6912895bb00840138e0895a73bb46f7824f1d7d0a560fa8294940306dc167405b9c7e41c4826805b28a1191e0d48080869b0d340d446418c8e153c32049b1842256024abcc3325a5234e260853c918f080c08b8fd0894314ec25084c690ff55c4aab45f986ea27cc2fc859d02b7056c57e83631685218ea9f894f06a91f0e2e696be8de72c8c2ce8b2087d70fac4ab8b3106c62bda07bc0f707c117e61ba89f30b3a27d2216c8c710c50fae4ab836506be2c32160d3b5127d05be43f8a0a82b727d450040f7a44e2902078c1f315c901e603d801300f203c41cc839f117d01e6078839d073203dc03c803d00f603cc6698cc902b633141f2925082b703c407b8ce704ea32742dd825f00f200f4664858105c60b9416f8c3919da331c168856b11a6330a078c0f700f603c4009945302b60ba417183ad02de09d4379416f81ee01e401c807b02b60b8ca2982d9061203c417483ad05da1a1c0de9479094604840c6803d005203cc009804b02de0fac13a94f5202a313c5af82c087d7012c03d801301ee03cc03c8029007a03c4343818d02b604840de803928f2128c17482e305da0b641d69453061205bc78a91d3211209d4928835716b105be45d85b3109a418c833907120da41bc830904d07d617e43658621164226c456e87c32b0a10b40b745e9888e476c2f48ce086db0bbc1a88aaa82b70db403d80f702b6004ca29827904ea2324379d2ab117d0db60ad80f700f603c403c8687007200f4079801328a609e41b690890d3e1a5434c868b29ea22a4177835104090db607b945300f603c403c868702b609e4464803901e64d9416082e50d1e325464d840f19c2141ca4986f2858322a4928961c82b7056c03d80f701e23f8403d815b01ee02b407884ed05822b4c07b836d04ea0b441e742c18dfa19cc576415b8582056c03d80f7015a004c2d98079007a03c4079945309da211442691092a1a3b34875870d15a5056e03d80f7015a056a160c0f700f200f403d80130b6603cc8448cb9015a514c27684ef02b61324251906d1f86418c7a38bc923dd056e27680f700f200f403d80f128a64d9419e94cf27a20b040ad50eb84ce4aaa852c1b705dd405683b90a120aa4054732909ea1231c3492f508fa8b602ba814cb8909d5269601392a6930b57c48148985052e26920dbc115036d2f8e5f19188a0530a94adb49e38e221c0c350455f93c6157a75aceb51ffb10a49324ff5894a3d425f9cbf328d53f861cc843d28fa516c1b686fd15a50ede6b5840e86e30dc41db45c38b7e170c2a38b469d5b09cc9014da98e4e1a826b5c5bf24b934360628da8902b544440a4c9b8b7e170c9184c8989f2126a4fcc027004a3ab242ec26728d51e2ea0c93b30bda2172245c70f251d064e2fd949681ef2e4c245807b032603dc9b2878b28a626544fc964b117d27e668e94f513f1064e03d848b01ee2e4c0c99375117d064ea29848b26ca01ec0ea8d0d03264d6a2e0ca45053e287a245c0f70b1e1e2c9b2807b17260b9416f82d128a62654a8289df1e0e3c2459f950505a20b7c6c684650e1a1c1c2f985c11822326c2458636967f4d0423249e38b42322459f455f9912296a202d4911ad612c48c840f7a6ca01ec5c9830f01ee278c1b883b700f2101476894f5081e2784343850b155510169b2807b061e) (q (ReplayFast.packedGroup 6 0x6404d877f0fae57d4384477fa7224b5a384c01901361f5c1bd80130bea28e45348a6b13a6294459489150e36028c9178eed1bde3afc973877e8d7710a4af4463385d20bac16b86328cff2dcc191831513d5191e07b800f0022191a246c53917c50dee00c809b091a0dec394809b18e618421bdc01924da1f5c04d837b04ea09e4ad1939106b64b5c54b8a3906ea3f8487f45058b7616e481544938fae00621bdc01901360dec246c013015e022404591671b7d0dee1bd80130d710dee04d801924da004c309846706b31794ad186110e52531a0f8c013277a4e8204dc0190136056e50d87088137026c174837b0032026c0a091210c1a0bb40ad914d0dce36ac3829693248e56b20adc37b00321f5c04d8141026a26744b285b10b0e07c41ac85850c16183400995ad172a056c33f83752bc643e20adc15b10f646e21acc48f0cfe0dd41a7cd4b07d22efa0f8c01902820b642c3858522422ba493495ac8137006469080190fae026c0d0d5e52bc5026e1bd801918e24c9c936860d03e20e2c1b981a10b6216142c38701244e09e413984e72b5a1414249809a834307c41b9838b06f60064638932724da4484b33860b0c1a13849ab82050d7a16c42c382eb1f8e09e4139809b190612340d041f186f60064993926d224218341a785b10b0a161c380835905de07c4a0486d50d5e0dec00c8c7123aa599c30680132b5a400400a8271070d0d66ad68c7f0d7655521a7c01918e2475493696670fae058c00984a3069e0bbc4a986550972161c1ac845121f223ac1368151023e36c2475c87b06e90d3e00c932706f6182c3068eef09c24d5c1028c7123aa599c65e827b069e23aa65ec37b2cce006499384e10c1618347779357040a32f4638801323c6119c4de844d0d7648021accf4720de41848dc95990ada441c0d88a652ba606d47639069276e0d6265ec60b0c1a004c9d0800f002202bc65e89bc990f39041f4907294c3238c37041f98102080c0fc80c90035036e8e180db01be37c24cbc729190e185243fcec920ee0364720437b80321f5c43f8dc114c21c242d880130b0e57d470e89bb28561174051837a8c67265c319470987121c226e0cee910ff00643eb827904ea3c3c53092dd10e224ac50d887f152f578c0adc15b14f738b412882451c35286e09e8e249257556c1ab82d924d921fe00c87d7002621fc43d8375143521ee495887b2ae60a6453d487f952e21fc7e14a619ab24b5a33fca5114d228cc53589d30cfe298256bc26d06aa07d46d84709827a38620adc15b0e120c745b98dc115ad38960558bdb82a2496a048c09117b5279e18d89e69c3f38dc2148df28d4b0f6c1ee855727d115862b086a4924712745c648f5924623d270bd2090dd933ae2688b9497774f3c13d405b91de185200cc05b00321fde39680130fee18425afc43704052666a5c912d0d9a44924c3c98706420c6c561498793320c544c348eba75226f21d8c34f07612396574853485cf3e140b58e7c80b7006402d88a903f60e742d481eb03e62114960872d0cd2239400982c519d623bc6b58b5f0c29016e009805b0732123ca20848f073e0e646628bbb08a2425448c405b8032444c34a805b05ce0b5c47582e92882265e1288e1691d70064173911300b60b5c34a944105d218ce7e0824b22110b9e88980191c3e182c2d4868b0a1a016c16a82e70a3a2aac34a872d04f617146758eef0c664f3c71383708cd74a444894633a6824754b30899d03f623ac09d84e880b70b9c00c80130b52387c3058aab0d661a2c286869522261cb402d83890c660ba413988711dce35ac675862d171a542c3154633a0de109429d906a80b70b9c00c85a91c3e182c555868b0a1a1474889872d04f61714675862d0c663bbc02d8139133a4f3c773405b80321a5433b801300b626a41ba8997085219aa4d4cee31cc624ac06b891880b7418471f907120d20dd41fd84a900c6016a173c279222600644d4872d1c3e1a2c00985a90c162aac359910f0a1a147434a8e2505de0b9c6a082d51c4e27c47e2d08120fe1b2483d4e2d9f8a092c7204e2585aa1cb44de8c7f05b20044713925124e2263426f83e12aee105c7169074935309e400c872d1c3e1a2c00985a90c162aac359910f2226143434a827510e226a417782e71c49443e6b5920085cf02ac09c814308ce006c274815d82ba0b9a712c53b0b4926a600c80130c1616a4345850d0a3a1a5439689bd18fe18bc16c801119d62e346b591b908a218ac26f83e1221e53444d48a849c3f444c00c872d0c2a475cb2b869511de389477492511e0e294c16b8b91222a510470ed59b04a2091470f83e51c394456267951a94a709ec9e782c914a5389600c80130e5a185447785e12cae475c96e8d59222616a478782791c493a365f1898c9c4b1a5488a9119015610348ce86ed24a20b5464a8e8d1c4a36941d1891300be25b288cc6950442446416a911b1c4f5104712c251048a389470d86cb1c4d446e928959b291e44eca81951b2a1254ac26f8637131a55f49385119a23211444f89216a233531454b887f90fe418288ac37304ea1ad2889d6490031385e1228e031c2e206c71351099c9e38f440d8e04a2030dd46d64019919a0064907884c9dd702248d44ee58026246254bd1091c7d277e06b84191ccd19ae6f782471d7d116604c89de8033) (ReplayFast.packedGroup 6 0x2a0c52c8a81074a3dae2cd8f6a81f3543c07c50f98d6a158a3cdc79b14c91bce2af86f2a00342548008b7ea12b16842ce8b528f372a0c4ea8a591502166c3cd5075921a51fa839c39b198e17e467145e99a9e03142f489db089940062cf8b549f83243407c494b92963f04107893e90c70d540fa81f32392218c59b80489fff42d482e8ad91ead3f8654085cd15093f76a6189788ce341ec85790ad20b2399480b4485949a287c150891086231214359867081a3237c06883109f83252c4d14fa98842108c77d4f8d9c5239047278e651c793a8e75484251d45396e72f84251cb53c669589033051d19c6316867096b7150c2a28b5a9dcf1c348e24a119d323c5c06b90a091fb23f408f45ed8bda285c28f8a10929f0d54136894e9dc70a645504ec9853a28722a4c1330a913afe70c908091d723ac1fd4ea7a9c657e2003c249000d2d061268b408f2f02543cb4d0986623422745d4c900f13a160f492349c8703d49334e2d8436520a713c669256938967c6937e9413023c72149e9941227a24e6c3af2bb60eb225dcb8d03e20934794430389760c0a4adc9cd12b5387608e86351405386e08684dc981f2a0c51e831f12f12d0633d8c0e8cdb156433694f09407224c4fdc93d2389273e9a982330e1a33f21fec3fd20ed2386834906120224194470904c8a9308a412f854892cf149c493495da4f258cc434493192ce28ac1928a2082cf092c0b34905939e241402e895c8c7718ec53a46018e42180247bc323063a24c22f6c52b11ed148629089fb1405115e22b887a888f1e2422385ed07c1231615488c4952f46bc8cb8a96966f1ad443182390ac51486290852b166d27ee28f89fa88bf3a1422f4a89a3b22d045444e19a0be42a480d88e1212d112e064844a9c1f09a45e64de99eaa42cc20d905a969b2d2c2ce8b4c9b83062403c4cc997660fa46644d4ba11a0fa47274d2b9a9e4aa265ece5d07d2433a497c1b113ad247e4978a2d15120a8448f4c87a26e0fa47414a1b94360fbc1f88ea69907553caa443ddac7a032c06783dc96f758a485548fd897a325a47bc52116f521fe47e829b11ed036e06d887e98e73a641238ffe98bf03b49b64bcd91260a3210cc21913812ae6153829915712e569fe80ae96e74a04a02919696bf12c4afe4b29837e5a6238fc3750e3d1466114825f1bd105be28c816e9533275c1af8b292bda0a5c54c4b29854a1702592c4a920f12c869408a428607133c24e40d198660c0c0684af394ca251c15382a3164124de4f9837523b20a9c49b4ad7a50259a4434963105192b4e0fa81ed03992b3e1478869051a1c343838893022255d2506c893238927b6a0b826d081d24ae4f6892b141a0cfc1b189ec952f515c11d95ff007e1132529c35503e62b5a064c0c91c1d286e8c283f31d3123c637f88f093d706dc4de48218dfa2082319c6331201277e9c1833c93b733845af41318baa04c20dfc1c5037e080a4e9c9eb15e60d8c56349659ed626c24a4c62d24b1149e293852513b524aeab78b2492470fec1ba88eb80c601744a446178c2e560243dcb2b14160d945b547d7950a2b3c52c477fa82e55541ab83550c6252d228dd2c51f09146628c85271421115e4f8941708ae285c28d8a108e13046cabf4633923e0d8c48840e38146038a30bd2b90c05147662f8c7e8a2b10642149178833308cc0a9819924b51236114825f038e0704619834f838e07043b9422d9c4a38620f8d18b096a12a47d4409ba2d23a2a00cc09b00324e2a02dd67914c900660f8809b0d2a006427285a902b63f7402d860b0a7a10b202dc09b0d2a16a47ee801902b6016c0f8868b09ca1474539834f05d204d46a9822c869f1a5427284e3264e2aac35996a9091908b613d853d279e3c22106c29d1395016e04d868b00321f5c2d4822d091e016c305851d0a1a056c31989f114f5016e0f8809b045a1cb48eb91eb00b63c1c3198a5283e3026c106851501361a2c00c84e509c61f5c2d4827504f2056c53287090c1607c428e8375190e185c359834f1555185e43883750bea14e4a5296810c2d1c2600c809b0fae29940ad872d0c2a4b748eb942d1256440228ac09b0d2a1a2c00c87d70b5208b4396827504f2298453d815b0a2a182c28e89f08a2b00640ad822d14f6026c34a85a90e5a29843eb92dd125627c2249c6b30a29118e1de862a845b124c116877f013600642d4895309c61394231817f02ee04d44ce870905d209ec16c87070bc21794a9b8b91179a126a384c4630032026c09a877f0fae004c0ad899d05d209ec2d489531fba1a2c28e93cf237223ac4d444638032056c00c8c710e1247541ae87d7013613942d489530666004c1c584630a7a472a384c09b09260064638801309ca138c2d4895306661c248ea84628eff124c3bf822d81361cb4116477f8032026c19980130b5209d44a987d704f221c427184e508c61c240bf81770efe023c69587748eff004c00c815b015d1c2649182ee88c7118c539894d0c56018471f422da542026c00c872d0666058c308822d0bca50b42b0409b8032056c04d44779cee0fcc89e437b9e3249ba04dc09b06f6184c39484768d7719fca15440990da102223bc01308ee119a1bdc01901361dfc3eb87092bc6026c384837b0d762b4a384c70901360dec0098a392bc2509c903856108ce246421989de8e13)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3e40bd8c8b015204dc66a82ed1e2a44bc00984e317fe4b341de83ea8a17004c1a68465018a05ec645821b01f202a466a8dbf02ee138c293928107ba17c4145919704ee09ac13385e90a16565c5558b608a4f086c1a680f900261194062817b191602a409b8cd5057a05dc53285270ec3281c76891a68a4f149c6e5853c8a4f372c5398527117e2dea399c5c114990d3654e80ef0ec2054c1ce817b026e086c273813f23c22184399834d17dd2ffe65e937e953b05ec10d87612c7204dc27382d923c11d866128a9d01de05e4009817b08ca2ffc53293750ec130960bd9375153a05e4077801308ca30945ffc39f25024d044309405152d2a760bd8013153a086c23280f904ea4dd49408bff0ec1156e0bd855a99b703049aa4a9d94ca04dc0bd821b0026119407c937509ce05542d98c25073e2a7494093410be209dc1358267235e2a5c2f480170e120dd498d95ac984b04dc0bd8013077a2e225ffc21b01f202a409b817b09ce004c23285b326aa0f5c45f937e8ec316ccafa950d0ec12e262d9879b08122a7c836454b9a46152c5ff48cb85e628ba0f9c44d012e07cc4654b6d91ce39ea1f5c3eb28de167c5b443a5abea1bcc2d0859f062a2bc20bdc33902f50d4e04a88cb0b8a0d4a0bdc2e502f5060e800937282f70cd488e827504f204dc0bd8b89153a004c2d981830626086c66d82031a9e4adc4ca888d184a0e945b682c70bf1336e381870b0dc222fc8394c25a13a3e848c284b5153d2db61899241074a0b4492b8b6c874b22fc1d24b89866a0624a3282752656004c2329281026e113c13c818306262e2466d82d11849336e09b80132a1a32f61de8a9e984b16cc612879b16da49c435a94b4984b4064859905b21623d545e9c4b51cc92e2645f85b320fa0e9680083a496db4004ad44b4d9ca20fa485c492f9d520fa48b5479b8f3658923bac21b0eea030c4ca81e5273255041844775a73601c4430892f048246bc2ac85910eea1372497d39b026e086c8f08733036e38b46e7479b96da2d323bac13704362184a464761a00241b2399cb8923c11c4600985b28c8f1b6436a88ca89434fb43b044778d2a16ca0f9c50b081d04fe422833309cd04de09b81f300e2086c09f80ad07b30e244e0428b87ba2dca0f9c137015a444a09bc21b03e604dc1ce81530eea0a2c03880eb01e6006c0db827503120c461868ee706110a2e0a095b9026f004c88f81f304ea0a2c497831109ca10f40098bf3026e57d4a86912520d904de0f9828b17e601c449780a9026e0c440a884e1121a10f404e83d903ee212c38843d981e603ac038821b0026080c15b879a8623062414542919f1a3932145c1f3015237dc0f98275125e004c148828b043603fc062888d24160b9419a84a32a1a0b4480a428b83e609d40f9801308ca03b4227829103061394270892f0436058c94082e5066a0c4ca8682d105160e6c1aa927d09410a4627284e103e602a40a8821b002616cc148921518490a4600984e50b66060c18984e103e602a449781510436113c232827505ca4a0423b94c905a20a44381839b0e16097c7658cdb0dc22f4c12383748523004c232928101da080c18891af05222a5c11e95ff0022155c2c88c6d0bd2103c39995828623080c0098465250216cc2518d2b197a1ccc742952507b210cc21c90011bd2128432383111c3112860d386b5094132f62329281089e16cc251838524fa12dc66d8de91c3210cc476809b1cca32f270cc8d71c324064732905a9bd342c47528247201534ae6958e8506ea54941ec8d8da39243e2695d27d2b51336e2af8a99223111de00985b3002e4e24219841708ed31b6373927d0a5a390a612d32b1a56359a3c5c3f107de397215bd3b30f16155c610406780ce008415b4c198e12317a497c27903e50a2e2d991191bd107ce14581fb223a07cc06080bf026e49fc06280ef0d791e6e45f90888e23336c25c811e8d7b47a413d464b98ea34f22a5ccc5125e310a145d2eb02f207cc88e821b04f60a2c1ce8861069a4cfc135910a851707cc13d821b01fa44749ba801309ca4bac2d98071290205e4270828b0c9e195416d87330f36152c4f48d5f0bf254dc325858f1b19152e9cd93990a96218413586bc851707cc13d821b01fa44749ba801309ca4bac2d98071290205e40c084e105de165438887330f360a2c4f485f90a7654ec612886085174e6c14589ea8e23004c2f9852d08ca5014226858f06e1192e76984292161165697882ee86130c241868591255907ce88981f304361654636899502f20e74a08842d05ae534a2cad11d26ea444c0f98179153a01c411d801309ca16cc270911d0436165410080ef018a34ac187888d2a1a3ba45ba93ff1ff617eca4e4595a22607cc0bc8a9d00e208ec00984e50b66086c6cf87110e2a1c2c07e846513c2163c2ca844d1832130425b838b05ae18dc325853aa24b299484a8b5483e707cc0a0946505d607dc0fa886100e20e2c29d8e85012e3c2288fc4e50b6544760c49112a0834614820918321c239948a1511b8a02539277acef528cd1cfe2b7873ea2334004ad483a4a22b1b2c71b510d82364432889c21b01f3004c07c80faa21b025c283915c8f370dd43cd510b9bf644349a1479b802606843cd434d873a31b40db834ca213448c73683ed22150d3604a834ca203584c53243a594ca) (ReplayFast.packedGroup 6 0x4dc434f8db10b59012603b957b009108660fb892c80930e3c07c80f11fb201dc0249555043216b42c295c484330e3c7ec80492aaa03c48cd87052b61012603b838f009249e42c4922080930e3c0e980f115a601dc0248219138207bc0e282ef080e277c2d644078d3e0bba0e2c6d90daa194441140f980ee0e3c1768139027a47f40e280ef0b5e281c2d98587111213a4203936501f211bc22586bc84031b6436a87171685033e2c295ac80ef004c03b8467071e265a03bc7612626004c35f81ab0bca1b94299867503ea07b410080cf019a255c03b89f7003210ec21b82e505a20c243ba84172aee3ffa3bad09720a629bc7a64675871e1d842f286e5297e1ca490285b12cce161c2268cf5240209ea24cc675093250d2372c5e50e5248141c786e51af2238c50485871f4e11323b0c2ed071e45343fd82e3027a1b7e00992770d3701ec00c4689830201e231bc4171ebd18be07987128c0b043495b45e99e2a1b7a2d3ce5f1ca21b2c730455b88ae58aa2a5c05b08dd149e0b180788a3b18840838e8887570a9419083aa8a23052caef450b8ba6114c30244d3864a259224bc07901f503fe02d807901fd12561cc839d109911962dd826488c726fc983445780b601e2223cd9b2426302a203c6671ae90fae212916c87c3108420b915a82c308840b043d98dfe52c21ebc01329990eee00783b980f2016c03b43b38d360ec630685b2874b2f2423243538d2a2e821a6cc010a390c461cf83990613118c2284305802201da17fc4c72b590a2e1ca83911595086e8d78a9719d61372037c06f015a0e248fa406f80260a2c97d828b05be01bc168805b067a541457a821b05fe3c22145c2df002603d4054828b0766119437e86fb0dfe0b4413a83570436237495b830508660f541eb85c90ac6243408d81d0860b004c60c84dc851702a407a80ed05be016c19e9415256e0b4413a821b27a22fbc9f58863022e2b12037c05b03aa0cf403782d11642519452193410be22f2c6568c79092a125c145406f818603d413a946b257e0c14383806e85ff0ee4a2b93d080df01bc49e42bb9c9e0fcc85942179d060fcc8ab41d18dfa2862088c21703a204e408842b78b9a401c13f90448437016c276418389a649ea0bdc6cd1b0a42d20b7d0ad0d9642ba0aac62f0762081209fcded0852397a075d3870a6d01c692585a680b7016c09e807103ee016c07580ad241903ae1c4805a814f12bc7cf407180b603ac05380eb030203ac038821b07b2016a075c0eb00b602b407d40eb81d602b402d4137a9b22392088c995037d03f6800818314c903be37f87070dc103ae02d80132a1e511a060d4e12b3902fe52083e080df0bfc119953d0c6d016e09b801302f601bc05f839903ee1c0c10087150e1607f40608071030235c404e80a9109609e413a82bb023e03ac271805b111a111c6278ce90b1e33743728457198d016e12f8d2f19a6091402d40eb873e0e642d980eb198a34f42c788852a1903ae1ce8399074a0d4a060c201253902fe037817b043603bc05f80c3244a03fc15d89a704ea2fca05fc0ef09c601bc00980c100e205e405f80eb1b3e0adc07e888d14fa221a07ec0c1017e03ac054818100e203bc037817b043603f41a6869504f2429415d40fd826e016a05fc0ef026e03040bc807100de05ec10d8013282603f46a780bf111a016c1a68ed128b23c1a060c06f02f6086c07d80ff01520302077c06f02f6086c07780c3244a03fc15d8179036e09d406180ff06222fca077c0ef02aa03ac0c0817900e205ec03780130b660eec08881370436139c3ba813f04f20aeca408861271e27a408b853702de56545c48a992bf903060608c56822302a410d8151022203ac55681f3036e0c249cc41118152054410d8cd5265607cc15d92bb02220c221ddc17b26ea004c09b817b02aa05e403784e70eea04fc1dd415581de02a4037817b0436336c07f40ef82aa156c0bc80130b6601bc0bd813709ce1dd40778d0d111a07ca077c13702f605542ad817900de139c3ba813f0436004ca0980ef1a9e22320aac01300de05ec09b84e702aa156c3ba813f26ea0eee5c483bd14c90e961de95f486a716cc1ce83990f36102469e434d83e634249cc41f393ca3fec84e824d1f9103be2d9939913ca3fec1d2909c80df05ec09b816300260d3433b84e3191601bc0c080f301de016c0f98695077633146768c3913f215bc40d81d91986127466b41f384be0e7c4f182eb0a9609144ee40ef80260d34232806f01de05e427181f310c20a2a0f9c013069a119403781790436353c07784e306a63b443458699080e53d40f9435380260d34232806f02f2086c6a7813701de03cc0c08c8b09c619dc0b1886112ea14dc0b783eb0d121a4c175864904f630441a943eb97c62a7c4fc90ab215e3d4c851856903b10eee12f839f048a2a7c62184b51a8901be1a68c8b09c605ec09b821b002603e404e80a919aa01bc2328677073e07dc247884b14ca0fac503869524b2142c29b83bb086632f4664450b84be1c2c0fb851102de34e46878db51ba20bcc47343eb873e0ef454f8eca80df004c232821b01f201bc0c6c275250101be0098465018a086c0bd80f90152335415e81770ec2142c009834d08ca03140bd8c8b043603e40548cd51b7e063404e82ed05b20ba413a8f15225e0d5c037821b069a)) (q (ReplayFast.packedGroup 6 0xa4603c82910ce23614491907e8cfb01e405786b929fa19f4251837511d60a42443c2e30a920bb40ba8279039214640a191fd01b6221c429898d0a4a05bc83d488785aa1d36837842520d51c7e1d789cd05b21bf4a7845ed8952429a2a4c265027a05da289ce4120c241f484082570cf62a1c52e891d23461c949738d9114564a0453840cb929e032c40d417585c6144c1328175003215240bb45138a260b8c03c85190031144e17182d904ea0bb4289938b0d721cb403c95c917220064586874d26124a32289c07904f20b8c16c8275013a02bc8f186b9277a09b4044808b00324ac460e823b25a613748f095a3237a1d9c03c94c70a261c7c2f68da6910b09940ba474da12229da132c26503921d341c58d408e9b0994261826503920bb438180ea8dc7130c0a2426584ca09d404e884b05da097c385839b0e060e7c17182e90dc61d346628d451a46328467986cd04fe0d0454d474d84ea097c1cd839d0e9a33b46618c9d198e0bcc1a086cd15911d3613a825f073a0e6444282f30e9a09fc65f8ca30d9a32ca442ccf918ea327a3a6c39d073e2a42132c2751962337417182e91a7231d46ad4003904e20b43c7874d04ca000c035486384be0e6c1ce83991986331c17995f7146121860478ed490a7266488290ff0d92440a3ebc4b709dd1aaea6e862911dd04468fa946528fe04422e2c0c301fd147e28f8a848a1b0f749ac40a58ade191203fc07f0046041c0d886f701491376162866c870f3ea477b41618b8a523c28686b302aa4d0a09dc95912a9036e06d83ff05da2b3c1338275021a0b8c03c82e902c204e47d78387147204ecb1943878fae26a20b0c079126e26a206dc3ff05da2b3c1338275021a0b8c16c8aa306164d0403c82e9109a04ec49b8a7b08da036c335413b87fe0bb417181391aa617bc2d78d86821b0bb417482e3038a0e1c07883ff05b2214c0b08d53021a04eca97826b0d56158c26e85872b61137617182ed05d21b9c8e9956c82c30e1c17182ed07fe0ba416c8853027653f4b4c952f01e225dc0a2810f021a0e7c8d7828909ba05821c3c2ed07fe0ba416c8853027653f41c346ab8d560744370413b85b20ba409d8d53141a283c13582370dce29842b184bf03a1214e49e88f12b8653da40dd2df10a519e6587825304a239fa1aec61f0cf1096e03182110e4a167c12d83aa82ff1944393958e82ef016c0bf817721d5019603284571c5d019603282d920420d747dd82ed207e0b8c8138861046240ec0098ca902ce206a430c06505b24084176903f05c6409c1ae8fbb002632a41f981672076206eabd903080cb3cdc032902705ca40fc009881b003e0d747dd802f01a6093c1f980690e9e1f74411c4b517f9019679b831300ca2184815406586ba3eec06982df05d60b5c1749027207e408479b82f300ca539ca1f435d80260d746b7903a86bb0d74815882305d23cda411c3f306ba40ac16f82eb204e40fc16b816b083640821aec82306ba09ea411c887207e218c1718f37096a208a431c885110e40fc81e86cb202602b4431835d0042016c069902727ea10f44308251074640c452f8f3718a2229cb4c92d32075221e17282ed10c23cda442c86300b602b4abe8f3710c2208c17284b5207d218e251903d10463cdc21284c32071208e81e886110460b448104861a0260d7402d9027087a09441d18bea904715b400982e5207e1b2c3108645109e1f6c42c881ba8d240ea3d0c5891baa49e23cdc5b30f2349dc00c4775830257223b0c03107d259d238cc03b07711af63348da886ab09a41668bca855743dc15584291dc10aae155835501da03d435e90b720be016c03c8e6104a21c6400990f71a3e02b413a827926ea431417783a3057a50f452d890d0b9a010c6368a5e86ab1af485b905f0556016c03c8e6104a2004c87b90e5265617f4056827504f24dd41aa95ed21891c667eb82ab0d7a42dc13a827926ea417c812946b24664312155d0f70d7a42dc13a827920be409486282ef074604841558fd7159e091413f8a21119a516ca648b99079e247c24289cb1fba1b3ca6f42aba1ee09d413c90c50d7a42dc82f82ef1a3e146438c8e6104a20aac13e80af001e09b411f92d30476164418681eb075a0ffc8de83748e3305d493542ab85de146486290b720be0e8c81282510d72436c3d287910f420aac2fa85fb1ade43d235ec6bd1dc210a487b471789f2501235ecdc11cc21af487a82750e2e59748694717a04a417c1f4869f24ee16cc7eb8871048e1b9613f8a228d7b417c87b85fb1b82398412a859705c60b7c8628d1f0842109420b90e521e2436c9cb808f267609d41ab86bd015e07040e39231150246f4988941504064cc427c852f088629e235ec01300de02b4464912f13e5025e04b80728ceb30ccb2f45dd8d2a1304100865688ef3b7c5378eba88cf0edc00a8ab6880f1ab4979434f815a0d3a10cc78f0f7d071610c8533038908661c78385038b01246e584ee826703bc9774077826650c2024c07708ee0122078c6fd0e310126024838f01de02b403b80f1038a488c1ff8d6f051d071602491ff015a01dc76880f988de480464a40f184ea0126024838f0a6655aa024c077071e03e40e982190092115c0e280ef0b661c9c6b7919b0e0a1ac403d83052c9e177490c4049871e03e40788ad300ee012410a925b24e6) (q (ReplayFast.packedGroup 6 0x1b247cb80270ada365425a86cb1cca487c86b9173074a047431a84b70192060a032c42522ea10848b7803300b60d62019c42122de10948ba803300ca0d66057808b074a0d64237416f8dba234a0a5c2e505a245ec5e990d680cb10948ba8033084245bc3648f971b2a01948bd822f1d1e072c89e82e5222e05ac849945b04a20e8c4b64065884a45d4210916f039644f40d586c91f2e009c2b684b50d96487c537917321ae12dc08e8635093e4b3c5b54033884245bc21291750d923e5c07a80ed00ca02b401940659b2a128c25a84ab22f645cc314816f118d00ce210916f01e63a3c21291750d923e5c6ca86d107d20e948af84390dc645ec38f84b722e6187c01980650e4e1b6c276913d099236e4b50847e806745d46ca871f096e45cc371917b0066019629d84f109b21ffc4248db904f244f2019d17b006609e407840338d7e042401391750ada36546c98d970dae081489e87790d4636e4a8a921f1092213c42881ad0ffe1d8c26c8c17025a2064264814b102e4b343bb8ff704ea00cc032471f8dc614f429b84ef27e61c9c36b8daa8dc7130446986d90daa4fcc10246d19f2e034c8b780f31d1e424c2b6802707861f743a786e3222e1f6441c86d08dc705acb4246d181e6365417282df00de45ec89e86770d961902364cd9503921b243718605821e18148f146c9839236540bb4183838e060c72243eb80b634a21d5c5692a850b1e10883aa829f10841f54077829e01da0cfc19f058d1a3608c87968cfb09042ac89fb047519c60e1826517d119ae67592ec8cc30e8454c431986460c622fcc39f16b90f7e1d083de863f0c7c99e45eda39227b20edc58703b5114e229866088a31144009950c822302b4088449780264672239c05b092d038639280e086174d042c99358822f4edc27c855d2662127c94c811685ef0c2c7dc82f718de10a420b84251d7a3e6c7d99397011e4f5499d8e130bd63e4c2398fb7155616ca239cfb905ee3d641c1c0210bf6314457685a685ef3ee417b84291d790bde7dc82f7082e3e6a17bcfb90706184c13a8f430b7608940478fb70aca0bdc7098f5904aa17d401083f3084a3ecc2f58f932a86169c2bb8827105a10ac40e87370fb6102c9d383c309f211cc7d645eb88660e921c1c08f1f720bdc637827508423e9430683830b0e10cc5f785b1102a1a3400c4383811e004c7dc82f71c2610847d280af0c1a0e0c9cb82751eb231bc7c983e9084a3ecc99d87010b6211443878f188b4f15a412a93f12382550a203c08f0d7208bc0a88e4485ef101c7ac82f71f6e163c1f38f92890b3c041dc440780f253247ac830d80f2016c1868450868f01e402d83471d1611421a3ce8b061b01e402d9671060a0c3217bc2f706170c2c7d2430d933a2bca185c4211f710bde17b830988ae152c03d42f788ae59c422b8305133a3ee47ac845700f640348d88309082e10a421284e51f363af47d9966713b202ba148cb570a562812117c075277e00dc01c8e4482f708a412f93bd007e010c7224175987212ac66b416f8c52060a086c1fb061a40ca074cfc502f605ba06dc4251971030683d90590682405a05bc5eb080d015e0ba827504f20bb42a482e305b2015c05b80db01d20304148810d126e19c41174291818209e413a82e305b2015c07480db0a9202dc03c90611c7e0bdc49140c184f209d417182d900ae03a406d8549016e01e41768175018208bc14882f707f60dd447583211c7a38a41a08afe85ef09e4176854905c60b6402b80db2b2203c453b84c329f90a4607480db05e2413c83f90810c4215ac17b84a305221914ac888492abe04045c3907885ef01e404e93fd028a5a6445e8d0924f2144a148d08120fe15ac8278621094619144248101170e41e4aaf867c845f043454440c184f209d417182d900ae03a406d8549016e0bb40ba80c10cd229dca7e822f07fe4c24a7a8d86845f1afc261829081831afc13c827505c60b6402b80e901b6152405b807902ea25ec11780c1126e0dd42fc88eb1c9503060ba82e305b2015c117827904ea152405b807905da0274060851326a20ffa117d279168e0c2a074d1c9166e227206dc0ab0a322e6a05bc71f075a155c0f5934280af0b64171854900f20bb40ba827504f2015ca2d964917320f3c4e683ad075e07a437d86ff016e036c60780e9064e0c744c840e9938a0c6c49a89d32535036e830907120de03a43658b16816f247c05b88530da2557c6e340b7845e02dc06d832710fe0c74153899281b7256c1b18484816f01e4b268679161a29ea02bc2d905c6152403c82ed02ea09d413c88870bda036c08683ff016a46bc94080cb126e2a2433880571d060944335805f15e5015e05a80b705ea188402b8e7d22a209442e6949680af26243648e8104a219ac02b805f2bb90bd686186c9217d02de4c481210a2e557c05b85a7217a2d3445140b7931202d4a9488890cd6525c4b882a90e3a15142e980b7146229144e8839505ea0bdc3538825068e2892444c25106362db2338c8530da255a22f6c2ed04f209d40ba854905c60b6444385ed2b22130c5ca45ed80f217b416a90611c7e41c4808906f209a39942518145021e0b1c49145ed80f202742f6894f1b1a0d5c0088a531e2a213495185128bdb0a44368955f1d7e17b447084c3131917b62f686cb16490a4614884a31729) (ReplayFast.packedGroup 6 0x7425a8dc10c260fd42db842121c116de2db85df87e61e2c72b45b7969610842fd905487eb184c8798e5f21c60fd48d08b4a8ae712dc644801519d102e656c841b04120404a24818f287e18840838227096a009c05c834b0b76207414285c10ae62242142c02b01061cd205cc65d072a05240838227004e1eec3de87b90f62215c0f386f9178a52ec05c85730bee16dc14285de8c57063c9ca92db29f221ac37b802b03cd17f626484cf274e43422f6c1012891036650880d901be3b5a2ebc341010e1192233c4b508cd173e86181b11dbd170e8a791910d96463a250c1090941122634f8335262207b424445c19e36217ca5d45b58546231214bcaa514be0a644a2420d93fa0834481829712010836151820c874f0e9c4ce862a8a0f065c28391d12355127e0d88023020e18841a0921b025d119e2b781070c424f921bdce8315b239421b4c92b08a239020cfc19f14a5029e39f833a803b0b9417182f7014e0b447b48621003a0ce403c8e11019e3ed463482df1f1219dc94383012b963ec425184a90d1e1a747d5836906f63e6464d93b686f73ed47c48f6904ea0dea1b4cfb51c223d5c12a8c691d76035c1b48ffd09f2557423343018ace0c0200ec01d05c637040538e11019e3ed416f8f8905a23da4172928704ea3d5c7a0825506820dec7cc84438bda291a1bdcf4106820bdc2b38621110215dc2bc8f9117de3caa00ec2e505c60bdc05380cf1f6a159c6e08e1118d23aec00e8f5704aa035c1b4806f250e3ff42f58f9100621d846e287470bea1cdc9e9846a86d3184c07d8fa312350c0636684af0d91078612a8a46819f029c1718dc11c2259747c883e90d3e16cc93b8f2b00263d5c123891501ae3aec13a8f4110e21b92053c42905c60b440538eaf03c20b9417b86db0d960c0475585bb1cca0d04067842509460dec3df8eb906d213e4a2e430185c60b440538eaf0602078417282f70db61b2ca02844306f612bc27c8eb8888713c417b856b0c8a21243ff8d551d6e13e42128eb88603029c17282e305ee0b4431084291d5d078605382e31d69029e05382e505c60bdc36d82df05a2078413a8300862319dc2d843018c6e0c042dd8e6509460d0431086cb0ad6033c3df883110920d9cb39863f074217d433b895d0b5a15c444094431e9a3e54152877f0b810c0620b8f3683c3029c17282e305ee1b6c16880330c6e09d420b8f370b76033c41893fb2ce5046e0c4822e819f1e3c08086211a69029e17282e305ee1b6c13a8301019e046c2218421014d046e2e7811b09f214dc18082df04ea0b9417182f70db61b2c2b5808f09f24cdc9db855d093e00449ee88dd2422155c2da933b05ee188411f80ad03c210fc1888f2f1e463d2c1a085810bad0c4629a914d24460ffa0f0ce45062230e208dc275019e0c0417282e305ee1b6c365811b0b7639941a0927103c210847ce41e185ee15ac0f094630bfa31dc3d3411b88423ce2067c2e505c60bdc1808621044e0b7c13a85cf07f21b6c365856b0626170c28b80cf1cca191461a884902021ffc08b8f3b28c62e1c6aa939f09e21aa49089201102610cc2da87b11e6a20742c09366819f0b8c17282df0db6173c13a83010b860bdc25480cf186a045c79d40cf85ca0b8c17b84a9011e0b7c36d85cf04ea0c042e1933b272e188411386cb0ad616ec1a080cf276e13e42ae921126624f7424f85d70866237494c811b0406097c2c08c4a819f0b9417182f70db61b2c2b58f5118b617ac9188f8f019e07c42bb85fb23c9033e067940a8b870bdc36586e708862f8c3bf84af1e7a0d041de8b028887399436e430185c60b4418084251ec90c0617182e505a2173c32084431e8a4e5c13a8f310b76089461e808f26760c0408b8f6286030b441718c3d05ca0bdc36d86cb0ad6187cadf8301109217d42fd881d1ece15c42e185472c66158a221cc3d05ee110c25781171ec919062108f608b9f128c36d82e505c60bdc16882750ef2173c3208e650eee30d479f85f50bfa170c3be8f388c830b8c16882e505ee1b6c25182750ef2173c3658f311ece16ec3cb9673106220d439b88390c8219dc17182d12cba37047ae85b11c0e0fa401893d68f2f30f42fa85fd0b863d843bed201272e3f1c2a385b28ef30b4413a84a30db60b9417182f70ef2173e2e78f448ef30b4413a84a305ca0b8c17b86db0bf61ddc79885bb2ce620dc3ed8dc110b2381a3bbc4a30d9615ac3108e650c8a0c0442485b50ffe48042788d551e7613e436ec4251e791b6e17282e305ee0b7c16886db1b82105c7c086dd0eee3e1a180c56b060219123bbce0b1eb6188411387770b7609d479947778eee10847c147778ad63d2412a85fb0bd63dfc2bb932f07551b7636d82df05c6105c7c084251f0a10847c1808f267631249cb85470b620ecc38046db85be0b8c368c4291d651b26322929510b1175e11385550efa20e408185d7014918ee19888a88c0b092c79145cf9cca3cba0b7c1cb02dd0d661d3863b1511086630281448307041c31094248067105c0194129a45a08641b34065820e18844684033806614547854033806610848b7842522ea01940d5805b02c609d481d818322f6130413a903b0b761b247cb80270ada0e9423785f50bca0d648b984ab021204a43af88330b9e1afcad193f686b3130431482e10c21060e0e5913d0356)))) (q (q (ReplayFast.packedGroup 6 0x201c029939e804718842b586cb004e12d4212813f14de39940118183014a06ac0d78e35175e37ac42481010ffe512420b833f068a10847178e31011e02bc00980ed01ea08947198d55273e04ac40c4225811e1c249db86e91da223b2106c065003a00346e082df05ca0b8c1068ea30d9629bc13a8de6841b01946e082e5041a09d42148e00841b01940068dc105ca0b8c310856b0d96083442486451c1a1c5c13a902c841b01946e0801d0ffe09d421484171bea501438b84f109b237e2032c00d1b82007416f82e51d523a040328e39041a29bc3e886cd0eb63a843ff8275205a501438b84f109b23a6a032c2e51b823aa400e84b50ade00345eb82df1d020b8c1a0849f289237fc3d581010ec61f6c42487d110464e740d5867700ca3a4404780af002616cc752806f07de3a5a106c1b104ea37fa09fc027096a029a082c4f90a6d020e5ef8421082e3a6408b8e9280a7041c15f87a70f261eac3b185bb17821194096812f020a020c10487de8047008c0d8851c801b37041688053176e0b9416f8e51001a0fd400e813f0842396c20b8e570bee395400980a9272e16cc99d854680a7014c1f882d105ca0aac00e84b500a60b4416f83f5001a0894106965d0d3e16cc2d892770bea15c417a82631faa105c0178247218e1e0c22c901e84c70fa4029422587ea370416f82d12cba2d32106c05300be01841fa82d105ca0b7c006826307660aac365820d044a161c17ac3e920a1098e1f4965d2191083616882e505560034365805300be018416f83f5076608942c485850b0e098c37386e10d620e949a0820d0d3e16cca4f89171d990836030833514b20a7403080d3074a29cc9a095cd143e0d7c106426385ca0b7c1d982250b1225fc19a8a5f053a28b49a083a4844b16c4530833912fd019e0188581048e5082029c01d05a20b94155800d07ea0b7c189806700a6597467b8cfb096a007c2b583c30fa61cdc2cb90b900620f349d285db0aa215fcacf93cb014d014e00e82d105ca0aac25a801f001a15ac1e187d30ffe019c60b873707ea1b2c94b80a70cee154c2a88225274a432c2148edb00a6105c21285f5218e43345a393b6844b59741fa406787ea597416882e50556007400f800d00ce1b2c16882e50556007425a80a70aa64a5c33b800d07ea16cc2fa805280cf019c0d584c905a20b94155801d096a007c006856b07861f6441c87d30ffe0b7c85c8225217a042424095bf09e21afc29d82f4844b06ac168800d05be08941fa869f00620b7c1688cf905ca0aac00e84b5003e00342b583c30fa61cdc21090bb0b660ecc2d880130e024f5c212841723c6236486a4067803a007c00683f50b2e0b4417282ab0626019c16882e50556007425a800d0ad62694005801f07861f4c3c783f505be1a7c1128275203a413c2dd826304fe49dc7e9422588523b62033c56b096a441c1e187dd0eca477c3659297014e196c9c08553101621549818052801b0fd42cb82d105ca0aac6e0801d05be0c4c8618e5f1a2e346c00f965d25f243442b784b5078600c43e9873700ce0f44264800c80cf12d42a8857f0af6567c053871b0d864f12006c2d10626007417282ab07ea165c16f90c31b82397c00f965d25f24344018836b21de12d42b783c30fba1d3c3e987370f1e1a7c25381ab0b9e09d4811905d044a166400681030212048c87480670ea212dc14c8c8908ed166603e8087015e436400993d70b59129e25a801f0ade0f0c3ee876523be441c8748163096e13aa1b5c4b50ade0f0c3ee87c10fa61cdc36681b5094e4a5c053910706d6154430e87230d0a0f4223bc7a521b10fd616882e51b82007416f847707ea43cc72f82ab0ace12d442c87d30ffe1f743b287d910721664874873707e6007c25b85fd0b6e040c929861b2b3e029c33b86bf09d614f40b189f48b6f269493a81ab02c603ac34e84ea8b33007c084848123be56fc2788dda87eb0b4417282ab0b321b2c23b83f51b82007417185b71cba344c00f86410cee01bc32184291db9190e68982ab0d9615ac019808f015e06ac2ef921f21cd190694b83e9219e18de2f580328b6f0b4417282ab0b321b2c23b83f51b82007417185b7176e04fc2fb806f0cee4a5c1f384171ca617ac72a45f7804e2edc15586cb0ad6105c72a808f015e06ac2ef921f1cb1177e25b81168b6f166416882e50556007425a801f07e615ac1e187d50e761b2c3648551281e187c23b9057096e2d222ccc2d105ca0aac6e0801d05be430c8608e5107e6177c2fb85b70b3229922dbc4b507e6007c861856b0b6e0f0a2fbc4b507e6007c2b583c30fb220e432185510b9a2e2a2efc01d1b820b4416f8e51003e0b9415590c30ad6430425a86c907e60f0c2a885b78faa1ceca07904e88ef0b4416f84772186109485f447785a20b9415584770d9a1b2c877447785a200746e082e5055616dc1718e5b0ace007c2ef84b521de06d4213830107e60f0c23b85530aa226943e987d504ea002c004878f0e764174811825504c650e45c745df884a007c2b384b50d920fcc1e185510faa1ceca0790588b6f43b421290f287eb0b441fa85b7084a108486f45b7a1c6107c87743f5803a0b4417282ab1b8216dc41187d30ffe2dbc1fa861f2ba6567c0b186772942305a2dbc78b0bbe43821fac2d107ea12dc874842121b90fd616882e50556) (ReplayFast.packedGroup 6 0x105c84b40a180060b94050405180a20b940018417212e17ac050c4212141014617280511b822dbc0018053001a0b7c8468ced216610942bb90af014209d480d8111068216ec20b9443212e04ac85440a188523b5a028c01328d1000e028869f0e22014434f965d0006008c17280a124ee246412383e91fe50286001891505ca008c028869f0b66091c12f80a10c1a49dc2d885850e021094214841720123b0c7fc84ff221d0286028869f1b820b9493b842118e50146028802307e60b940288dc1143618dc04d405180a2000c00e8023001a041c17282e316de09d405080b901aa09542fd8ee51235035601984250842023c8c89185015e06ac2ef918b134902e617280230006014413a80a11b820b8c00980a9017200cc21284212322461499d806f272e48c205cc2550bf6299a050c25f1bba319465f40518006008c00e82df05ca09ec0288b8527721d0a028c01f08523c7c6288f048007014c011800d003a0b9406f80d700a23c5c2b680a11e3e17ec1f987430bd63c1400185a71e263b12050c2df05a20b9434f92770e861164a82405180a6008c0068dc105be0b44172827500a2597434f80a100be018493b85b30b6221c40cf80b9068225ac50f8335053a291205cc3e9206d0286028869f0b2e09d401180d501ba014c00682e50626028466085b3010a49dc1a18fbf10e2091c2288a69065a0cd43408a3312de3c6c42f40a180a209d4029800d0682021634f8dc105be0b442d992770b6221c40cf8a950532291a028c0d30046037c00e800d020e0b941718b6f010a37748c28051082e45ec04780af035626942518405022e462a028c2e504ea4124029801d0046007c0068107044e3704028809b0bd602840a5408580460fcc04240a18bae021c9964085804609541728b6f01a609d406f8053001a007416f82d1010a0d0400180b908a22b5c050841722c102e61e78a46814309d42214085a086105c81f83a508de4e5c940844108a1000e2dd83410bf6095406a80dd01be007c0188ba9104e000c3c78737010a05942eb826127e20e5c140842e80cb24440098a4c80a7014c16f82e51b82019410b91590ada35a400e800d020e0b8c2108429084a105c8a38efd22a645040479397267648c403780af0356177c7c589a480cb0b7c17280530142019484040a185ca0b7c0298dc12cba321a032c2df05ca014c8ac801d0046007c0068107044e0b8c03281632cba1a7c89b803101421f4c39a807d017210848a340b98d3e45646b483b30b62109420b870122a64cec8a040a18ada0f0c2128f8b0fae146a032c2df05ca014c8ac856d003a008c00f800d020e0b8c93a84a30962146cb2e869f226e01943a58691024e10840d580a1228d01963a8824724ee3fb2029c05308520192053c09d0d3e49dc22c827a81430ec4075406580a6008c0068dc1003a0b7c0328ad9014e4e22032c09d084e0e1c3108107044e06ac0508ef500ca17ac35f913507d204fa032d151003e17aca6d853b226a452c2788031288a1362029c2df00a635846b2800d0c420074011801f020e37042b784b500ca45549c486c910b22b6420d959f0e361f4c0b4816502025124295862a80cb0b7c0298efb1aca008c006801d0b2e09d48178065014f0fa4b2e913480cb12d4310801f020e089c56c841b1046567c05381690fa61c6c0808285287e51240c785c080a70b7c00e800d0c4202e4011820d00a60494b2e81ab00ca1a7c2b5801f020e089c11292770b6615c47f3801304c501966028ef307d20192131c275015e01f4047850523f10896a0580b8841b02e4106805303560034310801d0046007c08382df05ca0b8c155869f248e0404a1f82f1003e041c11382630e220892155c75b109204b425984a30a360ecc0754263a3663bca112c0af277a01f4b2f8fe70e69083605c8053044a00346e0801d05be0832112c2df0f0a008c0068dc1003a0494b2e8dad00c90836b2e8dad083502e600e84b5001a00740118dc105be083411280b907e618da112c7852b420192106c0170173188400f84250836567c03281630cee357443387d71aad01962b58621003e029c411959f0d8a1b043e980b90fa9014e029825d0b760192041c433241101962b5800d0c420074011822705be0b4417284b50fa22b643ad876307e60fc41f4881d109e15c49ce86770b6200cc89985eb2081014e0068621003a008c00f82df062612d456c92af07d20e5420b80530f0a32946a893b91a99014e2b58621003e089c25a8a6f0fa22b6495786c50d821d6c348876307e6172c0808555109e512432f939d278a1a0c2be88550f5e1edc17e40239b820b7c032802300a610a413a8df080a7019416f80231b8238ac2dd82e51d06007400684251cfa15bc5df82d105c6108421484171cf237c473b9397011e4cec0298e7b2462020c03780ae81073a0c25a8621177e089c0d581c703820dec3e8875b0ffe20749cf857109920f249608e7480a7370401182df00ca109473e8bbf0bbd008e032801d001a041c6e082d105ca0b8c189820d00462f7c7518e3b004e16ec02984171d2610842148e991c02020c097875b0f1e040469a85df08f1020e21480831c01014e0118053082e3a4a029c1b11c023a8c0d580530107128c0418e0c80a73a8c029812b89f212dc29b40539c760d045ee8be1020e11e474e82bf0f56)) (q (ReplayFast.packedGroup 6 0x28405280a719da0bb412f80a10006331405280a719da0b6c04e809f049a07bc0fb82eb0173073443140a7804a02840018cc5013e15a412f82311682330c4168c9105b21f6c0ba83c2814b027c2cb80a10ab6318204fc39b073e029404f8ce3014e307c20c8d95279e32d4001864a814f027c67180a504be0e6c1cf8399013a09d44258cb51a2609fc1a08a930746000c69e409f814a027c12f839b073a0e6405080a7013a099413a884b193a330c0018341198a0bcc56182ef145e0c8c34a8ac6814f2784050c09f07360e7c0508bbb088d0286052809f04be0e6c1cf8399013a09d44258003014e028413f8c7519e60d0450f8a9305462482053c00304ca1c2c1cd8703073e0e64009805b08ae02b424783750dc219540d289d7130a2a7c24a81251885029604f825f073a0e7c66380a5013a09d44258ca319f2000c13f8d23048a0bcc50e40a5813e300c2148d628143000c64f80a51941027e0508279013e029c05282d717f210a468c40a78006293a052c25f073a0e7c1cc824505e628c4764890e8143028413c8bf4814302744f0409f88ae4b52043c4b516f901c601780210ad215e41f98070810b097c1cd839d049a232a03fc0130d3501f69e3895680df13041d2843900de139c27486950d2618442a5406f874a10e42f584c1099e13541ea806f00fa51ec03f872f0daa124c29a407f89821c2cad993f680fb13042f584cf074a10e426a806f236a10ec02d846f1b664f0c2ad80192cba459a037c64727f1019638683a5087256b202ac6d50db21532029c58915f9014647785e70cda53ca011c7252981007633d825727dd00360b59176800701440018053003a008c00f800d0ade12d40379469002601540c1805f00c6246202ac051003a0034011801f00a6000c0379469002617d425a810705be0b4417286bf00aa1eac3d387630f461f4409681ab06ca017c0318913056218cc1b780e880ab014c00186c70d86014402a801d001a008c00f806f28d217d41f484b50ade165c3108107044e0c4ca1f944906820d8c1b0812f0ebe1a443b187a3109e4e7433b92770b6215c42c38555206a35f47f8827500ca02148458f030bb2027c157406f896a15bc9f34065872a51c202ac01d001a008c001856b00a61b2c0288621003e370416f84b5027e02940c180551092058c042810100fa50fc178869f067a16c424485b280a30034001862100a60074011806f0d960144029800300de1b2c032800d0c42370400e84b5027e3994019827511da17aca65406f80ca000c011800d1b82007417282e316de12d403f807d010e51243d581010ec61f6c42487d1104621649ce81ab07e2375c33b80af00de460a043c065001a000c3108053004600741a08275208e0fcc028836315b101fe001801d096a014c011801f001a041c113807f010a00bc0438101287e5124178834104ea40d48d78fbc810f12d400f875b0fa604b402a8822810b041c11387350e7a1d6c42487a908cd01fe01883e90fcd0196006800300a600740118dc105ca2dbc032807f0362041c25a89a5093e38dc1f98b750a2a4ee4823407f8c42007c0838f1d096a0fcc18089a5078601440d787d30d8e4b6c2f6406580a6000c3658023001a370400e80651fbe1b2c310813f07e237cc31b948880cb014c00186cb001a1884011801d00a30fcc09f404d899e15ca001c053003a008c006810705ca000c026805100ca465479081b116de1d0c1f989a5084e128c2559193020a4632032c2e50006013479082df05a2029c3a1405180060b9402682df05c6074c00e80531e4206c4011800d020e01448ca8b6f07e62694255918d0846461ca018f210e8617ac38b916b209600c403f405185ca013416f82e315a60b44b2e8b850d3e16cc1d292772a0a182c22c844c809b000c0298023001a370416f82d105ca02e402680a104ea412c4678341216a0144b2e892f010a24e2028d19507e60782026c0b900ca000c17280511bc2014c00e8023003e0034083822705be0b4419c869f232a2dbc1f989a5094612ac258918d2326045c09b917d04ea412c1a08087015a48b485a879504aa1d044b5804d122102e6032805105ca000c029802305be0b4413a80b9002603b405090b5066e1a7c4eb9195114e206c12a83748173014c00682e5000609d4825834100ca378401182df05a202bc0458089030e09b448240a180a20b940018de11b820b8c037406580060b946f0801d001a008c0288053036a464c0d5827520960d0405081af05a20b7c032853d02fe03ac3958729017212ac8c6811722fa1afc6e082e3025216cc85a85b5232a01bc12a891081732c245858af70ed62922050c01f020e128c25b918d0c460afc3d58763100e1f6c096847f10b2058c2648d0523290196574927d0a7501461728003230e0144209917c80a30b94001918700a2107c8c9405185ca000c8c38023216a037c029800d05a20b7c13a904b0682023c6f082e326760d5c028965d0d3e019405789110382071c123900f24f219d40bd92d31fca4d3427c8c7880cb004c5a394dd23b61032028c2e50006461c01190b501be4654ab0825500c9000e001801d001a041c17282e30ada109485780a100a202e44d284a324e233b420b8429212e045c76b40b98006370417282bb2cba352a028c00305ca0144029801d035606c476b80af011e) (q (ReplayFast.packedGroup 6 0x9e4001937500b60b540fe820901d20bb416d8653131a1494afe8e491ea642ac060877f02d6095c4b5420988ae016c92895b526fe4de45f785eb017a4a941ba41fd80b6000c9ba827903ca07dc16a8209015207f2104c69501d107f600985af0b0e021422b805b002653d49288aab2b364cec62f41f783ca02a413c80030be6474c0d2959724424cec2c38eff074a32520f2c00326ea07920f7c93d257d079602d876683c309e4001959126363b3a0edcd37146d074e009805b130a082403c8a7b292e0c5c2e6871d0a46295a0e6c01313ae016c16a852b130a082403c815f14f6525c9a4873282bf0b541b1898706e9045603c8279114209d40e2872723a60694acb86511b56006438287070d5a238c358851705de4804147858702be02a477f8cfd074a045464a82512b9d057e1ff846f19290456042870724a226f41a8949708b6478c08a8eff256e057c64a83a31b4906ce0d986051c0906ce12882451c05037e05e945b003202b4055809d04f2015c13a8bdb038a037c28981b303a621340e688791581074e05e95e120e241bc3658a6a839b21344bd88f5064a22f41078a5f179a223c49841b3950e25f454585cd20de39340b58f5681bf02ac0568bdb28b600641ff80df26820a3c38690fb109a11ac37641a78de6157c528419f810a2aaa0cdc4971119062e0428218830f2dcc1d241838c9a158a0bac085042a36220b6c0151c1d05a61b9881a82cb000c3cd414f8bce1212095c0030879041621986a4817b04146e080bd2682041403c805b060a2674095414b860a0b3a09fc08500b606143894137810a016c0c281790e26066c875411184f64f3c1b840bd822202f409b8309020904de082807900b6117c0f9412b820a01e402d846d233e07ca05ec10500f2016c0958057022204fc0a780bd026e18d425d40bd810a0444095813f1b32041403c805b00ae053c1dc80370c2658ac9c892d72b4609d449d80bd08120b5c0c28d9f029628042ca855d074a3384b5b414b86f24ef205ec085020a01e402d8305025241b47e190711e8e41bc8089063044616ec05e84250c36187c83582cf20d2367c0d384b72aa904fe082807900b604acb15811127224b5c02b812902c60b6c9c5813f02963d1c8268ae51c4a3cb20a5c10500f224ecaf2412b820a01e449d8111025204ac6fd813f0d12053c17589e902964e2c20484c103a606cc33f414b80f2016c8368ec71e8e41342b481b1020e052c4d2414f8252041403c805b02c63f2c8388f47209a106c0a5d62b1c4904fe082807902220604094813f026e18a44f7413f82523f2c55f4137810a128c082807900b60c141dc8037027e04dc6cf413f85c226da09bc4a3025212ec7e896108257021408283b9006e01e40888d9f272221bc34684f68253041403c8189025204dc0958129027e09142148ec0827f04ac094953a826f44a4122900a825702140828079025204ac122912900b60ee401b8417222e101c212912282570214082807900b604a42c78fe31fde402c09583e5201a0c140f981850c5e09d45e682791fd60eb41d183ff237a0a5c3679005038202ba095c10500f20c3413c938e8253092412981050b1e000c1a383e71fb504466e08105822204a41298104825304a40888e23048a0412094c11104a20412088c111020a095c1258fcc82233854725824d020b000c51c40eb810a1c3c2458011137a0b5c1bc964681bb053c8b884152301035e00182ee81ab281c6af83fe819f17949ac8b58806b033c705803501ba59c2003c78f2376001a01acf49019e382c79380eb1f0e035c7c485fb04920f9c01a80d5075609fc4138f330e6e20a420b842b020903ae0678e0b1b8203aa082d1cd1f0103ae7938f491eda091411180cf1c163e242b6855b1efe1604075827d154650343c081050ac6186c40f85bb0b723ccca988f80820b160c24240eb810a033c7058e8b00f23c9c7a48f6d048a03741ff81050c1a03ac1dc8cf10e0216a401b89bb1b5e367c18c835114620bcc7ad4105819e382c7458f490ab63dfc7c183e5061903ae04280cf1c1601e430583b90b6233c401b8d9f12a60db2070c0852cba161c6b794a3259a079493b91af28ae183426a92b102c22aaa067c00301ba012c7a480cf1f1210a475984251f0a105c7c084211f064e5c04787ef010a023c05781c1038e09d406f817b00364d3427c80e107fe4aec9c8897681c3471494081fb081a047c2ab82c30481033e7a4804b01ba3e242128417084210a47c28f811f063acc047939704ea02bc02481c70382033c3f780df00fa05ec5868a0f266e0b3468482c30a5e195c17740dfab7600641ff40dd81a63e2406f8f871e9217ec22b8e0b04aa037206fcf890da21c440428f8908423e0c0548425082e3e147c0939726762aaa06ecae108423dfc7c18f89082e17ac7c040d78b1e3dfa06ad4b30755032e0b692be817317940ed8444814f099c06540a5a13a15dc84240a187ae11ba04fc67b05ed0216053804b014202945fa8275193a097c0018cc51096330c179809f049a165c38a8703073a0e7c1cc8457010a28c450e890f0c220d0414180e1147d029e05080a517ea099461c825f000633144258cc305e6027c12681fd03de0e745d9818b12d1029604f825f0142000c662824d0b2e07bc0fb809d014a3b2c0538ced05d60b6c17680b8814b) (ReplayFast.packedGroup 6 0x402b82e3005222b20e5c1cb0a82105c13a889b011e13e49db80af242216fc00980c5257e2ad45bb88bb23ee0a7c59a41cb835607240e580010f0a1b2c53788b1096e4eec1b1411d804a22941a98067113e0d3c000835711320d840d581c70382072c0f787850d9629bc458811d1a620d8e20b889a86c3105c44d84570d710d5eb4787ff109236e413c8784869f00941a788a486a7227c21288b4869f115c02b4025804a0d26214889e804b10a401243478a8213e425b8b66868715142a194b6867f133c2198b5a804b00946be8419010317ac6ce4025867e376401283e917b2115c20c8d9d0102109c6e6933b08de02840cf860d03ef07dc2d84025804a019c20c88671b3a36f41a18345884e37321a1c541052d0cfe01280670a820f9c19b841910ce12bc6ce8dbd1b9a0a5e27c8b50840b130c10282972d26134427d81cc867b150c433969b169d024e1f383f31aee024c5e84105899e041219bc3e706760cd68f383ca866712bc25a8c62865b0f9c1e542499d0e3b8c52c406780ce378a097c0192af504a62b281292799019e2148c2d082e019c6d140978a8a150c01883e90799024e76a80818126025a033c08f112e09d42128dd300ce2f840798057015e0bdc15f81ab004e370c25581092cfe20243b2812e80cf225c67784251ba633042b6808f272e0cb405780d300264afc07a80671b0610cc041911b0aae092404088dd07c5019e01085450a8600c41f48c51079a377c3f487450e9e019c0348c9904a21e846a3432d8042225c0e482f7057e370c255967f100a1f642f583c307d2360a100d6672242195cade8200856f071c0e081ef056d0c668ce80dc862f016c03c8d00861b0fec1ef89e6830f14b40c343018d121e6a170c0332305096e14683fe83ab084cb1d417f8382080a0bac43b007a05d20b9c38901ad051e0bf8aa702fe07541d08013153e29cc02d89831562051c559859d08b6134a0a3c17f03aa0e840098a9f14e6016c4c18321156226c43e4876904222a9c031825b02e603a411481470c762a3a0bfc2e10186016c03c951d0716016c0bf84ee85fb0a9412d42e183aa29cc061805b00f2547402d82fd0742004c5b489b910f60a94190853d124e41ec1b982e085fb08444dc42e18e4a54e43e3883b14162dac3e18b0683ab07541708b9716550bd61b996c483ab0bd40ea8aae85eb19dc0098b2d163a166c02d89a1163a295403180130b6625cc22b82e7800639ba170cb2f03aa2aca16fc18f06910b4645f96811dc9045e0fa911b18523382042c085022d046e042811a859b021437142c1810a1c7a15fc0850bbd0af60428a0082c302140b04073810a01ca15dc085080d08be042822e82ef02140bb42b7810a0d3a04bc085012d080604282008563021431742af810a1772155c08506a502fe04280be8437021410d4155810a0552068c08501a10a7604290ea852f02144a44285810a2ca20dfc085037d0a0e04289ea85030214335427d810a276a136c085221d09960428e4483f302140fc4263810a3bba07bc08501ed098604283b6836f02140db425f810a35aa129c0850cdd093604286d68493021495b422b810a36fa113c0851b3d089604292ba844702146234219810a420a040c0850101085e042872e841f02143b9420d810a26f2104c0852d190816042862c8407021438941fd810a333a0fbc0850e0107be042868683cb021423a41d3810a0af20e6c0850409069604282028327021439486af0e010176009872d23ae0b0439691d70c26595c0c9805d039a01e202ec1930c261cb430a88ef2cae4b7402e81d3144201840f289810dd651dc0d28a8c83cb288434f8e690636137454641d380ba064c0e98a5880bb064c396861511de595c96e845114a2391c02e899f0dd651dcaab8fc883a70a640308e46839b51d45de84e3066606945188ad1151a2b2c5668299078e42120d2caa114b20a641158fc88327004c49f407f8d3e01fa08ad1210cad0246042809104e103ae10792f681d308448fd409b8136445400b402980064dd402d8013013a09e413a80a9015a115c0f2802901d2064c08a853b034a14f43298f151b0e350425b92bf05de275c22881cd28ae03ac6b380170dfa03d41d28c5f02be25dc8cc895119c10696001809d034907360e688df115106960098a071da235bc0f78ba70399045607481e5015a09e402d801300061c9c8e986511b5635bc5fb81148327505c29d86b1034903a601481e508ae02b4054827504f20274001937500b6004cacb81f705aa03a435a941703de275c295819303a60e8c0fe9497056e28820fec251048a38820c9c01313ae14ac02d8985282e115c8d792432bfe08f42ab92011dfe064c17383a303fa09441298e9e83fb525c510897108a6295a0c9c00305b20bb478a835681d3115c04e805b0026000c07482ed03fa064c95f8d6f1b0d064e16a89d72486057c29585c30da6064c8a841fda8d60732074c05b05aa004c0fe80d70ca619244c681ef0a4a03a44c241fd80060b6c63f85951d1907de00186691a1233f411988be81d30b9c1ba89f304a2076c2e68ea0818305ac01a402983ca115c05680a904f2000c9ba801301a607dc060866911be34244618cfd14ee00a4119804705b635bc9bf80e90a7a2dbc251892b06d2506c83e40e992560a4483d40c183ee079422b80ad04ea))))) (q (q (q (ReplayFast.packedGroup 6 0x13e407693dc800b001425284ab094611c4004810b10021f8419f4009878a00241f4800b00ca025c39b8577104e0fa4635940f1875019604080650049002e04080250016019603282bf026d019601282dd1a21002e01285410002319c63182ab0d2a0e9436a86d900ca0cd45a8895104a5002600583c50102009419f8737104e00242b483e70aee1a240008c6301e605bc237811b045e0cd42fa8c45043a4fac56d85a2826f0b74458400b810222e45d282bf17a100260128345010200240008c6303de0d4a004c02500120b7468a4009804a1a5463d4005800a1f4c39b87ff2cfe0cfa002c0250a8a15042a181f72cfe042c23e847b0016001400485530a9e15441e183d307d21f8c3fa8403026e0d165d282dd177104de04086890002314c0f7813683ef20043f081f7067f0cb41a18025067e0d1434a93691862131463d43458102319c45b8c8f01e62e8a19fc097023a2e920fbc8010fc20d0c04b8025020a07dc5ea9369175507de08288010fc20d0c01281f7066722cc9b488b683ef041440087e10686020407981f72ce2323a0fbc34301021c646498417084a32140f781f6859b1a543cd41f7804a0d0c9b48c8c81030d141998081004a028c0fb8013128e0ef4260894c83ef07dc23781f7074a016c199833f03ee00941a3843505990d1e0408429083236721a2c33f0666009450283bd0982282a19fc11d16320cfc1a2852f0a620d1a1a4c3e71bb10d1e08e81f70102009420c84291b3a31ac21984f91afa183c5a483e7055637621a2c0250a822d441de84da867f0e940fb43379856103219ac543169e150c1de8b6486670204214834483ef0d2404041e5842e195a0e5c60d03ca07da08ec2ed0049019e1e5806717a9042e311810b09050206012808105da2f9a040c347010213040124081868e02042558c15004a18a46138417181a4b9427c93dd002a14d4076c4d10db20982040c081173e03b4613410587ce0cd45d640ed882e303445280250a820e945b384370a0213fc113947b086a085a040c081180e2294070c06f004902061f48b4880cf15142a1967a804b038404081cb004a019c257833300ae306a070c08103960d3c02b81cb01da019c09b80e106d21ffc19b968f023a0414212833e820b04746e68db7082e04146c740e1839603b401080670ade012c040811d0fa621641e183e9066e0d8c6e68dc9082e0384b2e834d1b1d0d8e076804b0102047421284151bb2000c6ce80e1069b006423443379aee10946be413786d6318a076c0810396019c0768137095e12a41998bd11b6e4f8c3ba8039807200dc338413781da02040e5836317a204dc02b8c62826f072c6e68081023a019c2a08121004e105c6c7808f0d723b540d58d77066e372438c8c8d06861fa43f28765100a1f4426c8d111b6e09d413c800300f204dc1a68cf10b290d8e076836d084a2f64033842501020d8c6ec8719192604840e585411b820dbc6be83430fca201426c8dbd082a367403c813f026e09e435c8cf10b2a141a1b7c11d039615044c78be5007a131ca2f8b6686c7019c0138425023a0cdc6be803d00ea06246a1969f067f36f419f836286db0204076805706d710946354363882a367214ec05718cd03b60e5834e8103072c14e83630396012c02d811d004a019c040836d095e12a41998c1b1b6e03b41b5436d804204740338417084a363c2f58d7707d2025c8f3833a810331ac08e8025184e03b4025805b010236f41b5d51d2b910206033802110ce0fa4040436383960474033836306d2020420b84251b1e17ac6bb4081823a37346be841501010da61f4809723ce208a1b1c1cb053b04741a780f305390d3e0128347984e109460d429d97a210945ec41cb8396047414e82bf8392130c0bb818a853b072c08e82bf053a0d8c04785eb26760d1c5d283e918990d1e08e939700ce150425a8347069e0f9c1f48bd5179e067c26c88010fc20d0c93b8baa869f04742f580670a8235f41a784d90ffe21246dc82791a990d8e0e5829d057e0474033854106c6105c5e38c5307d20fcc25a8d6d1b2e0da46c584d910121ffc3d6884901c259746dc8c851a5a35448b182d71a050da62a184b72d390d8e14e811d057e0e94033854118d636745ec83e907e635f46ec843b0872161ca47826506d2016c16084b706c50da60338541277a4e8c1b1cdbd09b2200c3fa85bd04ea32ea14ec11d01e608bc0bc818502fe0a7219ecd2d1aa20e8c66642bf823a019c2a182bf01e608bc0f78b4f09c22d2425a8352857f047403385430576219c15f834f0bd62d3c19e84cf06af105c6de42bf80ce0aec433811d06c60d5c15f8c5c86af12d4411834706ae1f4a1b1c0670576219c1a984b510462d243e984b706af1cdc04b8bce86a731ac20b8c52869f019c6268d731afa12d41a384171ad90aee0108027174907be07982bb086e0e920e5c02503962f9c0128c27004e019c25a8417181a04742a085eb180e0d1c60a84d910ce20041f487e1173e0d0c22b967117d9072e01281cb182a00940f782e9180907be03384a92d1e1ffc4248025184e15ac6d041cb804a0ba40f781cb181907be0128c05097e150427c871727762fc43bf8bfb06822c420e5c025082e309a08ec02500ce22941a9811d0952226425a8001039205dcaaf411d86a60094452889f00ce04740e5889906ae) (ReplayFast.packedGroup 6 0x5884308403d807a011c00c833901250126023803d0091024e023803d009213a2048c8ef29a9020e12f808281131c1433380be81030734359826080ef23f406b4009910a00249df40758a5e10c424882210a020692039c2eb0d2a4da403984c1098a254c03a80771b821b7c0bc81852cce0b6c1dc803701022ba48ea80910772004c9de827a81030ee401b936923aa1a5403984c1098a254c03a80771b821b7c10e80130c72165c0408089123235243a640898112092483592d1268d0226124852120d502069b48dc10d2a1b7c10e8d21034101de6e086df030a161c2c28013201a599c890875318fa073c7d39227090e35fc208831880eb1954039c0130d2a254c18281150b0a161c0c993152b5901a60d4820280ab1a543bd8b472c660aba024c15d074900060008754808b00040f3403fa0ce3d3c0528e47210a4e9462087b28073000c0e28215007201241c7803f062e488c176822d24e619348de8dfd07fe4cdc49e8d1d016e21f413a96ab0ac6015443440398072000c0e2403980920e3c18b803903fe09eca0291bd08de3c1a01cc38f042a04f4939804500d201cc0e0838500920e3c022813d042a49cc034807303820f64977819d266e488c283803880e7054410a803f039e069429885330db24804130840b0aae157406482db00ee134424c4069871e0c5c10a813d24e601a40e7800302fe2f6a034c38f03820e14024838f03820f6497780690ab200fc13a819714064b3c10a813d24e6011491193150073000c0f08039171101a60348183007d01a61c78275062e085409e927302a2155c2ae86ad016e4ca42e483d918220704132820f019a11ac64a40458ca200fa020c289043100fe18b838d007e000c02481c5026604f410a815b241a49cc9b8801b007a11bc6178f06807f000c18b8057007e0e3418b922301ae47f405d82750a62071c91f80410506471415e872907fe157407c4041a3fa071c0e08317038a080c638403f871a0c5c02281f503da07ec020803f01ae073c16180c91126012415b848d0d7a037a01fc089071a0724a568821007e33f2020c045011207b40fa838d062e01040e4813905a633fc41080c901a10106198832f008a02240f681f5071a035c0e782c30a6214cc00d80412051011605591fd11be099201ccb5f1fea57f2012c43b0349001e2f3866d2bfe0062002c4b91739000600080050a7e0092002c0250002001434a8d7d05d610946bb84c1040100060038005004a01a408e8045098201cc44a80010072226431484cf27ba226c20b889e80e7009426080050102038462680391ae602146b684171af90116003811d00d20fcc0028543008a337c6318d7704aa00e46db84cf14c50116003806907e615a4022802505d6001408e8073189a3534693816b096206d48834073810201cc13a8ad680e7001c03483f300e602f45324073804a164c96680472756090a034c0051af622dc0708dc9084a3762003c0050102001c6bd88b700d22f52003c005000e01cc5e188b917564ce40764073800e1c640028081190222cc6498861082e3212003c08100e609d40034073800a020445d8ccb00d22ed2003c0050102001c4558ca719762ec443084171955001e0028081000e35f45ec889f00d303cc032c0670061001e13f8229017a15e40228081004a0bac00385fb082e1e7c41382ad1b0204a4069833d077a109404795bb155e130404988b4808b0b94012403989565a0c42c403181e64c340a880af02ea0e92005c045002206f40e181f8801300e403a4005804a002401880050972002c03983e900d2019420b8bc680d3020401280f300ce01a4057407380620d24018800b07ce00ca005c00500620024005807307ce0fa45ea4073804a12e41558073012f016cad94073804a12e4040939700d2478c140860d08dd019601883e917b1002e0408009004a001425c803101e61ae40348349010200240128005097203cc35c806907f200c41f38425001500160188009000a02041f48bcf1b7a105c6c581ef084a36da018c005006233640048081004a01946c5808f272e36f42128db72676085c0f78bcf012e1cdc41395231b760b943cd4065800a0d5c018c02509720024040803101e6019c057806500d3012415540678112022c039406580ca00c4004808101e6042c04085432ce209d46478cb70ff23392018ca65004a12e40328031192e150403389530b66064c5a8406780ca009403382e51a7d019e0348bd48063009434b86951a7e019c5ea87e90e9e00c4034c25119c900c60188021010201a43d980d30539019619687370fa61fa43e0874f0ad2009425c80810a860bac17282ed05b6019415d81050786046c6228035187e0bec12b86770ea2325c19286bf04ea0d9c1a08c3682370cb43f4874f004a12e40048081181212c469d80851a5a105c6a14105804a12e40048081174a04142588bd1010a03b65e3841717b10196040832d0e6e209c2cb800901e6042ca0083aa801702046cb80851b910026002889900ca22e400483e701da22da004c0651172002c39b8827000a226407688b70aee042c91c86770011042e38c80bc8013009425c8c97113e009425c86290102105c00440ed804a12e40408695192e227c024836080cb001444c854107d2227c20b889b084a0a5c45a400b804a0d0c19683328013226c212808f116a)) (q (ReplayFast.packedGroup 6 0x49e41768f4f20ce41543118c1305d60bc460e886c809b01341768f4e80d7009c07b909c809b426408480271c8e007c001906702d604b43ae8749009a342c84e404d804e14fc0268e46804f370483386891e9e01ac84e80f920aa009c85080870e323f22013c6891e9e01ac03c805b030a009c25184ab2c6a42641828c230405009e84e802701da59c40f940f981f20b6c85040f98d123d3c035909d004e12d4076871903e503de72385970042000c833806501d903ce2678113093613f4644830320aa42842cb906704623f246f280c904561e246c384ea805700ac1798fc881db165c0768f4f01e656d42ad908881e715a4001906701e6428416d9055020e49d4685816300f2391a079c67b10ed03b62b480ed07861f6441c82d905da41548508621000615d483340ed8b2e1a24ada400da13201ac72390a10ade03b40019099095604247239067001a491cacd40ed8cee1a7c43a906680d7009c035909900da42842b780ed0cee149c0ec40ed80d6426403690a10956115c013966700f240340b18185094213c42078529124a05fc143406b80d601b634a80730b6501ae5f28dc120ce115c85084b52ce20ee403c8e8b00ba33c401b8409224235fc11384b709c24434294404dab361d44842402da13a391c0b590550626041c09095b51a16106c25584a32c6a428484c862900560bc4016803f09924f7464a402d9bca133c9e093dd089100ae82a81071a160484b1a816b08364284255909905d641dc258801f19a20004093875b0eba04043a482b90f660ff4842804d04ea3c1a000c16b003e041c0d781ad036200043a3874b02021ed415c832b28760ca2000c06b00da00ac016800081c3082c4fe40df84660d52052c1f51126064405240d982be0c341ba40d58086473c0fd858925a609046b783552561034634c868b010102fe0cf85b08177147c53f40b78bca58ba048d0fd14c901be0ab907480bb1a5400180bb00f2348405b8013060a1cb42d4868b00de18540be805c80df1cb4048806f1a65017605d807909ca1a2427180b70026403439680030aba185402e849d05de09e49d7405d816e004c05d900d0aba0c144ce8689004a09c403c84e5000634847458b9100ba0b5c13d9209017e0e9c7948b8d048a0e8c4af8786817f49c462a8a73062a2b8a05dc0b70006006205bc0b70d1202ec02d94f52c5e467c64580bf1e9e1a5405d8c8b017e016ca7a962f233e009c1828163140e19dc850856f03b201bc84c40b78176322c05f85af0b0e000c02d8a07016e31c46bf84e50d2a467c8338e471f9242847a7824b096a29ca05bc0bf0006348402d85af0b0e53d409a82d905da112cacd919f0516419c72390851f9202dc85040cd98b20a4a05fc05b29ea000c1f580d5090a316205dc5af0b0e53d476880bb2c9202fc1ff934102da0a3c13a93ae817f000c23991db0052385a05dc5af0b0e53d47688003017611cc8ed80292412315205dc5af0b0e117c03c959b000633448338e47210a3f24125896f122a05ac7a7805705b20bb406c80b782ce415202ac9bb11ee0152052c2cb01ad024e0c780450f7a0d2a037c4e509c6494a02ac91d12860c5449a40538c7a44b2017cf7b012600bc0528add1c123de41f9806f0faa1cec02a8f731e8e548c05b402f814a10a475880551ee600bc6b780090f3500be0528e09082e3dc405d84291d623d1c0478f252b76014c017845101a6423a05dc05501763dca052c4291d6201547b980a5082e07bc7b840bb87d202de2f58f6e814b3ddc2128f7a80ab10847bd402f805e15b402a82b48127105c7b8406f8ada0f0c02ac09309460bdc2148417084a10847588f711eee3dcc047933b272e01bc10b81ef1ede382402a8f791e8e17ec1c185a725de10ac19b405583960152049c63909462e347be8429082e10847588f71010a3dca03bc69f1141014e0d98e09048e3c92020c31300824e2c18991dd0ecd014603b8f7480830c4c36f80bb00f20c4c00c85890072024c0288053046602941348040814b1cb438780a525b9014e33480b700a50146049831300f2006447782c500a102ee03c8313003200e40f580931476541c05bc6690e5a162438786b325ba0554052c009071209ea049c72d011a0c4c03c80190b1208f4a798b0d04d60e241318562811b01e4189801924ee01e418980190b121cb40a1813911e6023411e94f32cbe18645869665050a1464135866325261acc1308f08811b01e418980190cd204e47f282d900a5022e189945b10990226753944081070acc16f407f8ff6067a03ec2491a922462032d09d04ae391a01ec01329e900c60078ce68013000c9c583a50012182c77583770e5a067c34586b301022dcc22681f503da0ac403e8018804b0dcc16480d6802b08cc684400b8d423c5433494768013004c39680150012002c01881c3037a088c383803d00324b34b3484d7004900f6396869f0c2100c600a82bf0e5a004c005808300124ef40bb80af03165724046808b09be565c28792cd01ee00641b982d3129d002e332808900164ef200ac0150e5a004c26f84e501424b3403f8610802b004c01e80150022478c01896210e5a004404481cd1a0e0ddc01c8611291e1a7c9d186b30032047c0aa8bee807b00f439680132c4202240e68065012616a4922869f2742523c00c821b02c22fba049c72d007a) (q (ReplayFast.packedGroup 6 0x544c589404380b6004c4e18a8116a6018c190845716fe16cc84a82e68063000c021803127c22a8c51a403188ae010c05e803102864dfc532403188ae004c02180bd15022e5c005867700b6034c060800301b2042c01882d50b9a0132085cb970182044a018c669117a18ec018907481b3004c540845714ca5254af085cd03b5030602180bd08ae34045cb800b00b64f8455183dd0dfe162c26f8e270299010e0219487259a515c5f791af09ae0cc4a0e81328087002c06c80430006115c9bf8d01172e054417a892b14ca055c720907d04ae2c3a021c45701b24dfc6808b970016016c0858dd5047e08f4021866929e2230c159892b14ca281408a937705b239040608b0e8217002c06c800308ae34045cb810b047216441d280c5028a230cb4a82c3121a4ddc088410b8b1a155c22b937f00b6004c11d925100860e948d282911e1a042c07a827c81b3000c0a184571a022e5c005805b02a20bd40ab827b04ba019406c925112562c3c532415785d609cc09f92be81b31584476827300ca036400b4151831a0e920a2c45728fe010c0548d0904ea19f20a1c013172e22fa038c35d2d421202026d0b11c9a01c47e7400b8016000c6e5400b802617cc02681430006002a026c1952af6067c35886af0d161c9cacb824d234a4f3c136827a8017137c3288013259a35bc393800b030e01320a1c5f30ca20e2c373803900b60b0209fc03d1b0d04d64bc813514d904e62cd859f150504de01994aa826b0844285413397964f82098c1452a5e386c275412f8bf62a02096d22703c904a60019374800302dc1ff8000805b14ac0164127860a080c80681a8823f11541474115822a26d208ec22b026a06a2036c69500da059208dc4bd0109037623580dc80d301a46b7407398e24712034cf0f023601a4039811c80d3046c00980390e52000c00c900d060a01ec0c2838b1b5652f4034411d85ca006208dd27700ff182c03f410584220d9408283a9083a041427a84f325f904564cf8463133500fe52c803f144d024608a8090823307d40f481d30232035a08bd27724861cb426e88ef0e1d03768cf80dc81b7036c41e40f78e320c2402e85b280571c6402b86fb0dfa09e4143827526be045c001830510de00ac890806d01ed045e14382790e321bf48448dc1247643ecb13846f0e5a0682015c6ff0e5a00ac2378c4e820b04149834067801e08cc67e403ba112359c1dc811b022e04746b38067211e00ec01b82750c26096a08bcd67023e00dc03c82271e0e045c216411f8772359a08ec4571acd046e6e08d6680eb13bc42d8075098d02de22796a3016e257a08ac0132201044e00988be82174424228906a820f36942108413227d041640892ca82030c4c020813d045903fe237800081cb203c3ab84cb03c6075c07240f98a5652a41b2932481ef0b3c06b40f3a35e02f2076cc7d02fe4d8206fc3ff005502e622f8004811b04fc03c4071849e01c2043c32105f9020610f85c480d71c9416340658006037a026c7270bd100fe14f8130805b3fa4961402b88da467c0024027922229141548a4c803f0c2400ec4570e5a16a4182900d00f61a2434a868b003a182c0cf84010d66007c106871919e1007e0b981a9027d0076345845700f6138c80685a90e5a007430a85e1275d00762f2808101710046afd826705290036227801301fe03143fe40078dea1802002c04d001a128c000800500224284257909b096a3d3c003801d0d321a7c271820520ce572404694f4803b013400684a30002001400890a1095e426c89092c91929004634a8953022a4c540c985b2800b0034003804d09460004008811302b23d3c00296672c6a12d485086ab055d001e006804d0946001c08984e7000b000434a8004800f0134251800d093a000401392530c624484503819f0d3e001a008c587099e4e8c1ed801124a618c4890817d033d000602684a3001a0004267849d20aa00747a7909d004e391c00282e52b6a419c42d80650055000600e909d004e391c00282e50002095c83340059e9e013425a90a08003013400e80271c8e427484283ed1e9e007c251800d19a20b94833803f02d63024264874b000a1274348810320aa049c1759077036a0004179802d1f910076001909d05da42842b3804d094600340138e4720ce01ac842801d251203e482a406ba1424274251800d004e56d425780f32135007617690a10c42427433d80270ace391c842801d105620e431f82e920ee1b2c84f404d80d601347a780271c8e008404386770d2a42842b780ed05b21f649ef9054810f021c02683011e9d021e02682e31e9d01360138e47009a05ac0019066809b013434880271c8e007c04382db025a041c82a4087801a009c07b909d010e009c723801f214203b43e9873701ee4274006959b210a106c82a8101093a26ac26484e323de49dc7e44101804e03dc84e80030f3613944d740f989921272026c7d9004e391c00f804d214203b6006802701ee0cec84e959b010f216cb2e812e809b0b9401382cd00d50036013804d0946003485080f7213a1a540b2400d8c720134251802701ee42740068f4f0986426c212909e809b01347a7830f05c6419c0148056809b0134006804d21424264256806a809b426402682ed09563d3a026c003009a42640138e4720ce019412582ed0d2a3f247a7816b05b6) (ReplayFast.packedGroup 6 0x299402dc321253d01660068961014626b2027d2e905662d54502800d246e2c042318b5700fe372a026c02d0cd2251c5aa8723009a01241d08669006219cc32c800d04260114657842b0f921f3453288db169e139c502880d10ae1d5c05180e303aa016402781e301660504017868301ca13340848739105101260a98048809b19a433984ec8093004caa8403588de02e2019c00708dd00ae5988adf1315005e8aa802b0852005c77c402ba2aa10848a14017a2aa00cc212914f005617ac00b402b800e4554212914f0066023c2e380350ada027401591570236452408484ab015e06ac4d2402b9df24554003827500ae00cc212808f229e02bc99d935f000e023c05781ab006a12d42b783a5086610dc13288df002e2b644d290c1021231fc8a4401783de005a009c71900262e4c182813d042a03b40158cf100920132015cb93042a004c101819d027a03b418291dd017a00e44ce80bb05a200aa026c06d22420b3c0b9402b8c261c6405e8b9302f2004c02285e50c2201340ba838914ca00ac088404d830a004c2f28719017a0c14b15820314ca049c064844d0a02421a025c1cd0a12140c17f4049808a179402480090ab6313a024c01d0fed01161d2803c807f163c011403d8c2601b4001803f25ba00f43098049008a09d49af4045807e184c01e8045009202ac6ac92dd0026012c06b811700ba33f400c91210295012e30985e72cae12143cd404980264ef48f183b900324b4c2f38a0e808b00fc0098056807b184c13c803c807f184c01ec03d007e000c00c92dd022d010e00c879b24861cb4946403f807a595c0b2403d829e156c7838689007a0b5c13d93cf059223bc62791cc807b01e4783842d002601b406b817306e606141018501024d00c658f8b5506462992011c03b001900860038473004200b40618007247a004c006809d0152116c01e93410be24a0422493590a1a008c0238a0f04ba09ac13b933711ba3084095820903fa081caca8a1316260d7c0c795a1083e06ec034876f25b22e02010c013025222fa006c031000e11cc006802108a100360188007001a00b400980812b2a0a945a9400d8062001c01f812b08a2003407d8719268200f2006c275001900fe139800d806200342289281007b066c016400d8062087c006802c8063000c01888cd14ca251c1518b1e806329945a982a7128d00b6003802d009603ec016804b000e016c00980ad01520014995827904ea008401e83f307d200c401f8043228600ec8c1842522fe4cec1ad898528ae198403193168087001c0098d6f00ba004c016804b000e53bc0018d6f0b5600f4010805b0b6221342c394ae807f001c00180290dd900f6016804b004209d413c8007000a4cac05480ad00261144a3592bf019635bc38382e1020e0d6c12a95268063001c56b92bf25024594a8083e0805b115c00380fb000e000c0148e68804309e405480030fdd002e01083c2800f001c04b80070716000c01880070016016c27783a5018a13b400980f108ae1b9c016803d01ea02a40db8fc111ba0124a4f403d8b6603f4a9d4031800e002c02d92550ecd002e0058006805b1b9c26180d6804717c4970400782520c5c22b805b007a001c0118a59167a268c38e8b1f0b9a018c016808913462c7c0318b3d13fa14ac33b95151d4214f429d83bd077e0f0432984f103ba3aa44f88af91d0206e4091922b05ae12dc03890e8805b115c0018e70804700f40168a85004600c402d89c726822d5c1148086806300b4542805b138e0c8401e82a5000e0c5ca8a844f00622d8a011c02d150a00f402d89c700d61f2c4208007089e2af40118606805b00f418b844f002600b44ea8365008601147f0803e808b011418b802d13aa010c1b2804d06e6000c830404d808a010c02d802d062e275401e931f1496349412e92810269011618b802d13aa010ca5487c50f6e1f243d887cd06ca0e4401e829f0006004c45f80c30ee2016c4bc831713aa001ca8a804d147a052403382b302d24c7c525818f110601140a386090ca604fa033c05b12f20be49c2822910ba292a026c013117e0c5c4ea800708ae19a4033806f11865a5498f80831495010e02d800708ae004c18980890cd2010c45f806700de18ecb4a8235058634241378cad1e2204fa021c317005a2754003803d00264c1c3e588411fc2113c0118602805b00f418b805b2a2a113c1528043009a0c844b1836500590136152800320dd010e2e6803c8063174c1bf80238b2e00c2003c03d062e016ca8a844f0ece008c003897913462714152859d0b9a185a003c03d000e296459d859d00b61d9c22b80130b662c7c03182e6800f0c5c01e802300b61d9c2278043054a275454194a90f921f2c42b884114ca04e498185cd000d010e02d87672a2a113c009804306fe04e4892404380b654543b395810de217442ea804315764b8495f8b1504ba349450a404380b61d9c22780431ed62992021c44f11a9008e02d8767089e2a1450b8b3d17060a9446a8022807b004c5c08b39062e284c1b2805b13865454540832129521f143db804311ae016c00989c316a6018c001801316a60c5c50984571cc60dcc589930104ba4afc56b803d0ac1010e009831714262e0402d89c315020c84a5487c50f6e1f343f887c90ed204145bb8b530086018c2888b7101d22bac0ee833123c2)))) (q (q (ReplayFast.packedGroup 6 0x216c03a819924da1384577400980120eec04b80090006004a004c00300160024396861500561c1c2f38117003100ae9c5800b8056010400a906f0016023c20b90648017002c0ad8096808301cc005402b80560064005804909c24b3402280a11dd60102015c6130016012400c84e1016d002e00c9277001600540c68044801713b400c804909461324005827517dd002e309844f26fe00b4015801b20de41b4831856d1116002a024c4ef00e6152493680490032038c03985490032515c9368049012a184c9bf844f014600b411d404980920854112801880e7179c13a805700e5010604b805d0081025600a85e72612025c00a85e726120174277408591420ebc37e81308037006c7384031a502005200dcae700ae2b9c0178417084a10847338e6d1cd2006c25184ab010a39aa00dc031082e399c2108e69011e109473680dd0036040c9cb933b012a025c0d58add005e15b49534095a67215842c480be806300640188e7300da0252018c0a5006209e457340a5803210a43658def082e399c71f808f012e017405c95bb038a030a04ace6f1c7e02f409740938b361c84049884710be594a049c7590eda03ac0f1934e81130854a74407d801e273a03dc011015901de00880de80bb04f45ed4059827a08ac04a810f0bfe068c0d4403b816601640704021802a4a04008800d0b662b5c010803a803b00442d940158006007402e8299002a0a845408c1d00f9017602e8ee50181017600e8015053601f460e80768047004493b401d8046005400e807c8047289c55c807a803b000c60e401586fa01f2008c01d0022592445f4011800600540088649127a085a00ac01d002a2cfc00a805d0e0e0a4c0fa81ed01261bec1da828f03f617e403c800d0112509a00ac05d003a0054011900301a9008e00a8023003a0082026c017009a04bc417404380862a02011c01100460dcc16d80a6804702c4008805d014a00543138707025a521401140b180ba004435b8f110b26008a00ac011250209ac00a830b1e21029602e91c6812700740528092804f02ec06c8a81004e259c432804281270174049401180ba02c400840a589c60f7405240b1803a138c1ee8093014b152c9ac4093803a039200ac01d00650046008805d1b0e024c94091c5018e00548d783a50045024e00e801100ca46bc02e80a480230074b24805d1b96036405e8d871e2a004401386a707260a4c0fd88a901620a3c12e8a81015209d413991bf01920dd40218a3d0292024a072c4e307ba03560108022814b00cc011405d803a35bc00e934100420172041c28d10d201fe0fd80a48087020c15489d0803b1cb41bb803d00121fdc03f860b003a010c001868b033e006435980d4808700f400487f70c1601b400e807f06ee1cb434f868b033e010c00c86b302aa490c13d830726ed0356036860b01ca0434958826904e6035c1308f090986035429c40e582aa13da04fc09f005d038e05192d281a70b8c06986990d12006430a87070bce045a06ac0d5037d034e3448790816f4b34067804480b3084c02c403581a602dcad74007800e00d203ac00700e9009e003802681c3001c070407d800e01f2050c0070141037e003835881bb001c0bd40d9800e2a2202bc00700ad034e003813a8197001c4a540c9800e3f72062c0070d71030e0038c828183001cb2640bb800e24da02ac00700a902e6003908e816f001c4ac40b5800e4d12059c007041502be0038380815b001c53a40a9800e02d2051c0072779027600391e2812f001c0574087800e243a041c00712010206003891280f7001c4944077800e2552038c007128101be003891880d7001c47d4069800e23fa033c007120d016e003890a80b3001c484404f800e24d2025c007126500fe00388f8806f001c49f4029800e250a010c00708d5007e06e80078006115c00380fb00520084003961c800301e41dc803708ae4034b15801f03121c64000803f002624ec8ea80bd160a3b9453280af05a238945bc80a30d7500fe745801f0e3202f400f804b0e32115c1ff934108da00fa025c457016e007c07f4001877200dc22b801f03121c6474580bd2716012c149846f0001012e6c386491abe304406f401f830a06240c087190ab633c4025801f002603da025c457040601b42d985b10026178c2c2803d0c1a121c027804b0d62049a027c5850bc601b4306848700960d44913837301ad007e1dc871908ae01749de801e806300c46f884291d0100c67408031082e39da018c0031cc6013c00b8031000e023c72080af0bf619e40808a80809f013c2fa80311ade001c2d9807708da39049a08842809f000c731804f00060064740803124ee00242148df0809f2a046b78a7a809b000c33c40319d02108473c402dad4e2c7c001803100260124006802d00b100c61d0804f0cee00c4391804d001a00b402d815325ae4ba44a382290566084c65787c50f321edc5028067168a23a4554823506222b548d6937720c1019e109800d0bca028c0ea81df01f22d5c39486ef039a2c04351835f05bd016e006802d00f601665328059128d013e0168947001a013c009804914ca016602d89ae809f0134006803d005a013c03d80591506016c4d94059809a1cb402c86a114ca26bc50283210ca622bc5a4817116ad016601e802d00f60e8400685a90c1601fc05f86b300b2) (ReplayFast.packedGroup 5 0xc403c8049007e29640148033006e0142014c03100f2012401f8029001a00ac0074029806201e4024803f14b200d40148b23006f01840074035806200dc3b38b1f0126268a007c00f1d2900c659d8b1f00e600ec01b804914b201041e28071065e00c4230803500c20fdc3f587f30fda202c3c68759107e039c3ce81e30dea1334599884504520962038c03f01e62962020ca5900e600ec01b804100621f3c5938a2900e22a82039c0030002056a015ca5900c200aa034c67700d1013e02780b500d50016007800480e3003c9ac406d98b20472034c5a1004100e600888730029007e00f831b0071013e034831b009d019e756811e803348ec00c405d801a002a02dc0072719008609c804c8013002401040278012009a028c00916a501360048a808097002403b4035801200d2024c009034d0116004807a8087002405440418012545a01fc0090b6500e600489c880670024038403180122ce2016c00913250096004804a803f00245784007803e00e4062800700120092003c01f0072027400a801f000e09d45068afb2ab1007e0048275001600549408011003e09e402b8003010625744e680d9000259a404d800c803f007c003864f04ea031404e8a03002a130406d401f800e193c32982db04ea09e402b801f00470054005401f940627ec0cb81fb00a1001e13a827900ae001c005801f007202ac16d801500220b949408083281230ac32b92090c4a01fc53b867d24c6037402e808b0b49007e0058275012e031400f800b000e005458d9308803f002429e8031003d001e0048023000d00960198c94804700240088015004a00b413a827900ae000c06b895d139a008c70e80a900f600f4092809f03e10096004802d04ea09e402b8011002a000ca6480d70106257401f95590bde24f401282c5017646bc931804c807f28348e28119011a316201ec03d001200fc4ff82a300b500fe15382a500cd00f60048042805b004427780570002000c044402380122da400a89cd015d0076004801c80334e3c042400f801200ca005c0070013000c000800b00120064007813700460dc2007c00b00020064007803d089e0e9454b83f30059003e0058009000240b2005c00100060064022800f0866515c460803f01a646bc966843f00da000c00085e525624c1496e965700165012007c045000600fc06784370b1200042f2800f25620264020400f807e01142c4800300021794969800f008303443cd403f808a179430886130e621cb40018009089e00fc006802d008100fe000803f0012387a020d5f51e1900fe02284330c2500ae0408063007d004e58f845d006d002e9ac8235291e)) (q (ReplayFast.packedGroup 3 0xc9c18e802c802b006400180010016005462c822b05d20b64053938f002600cc0088141027a0bb402b805b04ba0164134826b00fa01b402a801b004a49dc02382370062158c02586e714c213f40e84025802a31649c7804500261c8c066803901de02f402580268033002c00c82d900060004090805b0022005413480671736004c42680250066006c123806e80330b64174800305da002c090822900b60054134826b00ca46bc012945b075e0064ae481d125ea08dc2b140258196004c0228043063e00cc04382a5004900ce15182a9009900c6888912b00a63bc2015c06100c601aa009c0130053004400540138026) (q (ReplayFast.packedGroup 2 0xa401f8013001a005c1d1802f00363bb400781b102b600f2004c00104e60024014803f003a4dfa00cc019054e013a010c0650045007e4e68022803b2b5c0114011a406008a007c02b000900360348044800b01e44bc8005001a003c02f806e801f00340088021003a024400740058122001200cc04d003e) (ReplayFast.packedGroup 1 0x5d00060054003800100520024005800d2992004400f8005001e008400c801a801b)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33278 : (runProg 6 (evenMask 217) (s33278,get4 s33278 0) p33278).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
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
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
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
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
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
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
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
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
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
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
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
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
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
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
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
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [30, 46] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5895 := (m.poolC false [20] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 20] [46] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 57] [30] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6259 := (m.poolC false [18, 34] [46] 0 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6263 := (m.poolC false [18, 36] [46] 0 0 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6307 := (m.poolC false [20, 29] [46] 0 0 (by decide))
  have Z6315 := (m.poolC false [20, 34] [46] 0 0 (by decide))
  have Z6317 := (m.poolC false [20, 36] [30] 0 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6405 := (m.poolC false [24, 29] [30] 0 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6419 := (m.poolC false [24, 36] [46] 0 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6441 := (m.poolC false [24, 53] [30] 0 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6525 := (m.poolC false [29, 53] [30] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6617 := (m.poolC false [36, 51] [30] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [20, 36, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [23, 24, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [23, 24, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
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
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [24, 29, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h34 h38 h48 h82 h86 h88 h90 h100 h102 h108 h112 h118
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u84 := (R u90 (R u86 (R u82 Z901 82) 86) 90)
  have u66 := (R u90 (R u86 (R u82 Z907 82) 86) 90)
  have u114 := (R u90 (R u86 (R u82 Z908 82) 86) 90)
  have u22 := (R u86 Z1076 86)
  have u26 := (R u90 Z1288 90)
  have u98 := (R u34 Z1712 34)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have u33 := (R u49 (R u34 (R u1 Z1669 1) 34) 49)
  have good : Claims4 f s33278 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3699,Z7385,(R u1 Z3 1)⟩,⟨(R u79 Z754 79),Z5146,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u38 Z1879 38),Z6056,(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨Z2880,Z6730,Z2880,Z2880⟩⟩,⟨⟨(R u1 Z201 1),Z4000,(R Z7521 u88 88),(R u1 Z201 1)⟩,⟨Z1133,(R (R (R Z5307 u48 48) u84 84) u112 112),Z1133,Z1133⟩,⟨(R Z2108 u33 33),Z6259,(R Z2108 u33 33),(R Z2108 u33 33)⟩,⟨(R Z3095 u44 44),(R Z6837 u118 118),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R Z405 u88 88),(R Z4751 u84 84),Z7640,(R Z405 u88 88)⟩,⟨Z1370,(R (R (R Z5668 u48 48) u100 100) u112 112),Z1370,Z1370⟩,⟨Z2330,Z6418,Z2330,Z2330⟩,⟨(R u127 Z3251 127),Z7006,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u108 Z606 108),Z4955,(R Z7828 u118 118),(R u108 Z606 108)⟩,⟨(R u90 Z1539 90),(R (R Z5870 u48 48) u112 112),(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R u49 Z2610 49),Z6598,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3500,Z7120,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z39 1) 34),Z3771,Z7415,(R u34 (R u1 Z39 1) 34)⟩,⟨(R Z810 u112 112),(R Z5211 u84 84),(R Z810 u112 112),(R Z810 u112 112)⟩,⟨(R u38 (R u34 Z1936 34) 38),Z6091,(R u38 (R u34 Z1936 34) 38),(R u38 (R u34 Z1936 34) 38)⟩,⟨(R u49 Z2921 49),Z6775,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u38 Z256 38),(R Z4152 u100 100),(R Z7551 u88 88),(R u38 Z256 38)⟩,⟨Z1192,(R (R Z5460 u48 48) u112 112),Z1192,Z1192⟩,⟨Z2135,Z6302,Z2135,Z2135⟩,⟨Z3119,(R Z6879 u118 118),Z3119,Z3119⟩⟩,⟨⟨Z459,Z4801,Z7677,Z459⟩,⟨Z1411,(R Z5714 u100 100),Z1411,Z1411⟩,⟨(R u38 Z2357 38),Z6448,(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨(R u63 Z3269 63),(R Z7036 u118 118),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z657 79),Z5005,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1606,Z5956,Z1606,Z1606⟩,⟨Z2667,Z6626,Z2667,Z2667⟩,⟨Z3546,Z7155,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3829,Z7471,(R u65 Z127 65)⟩,⟨(R (R Z967 u81 81) u84 84),(R Z5245 u84 84),(R (R Z967 u81 81) u84 84),(R (R Z967 u81 81) u84 84)⟩,⟨Z2019,Z6120,Z2019,Z2019⟩,⟨(R Z2988 u26 26),(R Z6795 u88 88),(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4332 u100 100),Z7585,(R u79 Z331 79)⟩,⟨(R u90 Z1262 90),Z5507,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R u108 Z2174 108),Z6347,(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨Z3182,Z6929,Z3182,Z3182⟩⟩,⟨⟨(R u90 Z501 90),Z4856,Z7711,(R u90 Z501 90)⟩,⟨Z1452,Z5751,Z1452,Z1452⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6486 u118 118),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3325,(R Z7080 u118 118),Z3325,Z3325⟩⟩,⟨⟨Z706,Z5048,Z706,Z706⟩,⟨(R u38 (R u34 Z1725 34) 38),Z5994,(R u38 (R u34 Z1725 34) 38),(R u38 (R u34 Z1725 34) 38)⟩,⟨(R u113 Z2739 113),Z6670,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3604,(R Z7307 u88 88),Z3604,Z3604⟩⟩⟩,⟨⟨⟨Z160,Z3866,(R Z7501 u88 88),Z160⟩,⟨(R Z1045 u22 22),(R (R Z5270 u84 84) u100 100),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z2049,Z6154,Z2049,Z2049⟩,⟨(R u63 Z3037 63),Z6817,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z374,Z4628,Z7615,Z374⟩,⟨(R u90 Z1327 90),(R (R Z5628 u48 48) u112 112),(R u90 Z1327 90),(R u90 Z1327 90)⟩,⟨(R u108 Z2272 108),(R Z6388 u88 88),(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R Z3225 u118 118),Z6970,(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨Z562,(R Z4911 u100 100),Z7775,Z562⟩,⟨Z1504,(R (R Z5833 u48 48) u112 112),Z1504,Z1504⟩,⟨(R u113 Z2537 113),(R Z6525 u118 118),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3417,Z7100,Z3417,Z3417⟩⟩,⟨⟨(R u15 Z734 15),(R (R Z5098 u48 48) u112 112),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R Z1815 u100 100),Z6027,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u127 Z2834 127),(R Z6710 u118 118),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3644,Z7339,Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3706,Z7394,(R u1 Z9 1)⟩,⟨(R u15 Z759 15),(R (R Z5168 u48 48) u112 112),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z1918 u102 102),Z6068,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2885,Z6736,Z2885,Z2885⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4036 u48 48) u112 112),(R Z7536 u88 88),(R u65 Z221 65)⟩,⟨Z1167,(R Z5311 u84 84),Z1167,Z1167⟩,⟨Z2113,Z6268,Z2113,Z2113⟩,⟨(R u108 Z3100 108),(R Z6854 u118 118),(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4764 u48 48) u112 112),Z7653,(R u1 Z415 1)⟩,⟨Z1388,Z5690,Z1388,Z1388⟩,⟨Z2340,Z6424,Z2340,Z2340⟩,⟨(R u127 Z3255 127),Z7012,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u108 Z611 108),Z4980,Z7839,(R u108 Z611 108)⟩,⟨(R u90 (R u86 Z1543 86) 90),Z5883,(R u90 (R u86 Z1543 86) 90),(R u90 (R u86 Z1543 86) 90)⟩,⟨(R u113 Z2624 113),Z6604,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3506,(R Z7126 u118 118),Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z88,Z3794,Z7427,Z88⟩,⟨Z917,(R Z5219 u84 84),Z917,Z917⟩,⟨(R u38 (R u34 Z1943 34) 38),(R Z6096 u118 118),(R u38 (R u34 Z1943 34) 38),(R u38 (R u34 Z1943 34) 38)⟩,⟨(R u113 Z2946 113),(R Z6779 u88 88),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u86 Z276 86),Z4188,(R Z7556 u88 88),(R u86 Z276 86)⟩,⟨Z1202,(R (R (R Z5469 u48 48) u100 100) u112 112),Z1202,Z1202⟩,⟨(R u34 Z2144 34),Z6317,(R u34 Z2144 34),(R u34 Z2144 34)⟩,⟨(R u63 Z3140 63),(R Z6883 u118 118),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z481,(R (R Z4809 u48 48) u112 112),(R Z7685 u118 118),Z481⟩,⟨(R Z1415 u26 26),Z5729,(R Z1415 u26 26),(R Z1415 u26 26)⟩,⟨Z2367,Z6460,Z2367,Z2367⟩,⟨(R u127 Z3292 127),Z7062,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z669,Z5011,Z669,Z669⟩,⟨Z1630,Z5966,Z1630,Z1630⟩,⟨Z2678,Z6632,Z2678,Z2678⟩,⟨Z3559,Z7160,Z3559,Z3559⟩⟩⟩,⟨⟨⟨Z139,Z3842,Z7487,Z139⟩,⟨Z977,(R Z5251 u84 84),Z977,Z977⟩,⟨Z2027,Z6126,Z2027,Z2027⟩,⟨(R u90 Z2995 90),(R Z6802 u88 88),(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R u79 Z341 79),Z4440,Z7598,(R u79 Z341 79)⟩,⟨(R u90 Z1268 90),Z5597,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2189,(R Z6366 u88 88),Z2189,Z2189⟩,⟨Z3194,(R Z6948 u88 88),Z3194,Z3194⟩⟩,⟨⟨(R u15 Z518 15),(R Z4867 u100 100),Z7720,(R u15 Z518 15)⟩,⟨Z1470,(R (R (R Z5770 u48 48) u100 100) u112 112),Z1470,Z1470⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6492,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3352,(R Z7084 u88 88),Z3352,Z3352⟩⟩,⟨⟨Z715,Z5054,Z715,Z715⟩,⟨Z1773,Z6000,Z1773,Z1773⟩,⟨(R Z2750 u118 118),Z6691,(R Z2750 u118 118),(R Z2750 u118 118)⟩,⟨Z3616,(R Z7313 u88 88),Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z164,Z3875,(R Z7506 u88 88),Z164⟩,⟨(R u86 Z1052 86),(R (R Z5275 u84 84) u100 100),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨(R (R Z2079 u100 100) u102 102),(R Z6162 u118 118),(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,⟨(R u127 Z3051 127),Z6822,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z379,(R (R Z4660 u48 48) u112 112),(R Z7621 u118 118),Z379⟩,⟨(R u90 (R u82 Z1331 82) 90),(R (R Z5643 u48 48) u112 112),(R u90 (R u82 Z1331 82) 90),(R u90 (R u82 Z1331 82) 90)⟩,⟨(R (R u108 (R Z2290 u100 100) 108) u112 112),(R (R Z6395 u88 88) u118 118),(R (R u108 (R Z2290 u100 100) 108) u112 112),(R (R u108 (R Z2290 u100 100) 108) u112 112)⟩,⟨(R Z3229 u118 118),Z6975,(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩,⟨⟨Z576,(R Z4924 u84 84),Z7795,Z576⟩,⟨(R (R Z1525 u22 22) u26 26),(R (R Z5847 u48 48) u112 112),(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨(R u49 (R u34 Z2544 34) 49),Z6530,(R u49 (R u34 Z2544 34) 49),(R u49 (R u34 Z2544 34) 49)⟩,⟨Z3434,(R Z7105 u118 118),Z3434,Z3434⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z5123 u48 48) u112 112),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u34 Z1822 34),Z6032,(R u34 Z1822 34),(R u34 Z1822 34)⟩,⟨(R u127 Z2846 127),Z6715,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3651,Z7349,Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3735,(R Z7399 u88 88),(R u65 Z25 65)⟩,⟨(R u15 Z764 15),(R (R Z5183 u48 48) u112 112),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1923,Z6075,Z1923,Z1923⟩,⟨(R (R Z2907 u88 88) u118 118),(R Z6746 u118 118),(R (R Z2907 u88 88) u118 118),(R (R Z2907 u88 88) u118 118)⟩⟩,⟨⟨(R u65 Z232 65),Z4072,(R Z7542 u88 88),(R u65 Z232 65)⟩,⟨(R Z1179 u88 88),(R (R Z5439 u48 48) u112 112),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2121,(R Z6286 u118 118),Z2121,Z2121⟩,⟨Z3108,(R Z6861 u118 118),Z3108,Z3108⟩⟩,⟨⟨(R u65 Z440 65),(R Z4772 u84 84),Z7659,(R u65 Z440 65)⟩,⟨Z1393,(R (R Z5698 u48 48) u112 112),Z1393,Z1393⟩,⟨Z2344,Z6435,Z2344,Z2344⟩,⟨(R u127 Z3259 127),Z7018,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4987 u48 48) u112 112),Z7850,(R u15 Z622 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5907,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2635 113),Z6616,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3519,(R Z7143 u118 118),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3810,Z7453,(R u1 Z92 1)⟩,⟨Z941,(R Z5236 u84 84),Z941,Z941⟩,⟨Z2002,Z6107,Z2002,Z2002⟩,⟨(R u113 Z2955 113),Z6786,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z300,(R (R Z4216 u84 84) u100 100),(R (R Z7564 u88 88) u118 118),Z300⟩,⟨(R Z1208 u22 22),Z5491,(R Z1208 u22 22),(R Z1208 u22 22)⟩,⟨(R u34 Z2154 34),Z6334,(R u34 Z2154 34),(R u34 Z2154 34)⟩,⟨(R u127 Z3154 127),Z6889,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R Z485 u26 26),Z4827,Z7701,(R Z485 u26 26)⟩,⟨(R u90 Z1424 90),Z5737,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2384,Z6467,Z2384,Z2384⟩,⟨(R u127 Z3299 127),Z7069,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨Z688,(R Z5018 u100 100),Z688,Z688⟩,⟨Z1655,Z5971,Z1655,Z1655⟩,⟨(R (R (R Z2697 u84 84) u100 100) u114 114),Z6651,(R (R (R Z2697 u84 84) u100 100) u114 114),(R (R (R Z2697 u84 84) u100 100) u114 114)⟩,⟨Z3575,(R Z7168 u118 118),Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z148,Z3849,(R Z7492 u88 88),Z148⟩,⟨Z987,(R (R Z5258 u84 84) u100 100),Z987,Z987⟩,⟨(R u38 Z2031 38),Z6138,(R u38 Z2031 38),(R u38 Z2031 38)⟩,⟨(R u90 Z3004 90),Z6807,(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨Z349,Z4468,(R Z7603 u118 118),Z349⟩,⟨(R u90 (R u82 Z1316 82) 90),Z5602,(R u90 (R u82 Z1316 82) 90),(R u90 (R u82 Z1316 82) 90)⟩,⟨(R u108 Z2218 108),(R Z6373 u88 88),(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨Z3200,(R Z6955 u88 88),Z3200,Z3200⟩⟩,⟨⟨(R u79 Z543 79),(R (R Z4890 u48 48) u112 112),(R Z7728 u118 118),(R u79 Z543 79)⟩,⟨Z1492,(R (R (R Z5779 u48 48) u100 100) u112 112),Z1492,Z1492⟩,⟨(R u49 Z2515 49),Z6503,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3372,(R Z7089 u88 88),Z3372,Z3372⟩⟩,⟨⟨Z721,(R Z5062 u84 84),Z721,Z721⟩,⟨(R Z1789 u33 33),Z6015,(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨Z2806,Z6698,Z2806,Z2806⟩,⟨Z3620,(R Z7319 u88 88),Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z172,Z3881,(R Z7511 u88 88),Z172⟩,⟨(R Z1075 u81 81),(R Z5290 u84 84),(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨Z2083,Z6168,Z2083,Z2083⟩,⟨(R u127 Z3062 127),(R Z6827 u118 118),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z390,(R (R Z4716 u48 48) u112 112),Z7629,Z390⟩,⟨Z1341,Z5650,Z1341,Z1341⟩,⟨Z2295,(R Z6400 u88 88),Z2295,Z2295⟩,⟨(R u63 Z3238 63),Z6981,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R Z588 u44 44),(R Z4929 u84 84),(R Z7801 u118 118),(R Z588 u44 44)⟩,⟨Z1530,(R (R Z5857 u48 48) u112 112),Z1530,Z1530⟩,⟨Z2594,Z6576,Z2594,Z2594⟩,⟨Z3456,Z7110,Z3456,Z3456⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z5134 u48 48) u112 112),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u34 Z1831 34),Z6043,(R u34 Z1831 34),(R u34 Z1831 34)⟩,⟨(R u127 Z2852 127),Z6720,(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3658,(R Z7368 u118 118),Z3658,Z3658⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3756,(R Z7408 u88 88),(R u65 Z32 65)⟩,⟨(R u79 Z787 79),Z5191,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u38 (R u34 Z1931 34) 38),Z6086,(R u38 (R u34 Z1931 34) 38),(R u38 (R u34 Z1931 34) 38)⟩,⟨(R (R Z2911 u88 88) u118 118),Z6767,(R (R Z2911 u88 88) u118 118),(R (R Z2911 u88 88) u118 118)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4108 u48 48) u112 112),(R Z7546 u88 88),(R u65 Z239 65)⟩,⟨Z1188,Z5451,Z1188,Z1188⟩,⟨Z2130,Z6291,Z2130,Z2130⟩,⟨(R u108 Z3114 108),Z6868,(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R u65 Z449 65),(R (R (R Z4780 u48 48) u84 84) u112 112),(R Z7665 u118 118),(R u65 Z449 65)⟩,⟨Z1401,Z5706,Z1401,Z1401⟩,⟨(R u38 Z2353 38),(R Z6442 u118 118),(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨Z3264,Z7026,Z3264,Z3264⟩⟩,⟨⟨(R u79 Z646 79),Z4991,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5943,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2656,Z6620,Z2656,Z2656⟩,⟨Z3536,(R Z7150 u118 118),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3820,Z7464,(R u65 Z116 65)⟩,⟨Z963,(R Z5241 u84 84),Z963,Z963⟩,⟨Z2009,(R Z6114 u88 88),Z2009,Z2009⟩,⟨Z2965,(R Z6791 u118 118),Z2965,Z2965⟩⟩,⟨⟨(R u15 Z315 15),(R (R (R Z4240 u48 48) u84 84) u112 112),Z7579,(R u15 Z315 15)⟩,⟨(R Z1256 u26 26),(R (R Z5503 u48 48) u112 112),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨(R u108 Z2165 108),(R Z6342 u118 118),(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R u127 Z3165 127),Z6897,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u90 Z491 90),(R Z4839 u100 100),Z7705,(R u90 Z491 90)⟩,⟨(R u90 Z1436 90),(R (R Z5747 u48 48) u112 112),(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨(R Z2397 u112 112),Z6478,(R Z2397 u112 112),(R Z2397 u112 112)⟩,⟨Z3319,Z7075,Z3319,Z3319⟩⟩,⟨⟨Z694,(R (R Z5038 u48 48) u112 112),Z694,Z694⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5979,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2706 49),Z6662,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3591,(R Z7172 u118 118),Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z153,Z3861,(R Z7497 u88 88),Z153⟩,⟨(R Z993 u18 18),(R (R (R Z5264 u48 48) u84 84) u112 112),(R Z993 u18 18),(R Z993 u18 18)⟩,⟨Z2040,Z6144,Z2040,Z2040⟩,⟨Z3018,Z6812,Z3018,Z3018⟩⟩,⟨⟨Z366,(R Z4560 u100 100),(R Z7610 u118 118),Z366⟩,⟨(R u90 (R u82 Z1322 82) 90),(R Z5610 u100 100),(R u90 (R u82 Z1322 82) 90),(R u90 (R u82 Z1322 82) 90)⟩,⟨Z2229,(R Z6379 u88 88),Z2229,Z2229⟩,⟨Z3215,Z6960,Z3215,Z3215⟩⟩,⟨⟨(R u79 Z551 79),Z4902,(R Z7732 u118 118),(R u79 Z551 79)⟩,⟨Z1496,(R (R Z5819 u48 48) u112 112),Z1496,Z1496⟩,⟨(R u113 Z2531 113),Z6512,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3399,(R Z7094 u88 88),Z3399,Z3399⟩⟩,⟨⟨(R u15 Z728 15),(R Z5071 u84 84),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1810,(R Z6023 u118 118),Z1810,Z1810⟩,⟨(R u63 Z2821 63),(R Z6703 u118 118),(R u63 Z2821 63),(R u63 Z2821 63)⟩,⟨Z3637,Z7332,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R (R (R Z191 u66 66) u84 84) u100 100),(R Z3934 u100 100),(R Z7516 u88 88),(R (R (R Z191 u66 66) u84 84) u100 100)⟩,⟨(R u86 (R u82 Z1119 82) 86),(R Z5297 u84 84),(R u86 (R u82 Z1119 82) 86),(R u86 (R u82 Z1119 82) 86)⟩,⟨Z2099,Z6244,Z2099,Z2099⟩,⟨Z3082,Z6832,Z3082,Z3082⟩⟩,⟨⟨(R Z400 u88 88),Z4740,Z7634,(R Z400 u88 88)⟩,⟨Z1362,(R (R Z5659 u48 48) u112 112),Z1362,Z1362⟩,⟨Z2326,Z6406,Z2326,Z2326⟩,⟨(R u63 Z3247 63),Z6989,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u108 Z600 108),(R (R (R Z4933 u48 48) u84 84) u112 112),(R Z7815 u118 118),(R u108 Z600 108)⟩,⟨(R u86 Z1534 86),(R (R Z5864 u48 48) u112 112),(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u49 Z2598 49),Z6590,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3464,Z7115,Z3464,Z3464⟩⟩,⟨⟨(R u79 Z750 79),Z5141,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1871,Z6050,Z1871,Z1871⟩,⟨Z2871,Z6725,Z2871,Z2871⟩,⟨Z3683,Z7376,Z3683,Z3683⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3701,Z7387,(R u1 Z4 1)⟩,⟨(R u79 Z755 79),Z5147,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R Z1897 u33 33),Z6058,(R Z1897 u33 33),(R Z1897 u33 33)⟩,⟨Z2882,Z6732,Z2882,Z2882⟩⟩,⟨⟨(R u1 Z206 1),(R Z4012 u100 100),(R Z7531 u88 88),(R u1 Z206 1)⟩,⟨Z1141,(R (R (R Z5308 u48 48) u84 84) u112 112),Z1141,Z1141⟩,⟨(R Z2109 u33 33),Z6260,(R Z2109 u33 33),(R Z2109 u33 33)⟩,⟨(R Z3096 u44 44),Z6838,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨Z406,Z4753,(R Z7641 u118 118),Z406⟩,⟨Z1375,(R Z5671 u100 100),Z1375,Z1375⟩,⟨Z2331,Z6419,Z2331,Z2331⟩,⟨(R u127 Z3252 127),(R Z7007 u118 118),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u108 Z607 108),Z4959,(R Z7830 u118 118),(R u108 Z607 108)⟩,⟨(R u86 Z1540 86),(R (R Z5871 u48 48) u112 112),(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨(R u113 Z2621 113),Z6599,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3501,Z7121,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3773,(R Z7421 u118 118),(R u1 Z40 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R Z5212 u84 84) u100 100),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u38 (R u34 Z1937 34) 38),Z6092,(R u38 (R u34 Z1937 34) 38),(R u38 (R u34 Z1937 34) 38)⟩,⟨(R u49 Z2932 49),Z6776,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u38 Z262 38),Z4160,(R Z7553 u88 88),(R u38 Z262 38)⟩,⟨Z1199,Z5461,Z1199,Z1199⟩,⟨Z2136,Z6306,Z2136,Z2136⟩,⟨Z3124,Z6880,Z3124,Z3124⟩⟩,⟨⟨Z460,Z4802,Z7682,Z460⟩,⟨Z1412,(R Z5715 u100 100),Z1412,Z1412⟩,⟨Z2358,Z6450,Z2358,Z2358⟩,⟨(R u63 Z3271 63),(R Z7054 u88 88),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z5008 u48 48) u112 112),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1617,Z5958,Z1617,Z1617⟩,⟨Z2668,Z6627,Z2668,Z2668⟩,⟨Z3547,(R Z7156 u118 118),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3830,Z7473,(R u65 Z128 65)⟩,⟨(R Z969 u81 81),(R Z5246 u84 84),(R Z969 u81 81),(R Z969 u81 81)⟩,⟨Z2022,Z6122,Z2022,Z2022⟩,⟨(R Z2989 u26 26),(R Z6797 u88 88),(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u79 Z334 79),(R (R Z4356 u48 48) u112 112),(R Z7586 u118 118),(R u79 Z334 79)⟩,⟨(R u90 Z1264 90),Z5587,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R u108 Z2175 108),(R Z6350 u88 88),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨Z3184,Z6931,Z3184,Z3184⟩⟩,⟨⟨(R u90 Z504 90),Z4857,Z7715,(R u90 Z504 90)⟩,⟨Z1453,Z5752,Z1453,Z1453⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6487 u118 118),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3327,Z7081,Z3327,Z3327⟩⟩,⟨⟨Z708,(R (R Z5051 u48 48) u112 112),Z708,Z708⟩,⟨(R u34 (R Z1736 u33 33) 34),Z5995,(R u34 (R Z1736 u33 33) 34),(R u34 (R Z1736 u33 33) 34)⟩,⟨(R u113 Z2743 113),Z6671,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3613,(R Z7308 u88 88),Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z161,Z3868,(R Z7503 u88 88),Z161⟩,⟨(R Z1046 u22 22),(R (R Z5271 u84 84) u100 100),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2066,Z6155,Z2066,Z2066⟩,⟨(R u127 Z3045 127),Z6818,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z376,(R (R Z4636 u48 48) u112 112),(R Z7616 u118 118),Z376⟩,⟨(R u90 (R u82 Z1328 82) 90),(R (R Z5634 u48 48) u112 112),(R u90 (R u82 Z1328 82) 90),(R u90 (R u82 Z1328 82) 90)⟩,⟨(R u108 Z2278 108),(R Z6390 u88 88),(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨Z3226,Z6971,Z3226,Z3226⟩⟩,⟨⟨Z565,(R (R Z4917 u48 48) u112 112),Z7779,Z565⟩,⟨Z1510,(R (R Z5834 u48 48) u112 112),Z1510,Z1510⟩,⟨(R (R u113 (R Z2540 u81 81) 113) u114 114),(R Z6526 u118 118),(R (R u113 (R Z2540 u81 81) 113) u114 114),(R (R u113 (R Z2540 u81 81) 113) u114 114)⟩,⟨Z3418,Z7101,Z3418,Z3418⟩⟩,⟨⟨(R u15 Z735 15),Z5099,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1817,Z6028,Z1817,Z1817⟩,⟨(R u127 Z2837 127),(R Z6711 u118 118),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3645,Z7340,Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3716,(R Z7395 u118 118),(R u1 Z12 1)⟩,⟨(R u15 Z760 15),(R (R Z5174 u48 48) u112 112),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1919 u102 102),Z6070,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2891,Z6737,Z2891,Z2891⟩⟩,⟨⟨(R u65 Z225 65),Z4052,(R (R Z7537 u88 88) u118 118),(R u65 Z225 65)⟩,⟨Z1168,(R Z5312 u84 84),Z1168,Z1168⟩,⟨Z2115,Z6272,Z2115,Z2115⟩,⟨(R u108 Z3105 108),Z6855,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u1 Z426 1),Z4765,Z7656,(R u1 Z426 1)⟩,⟨Z1389,Z5691,Z1389,Z1389⟩,⟨Z2341,Z6426,Z2341,Z2341⟩,⟨(R u127 Z3256 127),Z7013,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z612,(R Z4981 u100 100),Z7841,Z612⟩,⟨(R u90 (R u86 Z1544 86) 90),Z5890,(R u90 (R u86 Z1544 86) 90),(R u90 (R u86 Z1544 86) 90)⟩,⟨(R u113 Z2632 113),Z6607,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3510,Z7127,Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3797,Z7436,(R u1 Z89 1)⟩,⟨Z922,(R Z5220 u84 84),Z922,Z922⟩,⟨Z1977,Z6098,Z1977,Z1977⟩,⟨(R u113 Z2947 113),Z6782,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u86 Z281 86),(R Z4196 u84 84),(R Z7561 u88 88),(R u86 Z281 86)⟩,⟨(R Z1204 u22 22),(R (R Z5484 u48 48) u112 112),(R Z1204 u22 22),(R Z1204 u22 22)⟩,⟨(R u34 Z2145 34),Z6319,(R u34 Z2145 34),(R u34 Z2145 34)⟩,⟨(R u127 Z3151 127),Z6886,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R Z482 u26 26),Z4810,Z7686,(R Z482 u26 26)⟩,⟨(R Z1418 u26 26),(R (R Z5734 u48 48) u112 112),(R Z1418 u26 26),(R Z1418 u26 26)⟩,⟨(R u38 Z2368 38),Z6462,(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨(R u127 Z3294 127),(R Z7066 u118 118),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨Z671,(R Z5014 u100 100),Z671,Z671⟩,⟨Z1631,Z5967,Z1631,Z1631⟩,⟨(R (R Z2694 u100 100) u114 114),Z6639,(R (R Z2694 u100 100) u114 114),(R (R Z2694 u100 100) u114 114)⟩,⟨Z3560,(R Z7161 u118 118),Z3560,Z3560⟩⟩⟩,⟨⟨⟨Z141,Z3845,(R Z7488 u118 118),Z141⟩,⟨Z978,(R (R (R Z5254 u48 48) u84 84) u112 112),Z978,Z978⟩,⟨Z2028,Z6134,Z2028,Z2028⟩,⟨Z2997,(R Z6803 u88 88),Z2997,Z2997⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z4456 u48 48) u112 112),Z7599,(R u79 Z343 79)⟩,⟨(R u90 Z1271 90),(R Z5598 u100 100),(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨(R Z2212 u44 44),(R Z6367 u88 88),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3195,(R Z6950 u88 88),Z3195,Z3195⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z4879 u48 48) u112 112),(R Z7721 u118 118),(R u15 Z519 15)⟩,⟨Z1471,(R Z5771 u100 100),Z1471,Z1471⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6498,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3355,(R Z7086 u88 88),Z3355,Z3355⟩⟩,⟨⟨Z717,(R Z5058 u84 84),Z717,Z717⟩,⟨(R Z1786 u33 33),Z6003,(R Z1786 u33 33),(R Z1786 u33 33)⟩,⟨(R u38 Z2761 38),(R Z6694 u118 118),(R u38 Z2761 38),(R u38 Z2761 38)⟩,⟨Z3617,(R Z7314 u88 88),Z3617,Z3617⟩⟩⟩,⟨⟨⟨Z165,Z3878,(R Z7508 u88 88),Z165⟩,⟨(R u86 Z1053 86),(R (R Z5276 u84 84) u100 100),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨(R (R Z2080 u102 102) u112 112),(R Z6163 u118 118),(R (R Z2080 u102 102) u112 112),(R (R Z2080 u102 102) u112 112)⟩,⟨(R u127 Z3056 127),Z6823,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z380,(R (R Z4680 u48 48) u112 112),Z7622,Z380⟩,⟨(R u90 (R u82 Z1332 82) 90),(R (R Z5647 u48 48) u112 112),(R u90 (R u82 Z1332 82) 90),(R u90 (R u82 Z1332 82) 90)⟩,⟨(R (R u108 Z2291 108) u112 112),(R (R Z6396 u88 88) u118 118),(R (R u108 Z2291 108) u112 112),(R (R u108 Z2291 108) u112 112)⟩,⟨(R u63 Z3233 63),Z6978,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z579,(R Z4925 u84 84),(R Z7796 u118 118),Z579⟩,⟨(R (R Z1526 u22 22) u26 26),(R (R Z5849 u48 48) u112 112),(R (R Z1526 u22 22) u26 26),(R (R Z1526 u22 22) u26 26)⟩,⟨(R u49 Z2546 49),Z6532,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3437,Z7106,Z3437,Z3437⟩⟩,⟨⟨(R u79 Z743 79),Z5125,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1824,Z6038,Z1824,Z1824⟩,⟨(R u127 Z2847 127),Z6716,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3652,Z7350,Z3652,Z3652⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3737,(R Z7403 u88 88),(R u65 Z27 65)⟩,⟨(R u15 Z766 15),(R (R Z5187 u48 48) u112 112),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u38 (R u34 Z1925 34) 38),Z6078,(R u38 (R u34 Z1925 34) 38),(R u38 (R u34 Z1925 34) 38)⟩,⟨(R (R Z2908 u88 88) u118 118),Z6747,(R (R Z2908 u88 88) u118 118),(R (R Z2908 u88 88) u118 118)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4084 u100 100),(R Z7543 u88 88),(R u65 Z233 65)⟩,⟨(R Z1180 u88 88),Z5443,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2122,(R Z6287 u118 118),Z2122,Z2122⟩,⟨(R u108 Z3109 108),Z6862,(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4773 u84 84),Z7660,(R u65 Z441 65)⟩,⟨Z1394,(R (R Z5702 u48 48) u112 112),Z1394,Z1394⟩,⟨Z2345,Z6438,Z2345,Z2345⟩,⟨(R u127 Z3260 127),Z7019,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z630 15),Z4988,(R Z7851 u118 118),(R u15 Z630 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5911,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2636 113),Z6617,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3521,Z7144,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3813,Z7458,(R u1 Z100 1)⟩,⟨Z960,(R (R Z5237 u84 84) u100 100),Z960,Z960⟩,⟨Z2004,Z6108,Z2004,Z2004⟩,⟨(R u113 Z2956 113),Z6787,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u15 Z302 15),(R Z4224 u84 84),(R Z7565 u88 88),(R u15 Z302 15)⟩,⟨Z1235,Z5492,Z1235,Z1235⟩,⟨Z2155,Z6336,Z2155,Z2155⟩,⟨(R u127 Z3162 127),Z6890,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z486,Z4835,Z7702,Z486⟩,⟨Z1430,(R (R Z5739 u48 48) u112 112),Z1430,Z1430⟩,⟨Z2393,Z6468,Z2393,Z2393⟩,⟨(R Z3316 u112 112),Z7071,(R Z3316 u112 112),(R Z3316 u112 112)⟩⟩,⟨⟨Z689,(R Z5019 u100 100),Z689,Z689⟩,⟨(R Z1656 u88 88),(R Z5974 u88 88),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R (R (R Z2699 u84 84) u100 100) u114 114),Z6652,(R (R (R Z2699 u84 84) u100 100) u114 114),(R (R (R Z2699 u84 84) u100 100) u114 114)⟩,⟨Z3578,Z7169,Z3578,Z3578⟩⟩⟩,⟨⟨⟨Z149,Z3854,(R Z7493 u88 88),Z149⟩,⟨Z988,(R Z5260 u84 84),Z988,Z988⟩,⟨(R u38 Z2033 38),Z6139,(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨(R u90 Z3007 90),Z6809,(R u90 Z3007 90),(R u90 Z3007 90)⟩⟩,⟨⟨Z353,(R (R Z4500 u48 48) u112 112),Z7604,Z353⟩,⟨(R u90 Z1317 90),(R (R Z5604 u48 48) u112 112),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R u108 Z2219 108),(R Z6374 u88 88),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3201,(R Z6956 u88 88),Z3201,Z3201⟩⟩,⟨⟨(R u79 Z544 79),(R (R Z4894 u48 48) u112 112),Z7729,(R u79 Z544 79)⟩,⟨Z1493,(R (R (R Z5783 u48 48) u100 100) u112 112),Z1493,Z1493⟩,⟨(R u49 Z2518 49),Z6507,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3392,(R Z7091 u88 88),Z3392,Z3392⟩⟩,⟨⟨Z722,(R (R Z5063 u84 84) u100 100),Z722,Z722⟩,⟨(R Z1791 u33 33),Z6018,(R Z1791 u33 33),(R Z1791 u33 33)⟩,⟨(R u63 Z2814 63),Z6699,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3632,Z7321,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u84 84),Z3882,(R Z7513 u88 88),(R (R Z188 u66 66) u84 84)⟩,⟨(R u86 (R u82 Z1107 82) 86),(R (R (R Z5294 u48 48) u84 84) u112 112),(R u86 (R u82 Z1107 82) 86),(R u86 (R u82 Z1107 82) 86)⟩,⟨Z2086,Z6234,Z2086,Z2086⟩,⟨(R u127 Z3063 127),Z6828,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z392,(R (R Z4720 u48 48) u112 112),(R Z7630 u118 118),Z392⟩,⟨Z1343,Z5652,Z1343,Z1343⟩,⟨Z2300,Z6402,Z2300,Z2300⟩,⟨(R u63 Z3239 63),Z6983,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R Z590 u44 44),(R Z4930 u84 84),Z7805,(R Z590 u44 44)⟩,⟨(R u90 (R u86 Z1531 86) 90),(R (R Z5858 u48 48) u112 112),(R u90 (R u86 Z1531 86) 90),(R u90 (R u86 Z1531 86) 90)⟩,⟨(R u49 Z2595 49),Z6579,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3458,Z7111,Z3458,Z3458⟩⟩,⟨⟨(R u79 Z747 79),Z5135,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u34 Z1834 34),Z6044,(R u34 Z1834 34),(R u34 Z1834 34)⟩,⟨Z2855,Z6722,Z2855,Z2855⟩,⟨Z3660,Z7369,Z3660,Z3660⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),Z3763,(R Z7410 u88 88),(R (R (R u65 Z34 65) u66 66) u81 81)⟩,⟨(R u79 Z789 79),Z5192,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R u38 Z1932 38),Z6087,(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨Z2912,Z6768,Z2912,Z2912⟩⟩,⟨⟨Z244,Z4112,(R Z7548 u88 88),Z244⟩,⟨Z1189,Z5453,Z1189,Z1189⟩,⟨Z2131,Z6292,Z2131,Z2131⟩,⟨Z3115,(R Z6872 u118 118),Z3115,Z3115⟩⟩,⟨⟨(R u65 Z450 65),(R Z4781 u84 84),Z7669,(R u65 Z450 65)⟩,⟨Z1402,Z5707,Z1402,Z1402⟩,⟨Z2354,(R Z6443 u118 118),Z2354,Z2354⟩,⟨(R u63 Z3265 63),(R Z7032 u118 118),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4992 u100 100),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5947 u118 118),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2664,(R Z6622 u118 118),Z2664,Z2664⟩,⟨Z3539,Z7151,Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3823,Z7465,(R u65 Z117 65)⟩,⟨(R (R Z964 u81 81) u84 84),(R Z5242 u84 84),(R (R Z964 u81 81) u84 84),(R (R Z964 u81 81) u84 84)⟩,⟨Z2010,(R Z6115 u88 88),Z2010,Z2010⟩,⟨Z2977,Z6792,Z2977,Z2977⟩⟩,⟨⟨(R u15 Z318 15),(R Z4244 u84 84),Z7581,(R u15 Z318 15)⟩,⟨(R Z1257 u26 26),(R (R Z5504 u48 48) u112 112),(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨(R u108 Z2166 108),(R Z6343 u118 118),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u127 Z3166 127),(R Z6899 u118 118),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u90 Z495 90),(R Z4849 u100 100),Z7708,(R u90 Z495 90)⟩,⟨Z1439,(R (R Z5748 u48 48) u112 112),Z1439,Z1439⟩,⟨(R (R Z2398 u102 102) u112 112),Z6479,(R (R Z2398 u102 102) u112 112),(R (R Z2398 u102 102) u112 112)⟩,⟨Z3320,Z7076,Z3320,Z3320⟩⟩,⟨⟨Z695,Z5040,Z695,Z695⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5982,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2707 49),Z6663,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3593,Z7299,Z3593,Z3593⟩⟩⟩,⟨⟨⟨Z155,Z3862,(R Z7498 u88 88),Z155⟩,⟨Z995,(R Z5265 u84 84),Z995,Z995⟩,⟨(R u38 Z2042 38),Z6146,(R u38 Z2042 38),(R u38 Z2042 38)⟩,⟨(R u63 Z3024 63),Z6814,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z369,(R (R (R Z4573 u48 48) u100 100) u112 112),Z7611,Z369⟩,⟨(R u90 (R u82 Z1323 82) 90),(R (R (R Z5613 u48 48) u100 100) u112 112),(R u90 (R u82 Z1323 82) 90),(R u90 (R u82 Z1323 82) 90)⟩,⟨Z2230,(R Z6380 u88 88),Z2230,Z2230⟩,⟨Z3219,Z6962,Z3219,Z3219⟩⟩,⟨⟨(R u79 Z555 79),(R Z4904 u84 84),Z7769,(R u79 Z555 79)⟩,⟨Z1497,(R (R Z5824 u48 48) u112 112),Z1497,Z1497⟩,⟨(R u113 Z2532 113),Z6518,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3412,Z7096,Z3412,Z3412⟩⟩,⟨⟨(R u15 Z730 15),(R Z5072 u84 84),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z1812 u100 100),(R Z6024 u118 118),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u63 Z2823 63),(R Z6704 u118 118),(R u63 Z2823 63),(R u63 Z2823 63)⟩,⟨Z3639,Z7334,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R (R (R Z193 u66 66) u84 84) u100 100),Z3976,(R Z7518 u88 88),(R (R (R Z193 u66 66) u84 84) u100 100)⟩,⟨(R (R (R u86 Z1126 86) u88 88) u118 118),(R (R (R Z5299 u48 48) u84 84) u112 112),(R (R (R u86 Z1126 86) u88 88) u118 118),(R (R (R u86 Z1126 86) u88 88) u118 118)⟩,⟨(R Z2104 u33 33),Z6246,(R Z2104 u33 33),(R Z2104 u33 33)⟩,⟨Z3086,Z6833,Z3086,Z3086⟩⟩,⟨⟨(R Z402 u88 88),(R (R Z4747 u48 48) u112 112),Z7635,(R Z402 u88 88)⟩,⟨Z1364,Z5660,Z1364,Z1364⟩,⟨Z2327,Z6407,Z2327,Z2327⟩,⟨(R u127 Z3248 127),(R Z6990 u118 118),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u108 Z601 108),(R Z4934 u84 84),Z7816,(R u108 Z601 108)⟩,⟨Z1536,(R (R Z5865 u48 48) u112 112),Z1536,Z1536⟩,⟨(R u49 Z2606 49),Z6591,(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3465,(R Z7116 u118 118),Z3465,Z3465⟩⟩,⟨⟨(R u79 Z751 79),Z5143,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u38 Z1873 38),Z6051,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨Z2872,Z6727,Z2872,Z2872⟩,⟨Z3686,Z7380,Z3686,Z3686⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3703,Z7392,(R u1 Z5 1)⟩,⟨(R u79 Z757 79),(R (R (R Z5153 u48 48) u100 100) u112 112),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1911,Z6059,Z1911,Z1911⟩,⟨Z2883,(R Z6734 u88 88),Z2883,Z2883⟩⟩,⟨⟨(R u1 Z211 1),Z4020,(R Z7532 u88 88),(R u1 Z211 1)⟩,⟨Z1148,(R (R (R Z5309 u48 48) u84 84) u112 112),Z1148,Z1148⟩,⟨Z2110,Z6263,Z2110,Z2110⟩,⟨(R Z3097 u44 44),Z6849,(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u1 Z411 1),Z4756,Z7642,(R u1 Z411 1)⟩,⟨Z1376,(R (R Z5683 u48 48) u112 112),Z1376,Z1376⟩,⟨Z2338,Z6420,Z2338,Z2338⟩,⟨(R u127 Z3253 127),Z7008,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u108 Z609 108),Z4963,Z7831,(R u108 Z609 108)⟩,⟨(R u86 Z1541 86),Z5875,(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨(R u113 Z2622 113),Z6600,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3503,Z7124,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),Z3774,Z7422,(R u34 (R u1 Z42 1) 34)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z5215 u84 84),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u38 (R u34 Z1941 34) 38),(R Z6094 u118 118),(R u38 (R u34 Z1941 34) 38),(R u38 (R u34 Z1941 34) 38)⟩,⟨(R u113 Z2940 113),(R Z6777 u118 118),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R Z268 u22 22),(R (R Z4176 u48 48) u112 112),(R Z7554 u88 88),(R Z268 u22 22)⟩,⟨Z1200,Z5463,Z1200,Z1200⟩,⟨(R u34 Z2141 34),Z6307,(R u34 Z2141 34),(R u34 Z2141 34)⟩,⟨(R u63 Z3127 63),(R Z6881 u118 118),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z472,(R Z4803 u100 100),(R Z7683 u118 118),Z472⟩,⟨Z1413,(R Z5716 u100 100),Z1413,Z1413⟩,⟨(R u38 Z2365 38),Z6458,(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨(R u63 Z3273 63),Z7056,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z659 79),Z5009,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1628,Z5959,Z1628,Z1628⟩,⟨Z2670,Z6628,Z2670,Z2670⟩,⟨Z3553,Z7157,Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3831,(R Z7484 u118 118),(R u65 Z129 65)⟩,⟨Z975,(R Z5247 u84 84),Z975,Z975⟩,⟨Z2024,Z6123,Z2024,Z2024⟩,⟨(R Z2990 u26 26),(R Z6798 u88 88),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u79 Z335 79),Z4360,Z7587,(R u79 Z335 79)⟩,⟨(R u90 Z1265 90),(R (R Z5594 u48 48) u112 112),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R u108 Z2178 108),(R Z6354 u88 88),(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨Z3188,Z6945,Z3188,Z3188⟩⟩,⟨⟨(R Z507 u66 66),Z4858,(R Z7716 u118 118),(R Z507 u66 66)⟩,⟨Z1454,(R (R (R Z5764 u48 48) u100 100) u112 112),Z1454,Z1454⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6490,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3328,(R Z7082 u88 88),Z3328,Z3328⟩⟩,⟨⟨Z710,(R (R Z5052 u48 48) u112 112),Z710,Z710⟩,⟨Z1765,Z5996,Z1765,Z1765⟩,⟨(R u113 Z2744 113),Z6672,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3614,(R Z7309 u88 88),Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z162,Z3873,(R Z7504 u88 88),Z162⟩,⟨(R Z1048 u22 22),(R (R (R (R Z5273 u48 48) u84 84) u100 100) u112 112),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R (R (R Z2077 u100 100) u102 102) u112 112),Z6156,(R (R (R Z2077 u100 100) u102 102) u112 112),(R (R (R Z2077 u100 100) u102 102) u112 112)⟩,⟨(R u127 Z3049 127),Z6820,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z377,Z4640,Z7617,Z377⟩,⟨(R u90 (R u82 Z1329 82) 90),Z5636,(R u90 (R u82 Z1329 82) 90),(R u90 (R u82 Z1329 82) 90)⟩,⟨(R u108 Z2284 108),(R Z6391 u88 88),(R u108 Z2284 108),(R u108 Z2284 108)⟩,⟨(R Z3227 u118 118),Z6973,(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨Z567,Z4920,(R Z7780 u118 118),Z567⟩,⟨Z1516,(R (R Z5839 u48 48) u112 112),Z1516,Z1516⟩,⟨(R u49 Z2542 49),(R Z6527 u118 118),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3420,Z7103,Z3420,Z3420⟩⟩,⟨⟨(R u15 Z737 15),Z5101,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u34 Z1819 34),Z6030,(R u34 Z1819 34),(R u34 Z1819 34)⟩,⟨(R u127 Z2840 127),(R Z6712 u118 118),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3647,(R Z7341 u118 118),Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),Z3719,Z7396,(R (R u1 Z18 1) u33 33)⟩,⟨(R u15 Z761 15),Z5177,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z1920 u102 102),Z6071,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2902,Z6742,Z2902,Z2902⟩⟩,⟨⟨(R u65 Z226 65),(R Z4056 u84 84),(R Z7538 u88 88),(R u65 Z226 65)⟩,⟨(R Z1176 u88 88),Z5432,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2116,Z6279,Z2116,Z2116⟩,⟨Z3106,Z6856,Z3106,Z3106⟩⟩,⟨⟨(R u65 Z434 65),(R Z4769 u84 84),Z7657,(R u65 Z434 65)⟩,⟨Z1390,Z5692,Z1390,Z1390⟩,⟨Z2342,Z6428,Z2342,Z2342⟩,⟨(R u127 Z3257 127),(R Z7014 u118 118),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z618,Z4984,(R Z7842 u118 118),Z618⟩,⟨(R u90 Z1545 90),Z5895,(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u113 Z2633 113),Z6608,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3515,Z7137,Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3799,Z7440,(R u1 Z90 1)⟩,⟨Z935,(R Z5221 u84 84),Z935,Z935⟩,⟨Z1984,Z6099,Z1984,Z1984⟩,⟨(R u113 Z2952 113),Z6784,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u86 Z287 86),(R Z4204 u84 84),(R (R Z7562 u88 88) u118 118),(R u86 Z287 86)⟩,⟨(R Z1205 u22 22),Z5485,(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨Z2146,Z6323,Z2146,Z2146⟩,⟨(R u127 Z3152 127),(R Z6887 u88 88),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R Z483 u26 26),Z4811,(R Z7687 u118 118),(R Z483 u26 26)⟩,⟨(R u90 Z1421 90),Z5735,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2380,Z6463,Z2380,Z2380⟩,⟨(R u127 Z3295 127),Z7067,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z677,(R Z5016 u100 100),Z677,Z677⟩,⟨(R Z1653 u88 88),Z5968,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R (R Z2695 u84 84) u114 114),Z6643,(R (R Z2695 u84 84) u114 114),(R (R Z2695 u84 84) u114 114)⟩,⟨Z3561,Z7162,Z3561,Z3561⟩⟩⟩,⟨⟨⟨Z146,Z3847,(R Z7489 u88 88),Z146⟩,⟨Z979,(R Z5255 u84 84),Z979,Z979⟩,⟨Z2029,Z6135,Z2029,Z2029⟩,⟨(R u90 Z2998 90),(R (R Z6804 u88 88) u118 118),(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R u79 Z344 79),Z4460,Z7601,(R u79 Z344 79)⟩,⟨Z1277,Z5600,Z1277,Z1277⟩,⟨(R Z2214 u44 44),(R Z6371 u88 88),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3196,(R Z6951 u88 88),Z3196,Z3196⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4885 u48 48) u112 112),Z7722,(R u15 Z531 15)⟩,⟨Z1490,(R Z5772 u100 100),Z1490,Z1490⟩,⟨(R u49 Z2509 49),Z6499,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3357,(R Z7087 u88 88),Z3357,Z3357⟩⟩,⟨⟨Z718,(R Z5060 u84 84),Z718,Z718⟩,⟨(R Z1787 u33 33),Z6004,(R Z1787 u33 33),(R Z1787 u33 33)⟩,⟨(R u38 Z2767 38),(R Z6695 u118 118),(R u38 Z2767 38),(R u38 Z2767 38)⟩,⟨Z3618,(R Z7317 u88 88),Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z166,Z3879,(R Z7509 u88 88),Z166⟩,⟨(R u86 Z1057 86),(R (R (R Z5288 u48 48) u84 84) u112 112),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R (R Z2081 u100 100) u112 112),(R Z6164 u118 118),(R (R Z2081 u100 100) u112 112),(R (R Z2081 u100 100) u112 112)⟩,⟨(R u127 Z3057 127),Z6825,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z383,(R (R Z4696 u48 48) u112 112),Z7627,Z383⟩,⟨(R u90 (R u82 Z1334 82) 90),(R (R Z5648 u48 48) u112 112),(R u90 (R u82 Z1334 82) 90),(R u90 (R u82 Z1334 82) 90)⟩,⟨(R (R u108 (R Z2293 u100 100) 108) u112 112),(R Z6398 u88 88),(R (R u108 (R Z2293 u100 100) 108) u112 112),(R (R u108 (R Z2293 u100 100) 108) u112 112)⟩,⟨(R u63 Z3234 63),Z6979,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z582,(R Z4926 u84 84),Z7799,Z582⟩,⟨(R u86 Z1528 86),Z5850,(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨(R u49 (R u34 Z2547 34) 49),Z6571,(R u49 (R u34 Z2547 34) 49),(R u49 (R u34 Z2547 34) 49)⟩,⟨Z3439,Z7107,Z3439,Z3439⟩⟩,⟨⟨(R u79 Z744 79),(R Z5128 u100 100),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1828,Z6039,Z1828,Z1828⟩,⟨(R u127 Z2849 127),Z6718,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3654,Z7352,Z3654,Z3654⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3739,(R Z7404 u88 88),(R u65 Z28 65)⟩,⟨(R u79 Z785 79),(R (R Z5188 u48 48) u112 112),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u38 (R u34 Z1929 34) 38),Z6079,(R u38 (R u34 Z1929 34) 38),(R u38 (R u34 Z1929 34) 38)⟩,⟨(R (R Z2909 u88 88) u118 118),(R Z6765 u88 88),(R (R Z2909 u88 88) u118 118),(R (R Z2909 u88 88) u118 118)⟩⟩,⟨⟨(R u65 Z237 65),Z4092,(R (R Z7544 u88 88) u118 118),(R u65 Z237 65)⟩,⟨Z1181,(R Z5444 u100 100),Z1181,Z1181⟩,⟨Z2125,(R Z6288 u118 118),Z2125,Z2125⟩,⟨(R u108 Z3111 108),Z6866,(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4774 u84 84) u100 100),Z7663,(R u65 Z446 65)⟩,⟨Z1399,(R (R Z5703 u48 48) u112 112),Z1399,Z1399⟩,⟨Z2347,Z6439,Z2347,Z2347⟩,⟨(R u127 Z3261 127),(R Z7020 u118 118),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4989,(R Z7852 u118 118),(R u15 Z634 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5918,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2645,Z6618,Z2645,Z2645⟩,⟨Z3524,Z7146,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3814,(R Z7459 u118 118),(R u1 Z104 1)⟩,⟨Z961,(R Z5239 u84 84),Z961,Z961⟩,⟨Z2006,Z6110,Z2006,Z2006⟩,⟨(R u113 Z2958 113),Z6789,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4228 u84 84),(R (R Z7566 u88 88) u118 118),(R u15 Z308 15)⟩,⟨Z1247,(R (R Z5499 u48 48) u112 112),Z1247,Z1247⟩,⟨(R u34 Z2156 34),Z6338,(R u34 Z2156 34),(R u34 Z2156 34)⟩,⟨(R u127 Z3163 127),Z6893,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u90 Z488 90),Z4836,(R Z7703 u118 118),(R u90 Z488 90)⟩,⟨(R u90 Z1432 90),(R (R Z5743 u48 48) u112 112),(R u90 Z1432 90),(R u90 Z1432 90)⟩,⟨(R (R Z2395 u102 102) u112 112),Z6470,(R (R Z2395 u102 102) u112 112),(R (R Z2395 u102 102) u112 112)⟩,⟨Z3317,Z7073,Z3317,Z3317⟩⟩,⟨⟨Z690,(R Z5020 u100 100),Z690,Z690⟩,⟨(R Z1657 u88 88),(R Z5975 u88 88),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨Z2700,Z6658,Z2700,Z2700⟩,⟨Z3585,(R Z7170 u118 118),Z3585,Z3585⟩⟩⟩,⟨⟨⟨Z150,Z3858,(R Z7494 u88 88),Z150⟩,⟨Z989,(R Z5261 u84 84),Z989,Z989⟩,⟨(R u38 Z2034 38),Z6140,(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨(R u90 Z3010 90),Z6810,(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨Z359,(R (R Z4540 u48 48) u112 112),Z7608,Z359⟩,⟨(R u90 Z1318 90),Z5606,(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨(R u108 Z2223 108),(R Z6375 u88 88),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3209,(R (R Z6957 u88 88) u118 118),Z3209,Z3209⟩⟩,⟨⟨(R u79 Z545 79),(R (R Z4898 u48 48) u112 112),(R Z7730 u118 118),(R u79 Z545 79)⟩,⟨Z1494,(R (R (R Z5784 u48 48) u100 100) u112 112),Z1494,Z1494⟩,⟨(R u49 (R Z2524 u33 33) 49),Z6510,(R u49 (R Z2524 u33 33) 49),(R u49 (R Z2524 u33 33) 49)⟩,⟨Z3395,(R Z7092 u88 88),Z3395,Z3395⟩⟩,⟨⟨Z723,(R (R (R Z5069 u48 48) u84 84) u112 112),Z723,Z723⟩,⟨Z1808,Z6019,Z1808,Z1808⟩,⟨(R u63 Z2815 63),Z6700,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3633,Z7323,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u100 100),Z3883,(R Z7514 u88 88),(R (R Z189 u66 66) u100 100)⟩,⟨(R u86 (R u82 Z1108 82) 86),(R Z5295 u84 84),(R u86 (R u82 Z1108 82) 86),(R u86 (R u82 Z1108 82) 86)⟩,⟨Z2095,(R Z6238 u88 88),Z2095,Z2095⟩,⟨Z3068,Z6830,Z3068,Z3068⟩⟩,⟨⟨Z394,(R Z4734 u84 84),Z7631,Z394⟩,⟨Z1344,(R Z5653 u100 100),Z1344,Z1344⟩,⟨Z2318,Z6404,Z2318,Z2318⟩,⟨(R u63 Z3241 63),Z6984,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z593,(R Z4931 u84 84),Z7812,Z593⟩,⟨(R u90 Z1532 90),(R (R Z5859 u48 48) u112 112),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u49 Z2596 49),Z6580,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3460,Z7112,Z3460,Z3460⟩⟩,⟨⟨(R u79 Z748 79),Z5136,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1837,(R Z6046 u88 88),Z1837,Z1837⟩,⟨Z2859,Z6723,Z2859,Z2859⟩,⟨Z3665,Z7370,Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3765,Z7412,(R u1 Z36 1)⟩,⟨(R u79 Z790 79),(R Z5209 u84 84),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R u38 Z1934 38),Z6088,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u49 Z2914 49),Z6770,(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨Z247,(R Z4124 u84 84),(R Z7549 u88 88),Z247⟩,⟨Z1190,(R Z5454 u100 100),Z1190,Z1190⟩,⟨Z2133,(R Z6294 u88 88),Z2133,Z2133⟩,⟨(R u108 Z3116 108),Z6873,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4782 u84 84),Z7670,(R u65 Z452 65)⟩,⟨Z1403,(R Z5710 u100 100),Z1403,Z1403⟩,⟨Z2355,(R Z6444 u118 118),Z2355,Z2355⟩,⟨(R u63 Z3266 63),(R Z7034 u118 118),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z648 79),Z5001,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5954,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2665,(R Z6623 u118 118),Z2665,Z2665⟩,⟨Z3542,Z7152,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3826,(R Z7466 u118 118),(R u65 Z118 65)⟩,⟨(R (R Z965 u81 81) u84 84),(R (R (R Z5243 u48 48) u84 84) u112 112),(R (R Z965 u81 81) u84 84),(R (R Z965 u81 81) u84 84)⟩,⟨Z2015,Z6118,Z2015,Z2015⟩,⟨Z2986,(R Z6793 u88 88),Z2986,Z2986⟩⟩,⟨⟨(R u15 Z320 15),Z4320,Z7582,(R u15 Z320 15)⟩,⟨(R Z1259 u26 26),(R (R Z5505 u48 48) u112 112),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2168,(R Z6344 u118 118),Z2168,Z2168⟩,⟨Z3175,Z6900,Z3175,Z3175⟩⟩,⟨⟨(R u90 Z497 90),Z4852,Z7709,(R u90 Z497 90)⟩,⟨(R Z1445 u84 84),(R (R Z5749 u48 48) u112 112),(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨(R (R Z2400 u102 102) u112 112),Z6482,(R (R Z2400 u102 102) u112 112),(R (R Z2400 u102 102) u112 112)⟩,⟨Z3323,Z7078,Z3323,Z3323⟩⟩,⟨⟨Z702,(R (R Z5043 u48 48) u112 112),Z702,Z702⟩,⟨(R u38 (R u34 Z1723 34) 38),Z5984,(R u38 (R u34 Z1723 34) 38),(R u38 (R u34 Z1723 34) 38)⟩,⟨(R u49 Z2719 49),(R Z6667 u118 118),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3595,(R Z7305 u118 118),Z3595,Z3595⟩⟩⟩,⟨⟨⟨Z158,Z3863,(R (R Z7499 u88 88) u118 118),Z158⟩,⟨Z1023,(R Z5266 u84 84),Z1023,Z1023⟩,⟨(R u38 Z2043 38),Z6147,(R u38 Z2043 38),(R u38 Z2043 38)⟩,⟨(R u63 Z3025 63),Z6815,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z370,(R (R (R Z4576 u48 48) u100 100) u112 112),Z7612,Z370⟩,⟨(R u90 Z1324 90),(R Z5614 u100 100),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2241,(R Z6386 u88 88),Z2241,Z2241⟩,⟨Z3222,Z6968,Z3222,Z3222⟩⟩,⟨⟨(R u79 Z556 79),Z4909,Z7770,(R u79 Z556 79)⟩,⟨Z1500,(R (R Z5828 u48 48) u112 112),Z1500,Z1500⟩,⟨(R u113 Z2534 113),Z6519,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3413,Z7098,Z3413,Z3413⟩⟩,⟨⟨(R u15 Z731 15),Z5090,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1813 u100 100),Z6025,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u63 Z2826 63),Z6706,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3641,Z7335,Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z194,(R Z3984 u84 84),(R Z7519 u88 88),Z194⟩,⟨Z1129,(R Z5301 u84 84),Z1129,Z1129⟩,⟨(R Z2105 u33 33),Z6248,(R Z2105 u33 33),(R Z2105 u33 33)⟩,⟨(R Z3092 u44 44),Z6835,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R Z403 u88 88),Z4748,Z7636,(R Z403 u88 88)⟩,⟨Z1366,Z5661,Z1366,Z1366⟩,⟨Z2328,Z6414,Z2328,Z2328⟩,⟨(R u127 Z3249 127),Z6991,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z602,(R Z4935 u84 84),(R Z7817 u118 118),Z602⟩,⟨(R u90 (R u86 Z1537 86) 90),Z5867,(R u90 (R u86 Z1537 86) 90),(R u90 (R u86 Z1537 86) 90)⟩,⟨(R u49 Z2607 49),(R Z6595 u118 118),(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3467,Z7117,Z3467,Z3467⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z5144 u48 48) u112 112),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u38 Z1874 38),Z6052,(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨Z2875,Z6728,Z2875,Z2875⟩,⟨Z3688,(R Z7381 u118 118),Z3688,Z3688⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3704,(R Z7393 u118 118),(R u1 Z8 1)⟩,⟨Z758,(R Z5156 u100 100),Z758,Z758⟩,⟨Z1912,Z6067,Z1912,Z1912⟩,⟨Z2884,Z6735,Z2884,Z2884⟩⟩,⟨⟨(R u1 Z213 1),Z4028,(R Z7535 u88 88),(R u1 Z213 1)⟩,⟨Z1154,(R Z5310 u84 84),Z1154,Z1154⟩,⟨Z2112,Z6267,Z2112,Z2112⟩,⟨Z3099,Z6853,Z3099,Z3099⟩⟩,⟨⟨(R u1 Z414 1),Z4757,Z7652,(R u1 Z414 1)⟩,⟨Z1381,(R (R Z5689 u48 48) u112 112),Z1381,Z1381⟩,⟨Z2339,Z6423,Z2339,Z2339⟩,⟨(R u127 Z3254 127),Z7009,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u108 Z610 108),Z4979,(R Z7832 u118 118),(R u108 Z610 108)⟩,⟨Z1542,Z5879,Z1542,Z1542⟩,⟨(R u113 Z2623 113),Z6603,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3505,Z7125,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),Z3793,Z7426,(R u34 (R u1 Z44 1) 34)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R (R Z5218 u48 48) u84 84) u112 112),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u38 (R u34 Z1942 34) 38),(R Z6095 u118 118),(R u38 (R u34 Z1942 34) 38),(R u38 (R u34 Z1942 34) 38)⟩,⟨(R u113 Z2943 113),Z6778,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z275,Z4180,(R (R Z7555 u88 88) u118 118),Z275⟩,⟨Z1201,(R Z5466 u100 100),Z1201,Z1201⟩,⟨Z2143,Z6315,Z2143,Z2143⟩,⟨(R u63 Z3128 63),Z6882,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R Z480 u26 26),Z4806,Z7684,(R Z480 u26 26)⟩,⟨Z1414,(R (R Z5728 u48 48) u112 112),Z1414,Z1414⟩,⟨(R u38 Z2366 38),Z6459,(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨(R u127 Z3291 127),Z7057,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u79 Z660 79),Z5010,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1629,Z5960,Z1629,Z1629⟩,⟨Z2671,Z6631,Z2671,Z2671⟩,⟨Z3557,Z7159,Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3832,(R Z7486 u118 118),(R u65 Z130 65)⟩,⟨Z976,(R (R Z5248 u84 84) u100 100),Z976,Z976⟩,⟨Z2025,Z6124,Z2025,Z2025⟩,⟨(R Z2991 u26 26),(R Z6799 u88 88),(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4432 u100 100),Z7597,(R u79 Z340 79)⟩,⟨(R u90 Z1267 90),Z5596,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R Z2187 u98 98),(R Z6358 u88 88),(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨Z3190,(R Z6947 u88 88),Z3190,Z3190⟩⟩,⟨⟨Z512,(R (R (R Z4864 u48 48) u100 100) u112 112),Z7717,Z512⟩,⟨Z1464,(R Z5769 u100 100),Z1464,Z1464⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6491,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3351,(R Z7083 u88 88),Z3351,Z3351⟩⟩,⟨⟨Z712,(R (R Z5053 u48 48) u112 112),Z712,Z712⟩,⟨Z1770,Z5999,Z1770,Z1770⟩,⟨(R u113 Z2745 113),Z6690,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3615,(R Z7311 u88 88),Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z163,Z3874,(R Z7505 u88 88),Z163⟩,⟨(R u86 Z1051 86),(R (R Z5274 u84 84) u100 100),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨(R (R (R Z2078 u100 100) u102 102) u112 112),Z6159,(R (R (R Z2078 u100 100) u102 102) u112 112),(R (R (R Z2078 u100 100) u102 102) u112 112)⟩,⟨(R u127 Z3050 127),Z6821,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z378,Z4644,Z7620,Z378⟩,⟨(R u90 Z1330 90),(R (R Z5639 u48 48) u112 112),(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨(R (R u108 (R Z2289 u100 100) 108) u112 112),(R (R Z6394 u88 88) u118 118),(R (R u108 (R Z2289 u100 100) 108) u112 112),(R (R u108 (R Z2289 u100 100) 108) u112 112)⟩,⟨(R Z3228 u118 118),Z6974,(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩,⟨⟨Z573,(R Z4922 u84 84),(R Z7794 u118 118),Z573⟩,⟨(R (R Z1522 u22 22) u26 26),(R (R Z5843 u48 48) u112 112),(R (R Z1522 u22 22) u26 26),(R (R Z1522 u22 22) u26 26)⟩,⟨(R u49 Z2543 49),(R Z6528 u118 118),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3432,Z7104,Z3432,Z3432⟩⟩,⟨⟨(R u15 Z741 15),Z5116,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u34 Z1821 34),Z6031,(R u34 Z1821 34),(R u34 Z1821 34)⟩,⟨(R u127 Z2841 127),Z6713,(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3649,Z7344,Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3722,(R Z7397 u118 118),(R u65 Z24 65)⟩,⟨(R u15 Z763 15),(R (R Z5179 u48 48) u112 112),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z1922 u102 102),Z6072,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R Z2906 u118 118),Z6744,(R Z2906 u118 118),(R Z2906 u118 118)⟩⟩,⟨⟨(R u65 Z227 65),Z4064,(R Z7539 u88 88),(R u65 Z227 65)⟩,⟨(R Z1177 u88 88),Z5436,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2119,Z6283,Z2119,Z2119⟩,⟨(R u108 Z3107 108),Z6860,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4771 u84 84),(R Z7658 u118 118),(R u65 Z437 65)⟩,⟨Z1392,(R (R Z5694 u48 48) u112 112),Z1392,Z1392⟩,⟨Z2343,Z6434,Z2343,Z2343⟩,⟨(R u127 Z3258 127),Z7015,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 Z621 15),Z4986,(R Z7849 u118 118),(R u15 Z621 15)⟩,⟨(R u86 Z1546 86),Z5903,(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u113 Z2634 113),Z6615,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3517,Z7139,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3800,(R Z7442 u118 118),(R u1 Z91 1)⟩,⟨Z940,(R Z5235 u84 84),Z940,Z940⟩,⟨Z2001,Z6100,Z2001,Z2001⟩,⟨(R u113 Z2953 113),Z6785,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R (R Z295 u66 66) u102 102),(R Z4212 u84 84),(R Z7563 u88 88),(R (R Z295 u66 66) u102 102)⟩,⟨(R Z1206 u22 22),(R (R Z5490 u48 48) u112 112),(R Z1206 u22 22),(R Z1206 u22 22)⟩,⟨(R u34 Z2153 34),Z6326,(R u34 Z2153 34),(R u34 Z2153 34)⟩,⟨(R u127 Z3153 127),Z6888,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R Z484 u26 26),Z4812,Z7698,(R Z484 u26 26)⟩,⟨(R u90 Z1423 90),Z5736,(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨Z2381,Z6466,Z2381,Z2381⟩,⟨(R u127 Z3297 127),(R Z7068 u88 88),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨Z683,(R (R (R Z5017 u48 48) u100 100) u112 112),Z683,Z683⟩,⟨(R Z1654 u88 88),Z5970,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R (R (R Z2696 u84 84) u100 100) u114 114),(R Z6647 u118 118),(R (R (R Z2696 u84 84) u100 100) u114 114),(R (R (R Z2696 u84 84) u100 100) u114 114)⟩,⟨Z3572,Z7167,Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z147,Z3848,(R Z7490 u88 88),Z147⟩,⟨Z980,(R Z5257 u84 84),Z980,Z980⟩,⟨Z2030,Z6136,Z2030,Z2030⟩,⟨(R u90 Z3001 90),(R Z6805 u88 88),(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨(R u79 Z346 79),Z4464,Z7602,(R u79 Z346 79)⟩,⟨(R Z1287 u81 81),Z5601,(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨(R u108 Z2217 108),(R Z6372 u88 88),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3197,(R Z6952 u88 88),Z3197,Z3197⟩⟩,⟨⟨(R u79 Z539 79),Z4886,Z7727,(R u79 Z539 79)⟩,⟨Z1491,(R (R (R Z5775 u48 48) u100 100) u112 112),Z1491,Z1491⟩,⟨(R u49 Z2511 49),Z6500,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3359,(R Z7088 u88 88),Z3359,Z3359⟩⟩,⟨⟨Z720,(R Z5061 u84 84),Z720,Z720⟩,⟨(R Z1788 u33 33),Z6007,(R Z1788 u33 33),(R Z1788 u33 33)⟩,⟨(R Z2775 u22 22),(R Z6696 u118 118),(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3619,(R (R Z7318 u88 88) u118 118),Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z167,Z3880,(R (R Z7510 u88 88) u118 118),Z167⟩,⟨Z1065,(R Z5289 u84 84),Z1065,Z1065⟩,⟨(R (R (R Z2082 u100 100) u102 102) u112 112),Z6166,(R (R (R Z2082 u100 100) u102 102) u112 112),(R (R (R Z2082 u100 100) u102 102) u112 112)⟩,⟨(R u127 Z3061 127),Z6826,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z386,(R (R Z4712 u48 48) u112 112),(R Z7628 u118 118),Z386⟩,⟨(R u90 Z1337 90),(R (R Z5649 u48 48) u112 112),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R (R u108 (R Z2294 u100 100) 108) u112 112),(R Z6399 u88 88),(R (R u108 (R Z2294 u100 100) 108) u112 112),(R (R u108 (R Z2294 u100 100) 108) u112 112)⟩,⟨(R u63 Z3235 63),(R Z6980 u118 118),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R Z587 u44 44),(R (R Z4927 u84 84) u100 100),Z7800,(R Z587 u44 44)⟩,⟨Z1529,(R (R Z5853 u48 48) u112 112),Z1529,Z1529⟩,⟨(R u49 (R u34 Z2549 34) 49),Z6575,(R u49 (R u34 Z2549 34) 49),(R u49 (R u34 Z2549 34) 49)⟩,⟨Z3451,Z7109,Z3451,Z3451⟩⟩,⟨⟨(R u79 Z745 79),Z5131,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u34 Z1830 34),Z6040,(R u34 Z1830 34),(R u34 Z1830 34)⟩,⟨(R u127 Z2850 127),Z6719,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3656,Z7367,Z3656,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3741,(R Z7407 u88 88),(R u65 Z30 65)⟩,⟨(R u79 Z786 79),(R (R Z5189 u48 48) u112 112),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u38 (R u34 Z1930 34) 38),Z6080,(R u38 (R u34 Z1930 34) 38),(R u38 (R u34 Z1930 34) 38)⟩,⟨(R Z2910 u88 88),Z6766,(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨(R u65 Z238 65),Z4100,(R Z7545 u88 88),(R u65 Z238 65)⟩,⟨Z1187,(R (R Z5450 u48 48) u112 112),Z1187,Z1187⟩,⟨Z2128,Z6290,Z2128,Z2128⟩,⟨(R u108 Z3113 108),(R Z6867 u118 118),(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4777 u84 84),Z7664,(R u65 Z447 65)⟩,⟨Z1400,(R (R Z5704 u48 48) u112 112),Z1400,Z1400⟩,⟨Z2348,(R Z6441 u118 118),Z2348,Z2348⟩,⟨(R u127 Z3263 127),Z7021,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z645 79),Z4990,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5931,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2647,Z6619,Z2647,Z2647⟩,⟨Z3525,Z7149,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3816,Z7460,(R u65 Z115 65)⟩,⟨Z962,(R Z5240 u84 84),Z962,Z962⟩,⟨Z2007,Z6111,Z2007,Z2007⟩,⟨Z2961,Z6790,Z2961,Z2961⟩⟩,⟨⟨(R u15 Z309 15),(R Z4232 u84 84),Z7577,(R u15 Z309 15)⟩,⟨Z1248,Z5502,Z1248,Z1248⟩,⟨(R u108 Z2163 108),Z6339,(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨(R u127 Z3164 127),Z6895,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z489,Z4838,Z7704,Z489⟩,⟨(R u90 Z1433 90),Z5746,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R (R Z2396 u102 102) u112 112),Z6472,(R (R Z2396 u102 102) u112 112),(R (R Z2396 u102 102) u112 112)⟩,⟨Z3318,Z7074,Z3318,Z3318⟩⟩,⟨⟨Z691,(R (R Z5032 u48 48) u112 112),Z691,Z691⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5978,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2701 49),Z6659,(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3589,Z7171,Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z152,Z3860,(R Z7495 u88 88),Z152⟩,⟨Z990,(R Z5263 u84 84),Z990,Z990⟩,⟨Z2036,Z6143,Z2036,Z2036⟩,⟨(R Z3012 u114 114),Z6811,(R Z3012 u114 114),(R Z3012 u114 114)⟩⟩,⟨⟨Z365,Z4544,Z7609,Z365⟩,⟨(R u90 (R u82 Z1319 82) 90),Z5607,(R u90 (R u82 Z1319 82) 90),(R u90 (R u82 Z1319 82) 90)⟩,⟨(R u108 Z2224 108),(R Z6378 u88 88),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3213,(R Z6958 u88 88),Z3213,Z3213⟩⟩,⟨⟨(R u79 Z550 79),Z4901,Z7731,(R u79 Z550 79)⟩,⟨Z1495,(R (R (R Z5785 u48 48) u100 100) u112 112),Z1495,Z1495⟩,⟨(R u113 Z2530 113),Z6511,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3397,(R (R Z7093 u88 88) u118 118),Z3397,Z3397⟩⟩,⟨⟨(R u15 Z727 15),(R Z5070 u84 84),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1809,(R Z6022 u118 118),Z1809,Z1809⟩,⟨(R u63 Z2820 63),(R Z6702 u118 118),(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3635,Z7331,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u84 84) u100 100),Z3885,(R Z7515 u88 88),(R (R (R Z190 u66 66) u84 84) u100 100)⟩,⟨(R u86 Z1110 86),(R Z5296 u84 84),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z2096,Z6242,Z2096,Z2096⟩,⟨Z3071,Z6831,Z3071,Z3071⟩⟩,⟨⟨Z397,Z4736,(R Z7632 u118 118),Z397⟩,⟨Z1345,Z5656,Z1345,Z1345⟩,⟨Z2319,Z6405,Z2319,Z2319⟩,⟨(R u63 Z3242 63),Z6985,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u108 Z595 108),(R Z4932 u84 84),(R Z7813 u118 118),(R u108 Z595 108)⟩,⟨(R u90 Z1533 90),(R (R Z5863 u48 48) u112 112),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u49 Z2597 49),Z6587,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3463,Z7114,Z3463,Z3463⟩⟩,⟨⟨(R u79 Z749 79),(R Z5138 u100 100),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1843 u44 44),(R Z6048 u88 88),(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨Z2860,Z6724,Z2860,Z2860⟩,⟨Z3682,Z7374,Z3682,Z3682⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3767,Z7414,(R u1 Z37 1)⟩,⟨(R u79 Z792 79),(R Z5210 u84 84),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u38 (R u34 Z1935 34) 38),Z6090,(R u38 (R u34 Z1935 34) 38),(R u38 (R u34 Z1935 34) 38)⟩,⟨(R u49 Z2920 49),Z6772,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u38 Z251 38),Z4140,(R (R Z7550 u88 88) u118 118),(R u38 Z251 38)⟩,⟨Z1191,Z5457,Z1191,Z1191⟩,⟨Z2134,Z6298,Z2134,Z2134⟩,⟨(R u108 Z3117 108),Z6878,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨Z455,(R Z4783 u84 84),(R Z7671 u118 118),Z455⟩,⟨Z1404,(R (R (R Z5713 u48 48) u100 100) u112 112),Z1404,Z1404⟩,⟨(R u38 Z2356 38),Z6446,(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨(R u63 Z3268 63),Z7035,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z656 79),(R Z5002 u100 100),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5955,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2666,(R Z6624 u118 118),Z2666,Z2666⟩,⟨Z3545,Z7154,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3828,Z7467,(R u65 Z126 65)⟩,⟨(R (R Z966 u81 81) u84 84),(R Z5244 u84 84),(R (R Z966 u81 81) u84 84),(R (R Z966 u81 81) u84 84)⟩,⟨Z2016,Z6119,Z2016,Z2016⟩,⟨(R Z2987 u26 26),(R Z6794 u88 88),(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u79 Z328 79),Z4328,Z7584,(R u79 Z328 79)⟩,⟨(R Z1260 u26 26),Z5506,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2169,Z6346,Z2169,Z2169⟩,⟨Z3177,Z6920,Z3177,Z3177⟩⟩,⟨⟨Z498,(R (R Z4855 u48 48) u112 112),(R Z7710 u118 118),Z498⟩,⟨Z1447,Z5750,Z1447,Z1447⟩,⟨Z2401,Z6483,Z2401,Z2401⟩,⟨Z3324,Z7079,Z3324,Z3324⟩⟩,⟨⟨Z704,(R (R Z5047 u48 48) u112 112),Z704,Z704⟩,⟨(R u38 (R u34 Z1724 34) 38),Z5986,(R u38 (R u34 Z1724 34) 38),(R u38 (R u34 Z1724 34) 38)⟩,⟨(R u113 Z2738 113),(R Z6668 u118 118),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3598,Z7306,Z3598,Z3598⟩⟩⟩,⟨⟨⟨Z159,Z3864,(R Z7500 u88 88),Z159⟩,⟨Z1037,(R Z5267 u84 84),Z1037,Z1037⟩,⟨(R u38 Z2046 38),Z6148,(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨(R u63 Z3036 63),(R Z6816 u118 118),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨Z372,(R Z4580 u100 100),Z7614,Z372⟩,⟨(R u90 (R u82 Z1325 82) 90),(R Z5615 u100 100),(R u90 (R u82 Z1325 82) 90),(R u90 (R u82 Z1325 82) 90)⟩,⟨(R u108 Z2271 108),(R Z6387 u88 88),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R Z3224 u118 118),(R Z6969 u118 118),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R u79 Z557 79),Z4910,Z7773,(R u79 Z557 79)⟩,⟨Z1503,(R (R Z5832 u48 48) u112 112),Z1503,Z1503⟩,⟨(R u113 Z2535 113),Z6520,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3415,Z7099,Z3415,Z3415⟩⟩,⟨⟨(R u15 Z732 15),Z5091,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1814 u100 100),Z6026,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2829,Z6707,Z2829,Z2829⟩,⟨Z3642,Z7336,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3992,(R (R Z7520 u88 88) u118 118),(R u1 Z200 1)⟩,⟨Z1130,(R (R (R Z5303 u48 48) u84 84) u112 112),Z1130,Z1130⟩,⟨(R Z2107 u33 33),Z6250,(R Z2107 u33 33),(R Z2107 u33 33)⟩,⟨(R Z3094 u44 44),Z6836,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R Z404 u88 88),Z4749,Z7639,(R Z404 u88 88)⟩,⟨Z1369,Z5662,Z1369,Z1369⟩,⟨Z2329,Z6416,Z2329,Z2329⟩,⟨(R u127 Z3250 127),Z7002,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u108 Z604 108),(R Z4936 u84 84),Z7827,(R u108 Z604 108)⟩,⟨(R u90 Z1538 90),(R (R Z5869 u48 48) u112 112),(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R u49 Z2608 49),(R Z6596 u118 118),(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3498,Z7119,Z3498,Z3498⟩⟩,⟨⟨(R u79 Z753 79),Z5145,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u38 Z1875 38),Z6054,(R u38 Z1875 38),(R u38 Z1875 38)⟩,⟨Z2878,(R Z6729 u118 118),Z2878,Z2878⟩,⟨Z3697,Z7382,Z3697,Z3697⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33278 ok33278)
