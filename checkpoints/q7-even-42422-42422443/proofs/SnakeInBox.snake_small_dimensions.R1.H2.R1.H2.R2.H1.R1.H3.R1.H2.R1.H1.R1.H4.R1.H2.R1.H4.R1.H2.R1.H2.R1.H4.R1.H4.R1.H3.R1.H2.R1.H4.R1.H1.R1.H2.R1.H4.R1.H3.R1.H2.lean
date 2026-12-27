import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H3_R1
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
private def s23852 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 136352529055788) (lf 57349) (lf 57349)) (node (lf 3825524745) (lf 837768490630152236) (lf 3825524745) (lf 3825524745)) (node (lf 62127843434569) (lf 1004413778987139114) (lf 62127843434569) (lf 62127843434569)) (node (lf 1711438235534573684) (lf 108859436351524) (lf 1711438235534573684) (lf 1711438235534573684))) (node (node (lf 5033287691) (lf 136352529055856) (lf 5033287691) (lf 5033287691)) (node (lf 64324987412501) (lf 9150485879449511854132) (lf 64324987412501) (lf 64324987412501)) (node (lf 1843419) (lf 8559919828922833928200) (lf 1843419) (lf 1843419)) (node (lf 3473689) (lf 97864320057394) (lf 3473689) (lf 3473689))) (node (node (lf 12013756563) (lf 1116971880479064080) (lf 12013756563) (lf 12013756563)) (node (lf 138001260109979) (lf 1135017065582559304) (lf 138001260109979) (lf 138001260109979)) (node (lf 6778560549) (lf 1044912086343385100) (lf 6778560549) (lf 6778560549)) (lf 3293515)) (node (node (lf 10478020865789331144716) (lf 927825093638864920) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1646665) (lf 1004406080392364044) (lf 1646665) (lf 1646665)) (node (lf 1657395039200723024) (lf 891813885987192852) (lf 1657395039200723024) (lf 1657395039200723024)) (lf 3408255))) (node (node (node (lf 1089541) (lf 927848737702264884) (lf 1089541) (lf 1089541)) (node (lf 837765199679471754) (lf 1116994970222805036) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 101553310987325458780586000) (lf 1004413780195098684) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 974959) (lf 6936804525309719674918) (lf 974959) (lf 974959))) (node (node (lf 42333143965709) (lf 702640714223419408) (lf 42333143965709) (lf 42333143965709)) (node (lf 1499191) (lf 1008905280094470196) (lf 1499191) (lf 1499191)) (node (lf 1679517) (lf 74772293910536) (lf 1679517) (lf 1679517)) (node (lf 3424553) (lf 1044936275599687736) (lf 3424553) (lf 3424553))) (node (node (lf 10268893331) (lf 837753097467297816) (lf 10268893331) (lf 10268893331)) (node (lf 11658900734477227950124) (lf 1008919573745631310) (lf 11658900734477227950124) (lf 11658900734477227950124)) (node (lf 15503777959) (lf 765688907030675468) (lf 15503777959) (lf 15503777959)) (lf 3424599)) (node (node (lf 778263) (lf 837755296490553372) (lf 778263) (lf 778263)) (node (lf 1663051) (lf 122606686879764) (lf 1663051) (lf 1663051)) (node (lf 8121147495) (lf 111058459639828) (lf 8121147495) (lf 8121147495)) (lf 981891930814890000))) (node (node (node (lf 4764917767) (lf 981891933633462330) (lf 4764917767) (lf 4764917767)) (node (lf 11142328850567594852366) (lf 117655261069356) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 16577650887) (lf 1004413780866187334) (lf 16577650887) (lf 16577650887)) (node (lf 8658067569) (lf 91264968687654) (lf 8658067569) (lf 8658067569))) (node (node (lf 918820095555379332) (lf 7600869285471334072336) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 1515577) (lf 9298276005921082507318) (lf 1515577) (lf 1515577)) (node (lf 1585337444088922144) (lf 801715505026449416) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 3309875) (lf 1044946171204288580) (lf 3309875) (lf 3309875))) (node (node (lf 10330428900450345598996) (lf 6715425574329711493144) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1548449) (lf 9298276029010826690656) (lf 1548449) (lf 1548449)) (node (lf 136355080077512) (lf 76971317526540) (lf 136355080077512) (lf 136355080077512)) (lf 3309923)) (node (node (lf 2214830097) (lf 9150395794262824747036) (lf 2214830097) (lf 2214830097)) (node (lf 1679437) (lf 101159298072612) (lf 1679437) (lf 1679437)) (node (lf 66528440393785) (lf 93463052107812) (lf 66528440393785) (lf 66528440393785)) (lf 963859940656201752))) (node (node (node (lf 4899151881) (lf 1135019269370642508) (lf 4899151881) (lf 4899151881)) (node (lf 102816619602099) (lf 8265042160611307880494) (lf 102816619602099) (lf 102816619602099)) (node (lf 1843353) (lf 127558314950736) (lf 1843353) (lf 1843353)) (node (lf 3482023) (lf 93466273546282) (lf 3482023) (lf 3482023))) (node (node (lf 10035172900632860393480) (lf 8265060158517142978576) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 12416622745) (lf 9150503904843137646664) (lf 12416622745) (lf 12416622745)) (node (lf 1876131) (lf 74774575874056) (lf 1876131) (lf 1876131)) (node (lf 3350935) (lf 7785300048) (lf 3350935) (lf 3350935))) (node (node (lf 10537361547) (lf 9297978751853001097240) (lf 10537361547) (lf 10537361547)) (node (lf 11953940561512599404548) (lf 1004413776705437704) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 15705342156) (lf 846767993437601812) (lf 15705342156) (lf 15705342156)) (lf 3424633)) (node (node (lf 1368227) (lf 918820093407363100) (lf 1368227) (lf 1368227)) (node (lf 61028197556239) (lf 1004396186532397094) (lf 61028197556239) (lf 61028197556239)) (node (lf 2056315) (lf 1044936275599491108) (lf 2056315) (lf 2056315)) (lf 927848736091652124)))) (node (node (node (node (lf 77978150488493595035746308) (lf 900827139535339566) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 7046897701) (lf 963869282075574316) (lf 7046897701) (lf 7046897701)) (node (lf 62127843434513) (lf 1004413779524010034) (lf 62127843434513) (lf 62127843434513)) (node (lf 1711438235534524476) (lf 5503582244) (lf 1711438235534524476) (lf 1711438235534524476))) (node (node (lf 11476770955) (lf 7526956208386795044880) (lf 11476770955) (lf 11476770955)) (node (lf 31339638464533) (lf 918833287546896436) (lf 31339638464533) (lf 31339638464533)) (node (lf 1794253) (lf 74772159561736) (lf 1794253) (lf 1794253)) (node (lf 3490077) (lf 846777889579302968) (lf 3490077) (lf 3490077))) (node (node (lf 10182728842672787832836) (lf 6420169582758764707864) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 1126003273486385306) (lf 9150512914241415659596) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 7047274535) (lf 828739301008506892) (lf 7047274535) (lf 7047274535)) (lf 3440975)) (node (node (lf 12684861595) (lf 8265123213309972791320) (lf 12684861595) (lf 12684861595)) (node (lf 57729796874311) (lf 1004411577950584844) (lf 57729796874311) (lf 57729796874311)) (node (lf 7852679251) (lf 101162854842388) (lf 7852679251) (lf 7852679251)) (lf 119859854393379))) (node (node (node (lf 2483134469) (lf 1116991671687872547) (lf 2483134469) (lf 2483134469)) (node (lf 8633913991695749628042) (lf 109958679560236) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 50033618214931) (lf 122608163913788) (lf 50033618214931) (lf 50033618214931)) (node (lf 2105595) (lf 828753596270444582) (lf 2105595) (lf 2105595))) (node (node (lf 81000833945388945089052676) (lf 900799095143497744) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 101717107957911) (lf 9298276004821570879540) (lf 101717107957911) (lf 101717107957911)) (node (lf 1826911) (lf 6789149491433807593480) (lf 1826911) (lf 1826911)) (node (lf 3391789) (lf 103359462277180) (lf 3391789) (lf 3391789))) (node (node (lf 12282159251) (lf 963853888912719896) (lf 12282159251) (lf 12282159251)) (node (lf 103916399665309) (lf 1135020364117442638) (lf 103916399665309) (lf 103916399665309)) (node (lf 8121032807) (lf 801717707270930444) (lf 8121032807) (lf 8121032807)) (lf 3490139)) (node (node (lf 1319067) (lf 963856087935975452) (lf 1319067) (lf 1319067)) (node (lf 99740291233317385855918146) (lf 122608163454996) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 7986667575) (lf 765703198936973348) (lf 7986667575) (lf 7986667575)) (lf 1116999919636250640))) (node (node (node (lf 11208302727) (lf 918844288233209928) (lf 11208302727) (lf 11208302727)) (node (lf 16040452267) (lf 123152819290156) (lf 16040452267) (lf 16040452267)) (node (lf 1108007568553853078) (lf 108859436556358) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 8657969249) (lf 828755794488393770) (lf 8657969249) (lf 8657969249))) (node (node (lf 5301723147) (lf 9150395787665754980368) (lf 5301723147) (lf 5301723147)) (node (lf 8120639543) (lf 900822187572265018) (lf 8120639543) (lf 8120639543)) (node (lf 1843361) (lf 6936804508817045258248) (lf 1843361) (lf 1843361)) (node (lf 3473719) (lf 7785300036) (lf 3473719) (lf 3473719))) (node (node (lf 101715094462601) (lf 7600869289869380583448) (lf 101715094462601) (lf 101715094462601)) (node (lf 140750106329248) (lf 127558314950719) (lf 140750106329248) (lf 140750106329248)) (node (lf 1958123) (lf 76973599244300) (lf 1958123) (lf 1958123)) (lf 3408241)) (node (node (lf 6509830161) (lf 7379535384781250838556) (lf 6509830161) (lf 6509830161)) (node (lf 44535388872717) (lf 14965833764) (lf 44535388872717) (lf 44535388872717)) (node (lf 13872528070710259515448) (lf 1044928579017981988) (lf 13872528070710259515448) (lf 13872528070710259515448)) (lf 1008889885857701912))) (node (node (node (lf 110510650499205) (lf 113262784806990) (lf 110510650499205) (lf 110510650499205)) (node (lf 8929061901273753084066) (lf 9150593962542034059310) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 16711950537) (lf 127558314950738) (lf 16711950537) (lf 16711950537)) (node (lf 3375377) (lf 1044928579018293290) (lf 3375377) (lf 3375377))) (node (node (lf 10035389081661512712200) (lf 927820695592353808) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 1531963) (lf 927851481917931592) (lf 1531963) (lf 1531963)) (node (lf 1892515) (lf 8560199052099731406856) (lf 1892515) (lf 1892515)) (lf 3227973)) (node (node (lf 12550627467) (lf 9297996766251510611992) (lf 12550627467) (lf 12550627467)) (node (lf 98530627489893313900199942) (lf 122604673974280) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1957999) (lf 828755793682972692) (lf 1957999) (lf 1957999)) (lf 3539321)) (node (node (lf 6778363941) (lf 9298086840443081441308) (lf 6778363941) (lf 6778363941)) (node (lf 131405532717255) (lf 1004406082137194534) (lf 131405532717255) (lf 131405532717255)) (node (lf 8389615675) (lf 909830483788398628) (lf 8389615675) (lf 8389615675)) (lf 107212853608476)))) (node (node (node (node (lf 1597573) (lf 981891932828155950) (lf 1597573) (lf 1597573)) (node (lf 1333122668064718856) (lf 1116991671687872556) (lf 1333122668064718856) (lf 1333122668064718856)) (node (lf 62128917192781) (lf 1004413779926663224) (lf 62128917192781) (lf 62128917192781)) (node (lf 17249050813) (lf 7785300004) (lf 17249050813) (lf 17249050813))) (node (node (lf 11476885643) (lf 684626315713904656) (lf 11476885643) (lf 11476885643)) (node (lf 64325524299813) (lf 927840486801653812) (lf 64325524299813) (lf 64325524299813)) (node (lf 16980336797) (lf 765686706262540296) (lf 16980336797) (lf 16980336797)) (node (lf 3490079) (lf 891813885987291192) (lf 3490079) (lf 3490079))) (node (node (lf 10182836931263069331460) (lf 7526974227183351070744) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 33539064504349) (lf 1008918474234003532) (lf 33539064504349) (lf 33539064504349)) (node (lf 16040927463) (lf 76971182948364) (lf 16040927463) (lf 16040927463)) (lf 3244369)) (node (node (lf 846764701413228684) (lf 9150593950447406153752) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 44535120437257) (lf 76972189958156) (lf 44535120437257) (lf 44535120437257)) (node (lf 16577880243) (lf 103359462211604) (lf 16577880243) (lf 16577880243)) (lf 878300893047848976))) (node (node (node (lf 4630814725) (lf 927848737836482614) (lf 4630814725) (lf 4630814725)) (node (lf 33538124849165) (lf 963882476215304236) (lf 33538124849165) (lf 33538124849165)) (node (lf 12470512451469747699730) (lf 122609103093828) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 2056439) (lf 7305757421183091310630) (lf 2056439) (lf 2056439))) (node (node (lf 112709673787531) (lf 981863889644126224) (lf 112709673787531) (lf 112709673787531)) (node (lf 100617327796375) (lf 8265042165009354391606) (lf 100617327796375) (lf 100617327796375)) (node (lf 778319) (lf 747672310303211528) (lf 778319) (lf 778319)) (node (lf 3359023) (lf 8560199080687033729084) (lf 3359023) (lf 3359023))) (node (node (lf 7896026202252887867526) (lf 1134990677302935576) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 16980091061) (lf 1008923971792142422) (lf 16980091061) (lf 16980091061)) (node (lf 7584161865) (lf 8560117989505461846028) (lf 7584161865) (lf 7584161865)) (lf 3408225)) (node (node (lf 1269911) (lf 1134992876326191132) (lf 1269911) (lf 1269911)) (node (lf 120410416455883) (lf 122609103093780) (lf 120410416455883) (lf 120410416455883)) (node (lf 16712130743) (lf 91264028819492) (lf 16712130743) (lf 16712130743)) (lf 107212584615960))) (node (node (node (lf 11208417415) (lf 981894683016511560) (lf 11208417415) (lf 11208417415)) (node (lf 131403384971407) (lf 1135043453861691436) (lf 131403384971407) (lf 131403384971407)) (node (lf 1761433) (lf 122609103159370) (lf 1761433) (lf 1761433)) (node (lf 2105569) (lf 8560118005998136262698) (lf 2105569) (lf 2105569))) (node (node (lf 9731956871) (lf 7527172381168909221904) (lf 9731956871) (lf 9731956871)) (node (lf 66524279119897) (lf 9150566947541339553850) (lf 66524279119897) (lf 66524279119897)) (node (lf 942183) (lf 8560117987306438590472) (lf 942183) (lf 942183)) (node (lf 3359035) (lf 1044943972181098566) (lf 3359035) (lf 3359035))) (node (node (lf 10805780617) (lf 9150395792063801491480) (lf 10805780617) (lf 10805780617)) (node (lf 614467) (lf 122604673597448) (lf 614467) (lf 614467)) (node (lf 16040943787) (lf 101158828146708) (lf 16040943787) (lf 16040943787)) (lf 3506545)) (node (node (lf 1319065) (lf 7896107269240841109532) (lf 1319065) (lf 1319065)) (node (lf 13758980237) (lf 6375997476) (lf 13758980237) (lf 13758980237)) (node (lf 16712130793) (lf 1044932977064558628) (lf 16712130793) (lf 16712130793)) (lf 1135014318682636312))) (node (node (node (lf 900799099506311300) (lf 1117010368419266646) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1482805) (lf 9150404814656219037748) (lf 1482805) (lf 1482805)) (node (lf 50033349713947) (lf 127558315049064) (lf 50033349713947) (lf 50033349713947)) (node (lf 3490065) (lf 828760193340211250) (lf 3490065) (lf 3490065))) (node (node (lf 9731940489) (lf 8265105194513416765456) (lf 9731940489) (lf 9731940489)) (node (lf 103916399648939) (lf 8265105225299742343240) (lf 103916399648939) (lf 103916399648939)) (node (lf 1990851) (lf 1044909887320637448) (lf 1990851) (lf 1990851)) (lf 3162439)) (node (node (lf 1286173) (lf 900803495874592792) (lf 1286173) (lf 1286173)) (node (lf 127007486189767) (lf 76972189450252) (lf 127007486189767) (lf 127007486189767)) (node (lf 16040943823) (lf 93466273333268) (lf 16040943823) (lf 16040943823)) (lf 3391869)) (node (node (lf 88859811120685952352403462) (lf 9298275991627431346204) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1071978770998050958) (lf 1004413778718703654) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16980599003) (lf 108856349327396) (lf 16980599003) (lf 16980599003)) (lf 109964249595948)))) (node (node (node (node (lf 1204363) (lf 878304193998700596) (lf 1204363) (lf 1204363)) (node (lf 58827026571307) (lf 100063074762796) (lf 58827026571307) (lf 58827026571307)) (node (lf 53331750363153) (lf 1044936275599810616) (lf 53331750363153) (lf 53331750363153)) (node (lf 1056879) (lf 7453250308979743342630) (lf 1056879) (lf 1056879))) (node (node (lf 1155085) (lf 7379400270195359711248) (lf 1155085) (lf 1155085)) (node (lf 103366442524850) (lf 963869283820683316) (lf 103366442524850) (lf 103366442524850)) (node (lf 16980385997) (lf 74771354386440) (lf 16980385997) (lf 16980385997)) (node (lf 3260709) (lf 891813886658396216) (lf 3260709) (lf 3260709))) (node (node (lf 3691192343) (lf 9297861658262689251352) (lf 3691192343) (lf 3691192343)) (node (lf 33538661785629) (lf 9298276018015710412876) (lf 33538661785629) (lf 33538661785629)) (node (lf 16040911047) (lf 6789149493632830849036) (lf 16040911047) (lf 16040911047)) (lf 3277139)) (node (node (lf 778273) (lf 9298275989428408090648) (lf 778273) (lf 778273)) (node (lf 13490512009) (lf 76973599350796) (lf 13490512009) (lf 13490512009)) (node (lf 68727597867061) (lf 127550328700948) (lf 68727597867061) (lf 68727597867061)) (lf 918841536031588368))) (node (node (node (lf 2617319431) (lf 107214598438966) (lf 2617319431) (lf 2617319431)) (node (lf 1351112876580175884) (lf 1008919572671741996) (lf 1351112876580175884) (lf 1351112876580175884)) (node (lf 47834326425623) (lf 127550328922180) (lf 47834326425623) (lf 47834326425623)) (node (lf 2023647) (lf 91264834371622) (lf 2023647) (lf 2023647))) (node (node (lf 702640716170477700) (lf 1134986279256424464) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 1107986675685277862) (lf 927841586313281590) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 1827023) (lf 765686708007419912) (lf 1827023) (lf 1827023)) (node (lf 3506479) (lf 1044938475428446268) (lf 3506479) (lf 3506479))) (node (node (lf 18143619751945) (lf 8264925054926368129048) (lf 18143619751945) (lf 18143619751945)) (node (lf 516155) (lf 9150593986731289870426) (lf 516155) (lf 516155)) (node (lf 136355080093924) (lf 76971183210508) (lf 136355080093924) (lf 136355080093924)) (lf 3514795)) (node (node (lf 1826967) (lf 7379508363183486566428) (lf 1826967) (lf 1826967)) (node (lf 8634058124478226456770) (lf 7785406484) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 16577781943) (lf 1044926379994693668) (lf 16577781943) (lf 16577781943)) (lf 900827138058944536))) (node (node (node (lf 1122313) (lf 1117002671837872200) (lf 1122313) (lf 1122313)) (node (lf 1466419) (lf 9150404811357684154414) (lf 1466419) (lf 1466419)) (node (lf 16711868617) (lf 122609103437898) (lf 16711868617) (lf 16711868617)) (node (lf 3260675) (lf 8560136020396645777450) (lf 3260675) (lf 3260675))) (node (node (lf 13892706439) (lf 900799097828081680) (lf 13892706439) (lf 13892706439)) (node (lf 101717107974297) (lf 7600977402648716738632) (lf 101717107974297) (lf 101717107974297)) (node (lf 1892581) (lf 891787497708224520) (lf 1892581) (lf 1892581)) (node (lf 3522875) (lf 111058459689034) (lf 3522875) (lf 3522875))) (node (node (lf 3959660571) (lf 7600878297068635340824) (lf 3959660571) (lf 3959660571)) (node (lf 11953940561512800755778) (lf 1004406080123928584) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 16980467917) (lf 5369004052) (lf 16980467917) (lf 16980467917)) (lf 3309941)) (node (node (lf 303139) (lf 9298059818845317169180) (lf 303139) (lf 303139)) (node (lf 44535523139655) (lf 127550328922148) (lf 44535523139655) (lf 44535523139655)) (node (lf 141303956185273) (lf 891813885987192868) (lf 141303956185273) (lf 141303956185273)) (lf 878301993364799516))) (node (node (node (lf 1138699) (lf 1117012567442522202) (lf 1138699) (lf 1138699)) (node (lf 33538661834773) (lf 7600959377255090946100) (lf 33538661834773) (lf 33538661834773)) (node (lf 16846119115) (lf 6789032397843495747592) (lf 16846119115) (lf 16846119115)) (node (lf 3326229) (lf 8560136024794692288562) (lf 3326229) (lf 3326229))) (node (node (lf 3422724115) (lf 9150566924451595370512) (lf 3422724115) (lf 3422724115)) (node (lf 138001394393259) (lf 1008916275210747976) (lf 138001394393259) (lf 138001394393259)) (node (lf 7047258181) (lf 828739301008375820) (lf 7047258181) (lf 7047258181)) (lf 3293511)) (node (node (lf 85835946946058649289785356) (lf 918817894384107544) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 7896134315035445444742) (lf 1004393985764278284) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 70926084153425) (lf 1044932977064558612) (lf 70926084153425) (lf 70926084153425)) (lf 3506557)) (node (node (lf 1035927981061849222) (lf 1008901980485435436) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 53331750412365) (lf 122606687518758) (lf 53331750412365) (lf 53331750412365)) (node (lf 16846250171) (lf 7785185316) (lf 16846250171) (lf 16846250171)) (lf 123158389325868))))) (node (node (node (node (node (lf 155653) (lf 878300895061114926) (lf 155653) (lf 155653)) (node (lf 7046897703) (lf 900818886352863276) (lf 7046897703) (lf 7046897703)) (node (lf 44535523123217) (lf 93464864358442) (lf 44535523123217) (lf 44535523123217)) (node (lf 14020102025499227619388) (lf 111056043720740) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 5033517067) (lf 5756068777307456864272) (lf 5033517067) (lf 5033517067)) (node (lf 33538930286629) (lf 7600977391653600460852) (lf 33538930286629) (lf 33538930286629)) (node (lf 15101288653) (lf 828737101985120264) (lf 15101288653) (lf 15101288653)) (node (lf 3490073) (lf 1044932977064804402) (lf 3490073) (lf 3490073))) (node (node (lf 15944596496403) (lf 1134986279256981520) (lf 15944596496403) (lf 15944596496403)) (node (lf 846779546229620890) (lf 9298276015816687157320) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 1908965) (lf 76973598736396) (lf 1908965) (lf 1908965)) (lf 3391821)) (node (node (lf 10478020867438799912972) (lf 9150512885654113337368) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 44535120453701) (lf 76972189843468) (lf 44535120453701) (lf 44535120453701)) (node (lf 13577380161132323209296) (lf 909828284765110292) (lf 13577380161132323209296) (lf 13577380161132323209296)) (lf 3506559))) (node (node (node (lf 872488965) (lf 981891933230809140) (lf 872488965) (lf 872488965)) (node (lf 1053944579064422562) (lf 918844280247222316) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 101553901283135817486237712) (lf 103360469008444) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 974943) (lf 828753595465138214) (lf 974943) (lf 974943))) (node (node (lf 42334217707533) (lf 9150287701274697891856) (lf 42334217707533) (lf 42334217707533)) (node (lf 93696104730989123407855638) (lf 9150593965840568942644) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 2072733) (lf 1044909887320260616) (lf 2072733) (lf 2072733)) (node (lf 3522857) (lf 101162855039032) (lf 3522857) (lf 3522857))) (node (node (lf 10268893319) (lf 900803493190008856) (lf 10268893319) (lf 10268893319)) (node (lf 12685107381) (lf 9150593980134220103758) (lf 12685107381) (lf 12685107381)) (node (lf 9076870068535266164902) (lf 7453250294686092181516) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3490135)) (node (node (lf 516111) (lf 900805692213264412) (lf 516111) (lf 516111)) (node (lf 50033081294923) (lf 122606955347988) (lf 50033081294923) (lf 50033081294923)) (node (lf 8121147479) (lf 127550328799252) (lf 8121147479) (lf 8121147479)) (lf 1008895936393117712))) (node (node (node (lf 4765048839) (lf 107214866874426) (lf 4765048839) (lf 4765048839)) (node (lf 11142328850567594819598) (lf 1117010363385823276) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 14430036119) (lf 122608834707526) (lf 14430036119) (lf 14430036119)) (node (lf 8658067553) (lf 1044926379995037734) (lf 8658067553) (lf 8658067553))) (node (node (lf 1171471) (lf 8043591143241168617488) (lf 1171471) (lf 1171471)) (node (lf 3825655861) (lf 7527172404258653405242) (lf 3825655861) (lf 3825655861)) (node (lf 12987084341976450596896) (lf 801715505831755784) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 3326259) (lf 111058459639876) (lf 3326259) (lf 3326259))) (node (node (lf 10330428896601853558792) (lf 6862999526919656341528) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 2105533) (lf 1135043453861691504) (lf 2105533) (lf 2105533)) (node (lf 1925227) (lf 1044912086343876620) (lf 1925227) (lf 1925227)) (lf 3342691)) (node (node (lf 6509830173) (lf 7379517370382741323804) (lf 6509830173) (lf 6509830173)) (node (lf 44535388921925) (lf 122607894986788) (lf 44535388921925) (lf 44535388921925)) (node (lf 66528440295481) (lf 891806189405683748) (lf 66528440295481) (lf 66528440295481)) (lf 963877532842246168))) (node (node (node (lf 84122371432583) (lf 963883583041880142) (lf 84122371432583) (lf 84122371432583)) (node (lf 100617462112403) (lf 900815590502498350) (lf 100617462112403) (lf 100617462112403)) (node (lf 2040009) (lf 7785406544) (lf 2040009) (lf 2040009)) (node (lf 3178765) (lf 8560181056392919564330) (lf 3178765) (lf 3178765))) (node (node (lf 10035389073414974177288) (lf 918813496337596432) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 16711622837) (lf 7896134315027861192776) (lf 16711622837) (lf 16711622837)) (node (lf 1925351) (lf 891787498379329544) (lf 1925351) (lf 1925351)) (node (lf 3547567) (lf 127551134302288) (lf 3547567) (lf 3547567))) (node (node (lf 12550643867) (lf 8264979098121896673304) (lf 12550643867) (lf 12550643867)) (node (lf 1630279) (lf 74773166686216) (lf 1630279) (lf 1630279)) (node (lf 16913350860) (lf 91264028819476) (lf 16913350860) (lf 16913350860)) (lf 3449251)) (node (node (lf 1400995) (lf 9150503880653881835548) (lf 1400995) (lf 1400995)) (node (lf 61028197523471) (lf 1004400584578973734) (lf 61028197523471) (lf 61028197523471)) (node (lf 8389615731) (lf 101162854842404) (lf 8389615731) (lf 8389615731)) (lf 963877533110681628)))) (node (node (node (node (lf 1106053) (lf 918841538044854318) (lf 1106053) (lf 1106053)) (node (lf 7046733833) (lf 981883680853491756) (lf 7046733833) (lf 7046733833)) (node (lf 53331750395977) (lf 101161445654584) (lf 53331750395977) (lf 53331750395977)) (node (lf 2072827) (lf 127550328799268) (lf 2072827) (lf 2072827))) (node (node (lf 13624254603) (lf 7600743184681767469072) (lf 13624254603) (lf 13624254603)) (node (lf 64325255864357) (lf 9150503893848021368884) (lf 64325255864357) (lf 64325255864357)) (node (lf 2072795) (lf 1044909887320129544) (lf 2072795) (lf 2072795)) (node (lf 3522845) (lf 846777890384609336) (lf 3522845) (lf 3522845))) (node (node (lf 10182836931263069331474) (lf 6641530511643681980440) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 1126002723126591642) (lf 8043744298613848326220) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 7449927751) (lf 76970377641996) (lf 7449927751) (lf 7449927751)) (lf 3457359)) (node (node (lf 103914654638221) (lf 981868289167409176) (lf 103914654638221) (lf 103914654638221)) (node (lf 44535120453641) (lf 909804096918732812) (lf 44535120453641) (lf 44535120453641)) (node (lf 7852679219) (lf 103358656905236) (lf 7852679219) (lf 7852679219)) (lf 878285499884830736))) (node (node (node (lf 4630618117) (lf 1116991671687995444) (lf 4630618117) (lf 4630618117)) (node (lf 33538124898341) (lf 1117002666804314156) (lf 33538124898341) (lf 33538124898341)) (node (lf 63227757748243) (lf 108858027065412) (lf 63227757748243) (lf 63227757748243)) (node (lf 2105591) (lf 8560118003799113007142) (lf 2105591) (lf 2105591))) (node (node (lf 81000834017446539126980612) (lf 918813493921415184) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 135802102669491) (lf 7379535399074901999670) (lf 135802102669491) (lf 135802102669491)) (node (lf 794719) (lf 6936723444023752441864) (lf 794719) (lf 794719)) (node (lf 3457325) (lf 1044938474622844988) (lf 3457325) (lf 3457325))) (node (node (lf 12282159239) (lf 1008889885857513496) (lf 12282159239) (lf 12282159239)) (node (lf 139100906021045) (lf 9298276019115222040654) (lf 139100906021045) (lf 139100906021045)) (node (lf 7047274569) (lf 828739301813977100) (lf 7047274569) (lf 7047274569)) (lf 3539291)) (node (node (lf 1319063) (lf 1008892084880769052) (lf 1319063) (lf 1319063)) (node (lf 99739700883462732043010058) (lf 6375899156) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16712130803) (lf 801731996492808228) (lf 16712130803) (lf 16712130803)) (lf 1135014318145765392))) (node (node (node (lf 13355786375) (lf 927851479636181027) (lf 13355786375) (lf 13355786375)) (node (lf 11745419407) (lf 1117015860944044076) (lf 11745419407) (lf 11745419407)) (node (lf 1843415) (lf 122608835002438) (lf 1843415) (lf 1843415)) (node (lf 17249050873) (lf 7305739408983605051434) (lf 17249050873) (lf 17249050873))) (node (node (lf 5301723143) (lf 9297969740255699828752) (lf 5301723143) (lf 5301723143)) (node (lf 66524279136281) (lf 9298059835337991585850) (lf 66524279136281) (lf 66524279136281)) (node (lf 843877) (lf 828737102790721544) (lf 843877) (lf 843877)) (node (lf 3506487) (lf 127551134302276) (lf 3506487) (lf 3506487))) (node (node (lf 10268893321) (lf 7896017195049270280216) (lf 10268893321) (lf 10268893321)) (node (lf 1597507) (lf 14966227007) (lf 1597507) (lf 1597507)) (node (lf 2056427) (lf 1044912087149379596) (lf 2056427) (lf 2056427)) (lf 3441009)) (node (node (lf 10805813393) (lf 9150422815860589019164) (lf 10805813393) (lf 10805813393)) (node (lf 12248998395249496195084) (lf 122608834625572) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 13872496543863466164280) (lf 828760191729549348) (lf 13872496543863466164280) (lf 13872496543863466164280)) (lf 1008913529116033048))) (node (node (node (lf 110511187435657) (lf 1117005970372755534) (lf 110511187435657) (lf 110511187435657)) (node (lf 8929043885775664726162) (lf 1116988373153480750) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 15101141145) (lf 7785406546) (lf 15101141145) (lf 15101141145)) (node (lf 3408145) (lf 93466273644586) (lf 3408145) (lf 3408145))) (node (node (lf 9731956877) (lf 9150512881256066826256) (lf 9731956877) (lf 9731956877)) (node (lf 33539064487979) (lf 9150512912042392404040) (lf 33539064487979) (lf 33539064487979)) (node (lf 1990891) (lf 74772294270984) (lf 1990891) (lf 1990891)) (lf 3260741)) (node (node (lf 14698111115) (lf 7527172385566955733016) (lf 14698111115) (lf 14698111115)) (node (lf 98531217785703672605851654) (lf 1044909887320743944) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7584211023) (lf 846770192460890132) (lf 7584211023) (lf 7584211023)) (lf 3187075)) (node (node (lf 88255274414894044026257412) (lf 1008892085954936860) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 113813078204559) (lf 91265841004582) (lf 113813078204559) (lf 113813078204559)) (node (lf 8255135803) (lf 103359462211620) (lf 8255135803) (lf 8255135803)) (lf 1116999920441557020)))) (node (node (node (node (lf 1138823) (lf 1008913530592428078) (lf 1138823) (lf 1138823)) (node (lf 1333122668064702472) (lf 1135006070465789996) (lf 1333122668064702472) (lf 1333122668064702472)) (node (lf 53331750395921) (lf 101161445752888) (lf 53331750395921) (lf 53331750395921)) (node (lf 2072765) (lf 127551134302244) (lf 2072765) (lf 2072765))) (node (node (lf 13624369291) (lf 9297843639466133225488) (lf 13624369291) (lf 13624369291)) (node (lf 64325524299797) (lf 9150512901047276126260) (lf 64325524299797) (lf 64325524299797)) (node (lf 1843405) (lf 801715503818375176) (lf 1843405) (lf 1843405)) (node (lf 3522847) (lf 909828284765208632) (lf 3522847) (lf 3522847))) (node (node (lf 1237015) (lf 8264843990133075312664) (lf 1237015) (lf 1237015)) (node (lf 33539064438813) (lf 9150593979034708475980) (lf 33539064438813) (lf 33539064438813)) (node (lf 16577798375) (lf 1044912086343516172) (lf 16577798375) (lf 16577798375)) (lf 3293521)) (node (node (lf 270363) (lf 9298167903037351002136) (lf 270363) (lf 270363)) (node (lf 57729259970569) (lf 122604942409740) (lf 57729259970569) (lf 57729259970569)) (node (lf 16846315699) (lf 1044938474622779412) (lf 16846315699) (lf 16846315699)) (lf 878301992559493136))) (node (node (node (lf 9463472261) (lf 963877534855512118) (lf 9463472261) (lf 9463472261)) (node (lf 1351112876580225060) (lf 1008918473160097836) (lf 1351112876580225060) (lf 1351112876580225060)) (node (lf 12470512453668770955282) (lf 6375997508) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 2056431) (lf 846767994779959334) (lf 2056431) (lf 2056431))) (node (node (lf 86321394720901) (lf 1008885487811002384) (lf 86321394720901) (lf 86321394720901)) (node (lf 135801968418983) (lf 900819988549009462) (lf 135801968418983) (lf 135801968418983)) (node (lf 1843423) (lf 8560036922513145774088) (lf 1843423) (lf 1843423)) (node (lf 3408175) (lf 1044938474622943292) (lf 3408175) (lf 3408175))) (node (node (lf 1253401) (lf 6641611576436974796824) (lf 1253401) (lf 1253401)) (node (lf 16980091037) (lf 9150593984532266614870) (lf 16980091037) (lf 16980091037)) (node (lf 8121032777) (lf 846753700323491852) (lf 8121032777) (lf 8121032777)) (lf 3440993)) (node (node (lf 1269903) (lf 7379481341585722294300) (lf 1269903) (lf 1269903)) (node (lf 129206509478091) (lf 14965932052) (lf 129206509478091) (lf 129206509478091)) (node (lf 16577880279) (lf 891803990382395428) (lf 16577880279) (lf 16577880279)) (lf 878297595049787416))) (node (node (node (lf 13355901063) (lf 1008916278633300040) (lf 13355901063) (lf 13355901063)) (node (lf 1071952929991475342) (lf 7379508373079091216430) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 15101255881) (lf 1044946171204460618) (lf 15101255881) (lf 15101255881)) (node (lf 3162371) (lf 846770192997908522) (lf 3162371) (lf 3162371))) (node (node (lf 11745239183) (lf 7600959357463881646096) (lf 11745239183) (lf 11745239183)) (node (lf 8120639513) (lf 9150593969139103825978) (lf 8120639513) (lf 8120639513)) (node (lf 942187) (lf 846751501300236296) (lf 942187) (lf 942187)) (node (lf 3391803) (lf 108859436449862) (lf 3391803) (lf 3391803))) (node (node (lf 12416393353) (lf 9297969744653746339864) (lf 12416393353) (lf 12416393353)) (node (lf 680003) (lf 1004393985495842824) (lf 680003) (lf 680003)) (node (lf 16846250187) (lf 103358119837716) (lf 16846250187) (lf 16846250187)) (lf 3539313)) (node (node (lf 1319057) (lf 8265042150715703230492) (lf 1319057) (lf 1319057)) (node (lf 13758980237) (lf 14965932068) (lf 13758980237) (lf 13758980237)) (node (lf 136905775456441) (lf 97864319909924) (lf 136905775456441) (lf 136905775456441)) (lf 107212853051420))) (node (node (node (lf 900803497552822404) (lf 1008926174237950042) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 31339638579237) (lf 7379535397975390371892) (lf 31339638579237) (lf 31339638579237)) (node (lf 67626072629275) (lf 630578717038575624) (lf 67626072629275) (lf 67626072629275)) (node (lf 3522833) (lf 8560118010396182773810) (lf 3522833) (lf 3522833))) (node (node (lf 10805715085) (lf 9298122862643030704144) (lf 10805715085) (lf 10805715085)) (node (lf 103916399648923) (lf 963880278936961096) (lf 103916399648923) (lf 103916399648923)) (node (lf 8929278100447367282850) (lf 1044909888126124040) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3211591)) (node (node (lf 15944730714125) (lf 9150485864056349065240) (lf 15944730714125) (lf 15944730714125)) (node (lf 127008023109831) (lf 122604941901836) (lf 127008023109831) (lf 127008023109831)) (node (lf 16040911055) (lf 828760191729549332) (lf 16040911055) (lf 16040911055)) (lf 3416479)) (node (node (lf 819750800901554310) (lf 810743593928343596) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1071978770998018190) (lf 122606687223846) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16980598971) (lf 111055641018404) (lf 16980598971) (lf 16980598971)) (lf 113262784528428)))) (node (node (node (node (lf 1597579) (lf 900818886352986164) (lf 1597579) (lf 1597579)) (node (lf 90067113590792198824411146) (lf 1116992771199516716) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 62127843385361) (lf 122607895478328) (lf 62127843385361) (lf 62127843385361)) (node (lf 1056863) (lf 8560054953404329705510) (lf 1056863) (lf 1056863))) (node (node (lf 24740152582155) (lf 7526974222785304559632) (lf 24740152582155) (lf 24740152582155)) (node (lf 12349513906) (lf 9150548929844295155764) (lf 12349513906) (lf 12349513906)) (node (lf 15101173917) (lf 891787497707962376) (lf 15101173917) (lf 15101173917)) (node (lf 3309861) (lf 8560181064089500958776) (lf 3309861) (lf 3309861))) (node (node (lf 5838675991) (lf 783709901133545496) (lf 5838675991) (lf 5838675991)) (node (lf 68723570810925) (lf 8265105228598277226574) (lf 68723570810925) (lf 68723570810925)) (node (lf 16040911015) (lf 6936723446222775697420) (lf 16040911015) (lf 16040911015)) (lf 3293523)) (node (node (lf 221207) (lf 783712100156801052) (lf 221207) (lf 221207)) (node (lf 128106595147913) (lf 122604942688268) (lf 128106595147913) (lf 128106595147913)) (node (lf 13724936103172250681444) (lf 7785185300) (lf 13724936103172250681444) (lf 13724936103172250681444)) (lf 927820693310300176))) (node (node (node (lf 4764803079) (lf 1116999922186387510) (lf 4764803079) (lf 4764803079)) (node (lf 1433647) (lf 113257214492716) (lf 1433647) (lf 1433647)) (node (lf 12618104422856248672326) (lf 127558314950724) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 1958111) (lf 1044926379994939430) (lf 1958111) (lf 1958111))) (node (node (lf 918813498284261508) (lf 9297942718657935556624) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1107986675685277846) (lf 1008906379606097974) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 1843297) (lf 7453250292487068925960) (lf 1843297) (lf 1843297)) (node (lf 3522863) (lf 108857020432452) (lf 3522863) (lf 3522863))) (node (node (lf 31337759285257) (lf 783709905562746904) (lf 31337759285257) (lf 31337759285257)) (node (lf 516151) (lf 1117012562409291866) (lf 516151) (lf 516151)) (node (lf 128108541542600) (lf 1044912086343778316) (lf 128108541542600) (lf 128108541542600)) (lf 3539297)) (node (node (lf 1826959) (lf 7527082315773431414812) (lf 1826959) (lf 1826959)) (node (lf 8634004080183119200394) (lf 14966226964) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16577650871) (lf 91267250044964) (lf 16577650871) (lf 16577650871)) (lf 918823944382414872))) (node (node (node (lf 1677860873) (lf 927853686511222860) (lf 1677860873) (lf 1677860873)) (node (lf 92487031301390908245950482) (lf 7379535394676855488558) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 14430052505) (lf 6376013904) (lf 14430052505) (lf 14430052505)) (node (lf 3285391) (lf 909820588183814186) (lf 3285391) (lf 3285391))) (node (node (lf 13892968591) (lf 9150485859658302554128) (lf 13892968591) (lf 13892968591)) (node (lf 12416639129) (lf 8043699260418551283784) (lf 12416639129) (lf 12416639129)) (node (lf 1925349) (lf 74772159954952) (lf 1925349) (lf 1925349)) (node (lf 3277117) (lf 111058459705418) (lf 3277117) (lf 3277117))) (node (node (lf 6107144219) (lf 8264961083723387158552) (lf 6107144219) (lf 6107144219)) (node (lf 11953832472922519257092) (lf 74773166587912) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 16980418765) (lf 127550328438804) (lf 16980418765) (lf 16980418765)) (lf 3342709)) (node (node (lf 319523) (lf 7600977378459460927516) (lf 319523) (lf 319523)) (node (lf 44535523106831) (lf 127558314950692) (lf 44535523106831) (lf 44535523106831)) (node (lf 17249018041) (lf 909828284765110308) (lf 17249018041) (lf 17249018041)) (lf 878304192388087836))) (node (node (node (lf 2885787659) (lf 123158389456992) (lf 2885787659) (lf 2885787659)) (node (lf 64325524299827) (lf 7896107282434980642868) (lf 64325524299827) (lf 64325524299827)) (node (lf 14698504347) (lf 6936606350433440595976) (lf 14698504347) (lf 14698504347)) (node (lf 3375385) (lf 846774594265645106) (lf 3375385) (lf 3375385))) (node (node (lf 5570207763) (lf 1008885488885170192) (lf 5570207763) (lf 5570207763)) (node (lf 138001394393243) (lf 9150593976835685220424) (lf 138001394393243) (lf 138001394393243)) (node (lf 7047258149) (lf 846753699786293260) (lf 7047258149) (lf 7047258149)) (lf 3162443)) (node (node (lf 10477894764999764770828) (lf 9150503878454858579992) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 8486430125394151096454) (lf 765688908842614796) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 13577380161132323209296) (lf 97864319909908) (lf 13577380161132323209296) (lf 13577380161132323209296)) (lf 3539325)) (node (node (lf 3825524773) (lf 95665028186156) (lf 3825524773) (lf 3825524773)) (node (lf 62127843434573) (lf 93464864260138) (lf 62127843434573) (lf 62127843434573)) (node (lf 16846119099) (lf 108857020432420) (lf 16846119099) (lf 16846119099)) (lf 7516553251))))) (node (node (node (node (node (lf 90119) (lf 878301994572759086) (lf 90119) (lf 90119)) (node (lf 7046750217) (lf 918833285130780716) (lf 7046750217) (lf 7046750217)) (node (lf 62128917192783) (lf 122606955675690) (lf 62128917192783) (lf 62128917192783)) (node (lf 14020102025499227619388) (lf 1044946171204288548) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 9597722763) (lf 684626311150501904) (lf 9597722763) (lf 9597722763)) (node (lf 33538930286613) (lf 7896125296833490157620) (lf 33538930286613) (lf 33538930286613)) (node (lf 16980386011) (lf 846751500763037704) (lf 16980386011) (lf 16980386011)) (node (lf 3375389) (lf 97864320155698) (lf 3375389) (lf 3375389))) (node (node (lf 15944596496389) (lf 9298275985030361579536) (lf 15944596496389) (lf 15944596496389)) (node (lf 1126003273486450858) (lf 8265069198701746569292) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 1892455) (lf 747674506507878412) (lf 1892455) (lf 1892455)) (lf 3490125)) (node (node (lf 103914386186381) (lf 9298086838244058185752) (lf 103914386186381) (lf 103914386186381)) (node (lf 57729259987013) (lf 122604942295052) (lf 57729259987013) (lf 57729259987013)) (node (lf 1657395039200673872) (lf 101160438923284) (lf 1657395039200673872) (lf 1657395039200673872)) (lf 107212047671312))) (node (node (node (lf 4630585349) (lf 1008913530995081268) (lf 4630585349) (lf 4630585349)) (node (lf 1053937981793255562) (lf 927851479636181036) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 101553901350691461298454544) (lf 103360469024828) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 909407) (lf 7305739406784581795878) (lf 909407) (lf 909407))) (node (node (lf 42334217805837) (lf 810727101253910544) (lf 42334217805837) (lf 42334217805837)) (node (lf 93696104730989123407757334) (lf 1116991671688364084) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 16980222109) (lf 74774575611912) (lf 16980222109) (lf 16980222109)) (node (lf 3162411) (lf 1044936276405190712) (lf 3162411) (lf 3162411))) (node (node (lf 12282175639) (lf 918817891967926296) (lf 12282175639) (lf 12282175639)) (node (lf 12685107357) (lf 9298167932724164952142) (lf 12685107357) (lf 12685107357)) (node (lf 1908841) (lf 765688907835981836) (lf 1908841) (lf 1908841)) (lf 3359067)) (node (node (lf 778255) (lf 918820090991181852) (lf 778255) (lf 778255)) (node (lf 58829979623499) (lf 122607492284436) (lf 58829979623499) (lf 58829979623499)) (node (lf 8121147447) (lf 7785283604) (lf 8121147447) (lf 8121147447)) (lf 1008913528579162128))) (node (node (node (lf 9597689991) (lf 1116994973108994106) (lf 9597689991) (lf 9597689991)) (node (lf 11745452199) (lf 119854284357676) (lf 11745452199) (lf 11745452199)) (node (lf 16577650839) (lf 122608834723910) (lf 16577650839) (lf 16577650839)) (node (lf 8658034801) (lf 1044926380800540710) (lf 8658034801) (lf 8658034801))) (node (node (lf 3154255887) (lf 8264952072126085890064) (lf 3154255887) (lf 3154255887)) (node (lf 66524279136309) (lf 7600959380553625829434) (lf 66524279136309) (lf 66524279136309)) (node (lf 12987084341976450596896) (lf 8560090965708674318344) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 3359031) (lf 127550328799300) (lf 3359031) (lf 3359031))) (node (node (lf 10330428900450345598984) (lf 7379508360984463310872) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1515681) (lf 14965792804) (lf 1515681) (lf 1515681)) (node (lf 7449960523) (lf 76973599227916) (lf 7449960523) (lf 7449960523)) (lf 3285391)) (node (node (lf 2214797329) (lf 7527091322972686172188) (lf 2214797329) (lf 2214797329)) (node (lf 44535388921869) (lf 122608163455012) (lf 44535388921869) (lf 44535388921869)) (node (lf 70926621122665) (lf 909820588183601188) (lf 70926621122665) (lf 70926621122665)) (lf 981891931351760920))) (node (node (node (lf 110510650499207) (lf 981897981551394894) (lf 110510650499207) (lf 110510650499207)) (node (lf 102816485367955) (lf 9150503890549486485550) (lf 102816485367955) (lf 102816485367955)) (node (lf 1646745) (lf 14966227024) (lf 1646745) (lf 1646745)) (node (lf 3244301) (lf 909820588586516522) (lf 3244301) (lf 3244301))) (node (node (lf 10035389081661512728588) (lf 8043708236831480463376) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 16711622809) (lf 8043708267617806041160) (lf 16711622809) (lf 16711622809)) (node (lf 1990887) (lf 8560181037701221892104) (lf 1990887) (lf 1990887)) (lf 3178821)) (node (node (lf 12550627475) (lf 837753101091291160) (lf 12550627475) (lf 12550627475)) (node (lf 47834058006599) (lf 122604673957896) (lf 47834058006599) (lf 47834058006599)) (node (lf 138554170441932) (lf 91264834125844) (lf 138554170441932) (lf 138554170441932)) (lf 3473785)) (node (node (lf 1466531) (lf 8265069172313467502620) (lf 1466531) (lf 1466531)) (node (lf 100949364644900102929465358) (lf 828753595129593894) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 8389615723) (lf 103358656905252) (lf 8389615723) (lf 8389615723)) (lf 981891931620196380)))) (node (node (node (node (lf 1138821) (lf 927848737299611694) (lf 1138821) (lf 1138821)) (node (lf 7046897673) (lf 1008905279020367916) (lf 7046897673) (lf 7046897673)) (node (lf 62127843418185) (lf 122607895085112) (lf 62127843418185) (lf 62127843418185)) (node (lf 16980598973) (lf 7785283620) (lf 16980598973) (lf 16980598973))) (node (node (lf 11476787339) (lf 8043465042451602014224) (lf 11476787339) (lf 11476787339)) (node (lf 64325255864341) (lf 7896134304032744914996) (lf 64325255864341) (lf 64325255864341)) (node (lf 1794205) (lf 74774575480840) (lf 1794205) (lf 1794205)) (node (lf 3359007) (lf 8560136028093227171896) (lf 3359007) (lf 3359007))) (node (node (lf 10182836929063844724740) (lf 6862891440528599253016) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1548349) (lf 8265105227498765598796) (lf 1548349) (lf 1548349)) (node (lf 7986798663) (lf 891789696731217932) (lf 7986798663) (lf 7986798663)) (lf 3490127)) (node (node (lf 10805813389) (lf 9150566928849641881624) (lf 10805813389) (lf 10805813389)) (node (lf 57729259986953) (lf 1004413776973873164) (lf 57729259986953) (lf 57729259986953)) (node (lf 8255332435) (lf 891816085010481172) (lf 8255332435) (lf 8255332435)) (lf 878287698908119056))) (node (node (node (lf 2483200005) (lf 900827140072210486) (lf 2483200005) (lf 2483200005)) (node (lf 24741897609229) (lf 1135017065582231596) (lf 24741897609229) (lf 24741897609229)) (node (lf 12470512453668972421186) (lf 122608834625604) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 2105583) (lf 828753598686363686) (lf 2105583) (lf 2105583))) (node (node (lf 81000834017453136196747268) (lf 927820693310373904) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 101717107859607) (lf 9150422830154240180278) (lf 101717107859607) (lf 101717107859607)) (node (lf 778331) (lf 747672309497905160) (lf 778331) (lf 778331)) (node (lf 3506477) (lf 891816085681651772) (lf 3506477) (lf 3506477))) (node (node (lf 14429642887) (lf 83570400264216) (lf 14429642887) (lf 14429642887)) (node (lf 139100906021021) (lf 8265123247394833252438) (lf 139100906021021) (lf 139100906021021)) (node (lf 66528037642313) (lf 7453313345080875483148) (lf 66528037642313) (lf 66528037642313)) (lf 3318163)) (node (node (lf 1319055) (lf 85769423519772) (lf 1319055) (lf 1319055)) (node (lf 99740291179273090748661770) (lf 14965833748) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16712130791) (lf 828753594659684388) (lf 16712130791) (lf 16712130791)) (lf 878287699444989976))) (node (node (node (lf 11208351879) (lf 927851487487967304) (lf 11208351879) (lf 11208351879)) (node (lf 16040452263) (lf 136347495825452) (lf 16040452263) (lf 16040452263)) (node (lf 1761481) (lf 111057050402890) (lf 1761481) (lf 1761481)) (node (lf 2105597) (lf 7453313361573549899818) (lf 2105597) (lf 2105597))) (node (node (lf 5301985295) (lf 8043618164838932889616) (lf 5301985295) (lf 5301985295)) (node (lf 3825639449) (lf 9150512904345811009594) (lf 3825639449) (lf 3825639449)) (node (lf 876645) (lf 7305739390291907379208) (lf 876645) (lf 876645)) (node (lf 3522871) (lf 1044943972181082182) (lf 3522871) (lf 3522871))) (node (node (lf 12416393367) (lf 8264952076524132401176) (lf 12416393367) (lf 12416393367)) (node (lf 565315) (lf 1004379691844468744) (lf 565315) (lf 565315)) (node (lf 1925323) (lf 93461307228180) (lf 1925323) (lf 1925323)) (lf 3457393)) (node (node (lf 1319069) (lf 7527172387765978988572) (lf 1319069) (lf 1319069)) (node (lf 1495239061920104460) (lf 111057050353700) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 13872528070710259417144) (lf 846774590507466788) (lf 13872528070710259417144) (lf 13872528070710259417144)) (lf 107212585173016))) (node (node (node (lf 684626317392527492) (lf 1008923977362178134) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 8929061900174174208146) (lf 9298276001523035996206) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 1117015867253129368) (lf 14966227026) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 3440913) (lf 1044928579018309674) (lf 3440913) (lf 3440913))) (node (node (lf 9731956873) (lf 9298086833846011674640) (lf 9731956873) (lf 9731956873)) (node (lf 94905178124558541550665754) (lf 9298086864632337252424) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1925315) (lf 1044909887320621064) (lf 1925315) (lf 1925315)) (lf 3293509)) (node (node (lf 14698373275) (lf 7600959361861928157208) (lf 14698373275) (lf 14698373275)) (node (lf 98531217821732469624815622) (lf 74774576095240) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7584210991) (lf 909820588183601172) (lf 7584210991) (lf 7584210991)) (lf 3219847)) (node (node (lf 1368103) (lf 9298167905236374257692) (lf 1368103) (lf 1368103)) (node (lf 1071978770998051014) (lf 122606687125542) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16980599027) (lf 1044938474622779428) (lf 16980599027) (lf 16980599027)) (lf 1134992876326117404)))) (node (node (node (node (lf 1204359) (lf 107214061568046) (lf 1204359) (lf 1204359)) (node (lf 1400875) (lf 963870381587218476) (lf 1400875) (lf 1400875)) (node (lf 62127843418129) (lf 122607895183416) (lf 62127843418129) (lf 62127843418129)) (node (lf 1056891) (lf 6789167522324991524902) (lf 1056891) (lf 1056891))) (node (node (lf 13624500363) (lf 702640709660016656) (lf 13624500363) (lf 13624500363)) (node (lf 64324987297813) (lf 9298086853637220974644) (lf 64324987297813) (lf 64324987297813)) (node (lf 2072801) (lf 828737101985251336) (lf 2072801) (lf 2072801)) (node (lf 3178789) (lf 101160439021624) (lf 3178789) (lf 3178789))) (node (node (lf 1677910035) (lf 702645112269930520) (lf 1677910035) (lf 1677910035)) (node (lf 68723570860077) (lf 9298167931624653324364) (lf 68723570860077) (lf 68723570860077)) (node (lf 15638257863) (lf 76973598867468) (lf 15638257863) (lf 15638257863)) (lf 3162451)) (node (node (lf 270359) (lf 1116976278525575192) (lf 270359) (lf 270359)) (node (lf 57729796874249) (lf 1044912086343999500) (lf 57729796874249) (lf 57729796874249)) (node (lf 68727597867123) (lf 103361878130708) (lf 68727597867123) (lf 68727597867123)) (lf 878304191582781456))) (node (node (node (lf 9396355205) (lf 981891933365026870) (lf 9396355205) (lf 9396355205)) (node (lf 1351104630041640972) (lf 112157702848556) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 1761367) (lf 14965932100) (lf 1761367) (lf 1761367)) (node (lf 2056415) (lf 8560136018197622521894) (lf 2056415) (lf 2056415))) (node (node (lf 112709673787525) (lf 79172353753104) (lf 112709673787525) (lf 112709673787525)) (node (lf 135801968418967) (lf 7600977392753112088630) (lf 135801968418967) (lf 135801968418967)) (node (lf 1827035) (lf 747672312719130632) (lf 1827035) (lf 1827035)) (node (lf 3440943) (lf 103361878294588) (lf 3440943) (lf 3440943))) (node (node (lf 13745439023113) (lf 6715398552731947221016) (lf 13745439023113) (lf 13745439023113)) (node (lf 139100905971869) (lf 9298167937122211463254) (lf 139100905971869) (lf 139100905971869)) (node (lf 136904835915977) (lf 846753701128798220) (lf 136904835915977) (lf 136904835915977)) (lf 3473761)) (node (node (lf 1826971) (lf 7527055294175667142684) (lf 1826971) (lf 1826971)) (node (lf 113813212455051) (lf 127550328922132) (lf 113813212455051) (lf 113813212455051)) (node (lf 16577880247) (lf 909818389160312868) (lf 16577880247) (lf 16577880247)) (lf 878300893584719896))) (node (node (node (lf 13356032135) (lf 1008916280780783688) (lf 13356032135) (lf 13356032135)) (node (lf 1433745) (lf 810743597954924590) (lf 1433745) (lf 1433745)) (node (lf 16711950551) (lf 1044957722653294666) (lf 16711950551) (lf 16711950551)) (node (lf 3187075) (lf 7453331375972059414570) (lf 3187075) (lf 3187075))) (node (node (lf 13892722831) (lf 8043681215233716191248) (lf 13892722831) (lf 13892722831)) (node (lf 11511308765289750364184) (lf 1116994970223247418) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 876579) (lf 846751502105542664) (lf 876579) (lf 876579)) (node (lf 3473723) (lf 1044943972986585158) (lf 3473723) (lf 3473723))) (node (node (lf 828750302635278472) (lf 6863008534118911098904) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1630403) (lf 1004396184519131144) (lf 1630403) (lf 1630403)) (node (lf 16846250155) (lf 4563697684) (lf 16846250155) (lf 16846250155)) (lf 3178869)) (node (node (lf 15100813457) (lf 900805694897848348) (lf 15100813457) (lf 15100813457)) (node (lf 1679501) (lf 6376013860) (lf 1679501) (lf 1679501)) (node (lf 16712130745) (lf 846777889042399268) (lf 16712130745) (lf 16712130745)) (lf 878297595318222876))) (node (node (node (lf 900803498022609030) (lf 1008926176385433690) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 31339638579221) (lf 9150422829054728552500) (lf 31339638579221) (lf 31339638579221)) (node (lf 12765696389844703002650) (lf 6124949611188743929864) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3277077) (lf 828760195756130354) (lf 3277077) (lf 3277077))) (node (node (lf 10805715081) (lf 8265123208911926280208) (lf 10805715081) (lf 10805715081)) (node (lf 138001394393267) (lf 8265123239698251857992) (lf 138001394393267) (lf 138001394393267)) (node (lf 1876069) (lf 76968230027276) (lf 1876069) (lf 1876069)) (lf 3227975)) (node (node (lf 18143888187405) (lf 7600977376260437671960) (lf 18143888187405) (lf 18143888187405)) (node (lf 118211393151111) (lf 122604942032908) (lf 118211393151111) (lf 118211393151111)) (node (lf 16040714415) (lf 846774590507466772) (lf 16040714415) (lf 16040714415)) (lf 3441021)) (node (node (lf 1035927981531652258) (lf 819750793317302316) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 8781650092016033906830) (lf 122606687240230) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16846315739) (lf 5369266212) (lf 16846315739) (lf 16846315739)) (lf 117660831105068)))) (node (node (node (node (lf 1597587) (lf 900827139937992756) (lf 1597587) (lf 1597587)) (node (lf 90068884478223274941366282) (lf 900822184887795756) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 62128917192721) (lf 103360468910140) (lf 62128917192721) (lf 62128917192721)) (node (lf 1007735) (lf 6789203551122010554406) (lf 1007735) (lf 1007735))) (node (node (lf 42333143932939) (lf 7600761199080276983824) (lf 42333143932939) (lf 42333143932939)) (node (lf 12617949362) (lf 981883682330198068) (lf 12617949362) (lf 12617949362)) (node (lf 16980385949) (lf 909801896485879816) (lf 16980385949) (lf 16980385949)) (node (lf 3326245) (lf 909828285167910968) (lf 3326245) (lf 3326245))) (node (node (lf 5838659591) (lf 810731499300421656) (lf 5838659591) (lf 5838659591)) (node (lf 68723570810909) (lf 8265123242996786741326) (lf 68723570810909) (lf 68723570810909)) (node (lf 16577781959) (lf 747674508521160716) (lf 16577781959) (lf 16577781959)) (lf 3342675)) (node (node (lf 221199) (lf 810733698323677212) (lf 221199) (lf 221199)) (node (lf 15638012041) (lf 6375637012) (lf 15638012041) (lf 15638012041)) (node (lf 13724918087124272316468) (lf 1044943972181000212) (lf 13724918087124272316468) (lf 13724918087124272316468)) (lf 927848735286345744))) (node (node (node (lf 2617368583) (lf 900827140340645946) (lf 2617368583) (lf 2617368583)) (node (lf 25841409253391) (lf 1117005965339246636) (lf 25841409253391) (lf 25841409253391)) (node (lf 12618104422856248672278) (lf 7785406532) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 1153058960071049438) (lf 8560181054193896308774) (lf 1153058960071049438) (lf 1153058960071049438))) (node (node (lf 918820095555379338) (lf 7379508356586416799760) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 1107986675685179542) (lf 9150593966940080570422) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 1585337444088922192) (lf 765686708812726280) (lf 1585337444088922192) (lf 1585337444088922192)) (node (lf 3162419) (lf 1044943972181000260) (lf 3162419) (lf 3162419))) (node (node (lf 84626873552489231146975240) (lf 9150368770466037219352) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 516143) (lf 1117015860944175200) (lf 516143) (lf 516143)) (node (lf 1117020816129425608) (lf 8560181039900245147660) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3162467)) (node (node (lf 999887088542466190) (lf 7896017197248293535772) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 8634058123378647646346) (lf 122606686879780) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 9150697582724241866934) (lf 828755793682972708) (lf 9150697582724241866934) (lf 9150697582724241866934)) (lf 918841536568459288))) (node (node (node (lf 40133852274697) (lf 1008918477656555596) (lf 40133852274697) (lf 40133852274697)) (node (lf 92487031319405306755432466) (lf 9150422825756193669166) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1843401) (lf 14965948496) (lf 1843401) (lf 1843401)) (node (lf 3318163) (lf 93463857627178) (lf 3318163) (lf 3318163))) (node (node (lf 1187857) (lf 9298059812248247402512) (lf 1187857) (lf 1187857)) (node (lf 16711622839) (lf 8265060189303468556360) (lf 16711622839) (lf 16711622839)) (node (lf 1990885) (lf 74772294172680) (lf 1990885) (lf 1990885)) (node (lf 3309885) (lf 1044946172009840714) (lf 3309885) (lf 3309885))) (node (node (lf 6107389979) (lf 819738702581776408) (lf 6107389979) (lf 6107389979)) (node (lf 97926681079912863791333380) (lf 122604673859592) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 138554170441932) (lf 7784923156) (lf 138554170441932) (lf 138554170441932)) (lf 3252619)) (node (node (lf 352291) (lf 7896125283639350624284) (lf 352291) (lf 352291)) (node (lf 61028197556295) (lf 7785406500) (lf 61028197556295) (lf 61028197556295)) (node (lf 16712016057) (lf 101160438923300) (lf 16712016057) (lf 16712016057)) (lf 900827138327379996))) (node (node (node (lf 5033271307) (lf 1117015865977405536) (lf 5033271307) (lf 5033271307)) (node (lf 29140480991253) (lf 8265042163909842763828) (lf 29140480991253) (lf 29140480991253)) (node (lf 16846119067) (lf 7305541231908302716936) (lf 16846119067) (lf 16846119067)) (node (lf 3408153) (lf 97861904138290) (lf 3408153) (lf 3408153))) (node (node (lf 5570453523) (lf 9150593946049359642640) (lf 5570453523) (lf 5570453523)) (node (lf 102816351084699) (lf 9298167929425630068808) (lf 102816351084699) (lf 102816351084699)) (node (lf 7852564549) (lf 76970377510924) (lf 7852564549) (lf 7852564549)) (lf 3195211)) (node (node (lf 10478020867438799962132) (lf 9298077831044803428376) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 8486466154191170060422) (lf 1004396184787566604) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1657395039200723048) (lf 846777889042399252) (lf 1657395039200723048) (lf 1657395039200723048)) (lf 3359103)) (node (node (lf 2617548809) (lf 1116988373152940076) (lf 2617548809) (lf 2617548809)) (node (lf 44535523155985) (lf 122606955561002) (lf 44535523155985) (lf 44535523155985)) (node (lf 9298289549712696230074) (lf 108857154650148) (lf 9298289549712696230074) (lf 9298289549712696230074)) (lf 7516741676))))) (node (node (node (node (node (lf 155655) (lf 878304193596047406) (lf 155655) (lf 155655)) (node (lf 3825508361) (lf 927840484519739436) (lf 3825508361) (lf 3825508361)) (node (lf 53331750412305) (lf 1004411580500721714) (lf 53331750412305) (lf 53331750412305)) (node (lf 1711438235534573628) (lf 111058459639844) (lf 1711438235534573628) (lf 1711438235534573628))) (node (node (lf 10403029131) (lf 7379382255796850196496) (lf 10403029131) (lf 10403029131)) (node (lf 64325524332597) (lf 8265060178308352278580) (lf 64325524332597) (lf 64325524332597)) (node (lf 15101288605) (lf 74771354255368) (lf 15101288605) (lf 15101288605)) (node (lf 3391773) (lf 1044932977870307378) (lf 3391773) (lf 3391773))) (node (node (lf 29139004497941) (lf 702645107706527768) (lf 29139004497941) (lf 29139004497941)) (node (lf 1126003273486450842) (lf 927853680941187148) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 7047274567) (lf 765688905285795852) (lf 7047274567) (lf 7047274567)) (lf 3359055)) (node (node (lf 10537361549) (lf 8265105198911463276568) (lf 10537361549) (lf 10537361549)) (node (lf 40136939708425) (lf 891789698409218060) (lf 40136939708425) (lf 40136939708425)) (node (lf 1990771) (lf 1044936275599491092) (lf 1990771) (lf 1990771)) (lf 107214463729699))) (node (node (node (lf 1409392645) (lf 107214464221236) (lf 1409392645) (lf 1409392645)) (node (lf 1053944578863022218) (lf 1008916274136809516) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 63228026216531) (lf 1044957721713770556) (lf 63228026216531) (lf 63228026216531)) (node (lf 115457138689183988937637950) (lf 7453313359374526644262) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 80999653353768227677749252) (lf 819734300642869264) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 101717107957927) (lf 1135006070466281524) (lf 101717107957927) (lf 101717107957927)) (node (lf 1135030266031079580) (lf 6272640657369000624136) (lf 1135030266031079580) (lf 1135030266031079580)) (node (lf 3309867) (lf 891816085010546748) (lf 3309867) (lf 3309867))) (node (node (lf 14429659287) (lf 927825091356885016) (lf 14429659287) (lf 14429659287)) (node (lf 16980091067) (lf 1117005965339525198) (lf 16980091067) (lf 16980091067)) (node (lf 7584161895) (lf 8560054939110678544396) (lf 7584161895) (lf 7584161895)) (lf 3391835)) (node (node (lf 86441664369572614215221262) (lf 927827290380140572) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 58829040082955) (lf 122607894986772) (lf 58829040082955) (lf 58829040082955)) (node (lf 7986896983) (lf 127551134302228) (lf 7986896983) (lf 7986896983)) (lf 107212048302096))) (node (node (node (lf 10134560903) (lf 1116999922454822970) (lf 10134560903) (lf 10134560903)) (node (lf 11745452175) (lf 1117012562409111596) (lf 11745452175) (lf 11745452175)) (node (lf 135804116066455) (lf 1044943972181205062) (lf 135804116066455) (lf 135804116066455)) (node (lf 8658034785) (lf 801734199945347114) (lf 8658034785) (lf 8658034785))) (node (node (lf 5301739535) (lf 810727105280507920) (lf 5301739535) (lf 5301739535)) (node (lf 3825655833) (lf 8265042167208377647162) (lf 3825655833) (lf 3825655833)) (node (lf 2105569) (lf 801715508247674888) (lf 2105569) (lf 2105569)) (node (lf 3424567) (lf 7785283652) (lf 3424567) (lf 3424567))) (node (node (lf 10330428900450345582600) (lf 7527082313574408159256) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 2105529) (lf 14965932095) (lf 2105529) (lf 2105529)) (node (lf 7181262891) (lf 1044912086343893004) (lf 7181262891) (lf 7181262891)) (lf 3375473)) (node (node (lf 6509830169) (lf 9150404801462079504412) (lf 6509830169) (lf 6509830169)) (node (lf 42336231399437) (lf 6375899172) (lf 42336231399437) (lf 42336231399437)) (node (lf 66528306077753) (lf 93463857414180) (lf 66528306077753) (lf 66528306077753)) (lf 1008889885857439768))) (node (node (node (lf 84122371432581) (lf 1008919579315667022) (lf 84122371432581) (lf 84122371432581)) (node (lf 133603213631667) (lf 9150512897748741242926) (lf 133603213631667) (lf 133603213631667)) (node (lf 2039961) (lf 127550328922194) (lf 2039961) (lf 2039961)) (node (lf 3326221) (lf 8560199070791429079082) (lf 3326221) (lf 3326221))) (node (node (lf 10035389081661512728584) (lf 8265069165716397735952) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 1116994424628740248) (lf 8265069196502723313736) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 1892547) (lf 909801896888844296) (lf 1892547) (lf 1892547)) (lf 3195205)) (node (node (lf 14698111123) (lf 9150422813661565763608) (lf 14698111123) (lf 14698111123)) (node (lf 98531217821735768226848834) (lf 74773166702600) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 16913301708) (lf 91267250044948) (lf 16913301708) (lf 16913301708)) (lf 3506553)) (node (node (lf 3557138469) (lf 927827292662120476) (lf 3557138469) (lf 3557138469)) (node (lf 100949364644900102929432590) (lf 1004403883113906214) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 8389615707) (lf 891816085010481188) (lf 8389615707) (lf 8389615707)) (lf 1008913529384468508)))) (node (node (node (node (lf 1204357) (lf 963877534318641198) (lf 1204357) (lf 1204357)) (node (lf 1333122668064718884) (lf 98963563118636) (lf 1333122668064718884) (lf 1333122668064718884)) (node (lf 44535388905489) (lf 1004411580903374904) (lf 44535388905489) (lf 44535388905489)) (node (lf 2105597) (lf 127550328815652) (lf 2105597) (lf 2105597))) (node (node (lf 13624270987) (lf 8264825971336519286800) (lf 13624270987) (lf 13624270987)) (node (lf 33538661720085) (lf 8265069185507607035956) (lf 33538661720085) (lf 33538661720085)) (node (lf 16980336845) (lf 747672307484622856) (lf 16980336845) (lf 16980336845)) (node (lf 3408159) (lf 846777892800528440) (lf 3408159) (lf 3408159))) (node (node (lf 10182836931262867980292) (lf 7379400274593406222360) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 33539064504365) (lf 8265123241897275113548) (lf 33539064504365) (lf 33539064504365)) (node (lf 6912794663) (lf 909804095509135372) (lf 6912794663) (lf 6912794663)) (lf 3211601)) (node (node (lf 12684861581) (lf 1008889886931681304) (lf 12684861581) (lf 12684861581)) (node (lf 57729796874309) (lf 76972189941772) (lf 57729796874309) (lf 57729796874309)) (node (lf 7718199347) (lf 909830483788398612) (lf 7718199347) (lf 7718199347)) (lf 107212047745040))) (node (node (node (lf 4630683653) (lf 918841538581725238) (lf 4630683653) (lf 4630683653)) (node (lf 33538124898317) (lf 927853678659469356) (lf 33538124898317) (lf 33538124898317)) (node (lf 12470404365078690807826) (lf 111057050353732) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 2105567) (lf 846767993974652966) (lf 2105567) (lf 2105567))) (node (node (lf 86321394720907) (lf 963849490866208784) (lf 86321394720907) (lf 86321394720907)) (node (lf 135802102669479) (lf 7527172402059630149686) (lf 135802102669479) (lf 135802102669479)) (node (lf 778327) (lf 7453232278088559411208) (lf 778327) (lf 778327)) (node (lf 3522861) (lf 8560181066288524214332) (lf 3522861) (lf 3522861))) (node (node (lf 14429905047) (lf 1116976278525018136) (lf 14429905047) (lf 14429905047)) (node (lf 12685058205) (lf 981902374027870294) (lf 12685058205) (lf 12685058205)) (node (lf 8121098345) (lf 828739302619283468) (lf 8121098345) (lf 8121098345)) (lf 3375457)) (node (node (lf 1826977) (lf 1116978477548273692) (lf 1826977) (lf 1826977)) (node (lf 99740291233317385788735498) (lf 122608834625556) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16712130775) (lf 846767993437601828) (lf 16712130775) (lf 16712130775)) (lf 89620398571544))) (node (node (node (lf 13355835527) (lf 963880284506996808) (lf 13355835527) (lf 13355835527)) (node (lf 16040452239) (lf 138546787516460) (lf 16040452239) (lf 16040452239)) (node (lf 2040023) (lf 111057050419274) (lf 2040023) (lf 2040023)) (node (lf 2105593) (lf 828755795293700138) (lf 2105593) (lf 2105593))) (node (node (lf 9731956875) (lf 837748703044780048) (lf 9731956875) (lf 9731956875)) (node (lf 8120639541) (lf 981886980865081402) (lf 8120639541) (lf 8120639541)) (node (lf 876647) (lf 828737103596027912) (lf 876647) (lf 876647)) (node (lf 3309881) (lf 108859436433478) (lf 3309881) (lf 3309881))) (node (node (lf 101715631349897) (lf 810731503327019032) (lf 101715631349897) (lf 101715631349897)) (node (lf 581699) (lf 122604673466376) (lf 581699) (lf 581699)) (node (lf 1925291) (lf 97859890610196) (lf 1925291) (lf 1925291)) (lf 3482023)) (node (node (lf 10805780625) (lf 7600959364060951412764) (lf 10805780625) (lf 10805780625)) (node (lf 1679563) (lf 122609103093796) (lf 1679563) (lf 1679563)) (node (lf 13872528070710125199416) (lf 97861903990820) (lf 13872528070710125199416) (lf 13872528070710125199416)) (lf 1116999920173121560))) (node (node (node (lf 7379382255801213173892) (lf 117660831318102) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 8929061901273685835922) (lf 7379517383576880857140) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 67626072694859) (lf 127551134302303) (lf 67626072694859) (lf 67626072694859)) (node (lf 3457297) (lf 1044928579823796266) (lf 3457297) (lf 3457297))) (node (node (lf 88520417976457) (lf 8043744265628499492880) (lf 88520417976457) (lf 88520417976457)) (node (lf 94905178124558541550600218) (lf 8043744296414825070664) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1925283) (lf 74774575972360) (lf 1925283) (lf 1925283)) (lf 3342661)) (node (node (lf 8043618171440365453450) (lf 8265042148516679974936) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 118211393167559) (lf 122604674252808) (lf 118211393167559) (lf 118211393167559)) (node (lf 7449731119) (lf 1044928579017981972) (lf 7449731119) (lf 7449731119)) (lf 3375485)) (node (node (lf 3691372583) (lf 1116978477548830748) (lf 3691372583) (lf 3691372583)) (node (lf 999912930287337614) (lf 1004411579695415334) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16980599019) (lf 103361878130724) (lf 16980599019) (lf 16980599019)) (lf 1135014318951071772)))) (node (node (node (node (lf 1597575) (lf 1116999921649516590) (lf 1597575) (lf 1597575)) (node (lf 32438747504683) (lf 1008906378532012076) (lf 32438747504683) (lf 32438747504683)) (node (lf 62128917192777) (lf 122607895199800) (lf 62128917192777) (lf 62128917192777)) (node (lf 1056887) (lf 6936741474914936373286) (lf 1056887) (lf 1056887))) (node (node (lf 7453250302387237781643) (lf 6641530507245635469328) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 103916265447603) (lf 8265105214304626065460) (lf 103916265447603) (lf 103916265447603)) (node (lf 1843357) (lf 846751500763168776) (lf 1843357) (lf 1843357)) (node (lf 3227941) (lf 1044936275599589432) (lf 3227941) (lf 3227941))) (node (node (lf 1677910023) (lf 9150287705672744402968) (lf 1677910023) (lf 1677910023)) (node (lf 68723570860061) (lf 1117004865827897420) (lf 68723570860061) (lf 68723570860061)) (node (lf 15638257831) (lf 6272640659568023879692) (lf 15638257831) (lf 15638257831)) (lf 3195219)) (node (node (lf 270351) (lf 1134990677303492632) (lf 270351) (lf 270351)) (node (lf 15638012103) (lf 1044957718492545036) (lf 15638012103) (lf 15638012103)) (node (lf 68727597867109) (lf 5369266196) (lf 68727597867109) (lf 68727597867109)) (lf 900827137522073616))) (node (node (node (lf 1105927) (lf 1008913531129298998) (lf 1105927) (lf 1105927)) (node (lf 1351112876580225036) (lf 1117004865827602476) (lf 1351112876580225036) (lf 1351112876580225036)) (node (lf 65426781003847) (lf 6376013892) (lf 65426781003847) (lf 65426781003847)) (node (lf 2023663) (lf 846767997195878438) (lf 2023663) (lf 2023663))) (node (node (lf 112710479126669) (lf 1116971880478507024) (lf 112710479126669) (lf 112710479126669)) (node (lf 828762948696850582) (lf 8265069186607118663734) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 1827031) (lf 6936741458422261956616) (lf 1827031) (lf 1827031)) (node (lf 3457327) (lf 1044938474622959676) (lf 3457327) (lf 3457327))) (node (node (lf 31337759301653) (lf 6862972505321892069400) (lf 31337759301653) (lf 31337759301653)) (node (lf 1135011022429913244) (lf 1008926170815397978) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 1117020816129425608) (lf 8560136003903971360780) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3490145)) (node (node (lf 1237135) (lf 9150368772665060474908) (lf 1237135) (lf 1237135)) (node (lf 120410282221707) (lf 127558314950676) (lf 120410282221707) (lf 120410282221707)) (node (lf 16577781975) (lf 91264834125860) (lf 16577781975) (lf 16577781975)) (lf 878301993096364056))) (node (node (node (lf 7305658333200028598407) (lf 109964249923656) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1425552) (lf 9150395804158429397038) (lf 1425552) (lf 1425552)) (node (lf 15101255833) (lf 111058459811914) (lf 15101255833) (lf 15101255833)) (node (lf 3219847) (lf 846770193803214890) (lf 3219847) (lf 3219847))) (node (node (lf 13892706443) (lf 8265042144118633463824) (lf 13892706443) (lf 13892706443)) (node (lf 12416639157) (lf 9298276008120105762874) (lf 12416639157) (lf 12416639157)) (node (lf 106994141370981130044981282) (lf 8560136001704948105224) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3506491) (lf 1044946171204337738) (lf 3506491) (lf 3506491))) (node (node (lf 1269787) (lf 7379517368183718068248) (lf 1269787) (lf 1269787)) (node (lf 1663171) (lf 1004403881100640264) (lf 1663171) (lf 1663171)) (node (lf 15772246187) (lf 111055640756244) (lf 15772246187) (lf 15772246187)) (lf 3277173)) (node (node (lf 1843361) (lf 9150485866255372320796) (lf 1843361) (lf 1843361)) (node (lf 1695823) (lf 14965948452) (lf 1695823) (lf 1695823)) (node (lf 17249018089) (lf 101159633616932) (lf 17249018089) (lf 17249018089)) (lf 878300893853155356))) (node (node (node (lf 900803498022609028) (lf 119859854573658) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 33538661834789) (lf 7527172400960118521908) (lf 33538661834789) (lf 33538661834789)) (node (lf 12765696389844702937114) (lf 6272523563778688778248) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3293461) (lf 846774591849726002) (lf 3293461) (lf 3293461))) (node (node (lf 720655664502898824) (lf 981863891120898064) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 103916399583387) (lf 981894677446475848) (lf 103916399583387) (lf 103916399583387)) (node (lf 7852597349) (lf 747674506507747340) (lf 7852597349) (lf 7852597349)) (lf 3260743)) (node (node (lf 33537050976269) (lf 8265060162915189489688) (lf 33537050976269) (lf 33537050976269)) (node (lf 8486466157489772093634) (lf 747674510333100044) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1076488969238724782) (lf 97861903990804) (lf 1076488969238724782) (lf 1076488969238724782)) (lf 3473789)) (node (node (lf 1035923583015338118) (lf 927837185984806956) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 44535523156041) (lf 1044957720237375526) (lf 44535523156041) (lf 44535523156041)) (node (lf 16846250203) (lf 127550328700964) (lf 16846250203) (lf 16846250203)) (lf 123156241842220)))) (node (node (node (node (lf 7158066364012550996100) (lf 918841538447507508) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 90068884532266470469812234) (lf 102262098051116) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 101553901350691461298487368) (lf 122608163520572) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 1007727) (lf 801732000922091558) (lf 1007727) (lf 1007727))) (node (node (lf 24740957921293) (lf 8264843985735028801552) (lf 24740957921293) (lf 24740957921293)) (node (lf 12617973941) (lf 9150566944242804670516) (lf 12617973941) (lf 12617973941)) (node (lf 2072781) (lf 74772159692808) (lf 2072781) (lf 2072781)) (node (lf 3162407) (lf 8560199078488010473528) (lf 3162407) (lf 3162407))) (node (node (lf 5838921751) (lf 819738698689380376) (lf 5838921751) (lf 5838921751)) (node (lf 68723570745373) (lf 981897975981359182) (lf 68723570745373) (lf 68723570745373)) (node (lf 16577781927) (lf 8560036924712169029644) (lf 16577781927) (lf 16577781927)) (lf 3359063)) (node (node (lf 188431) (lf 819740897712635932) (lf 188431) (lf 188431)) (node (lf 127556839325832) (lf 14965571604) (lf 127556839325832) (lf 127556839325832)) (node (lf 13724936101522781798452) (lf 108859436351508) (lf 13724936101522781798452) (lf 13724936101522781798452)) (lf 963877532305375248))) (node (node (node (lf 4764852231) (lf 927848738104918074) (lf 4764852231) (lf 4764852231)) (node (lf 11142328850567594852390) (lf 1008923970718318636) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 12618104422856248573974) (lf 14966227012) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 8658067577) (lf 8560199068592405823526) (lf 8658067577) (lf 8658067577))) (node (node (lf 918820095354028164) (lf 7527082309176361648144) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 1107986125593821334) (lf 1116992771199991862) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1585320401457250336) (lf 8560054936911655288840) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3277107) (lf 108859436351556) (lf 3277107) (lf 3277107))) (node (node (lf 10330320810210796666888) (lf 9297942723055982067736) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 1548473) (lf 1135030259722092640) (lf 1548473) (lf 1548473)) (node (lf 136355080093896) (lf 8560199054298754662412) (lf 136355080093896) (lf 136355080093896)) (lf 3260771)) (node (node (lf 2214830105) (lf 810733702350274588) (lf 2214830105) (lf 2214830105)) (node (lf 8634058124478159274122) (lf 122606955348004) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 2039929) (lf 846770192460890148) (lf 2039929) (lf 2039929)) (lf 927848735823216664))) (node (node (node (lf 4899086345) (lf 1008918479804039244) (lf 4899086345) (lf 4899086345)) (node (lf 92487031319406406267060242) (lf 7527172397661583638574) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 2040033) (lf 127550328922192) (lf 2040033) (lf 2040033)) (node (lf 3326211) (lf 1044928579018194986) (lf 3326211) (lf 3326211))) (node (node (lf 44531361882121) (lf 7600977371862391160848) (lf 44531361882121) (lf 44531361882121)) (node (lf 136901614297241) (lf 918844282663174216) (lf 136901614297241) (lf 136901614297241)) (node (lf 1876163) (lf 1044909887320522760) (lf 1876163) (lf 1876163)) (node (lf 3326269) (lf 127550328815696) (lf 3326269) (lf 3326269))) (node (node (lf 10537361555) (lf 9150404799263056248856) (lf 10537361555) (lf 10537361555)) (node (lf 11953940559313576148996) (lf 1004411577682149384) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16913350884) (lf 828753594659684372) (lf 16913350884) (lf 16913350884)) (lf 3375481)) (node (node (lf 417827) (lf 8265060165114212745244) (lf 417827) (lf 417827)) (node (lf 43435743043599) (lf 14966226980) (lf 43435743043599) (lf 43435743043599)) (node (lf 1153058410315186360) (lf 101160573141028) (lf 1153058410315186360) (lf 1153058410315186360)) (lf 918841536836894748))) (node (node (node (lf 2885804043) (lf 1135030262339436640) (lf 2885804043) (lf 2885804043)) (node (lf 64324987412517) (lf 900818889037381684) (lf 64324987412517) (lf 64324987412517)) (node (lf 1126021967331803290) (lf 630578719991365640) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3424537) (lf 1044932977064706098) (lf 3424537) (lf 3424537))) (node (node (lf 12013723795) (lf 9298167898639304491024) (lf 12013723795) (lf 12013723795)) (node (lf 138001260109995) (lf 1117002666804641864) (lf 138001260109995) (lf 138001260109995)) (node (lf 7852564517) (lf 76971182817292) (lf 7852564517) (lf 7852564517)) (lf 3260747)) (node (node (lf 10478020867438799962124) (lf 8265069170114444247064) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 8486466157489704943750) (lf 1004403881369075724) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1657386792662138960) (lf 101159633616916) (lf 1657386792662138960) (lf 1657386792662138960)) (lf 3383707)) (node (node (lf 7046750245) (lf 819754091852234796) (lf 7046750245) (lf 7046750245)) (node (lf 53331750412361) (lf 1004411579963850794) (lf 53331750412361) (lf 53331750412361)) (node (lf 2072701) (lf 1044943972181000228) (lf 2072701) (lf 2072701)) (lf 13087146028))))))
set_option maxRecDepth 524288 in
private def p23852 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3c62396c4ff1e491ca60198f228dc700bc79841e383c63c22120c33d048108760ee821c875f0d441d74367869e0d9a1b6c34f06d90a9619d82a483e3076c0f84243867a090a1d6c351075908fe19e823e83d707640f5425f83be097a12ec1df04b90d761a6835c88630d4c2184369869e0da21b5c34f06d510b61a9842c885f0d4c2174477895a11da1f2c4b107c91a36371868c8db31b8c36c46cd8dc61b3235dc6e30d751abe37186ae8d471b8c35146738dc619ca0d3c739034d1a2639c86888e0b1ce4382470d8e721c32370c7390e5119c639c86708d071ce434140098dc2002236fc6e10dbd1a76370869c8ccf1b8433346c38dc21b0a389c72d0e251c6e396871a8e9b1d3c3a6470b8e9e1c2a35bc74f0d6d1aae3a786aa8e431d8c39047458ee61dc2393c7730e4d1c0e3b987028da71dcc36946a98ee61aa239fc77f0e7d197e3bf865e8e4b1dfc392471f8efe1c7a383c77f0e0d1b463bf86d08d8b1dfc36247438e8a1d5a36dc7450db51c463ae87108ccb1d74332470f8eda1c3a39ec76b0e79194e3b586528e2b1dac38a46278f02189a3a0c7830c4d1cfe3be862689af1cfc26b473d8e7a135a349c74309ad1a463a084d6834f1a440d3468d8d26069a32fc68d034d002632f80088cb3196400446538ca60022176c33905d90bbe19c82ee88eb12b423a443b895e10ea21ec4af087910fe257843e87cf12c41f34ee9881a3ba21d5c35107550ea61a883a888670d4c21944c18956130225ec4ab097912fe25584be9f2f078c7cd4f7783c23dda7b4c2e11ed1130e0e484c29ebf151c7af4f3b86ae3cea78ec34d1e393cce19c8f329e5f0d3c79743f589720fd2110c1e3044108960f182248447078c11143bf86ae0efa1dcc35707710fbe25c83ee87db12e41f643f389720fca0fcc1e103f107d60f081f4844f078c113426b83ca09aa0f9c1e103e50df61aa837c889312dc224426f83ca09ba134c1e504d109b60f2826c8453078c114437f86aa0dfa1bdc35506f50dde1aa837686f30d541bc43bb86ae0eea1dec357077911fe25a847e9f270d547cb42df85be3e4a331c1e30cc518162c486049f5b05047d5c7330cff1d8c33f468f8d1e069a7d4c02f06bd3e9e7ae835e9f4b03ec7c046a18ec61a82391c7390e451b1e3b186c69f4712845454fa18b3a0d7c37687589f3f03e47c04f9d89262a8a7cdc247011a089233bc6770eb13e6628f85170bbd3e5e02a852106fd0d7e1a6835e9f2b139c00b81f69f2716c47c8c12505753d162088f449f1f140c29e468b8dc61a2a7c6c1cf02a93e2e2f98304898b12ac2624f89824a0ada7c3c7330ec31d8c3b04f858a2e14e27c1c24504453e061a6802f021a3d741af4f7f835206c40aa4f7d8022005c0364f7b9eea3dda7bcc01500d93dde02481f89eeb147c28d863c84b7077c12d4f738be60c1a7b8c64d06913dbe15e8125025601ca7b6cebf1d860f647634f6b83c2145c0fa4f6983a23bf619883488d633bf43584f67818a090a7b2c5f30611198e2ab8095044d087e331821e8437077403d821a843f077403d821e9ec723444e6809f14453d861c984f906bd198e35286628d4f0d442a386a71ebf0774041821e8ddb1cb4376467581f600b414a8f190cea043233bc72d0ced3d7637786798dc219e27adc4e309ca17f277ac5211de91946281851701810fc625980d507e1075e32881d706913d662b686609eaf1dc43b987489eab15b42c044c38956192420e84c29ea71a9434a4f518182192c31e45d986aa12e425b837e8ba7174c2ec863c9e9f020c10e46bd8ed61af27a6c1cf1e97035407b42a386760a8a7a4c02506b93d1e1aa804f01b60dfa7a2c41d080a237a79ac77f0d6105ee25584c302f61a1e39885ef8ee61a1a2f6c5a51e6903062f785ed09e502f605e800d018107de0f081f69deb078477a4f43833a03927a0c15b08ed3cfe2b685829e7b15b40f782429e0f12e406d8f069e77022c1de4f398a063cde2a685608e6f1ce439b4f35867607bc2b68243033e0a92799c5eb02ba0bb2798c28101f2043a797c50f00860db2796c71f0efe19ea795c6550dc93ca6309856286b30d341ac4f27806603c405d4f2583b20a4411581ea86c30d341b04f23831603bc05c465b8cb61d5c2cf4f218b7604bc15d46fb8df61dac3724f1f8df61dac34a4f1d89fa00bc1b04f1b81f6043a78cc4ff052a07aa78bc1c3034e1304346877f0e5d19d634c87450ce93c5608d85a31e270514788c5cd0d061ce43b34f0f867604642d282a500ef1734362877f0ebd01d603b800b00e93c362e885d70c793c2e1ab8557012a0eea784c089048a0892783c57507e13c1625c857507e93c0e25c83f08df31cb437c4f01848a095a77fc6270b061df477ec77f0e8d1bc63b586fa8cab195437846a58ed61a9238cc6570df9049e09381bc8e03196c38c46f38a0e0daa35fc65b0d7d195e32b86f28d4f0eb4353865d8cba1c0234fc76b0d3d3bee0e384ab0826016c2618ef981d219be39a85678e9e19ba2b1c56709b6158a091c12b0252007a090c1230242007a77bc0a307993bd602a81f89de7068c0ce85e905de181c778c6d10efe1dba777c56d0822192425681c90986198639a86610e9a1602776c09f01c13bae56e841d11a13ba620b840116093b9e57c841311b13b96206841107f62b9a1adc34d06b5) (q (ReplayFast.packedGroup 6 0x402e32481c91eb21312804c5b30c79401e2c8863c848315bc120423589863be439887350d521d3411a820b0afd4016062856d10553d0e0e080a109861cd42b380e5033e1cc42f78f430e9a1ccc3638ef90c92011c5088efb063e25442c0857f155207443108205041a3dc41528a7185b629c27a4c3171e91400e06280e4a003190c26247638e6a1d342b3872f1e6a03142b68f3f0ec608140734fff8c660c227fec1591ff717a41774ff98a9e088a093c4b7024d3fde390843e9feb01740734ff3839201747f8c4c51fdf3eac0a2466d8cfe19b27f6c69d0ddd3bb602e8eec9fd706dc0aa4fe98bd60e8c23b4fe7819a0f9a7f2c5fb08fd16160e1841d013e130c2c28735033a159c0724fe38b52047c21f4f498bd2190c7a445e18c82056c2f383a30c0e178423b477b8c0e1a2e345877a9fc3057423b4fdf824a0af27eec5171fb701240fb4f439e8605fa7e8c11b02893f2e2b583e49f6314841be4f41836603da2f0c6e10ef1011e2f08333008d1866298857e808f27042f08619061a0c9c24c8aa31f62011c5528a7502b22324508809f0b0b070c7e84047861a011c55286190bc228441938a7509322a8c0e1864902b23f642c28f409f631784508832714ea0c340238aa50c32270424c8aa3083a23242c281c30c9205647e58f418d721b5c3a882ef0c3e09542be8a5703fe08fa779c3b5012d178655286191552178424d8aa3061a0c945088a751de63ec452b82551e8223227ebc3b11e0d3f167de85809e8319047a084c29f6317a43be856d042e3d3e3a38f350da23f141204ef38c821074464825514ae15b43a4c2170bd2181c779876f1e6a09022f0caa51552190418689c10bc21d2455181c31e8213123a4c5e1154a18645548641061a117454085310afe1d243a284831f61178655286190bc22a0420b8f9c8eef179c32086070ef21ddc370874d08ee15f41d0856907e117864e08aa50c322aa4320830d066e117455181c3080a2a4c26087310e8a181c2f085e7153e0ec40b6847e9e4b3c940e185e71e9d3f563bc8fcb8e6e130230ccfcb0ac63f6c5528a810a622a2c2068a11014a15fc3a886710c3223240e0805f01d11866508832714ea0c345528a8b150214c4206857f0e921aa411b8585842e3f522bfc5850c3215fa7e5ca8b154a1174551864908223f5c5548fcb1fb70ccc4e04fd98e6e13127e5c30d03863f2c2624fd7882219241868f4109793f5612a8a569e831cc439a87450e9a181c30f8580808f011c1998f409fa73c1c12b4fd189861a1e343817e9f9f159c0734fcd9f7a160a7e5c7310bde0c9c5088a75014a3f260ac817e9e8327047a08aa3008e127c5458a11014a3f240e1830d064e29d455281590c9205fc34384c49f9310445524fc78ca61b927a0c495008d04fe0cf813e9ddb03a4293c5670e6a1312023c527008e2aa41868325142229d42f48eed1546190c7a088c9083207247a484c49f8b06741774fc3808a01c2776c46115523bb4551864312a2071c26087310e8a149c186832514ea3f062f486069ddb011c4a880610a4e0e04554830d064a284453a8f41119201d47764fbf8ad6160a293c9c1008e2aa42938aa30c86070c7df88c90832017c2628a110e6a027c2b380e89f7f190c12a8aa514ae105c3be8fbd898a1dc639b87508a4f118429346738ce6039a293c04712a2270455485271546190c0df84c10e6a1d342b38a110ee2105c5524771837e3d9c46482551f79149e55489c1008e0e04186852700ea09545528a1114ae1904298856d0afa1d2435487450472181c05285e70ee1149e4a88061061a27044a881bf0902124c2938c9f153e2a2c3958c9902b60f24345817e9f7b2a9452b85311e7d3eee2b782429f73145c7bb4fb781ce19cc2c14fb38e021baa54dc3c71be9149e2408493193e326454f8a8b0bce0f0c3a7404795021194023852712a21194540460587aa02f2293caa913823ecc55181c30c86149c2f18a81061a11342608a9b0e661cc408d85a70e421d14302843c9f6b19bc0734fb388ba2a027d8ca9f1f5f179c3034f9b8dda1a427c1c73f0e5d3dee32f872e9ecf016c04f80e88a4f2a042328527008f2a045548f6712a10116022804703793d9e1928a750bd228441868f411192071422e8aa31ec3190c7a7c4c11e931cc43a286069ddb063c24d8eed18e53d067a0864115493d062f4825514ae085c11986070d5e1dea798c5030a71149e54084650a4d3c962448a9e9df3107477c84c29e47069c3a0482b81ca1604339c6730ea5149e540882b00b22544554852713811dc65458483153d149e0df830d08ba2a8c32184c10e621cd42f786a90e8a159c3a685271192284404f8771033a05fa78cc01300d920ae4a88aa9138206fc540830d08ba11345518a9b0c86046c26087330e621cd433f86a90e8a1d3429388c900b604fc0828c99194a20a627e8fa08a4f20ac414825514ae2a94508856d046618242be821909ee1674293874309ad3c5e2818f849e1f179c3a74f09818e039a776c0a315151e0e32184c08db30bbc36c873a8f0312ac78b477f83c23dea0bdc1c302f517b616485ec8efb19047aa477385963c3a3b8c1c11dd91db60128f608d4f020c353476b83c23e0a3b1c33d1ecd19460f086508ceb076433a475d869a3d223abc5471e9d1d3e2568f408de70d3c3794739805a) (ReplayFast.packedGroup 6 0x30ec21b8c5518d203ec5c980ca8213136483340cb987600bc0848b9707aa31c425984b501963c740b886ef094e19e4309810d0526309a630c3c706c104266388bb718c2009c63480fb021230ea853c0fb051a0432630c43718aa0f1463050a586c23fb43495077a0ee1bba851c4b520a5428617483369e4712d425c80950aae0efa21bc3cf21390f7621c843707be0f7479141099e3a1bbc33c8bdb0219032e5db8c3b18d231c40178f1d01f60422064c0c90196194a5edc29517b519de33b859e84830334120509f8732425a84cc1c31f992e6e0188bda82133d740844b93878631825c0c649083a130c5bec7710b0518d65cb909f213213e48508b7f0c6a2dd40ff820b16f22d340248b8116ea00c414e82a7173607cc122835f16fa1bbc34e872c8c6b18d45a6820b16e918d65ba803116ea07fc5bc90a116fe054c84f8b81213213e45b9828f0c6a16fc5cd8fa10b122e4a31acb810c6a06d4173835f0dde1a74349822b054e2df4183854f0ed5427e84f90a184122dd284fc33f16fd2e265c48f9316f1427625a84b9213715341dc5099896e12e41c08393070a2d345c4909780960de2304c6430c11409e2fd816d061117262e48f8709813ec602a8fb086570cac7b95025a04e40944e74f4183523d0284ac24503ed424e2c6858f05d942262a79088a12314541bd508f89d6089a846c28104b9422e148823103d542261788226a10f0a4c0bb8f1aa10b153c2b05083848a3d0a840c54d077541fe27181f6a0fb155c1de432d865a09b283dc507071a00ec1b55079854e07e283bc679021941d60498095061140662dd90188d2700c40f5407f84ba1b0c349403d83b601fc01e8008a0e71bb478e5071801e006405d506f802602ea836c36307e541ae2e3859ca0a70f4c829506987b20daa38cc71907591be637c86908def196c37b506789c61592832c4d909c61582831cf9b06bd418603d80aaa0bf155c04a8228a0bb151c1d64fd99fb21b2a82dc0fb0b1210c282cc7010ded415e25880cd034d415638d869aa0a7153479d43678a0e0d9a828c04b06f91a5e05586658cca1a5a1b6c03b06d9413e2c780fd086141363a1859ca09701240f95049867217a439f5047a08e4124573840911ad412620e840511a5411e46c8ae9080e2be2803c593200d41166c28ea3052a3772821c52d0afd41062d1811b087d40fe2d1811b0c8e071c0a0867b0d061c7c3b3843f0b9a0d8c81ec525073d40ee06780d1003d057e0b0815f2073019c031801ea06f056481ac5e905d9406e0e48407203540ce0e48419098940c62d4811f05493ff618f82171ff940be08d85a3087940b612c829ca0571014493477b862e1dea814c7330e6a1d843a685cd0c4215ea366c6cd0e752bae091801f04c60aea4a8c951082e10145755027882e0ffc4f35025880a2752811c1c302b61a1e34384c0a0030b2c8005021859604642d282a4a03f14bc3b94fbf8a5e3efa80cc12f089140460e38144a01b168c2e4500182323fde3238ff1838e3fc27f0c16303793ed60b183089f470174808495195fe0ffc5934901844a15c44a848eb91d62cf44808407164d23ae475841d08122c8a475c8fd080a23aa7cec57501b60fca779c0d71de52a7e08f8a9e9eab02247a1c54f04493c96196900c9ddf1b44177466f8bd63f822a0c411082e2b8229fc53f09b21502072c413200219bc07246bf8c92072435f45278392149c0734aa98956046c7bd84c4954b01740a24aa3820e06fc0be470b8e161cd254fc5a905451c260e0809f105519b67fb8708827b19b409e4a9382ce06f2545c5e90bce2b42540c68b02fd1dee0ac85e90ef605fa53ac05b1f6929c6350821094af02ac11ac6670ddd011e11a8a571516011c5528411203d295e250823494230dbc1f649c1808a01b24a8c5571e05232628e837c8eef11ec0de46598e9a15f211ac2351382196455184950ac628445528aa9063e011c241845d153e2a040ad84010a621ddc5494659808e2a942088a8b0cb2127c5544659954a190c4e0804708222a2c508831f1e4908d64648aa5008e107420a8aa309262a2a023c235154a095452b856d067a19640e5804714ea12747b88aa30c9216043a88737098a065c0e3901514e2254253ac65915523e8c11a8aa504aa295c3be87510e6e190425e4659938219645529019046a070c7aa46599552158c4e0865903863e7232cc65920023e7232cc2350e6a1d3412a8a570efa2a9211ac8c91dde3d0c24e8aa30392284402384a509222a2c54f80a3154a196453a82350c16058c10a8308a03f125c551500b99da327c0ff8cb09e873bbc5548f431f472a8c24d85629e872a9432188c903923bbc26287350e9a1cc43818a112016160452b856b15263c1c1d08ef71f453bbe5528eef1552406446489c11e862a2c12b8a11013e070426187350ace03940638a93203b0f3c7834eef942223244e0809f008e0c7c69a80bd008e2844464809f063e0f5469a465989861cbc39285eb02ba3fa477784771526196452b47278e4e1cc280dc0c701c9406624a8aa2a02f3fb41af46bf8ad6031c415465987423c1a08bc71f0e5e131208ac117022a096c35f86589ff705647fd50158ada3cf43588580a027057c0b0801e9eab192426287350e9a09547aa8a569ff70c5c7fd501182320512807c1bd0562094a806c1631ec9))) (q (ReplayFast.packedGroup 6 0x89a868cfad0989063e0c780bca19f128c05e4f838bd63e0a3f6c7ed098943362d285cca1230e6c0259090a197101c51d50c99f0e13122bdc57b0b9a431e3b0874a9f6b0c247da8169017d431608d8ff0a187012c1bd50c18b1603e412e4be181f22f8285fc013044942f604882249553071c5544eed838a3bb27b3c1c11ecd41ae27b906a8d7f102435f4fa3838a3e8a7f9c4191fe54236288908ca177070c2604c61805631825dec4f91779415e19e90569fd305747f450b7863e161279ec33d1e7940de28090b69ed30c5c81b476d869a1db239cc1d90e712fde3268f688a5714ac5fb50b780620d72858c389071e37c2634c4f918d12fe62808bf8a12b1444289863ca08f145c84a42a38b4a0a8a75ecebd208d42b603082c72021429627384df0a6d427e02983789d7b3af484f840308362c8284fcebd11ce100447d508d8a92140c2794ebd8832105c1ff88e89d7714641bd4ce5809e06f2671cce30832105c20588e299c7338c47d840d11c1338e20d840f1621336666c8ce31d7a0e346724ce399b2338c66d838919bd336666c8ebd1d76339266ccce319b13aee75e83951d75421e705838b1bfd33966728ec49d7b0e4475e4dfb870a0e3c6fd4ecf9d9e0e141c18ee29d9f3b541c78ecea0f741ec13e82951d0941ee6d2827f1aed41e683c8e87052a35e283cc27f04fa369a75ec393070e3b32672c39507163af2671cce519da0e146714ce5871e0e0c6724f53a00e09b23e1c4b901aa06f23e0c7c10f8613ca5ffc57109e52fe601890a4952712d45494bf1839602dc7a54bef839a0d225c0c56b170105fe0ad817e97d3070c0be417f838605fa5f1c64720192f862c5825a822f191c0e38117205d2ef61c28fa8976f10145124ba5848a0bc47ed84e304452e5e38f875e972713ac2af473d80661cf25bcc64720452d6619f8b588e7b0124858452b8a4a2d3c10e8bed070a14ac27c835f0dd61d0c377867917ea2fe439e8b79052a2ef25bcc589096612d478d859f094f05c42ff84a68e7b08745f683850a5613e41af86e517ea2fe42c4843717e21bbc33c86f10d7a195439e83c107aa127c2508b7917e6421c03e83d917d241ec37983ad16a600dc2a1854717c22e4c19b8223044e09c412a800d1f0204cc0364b938e7a0ba4178908d17c52e2617883368eaf04cc5cb473d81f62fd2349c019001e02e2295c031177914a60ec87391ea61d5a10ec21d09a312dc25c8692843b087410590b8843b2e4c2688bdb043913462c490ba843b14945a78bcb0a522fbc0248b93179614ac35e829509a207cc27b821d09c6132c1228bff185a00b40ec84b509720d3439e85471882427c1dc8b89078208b41b08fed0e7114ae27b86e50eaa14ac0168295185a0d7c2ecc5330b3908762ec8bcb043a2edc5d28529841242da10ec5d917de01240dc863904b2087415d81f8843b17645f78f771fb608745e54505806603c4038421d8a5600b413e84fb04762fbc2828b89048a2ffc116807b03d61a5435286bd043a134c268450580662fbc02490ac8997149428285090a0e14a485c85d909962d3a5d2c5d92181132e28485070a5242e4265850517de2e9413e8289176e42fc85b4fa1802a09aa603c2a704d6005483c4bb7896e12e485e44cb89962eda294c20b1749132e283850909962e4a268c2a1054e301c07c825a899714ac01784cb09a214a2295c525169d14a629585291f4143065f790bf809241e285ecc071f262f8a85dc4b709722fd47c98c44a17312dc25c8b5f1f262d4a85bc4b70972303c7c98be6971312dc25c8b88a16b07fc1058b52974b12dc25c8ba4a167022411250b181e201b231ac63517092d3e12f80cb16e62e7c10481ff04162e9c5d08b4f215f012401990ad81e242a60a9806ca13f12d425c808b077d3be60e48ef8a13b1bbc333906084bf10dc12f4f7b84620a443704f7987b211c2638c361015b08d40564c6987261d7261dc4f9187531562a7822698770d745d6c393070a0e3c6218bdb16c92e9628485070d272ef47c98bca84bf032c5d88c3b00fa31545d684f900560f1c1c2835d0dca195435e86f117660f641b58471075a001c01b8ba109a6150c2a38ba3048a1dac0f982e90542097c5cf8ba5054e1a4a62ac0cb175e12e425b8f9317b62e841028b4e987712dc25c85090a0e2e847c98bae97b712dc25c909e976f12dc25c85090a0e2fb47c98c2c97370d8c1cf4b93896e12e45fc8f9318952d262a7855e93db19247e246e189f600a40f5469384122e9a33bc5010d2515160078f7888e3010c287836a87c3162433b8f1a819730ec06583c1213a2e4c62a40cb98762e6c63884fd06c21bac3a18c690b122edc0658bdb0b39032e0658c7118d2162427e83610dca1c545db80fb0862046c854834d169212cc2d183e1051a1664083843718aa11c42a286e113d3071c32384c10fdb3e1c2e646e1962a128c4ef4545896612a425c849f094227b44f487ed038e191c26080c91ef50f86065858909fa0d84372871501f610c42d1811b0dd61d0c37786790de22d242548f1b0b3e06fc2f3863f07c20b4c2e643e182b61d9c3af86e1034e1cfc3a7808107c215141d650ab807e194a854cc6918e213f41b086e50e2a162421980fb176d419e08d81c70c863eb42604c2785a63c525cbc5bf08d9176602585d88cb7196c37540cb976e) (q (ReplayFast.packedGroup 6 0xe7c26c80f3232a03ac2ad84dd09ea0e042ff82710c663d548b083311ee20f5c1f482d7053a43241748fb50042402c655835306421b7436d86ed0d320d7c0f58ca19bee36c41028c9886a744bc1a9822b0a1332fc0ff8ca686a732846478c911946327464c8ca506a616240ed85090a8e418a8bcc5890b3d32ae8bc8cd7192e07fc6555179a2f237b41028daea2f307f41058e34a25f32bc115912f1b6a36c42a3808306be0f0c8b1c6fb075944be0ee8205007238146fb8d5b1c1e0d44041835f01f63f1a894c5112167140c29d463b89c2137c26e863b1e4a02cc0578187053a06f407f812304dd407e8b18adc9963407c8598cb1193d42ce10082071b6d407e7148ddd03fa333a2b8c5711e76459a805d12f201532c60fd8cb0997b3a5466783931d4102fe1ea8255017d32b61fc8ae8817f03cc2a4856109b2465428184a301d642cc8b083d706622fdc7b89129092a122c16082d7017e414c14e82e904b232f45308ab10c9232b452f8ae112d62abc0f7901e995b32b4208912e956327544b88aff1566070c323917894c325bc5308ab115f62be40f78645203d32f66698cbd2325465612681f506620b5c7b85193a326465c8ca8cbea32f14cc2988b16a32b328c674822b0d4d464e8978caf19a601841ca8391124a08ac6fb4e5f9b320e446454caf995e08141058da8995f37240fe8e1a995b402c72f8cad03fe32741e18c98995b32bc1e18caca25f44bc8c8c205041636da897ce0b03fa390a65eccbd2016103472f8533071e29ac55f81ef1959397e66f83c319d132f60308cbd081a0e541c8895d127607bc71d4cbda20207f41058e429973397c65c8cbf071e32f272fd12f072a397a669d19119ae334c1c78cd4a32346441ca83931d51464675583911d6545c60f29170a31f00bc414518d9d9e0e3c1c48e90a31319248c4518b8daa1adc120518988223f128c3c52d0b05458e7728af8817f122c2b885731e7643d41f780bf21c6003c8b15185880a2b628c1d10b23031dc42bf517f842e08fa72fc3911cbd45f62028fc4a2f70a94364823ea2f3445436684c0a18f431c2be514b87aa03da7b9cf8b22963dca87cc1ab036e03da21dc5a308751a2e3458606a19343e4137495192a22cf4591840115f53a761e38e9c97c7191c8648be29ff70b440cd4ef19de23fea364c6b70d9145de1fe8b20a2eb0a3c6d251738a9215728b8d0f9003d45be32385a30fd945b6019806e86eb072432384190fd9015e1ba8056a23b45b488e896ea2db105c200897ea1f318ec07f90f889d313a42778576a2930d548a4516b9d0a09dc7064e779bd639dc13f8eb4a2d314641bf514986ae45248b3c0d507dd459628c8376a2c313648b0516382de1f0a8b0c4db0aed457e0ad815915a145262739148a2bb021c04281bca2b7013c1bd51038b460d94881843ea2b302440de5157823e45428aac00b002602fa8a9c63f09813bc67788fc09f0712ac7c190baa2a3056c3c0514f8aa2088a88ec40512d91e4e3c982cb0f151c2e1ff83650e1613127f3c5110a751c2e3858fe69edf3f6c7b74ebf9d7e44728a6c4e509d615da85ec2bb057204ac0fb4305860a42f4183514b82d208920cdc643020e066a8a4c4ed0aed451e2a4855ea28b14641cf514383c2079415c50b38aa242ca8a0c49f0ff1066e0df84c10e661cc433f85ef0336050289fc5110a712ffe28885368ff315242b047b18ae62ffa239c47307c9173e2e7911a8f5f1ebc3d884f28fef1fdc3fc84f28b9f168c38f875f0b99172e2e786170b9544f633a8edea277190c25e5023814a408a89cc08d044942b608c90ac87cf033408f83e68d171a2c0be4b9b80b22e6a7eacfd51f81051e052814687cf0d942d483e6a26f40642364ecf9d423a641c28e949d7f3b3c76583891d7d44d60df8f1485e30bc411151338c8e1312898c0a113453eb67d684bea25f39a41c98e5ca25b04bc15f512b83de1dca304c1bf0c7e3f5430451298c5a18dc17185dea2131074884512585ba177a884c405115941e683c9109224a384a83dd07b1c1a35641408dcea24f369c1c78d9a9a8b350c2e38d44a24b0a0414a8dd0a2470e0c6fb5107882e441a336c327066209b21f3c66d07cd44866fd8e0a9e5b3cb40a2511f8b8e3fda2bdc6450af544767678ec69bf737ec6fa511b8236443a88cc2610655445e0528fc8a22b04641514fc983860c4c7e45113964e2cf41fc8b16a223191c7ec510f86ca168c21f4fd9838e3f62886c6490989442e32484bca21341e46ad51078a5a3f32882c6c70549440e0cf83e69fb33f648104df187260e346f85101993e37d41c98e0a828f041c0a350ff80620d8287ec2fd037943ee2d282cb0b993f363248fcca1f304040de50f581aa43d287bc401082e28e287ac08701161f0c87183eea1e703ec21850f1825e0af2877c417116543864638403152101de03b903095031b141524193820243820c1c15b15023eba0c0c5dd0a7d051e0c081930305050e0a381950285066e0cd817ca1db0a545fc50eb9522231c2038aa0a1d3112423650d9810e43623a9c6470fd91abe3578752a1af01540fb4fa380a2435a788c5a51e223e8a873c8e911f60fe447150e58b324032871c05308860df2870c2f304d9437e006801300e5437632390db838e131286cc1850171435e15681f8a1ab03243aa50d385ee) (ReplayFast.packedGroup 6 0x2dde19f8c0a96cf0f4c374c08b017513d6374842f01de13d45b38bdd005e2e725b3cbd50dd31ba421780ef187a2ddc1e0856316ee0f0c1e08c2509ea00c45ee8b9109ea00c45ee80f104162d9a612cc25219e2e2a612c4f500622f7426d8b911e762dee24880bc96ef13d40188bdd09b60d748d586e50dde0374378869d18ae158c6248c6b184a02f43968b7b012a2dda624c56318d602f45c584b1095a3122635c4ad0956124424e8b0e98af136c25884ad07aa0f3c5c58c49875601e40418b7796f6089412281ff16ed30f627a80ef00622f741e4835d0dca1bbc378869d1ef630646278c25879e3ca46124c19896212b48d746e9885e03bc3744bd98dca0d62374c4f517b200c45ee86e897b3140c5ec4bdd86be3ecc5dc46e98a06319a216c6e906b103be26d84f509b212b425783810a062f741c8838f07062dac62390c321c6012c6338589085a1c043758c19187a03bc78e8bb481df0f041e483c3172a314c077847b1e7530662578589095a10b438e86790266054c5da8c19005e429a61ed16d00de2e5401083c906c12f762818c39186e13d45e38589095a12bc21687150eaa2eac2ecc2950bb103be07787c29773162425684af08592e66024904696db162425684af0e2a10b2217c42f16da30f41c791b096db30f42178381235a0f042548391071e0e0c1e483c316da31bc6248b9918ae145484883e920a21534829844108f218f4307855c885f2ee425684af187a00bc63580fb085e1c043758bdd06bd0d9e25884af06cd46c62818c6ea35f01f41d551ad977230f40178c6b235a1c04375836117bb14045ee51ad895a12bc07d842ea35712c425590370dd210822c7c58f04b5453e20e8409151d417e8a7905f1e0544c62d8863c984f071402d8c26a0fb025483e508780aa46aa6f8c0a32261326e64d8df1210d46ae290837a9937328c64c8385193546a64b5805b11a11ba638886e88bf33cec2fc855706113eee0668fba8b5716b42d584f2a34f193c1719186a347168c2e6518d836e0fca8c3c32f17dd3cfe7de8f3e954b0714552423983ce08e28b8c51d0c79458684a8536a1c343848b088bd080223028b0c41b081229e2870d0e114fd1ac63318252809f013c1bc42438ada090c358912a8b0315b42c086b1048544ae32291868e1b15ac322852d0b061d2c3a887210e19440e09281548e1b1c34881511589da137c2af50d7a1ae0fb2885c52d0b9943c626c84e30abd435e1be804f1e05426602580708ee7070418f809f0305044629987728217152c2af40038222000c085439b8a2a0e6c29d45d38a06138c2a585d30a7141d632490989d9f3b3c8c68e9707063a6a80ac2cb22293ba62dd90f09d63148486b43dd89620f7203fc1df00fd172631f85c89c670cf480a411582320452716cea11c5207fc6ee4d378c8e1302558c49f0ac129866978e4f045a377205fc0bf20c51d6e71681ff1bc51b7e007801500e50cd619a8ee922e20ffc58345419bda0f8669b822d1cb102fe24a849f017d0cd67749171162102fe05f833104aa054c83a90df2252442c2a48f430ac2136427a84dd22c2122c1de829d04b2128c06a83d7017e45240a982c10bfe09c42b4916700964144039844f0042074c16b90c905d20cd42a083e11c721b7c19086dd0db61bb434c836103d646846308e028dbf37046e3822f1a210f861f083210db61b7c34c875b03d6298470791791c2529868cb85310a66102c59e43e19b8234841c78e0f1ab6344c1f08e128a831504353ce33234637aa2a0ce2f071e37b469b8e591d620f2411686a6866b0cd45308ab10a821044324852f14be25ac8958aaea34b0e0c1c78eaea34707fc75951719dd2102c1fb8b20a293012431d5075817e03b412a82d70662074c83a5141845a395a83ac0bf00d245241cc80650a9245041f783cf0ac2137414e863322e241d48644d639a3a05dc6b151358a5e44d28d0cd110786343a8cfcd05045e36a26e0c2310456345c0ff8d269a43370411582311a4138de75c8e3703fe37ba717ce2f1bca07fc7554d639aaa358c0ff8d989c7337d471c81ff1d89347668e8d0b03fe34ea294c22d0a51442e07880be8cc31924330910aa33b146c0fa4bb794522edc513519b8a5e460a7d6c1c71f5945068b09140817f02fc8315199839e03da8cad1610ff1464e0308144866b298455889ed2306070c29789d6817f0b8c5fb81d3017e095419a85490c6e43e407b8f4b01a2458475d8561093243a28c2d11d12e145a68c28adea0bb020c82e4dc19b8208bc6854d17846208ac68b4c77845631da8a2c9ad227f10144d3512f9a2607f468f506383a60cc47b8433588c60cd27f6cfed18e6405e1178c909fdb31d4116850898eb31d40ff8c809f6b344c1028d04866b02fc7da825503a63d2c19a4fb586aa137c89f839e87c305dc1f0412182423e327c0c6770a0200c480b4cb381f613f47c04ca989fa384a653ce05040a36d264ac6771fda40da647c29f054e0a721a9cca706a6328c647820319290d4e1a9820903f632ca1a9c35319a1329e653820d0402081c6dc4ca7994e36b41028de0994f082c0fe8e2a8c77146c0fb44e98a3609340fb40bf817e0f543fc435383fe32a219ac549229a15dc274908d228902fe07980eb017e0d4c1248575194e0cd431d4ca78ab6140c1cf9155089a45a21a9c503017e)))) (q (q (ReplayFast.packedGroup 6 0x2348ac471185ae3ba209ec2cd00b60714083813d1ecd1bf632484c3083a3d62088c1ef02211bee16682d3008d1bd63de87bb003d163e297821081fb03f42c746958d2a2a6c7014695878a0f246f946658c6e452415e46239d563aa41c48ea6846b08d46958d2f078634b211ac2351d2a0f14749423587923a72054c3c900560d7411a80a88bf713e465440a7805207ac33280a68bef138c26d85388beb0f6427a45b389ce137c29c426384c60ada2aed01303210f9e2b783e6832b191c29982c903de43343f6875f032a2a022a1c1dd00f6194a29ec409147114de52b875c89eb0f0c8b190368993140c2af447f8b1210ca229c2e31df911260e1868682d714541bb416782d6059a217c44d16350f4616e8bee82db05b42fd830687730b940e8834882cf059c00f437385963c421b4c54d07790d9e1f683ef0c6e06dc22441a182da3f92077c3d1096212ac21781a101de122c59240ef87a20d9c25784ab01de0ee427a40ef889e03bc1b483d1089a068421784ab08a60fb41aa8373091621fa229c1a107a210bc1b4836701de12a4255862d0c664584244848b09922c520d0c3d106ce12b425784ab165a11340d0442f87a20d9c25684ab085e113422981a195ea1144227898903422ce2229c3d1085e11341b384b10956114c5738451089e25fc0d08b2288a703bc1b483d1085e113425584531e060fb406a835506e6214c3d18489081e2172229c0ef0bfe12248b9442f87a20da41b3842f096212b425784ab165a2c6c27a85370c66114c23f81b307dd14de25784ab07a213d42588b1b06d20d9c217845307d913d625784ab07a22bc425784ab095a2cb4598840d09122c321e8c45d07a1132662983c318710f462258481095a12bc57783d109262c2a1e8c4af095a0f421b9c3ed1e060dcc0d9847f0bea17dc27943bfa2aa3d021dcc46508c6261c59982d30c46186c2e687650e9a189430d84af095615f459841a180c206821d8c0d507e50da625684af09560ee41b483b109262cb21d8c4b1095e12ac24183b11635068616981a086d30efc21783671e72114c1c084b1095e311c6338c3909fa2f745dc800120b20da2229c38107320e5c5b58c3918ce0094221c4fd17b90efe1dc84ad095e0efc2408b0b15de0f462068b2e877f12bc2558b0d15e2103459843b986ce03bc25684a9095615342ae853d077e0f441dc83bd011e113461c84f507e6110c264845289eb12b425484ab0c5a18cc8b0845508a72bd4587840d166d0f4629e8367096212bc25583c107a230e45c1845307020e5c1ce8c2b16b6037c01d842107520da2229c53d07a20d9c61c855d0a9a0d5c07784b1095a12ac2258873163a2cdc57a841b11ea035429b81cf089e13d21dfc53d0aba15341b380ef035206cc04983bd077e0f4461c84530a6f150c22a8bff0a6e14541f94543895a12ac59b8af5083623d47a5839b1fce0fca229cb83095a12ac229839d16b63d0437a453d889615742a685430b66024c1df81b3036203bc37d83f30d2a0dcc29e45438956157426484ad035a12c458e81ab0df60fcc34a83730a9a03bc29ec44f0a7a150a0d0c6230332068430d8f128df718dc1f484488deb037c47a444388860fac0de45b3885e15742a683cf095a12ac79d83bd011e16cc5c883c908962c3a2d9c4fd17721c0437585b3079200ac1b045b389fa12a45b8802f037a2f742218383170d150e1b3842f18ce2ed45dc87010dd63c741e083c91e762e5227ac53717fe150c28a84f48abb1224245854d01de15722a1c5130b6613ca27ad18d21d110b61228eb086cf0d9c1ea836709ea0f04217842d170630bc60c86ff0e022ee461b442d86ce13d41e0842f09ee0e3c1ac86e50e2a2ee45c8838f085a313a27ac3cf06cd0ea638886f486cf13d41d48366885b00ac60c86fb06b90ea621780ef07520f0c79b84f7189e2f740188bcc884b1c6c3ac43a981de10bc25884af095628c42b18425084203742b087f90a86153463580bd0752027c7b189db142227721d4c4f7096212b45c583a90de22f62212c4f708590d9e27a842506ce2e0c5e386fd1e3e03bc3898c1d046228c41e28f37185d1c4e8428bfb075e30bc2a686130ac91bf62178f7b16ee30721b3c0ef08ba0d9c2b043af896212b40418547075d0d9e25884ad0952150c271854b0a9215342a78c2f17f6020c1d786fd0cae0d9c6158713017a45542b180eb0c1e3c0c31e844106fd1c4e34a84910ac51a5625884ad095e12ac596836f163910965e38b9d09ea2f1c61b842f1756162427b84b1095603ec016829517721c7438b87150cf21c3c3aa810d0b3a04cc297807501ba109227ac38f085e13d461b45d9851a41aa27acbb90e2a1d542c484f7175617645e340ef885e13d4077871317062f5461b8bc70a0630e460e8f7b16da1a52389c3c10e263ca460e4713978e0f043898b5b096212b47938079011602245d58c2f17f600b42a3872d1e3e0eba389cbc70a06082c61c40ef89ea10bc0778bd5183a1c4c5f58b828e272f5460e8bc70a0630e407784d9096212b425484ab1ef61a5434d86550de21c4c1b38c19084230ac61780df079e2d6c1cc8ad915ba2b6c87183eb09921dda5f5cbc70a0630e426d83d5146208ac5fd81e317d528c625784ab1462288c2298a3297d707fc5f54bd5978e140c61c8b7784122dda5cec20b16b5) (q (ReplayFast.packedGroup 6 0xd2c2d988211d263be45f1916f020a040c245858909ee208c2cf90d522a1209e88a8827092a2092413c35506ae3bf43c89167104210144134efd883a209a3fbc56d0ad61ecc5e687be8fd3429466c467d813e1eba0a0c141222a13c400e801709be006c27684e70022128c24a849f09161eb43e586f50f8a191c3d781478632408a0a0d1150946046c16891150fd23be40a081bf1dde1f9a0a0c2d102363be40a0867d0bde13c426f84ed09ce125424f87f70fce217c18c81469df3071c0a08ecd8cfe1ccc69b47e9a22a041c77787e7038e191c08387e91d9a1e323f4c0b90faa1fa42d987e10ade45f2777c4ed09be124c2b04ecd8c8e041c08d82d10bfe1f7c209805b1fe13aae0df81c50f193a9e1aa835708320ffc3d4916710d53a8e2b688269d3b13c426f84ed09ce0d542d185a50f8240643db4e938df61f3c16787b49c07071c8a94df3867e32aa385c56f0e1517861aa85a30b4a1782421c33d1085315e06380c518ad37c606287a09af74084599820521f50a66191829890770d54418901910c51fce0e184c10e7612ac1aa87810d1a046c3f9883a9aeb02e440b4d4f89821ccc3b0903d0b990a6613082d7053134b61aa88052032203a654c0b90fa931ee05c87b298f319b47b84c7786aa0d5c2029167109931be06a83f498d714bc77f4813867a02e44094c678ad615b462bc867179a204a405c0c7018a202a430c4050ad63f323f7c49f0de91f7e3ef84a1094621823efc7df093e1fba629c2e103ad313e2b6886898930e8c7874c4785b602e47ca8f88987b13b42644c398c2613225ffc33d17b302e440141b5836a18f25c0c5b1057129d637886e518c1196e32d835890e714046304081810242aa42ec0c710ba20845e6880290e3190c8a8485d818a03343c885b310411a1e3218686908702e4404480b90162f3442d47f3a03221c23a4c09f200519ae2b691888cc3006c27682251e4916ce1aa835722cd068618a87488173095405c83d103411596439885c87a3137c27684a10ac106862b28bcd0fc21fa4204856b17b2124c0d087e685bf191406384090ad614bc7db41a9855e07e20d0c1c913d904f6278801d027a1eb43ec83b90cda0b7a09ec33307a20ee43db40b9a22a159424a813d02e2006c00880b903822f3427884df09da139c0d087f30ffe1fdc5c08a750a5e0b9440041a183822f341ab809f035221a443d901b17fe19ac2b385ef0e6a3f242628843184a06841718877104e0c640bf41a9813e0cfc1a28bcd002e139c0d482e505b616cc61281f908a63be443380c7081215ac38444539f6a082c89741a9813e2f347be81a900b61efc35f87ca8353027c3268c7b18e63be45fd8319048a209463a84530b6504f60b8801b002202e424a864d0aca2f3427884df09da139c3098349035207447be8c390fee219c43d87cb013e1024330805b027a31e45fd8825058e089c88c88369873070453a809f18720c641898c3d09863be439a85672036016c3df4c3d8f9a209c421805b223231e416388389873027c2c28c7b00b61f3253acbff09e2137c27684e70fe61ffc3d780c714ea130a330c3550232046c2f0c837203221b22b2cbcd09be13b43ce86610f4a15943c685e10f5712642b045e18f1e1e9c3d5831f0bc1159626f84ed093612742b245e1892612043cc85e10f4130de324917c8cc32f343ce87a70ad610143304c2f8f4e1e5c296879d0802005c00883551d9a33641b2806f08a21e7a60ec3550ffe209c60e8856985716cc1aa839e984b309443e864911013096322864710f530760f38c9a981707341998f7097ff101c20e8868963b0c5c58e4bfb98f631dc6394beb8c8a14bc6134bdd8ad627b25ecc4df09da15825eac3171f812f362ba835506ae036c1fa4bc781b63c12274c2dd0b620aec15c81b9025613a431e4bb58b620ae47cc90bc82fb05640e1864721761ccc39787310ec21b442f78f3302fa09d45d5c28120192e764f882d312312e567518e0d05063ad20c4c00f001a06240b7427984f20a4442e427984f2357413d8d4e84f309e41498dd29723183c305863c97170f3c7814b879a623a5c1e48d871bc23a5c5fc82951d492e0e15e8b778a3a16ec8284b718c1a43c20cac5a5032911260ac8313014a11225b6c51d0b5e41425b5c3ff15412d6e2a4854b0c792cce08c82cb20212cc618e8ffa85630ac487e4b1d8c863bc258ac8b521962922587caa10826231a586c5af0b760b9a585c225044215541834af1879200ac1ae4a578056295a577cd5b04f2374256dc40713012a6e08d8f2d20810f361d180a507992a062988649082e3cfa518c1c9226518063008f570af9000e7d380029423284402f806111092846454805b124521fe2dd912c86df0dbc1d8455383a2440a23ccdf111510ef62a984790779155e04a8557044921ce13f8291052a35d242ec85d04fa0a3c73d485d9b2a09dc6bd48538b46442a1dcc64f07711fb611080d720bd1ef625b90088d0b3bbc34247bb85ae07e23d1d00704dd0fc612581f685e70bcc13741e389fe422a045c1d501160fc42b990f481d3091483f81e281c7038c0cb80e88d1b0cec08c868c8e4f0e8c23bc4c50e4e11da359c6a90d651dde32391568403080410285cc8ebb43c479846af84661abc2be472d83ea07cc27190be8e3710748c084c287a3193c1e847138442) (ReplayFast.packedGroup 6 0x3862b5856d10762f34696406f8ad615bc40a401ba22a006c037849510f901be00d80b9102e01bc3d486fd110101be00d8eef10fa35d400d806f0f9e12ec19e9115091621e42d9886b019a128c3f5815b184a1fca037c01b222a122c43c846110fa119442c8ea70172205c0e88bf7008e128c40081a30fd6211c0e1815b063217ac10b86d9097d006e037846500de114477780e1003644544278201032a0a8c3cf81c914621cd42b380b9101e0b6c60587f50e921f8a151c19500de44540e784f1003a02e45fb8c47034609b20cac01b1dde03840378451109e080441981950172203a100c41710dd05f629982c906e901be1aa831120323bbc070911509160d5c1a590a506ce01bc0be8647097a191c255848b06aa0d5c399872f0cfe080466c805905461f143db8e9d0f9a1efc19d852d0ad63b7c76b846f0e7d0a8e2458357166620d441c88310546127c41742018e661d8432387b9105a16947ec8201200101be32384ab002e00441aa806f1d7a0f346178cd90e5e07243dc885710a2210c416884d0e0e04642d2856b018e197c239873e879b4374518878a86971134188c01b10de3bbc07084ed09ce137c27887c1038e0c44431832b880a2f72188c35506ae2f348b3880f0dfa1e7a151c41121ba1cbc38383a31f963b5c0cf911f1db108a627c8bbd0a0e3e6a0a3c61f07c9038600d911506aa1784436901908a220dc3e582cb184a21ec25187e701c21a0c3b3852f0b99038622887cb037e0d5480c88370232051402c844d0fd2215200dd11501c211840a3887b18ce309400d87a50452204c24588750b4612bc1ab846510aa42942968ed71dbe11bc77f422988c221ec20d846510a9051e00d8229028e106420b87a6828f445424f86470452051c81987350ace072415180e1222a122c2ff84a317ee0c4419587df014602e480187d48657072404f8319200602e45bc88108623072440f80a320062f620a3c2a30c8e006c070911509161e84251849f0f1a1e640a38bf70f210a8e00d878f0c8e08a481987350e9a410c3ff4229803608a43cb80b910121bf442b422988ca03820a0c797083a215a00dc0e108c20d541ab84650036459c0a0817d82fa31dc42b417d87fe105c434414190aa219c200887a8037038423284610036215400d80e108ca073c88a84f1003a02e45fb90a508c2068c412826d0a6641e200dc0e1222a2fdc00d864701c2073c2d19115091602e40d1868d0946050441187d71032200c7518f8282831a3432385a3095e05f43f287d30fb61f540ae85eb061e085c17786d30c4e15a42b781410fc105f632381c3045205f4408870b0b6621920bec31102f908a60e188070e1616cc41f41a389e2007427683271ee63dc416d826a80372fdc323846509162074428801b0fba1fc40a3849f1091006e2328bf7103a006c27680b90cc22024199883d04521fc410b830f1cad05ee2b6907482830d541ab8c6e81c34454245801d002e006c008835506ae05041e880e10f6a1f143d68eef0f96045c398870302f602fc0d182a30dea0cac63787be865713c426f84ed09ce0f343d742a3893e44520d1c35506ae459c3df84050f9905ee3d6801d002e006c008878b034605ec20987ee834713c426f84ed09ce19f20bdc78b0f5a045c39a85670386400c63d41178c8e42ea070c3d1222a122c07087e5037e045c397848b092a34dc43a4117a22a122c1e880e10fca06fc08b811b028212bc362871f02f6068c4328bcd10220cf432f815702b2210488c832b106a096416582a2834740bc08d848b221e21440d1845d10e9068e2ff834b05a6068a1a5c48b080a21da0d1c647037e046c8688be322de040c23f84f70e2a1d548bc417ba08240bc88a848b01c21e241e887e5022e046c0a085a3095e10d42ff80c3034619a443a864708da0e040bd90dd0e661cdc33f83db10ca0f8c06387410f4216343c28787207e040c1a543db979a16cc6f8881082f7030c1aa835707b605ea334c48b06aa0d5c22e8851223605ee1f7886481c3445408b83d102f61cec3c98eab02360cc43ca867b0cd2051416081d7093e1f9c3d2885f18ae028407047959d56046c25784950fce204c3d2815b18ae197a3c9c73b02f6045c1e891150f0a12543f3887b184a44d239dc059086a445426f84ed18561eac236417ba22a045c08d85a3086a0d5425d8647038e05ec236873b0f0e1e146a7478780b240443c2c2c120c51cee0e38ecc82f712ec08b83d1028210d488a817b070211b2346c339067a201a0bdc1c70c8e046c257849f1a6e1ccc39d872120821e140ad817b0d1a0d541ab80c307b60fbc42d84130f391e1639986c70e5e1e343c287870cbe031c06287e1179a1f523c3c15702ba1f6c195911904b240543ec4785867a32a20bdc1c71a6e1ccc390902f0852109c39d8647023612bc0ad817b0d1b45443468339067a02e44038299100905ee0e38d370e661c84820849f0c8e17fc0bd87850f320d2c3c982990f1e11243ca434b807e071c08d834b1df22f8c8b7810509ee1bdc86a859e82f7071c69b87330e42410401f87350ace191c2ff880b018e02840bd878717c61bdc8b747878276038a37bc4f70dee1bca08bc11b07a2050488a848b17fe1f5c08b88230f223bbc412864710ba454208bc14107a21f5c08d81bf104e3bbc41281170c8e1e1c5ff91150bfe))) (q (q (ReplayFast.packedGroup 6 0x1f363e68bd290071fac7d28c5c8f9b07f42ee8f1717e503a685180e916c22f3c40387be81d3201c06580e916a2200c5e440e9899613ec40283c3175a00c41ae86e504161f3485a86550de242e41ec836b20ba00dc0748b54900f1f8c1ea8800900b2d741058bc890072eb426583c318d200e4372865504161f3483484d09003140c2ee85f70ac11fce5a88b5d00621fca29cc4dd0a711ffe25085628fef153c61c47e3835e06e40aa8b570fee2d5c5e187bf08c61f8a3f4c4fd0fd11fde60d87eb0c5e12cc25b863908da305c5d385bf0bbe1624606816b231e0e1c60747f58fd62ecc6328c5d196630d23f9c7eb16ba20a45b747f18fd612cc25b84b9151e0d9454b47ef886e2f3a3f5c7ef067e1faa3f7c7ef17be30a41478bba8fdf1fbc5e2829517511fbe1488293173d1fae3f58c1b17860a545d342278032089a3f5c7eb17be0a345cf47eb85120a2c5dd47e985023e7a3f3c29b053e0c8c13747e59e3a1b9435e80f90b162f8427e8f1d0f9e1bac165904c8fc707f478b8be68fc305ac25984b7026604ec236839d16bd1f7e26e8b928fbb145c29d47d996be1f6461a838716c9000e01780028fb700bc0878f5d06b514de06f85368fb30e0c1c58b5c8faf0e740a984b3096e177423647d5873a06020b5c4b709720e5c0b547d398623c8c5fe47d18b122f5a3e7cf1d005e41da3e6c1ed216a08145a847cb8b46191463547c5802601c23e0c46713c513ae27584dd0ac11efe10580ca807300e401d821c8f73082c5e9400b801641ba0cac1951c2e346c1168dae8f6f190c7f947b58c820c7c30347b39fd20fe4392872f22751ec62ac855b0b551ebe17190628f5b00cc4e0429784de09ac14b90268f570a546b947a9842e462c7fe47a780a633923d2c0591e951e866f782811b991e7e32285808f3b036400f47999d623c1c84340018002001c08646f98df20daa3cbc0fb08651e560e191888f27179c39f872f0f051d6627e859d231e1d6420690728f2318dc31685de8ce7071402e86732255059e28c9170802300440b3455d802215723c7c011202516ae00885aa82430044090478d80221ec23c5c01121191e26008903882bf00440af4787802240ea3c2c01115d5194600886508e9300447a840c180220302091c0110245007e008801e89e700442794741879e426a39dc38f15e11cae1a68af100563f1a38fcd8703fe3542385c2171b7901fe07c858b00fd1426657850919211bf6015835a8deb07ec68f822d1c351b661168e150daf07fc72846d39a3207fc69845838386160a343c1c30d0d05f62d2817c8d7703545c54279861a09e2274c64f09d11a3632288528cfb071c54042f382020bca0f1c02903c517ee28085fa8aa70b6c2a942638252098a336c0ef186519a60778b628cc303bc62f462781de304a2f0c0ef180517260778bd08b7703bc5c745b381de31322d4c0ef18b516360778c628b07190c7ea41df838e172208ac1df022915c619a901e89e315c41d8419b863a066a277d0b11bf513b620c8eec89cf06fc8a944e181aa3c0a1a5c6490695047e86e811f0e65137e1ba84e109de2ac225ec0ef184511ce35d872a88df07940f082dd170111660e88f7087eb373c6ee82751ab10f462298c7518e50f368a08d3486eb1384277855e86af0cc414e435585ae461a188c2170ada3d3c2be4141837e3da436b87370f0504f632390cc823f1b1c816901481c32c4c5848405222502e68d18b97208101be795835c803b107420888aa803704bc2dd90e8802f13f41af40118036119c00b801d1dde00443e58649097a3bbc00887cb00de070c0cb80170036007405c87b30e5e1cd479a874d1e7a1df409e87d080df004400e8eef0f96005c32487f71f89004600b801d017200440e3864900de046408d80e11f8901be18880171fe2006c037846308b101be7ca801d002e071c88687350e9a0d541ab916700de46442c140119dde006c231801110a9005e00d845f023e005c1ba801a823f005c00e801b08c6050200bc01b08be007420b80168023007400d845f0022005e20d83d10f4900460998381002e004408f831100360d5402c8cd90bba0fd41c38e9486eb118c42a414198ee05021a5c1c9083a401208fc07306e9007627383110036137c1aa801d10ae14ec08f82e51d9d047e00e8017002201cc1e684df09ce14ec00d82e31839007600e883908de0c4400d834b08ca11a443787cd10f616a408f90110cf61b1415281ef017220521bac31100360d5466c85dd06e911be00d84670036118c42b80610f99007600d82dd00391166030805b0f2d0f363e68311002e137c273801106aa215c039853b00c20f34665437599960dd466643f586220d5474883911d310f36666838519a10dd61c18cce803b006c32780b90b6213c400e84e706ea3e5485e82a303560d243368c3d06a50dd61e6837487cb030c1fa431181720c441c082c1002e137c27380111f2a14ec1e6807306a50f36233801a86230f3400d831108ce1ee21e6c31107ca0f34160801709be139c0fc853b06a50f9618882c109be139c29d801b07c716c41edc64f0bbd0f461aa83570802105c8b38866879b04cc1bac01700220c4403943738ac2127c2af436787b238121a5c45900350c46231801a854716c415e4201864a2fba037c06f189e20320d1c6450a5a0dca0cacd17233d) (ReplayFast.packedGroup 6 0x45482787810e3a00f4361902101f912ce1918c528953140487f405180a2013401144a7880a223a12ec383079213f4015858b069e03e478e87e90502005c37286eb037e20a40b986bd0e862f8412e859f023217a431f86071de21d142a1803f0d1d11fe01283c90a6d10f617e8022887313f47d440178dc63d7400b44378122008a219c5b12249109e29782d30b95058e0e68163064a064220fc5030ca2042a1efc6370a3a13841bd400180021e9a1eec0010f59059e0008166875b00045ad438780022e42158c00105610d960008f0c84bf0004389421d80021e8a0edc0011ea506f60009160837700048ae41b980023f0a0d7c0010ba5063e000913082d7000484a410f8002401a074c0011fc10386000900e808b000402240cb80023dd2053c0010efd020600087488073000431e4023800206f2003cf071201001626783ac8003001c25c80230002001412f9091007203841e4802b0fd614045d7838306ba1bbc34e8677045a08c45d187f7175100160028007214600e4280800101c2008c25c8b4f176242441e18baf21fe0e0c1ec86e50caa1bc47bc905d17422e645d1400780022e7a002cb73000310dc00380fb0072001425c802300024244074802f01c20d343f584b3096e12d462c8b4b18960f0c1ec835b0fb61b941ce8ae515c62b64573884b0872127c040887115d9001e636800581c200e40038005078610dc6284007807213f4074800100461fac25984b70b123e941ce8757231d001601c84fd01d200bc1af86e50de2195425c80230002424407480e1096a31143a08c51000a3de46028b9917e900160708c5120ba0f646224001886e05ac00080e1007200bc06580a718761b9432a80e90046043c5a280e1007200bc06580a718761b9c38786eb0e861b94378865509f2132c07487eb043a0f645ef836b0fa200140038041007e463c2cf83ab0fb614bc438841e8003038401c802f0196029c61d86e70e1e1bbc34e86790dca1bc432a84cb01d2008c3f581ff0cee087429583d906d600140038041007e000427a83ab0fb604cc269815b0e7a18d404f8423084215e4297875916961e020b5c0cb179e07fc0c780cb0a5600e401780a718761b9435e80230fd608245fc8c1102d618d4118822d184230042a78ba50ed6302417490c082d714ac8578022814f00e406580e100460f241e18437171a06bc295816b0e7a08240a980a6835f07fc0b5418f896a12e43a08c5882d7038401c83c30fdd043e7bc8bdb179503a601c802f01c2008c3f584b709720e041c1838f01d2425c06587d7181e312c27e8f1d0dde1bac33c8743188a03ec2c4810d0b3a16fc3f040e9897212dc0118381212e038401c8383096a0f0c3a08c4081c303a4281802317a61f5c60a80e1070207ec3ee8bf281d300e40708bad0195038601c80e100460e7406584f917b6310c5a380590fd612a45d9802f10060d7c6328c5d0dca1bbc375858901f6195438a86790e8610c423f810f0bb245e421c815b037e051433d87250cbe3c3c01f83df0de5038625984b701c211b409987f481c316fc5d980390fd631948c7858918b902ee21385a70879029e60890a316fd00e605d83d5170a00e41e080e9187e1fac07080cb169e13dc0138bc9031e03740538c1f035e08b45fe854f04aa05aa0d7c6970dc1029e0bb8231014d063e05d83d5170a03840658bc9169e10dc6188c3f04ae08ec2948bfd048a07fc5f640e180461f5c1ce8503181a2f2429d81fb0a2e2fb205dc02317b630b461a843718620f6407480e101762e12070c4b909660cd401183c5160e2b641ce80cb0a5e118c070416b8646088a05dc3d5004600cc078818f01760a7c00990a881d3008c5ed8c2d0fd612e40d780e9073a05ac53c40e9837230d40118bdb01d230b20dcc0cb187e008c02c87eb096612dc25c8a8f151a06e42e38c0d02a625240e3811b1fde34da0dcc1af0fd612e453c8463008d06be61a802317b630b40d783650fe21fac25c8417152106be0118bdb185a1fc43f584b709722a341ff8c3482d730d4074c3d9086e30c201cc07d00f61f4a011c1af019603a401c816b004607ec78b8b52835f00e4104802282d716fc0b580e90fe62dbc2c48b6882d703a41c08023058206e431784b3096e06bc31c815508da177c0b587d881d300e4103802280732d440118039173e04ec2df87eb17922014065816b17962f7c1c387d1231d00e65cf8b5100460b043f581b9096612dc0d7813b02aa11b45ef8381179232cc5eb40238eda2f243b68b5101d22dd401c80cb02d62f2c1c3803b173e0d340118b450fd606ec0d784b917be2f5c27e87d1002e03ec7d2918f0dca1bbc375854302721c5433c8743177e43cc2198f1b22f23c8c0ad85e70c7e2f3c5e980f700fa0f7406f879b0ca500e65cf834d00462d143f58039072613e44028139094e0f041af8bdf17ae1b9437786eb0fa203ec37887150cf21d0c8c790f30866167c08785430b8a056c2f38bbf1e462f3c03e865309aa076c1d683dd09a11db63f1876d0f7e1ee43e6cf311002127c87847b98bba1efa3b6cb5d01d22d343f187eb0eda1bbc34e867704622d623b6c873086e2d82074c76d01d22d923b6c0e90fc61f343dc80ca894f1fac25984b5179213e43b68bdf17ae1bbc37587d101f619e43a1859f094e043a402c7eb179213e41c98fa517ad)) (q (ReplayFast.packedGroup 6 0x41f478349419a8208c47044237814a08da1d9c371076613ca0d5c1b103550ffe52483ff147523ee204841d11d62c6c4bf8645184d19de253841d15b5150e2fb85030a8618442af418b851e19da0c2c18b030a008a433c867008d2386136914d03b5233e4818b3f080e2ca2464c2d3058e286a460c0ff003d22ae42d856290cf0b4c43348a1945614bc51440ff820203fc011488b808e14cc2978a7e910314bc3bb90dc908f465c423487d8586257a43ac64b0bbd17c632685f090ab21d442a487ba30a44744c083ff131d21e6083814290ef45241d848759e8a238c2038b06909f0cd442743a98a5e0ea2439ca83151210145434871a1d6453c4608405118921be13d82911b9d2176762885d1dad21b652b8af090d72a841fc8a9090c306fc43044a79122129c4454869859a2492433c2c9128121962d883ac90c72a2445f841d150d216642c855690af00c442b47399b2637b475c8eb70e72415482d485f89b61f4242ec3c71a85216e05f838689b7138c26d853a90b33e7478548118056204242bc029005a33f242ac8e1160a1024588401d946a007451948538cfa2862428c8a7083a285a427d16915b914e62728538897340944e984b913d52136298853313dd19464508651062e233a425c9e71142101c4f548498f1a0fca423cae10a5e2b7a421c9e10a5e278a420cf5b019520fe51a852f146d20f641e828f04ee35e241ece7904fa364a0d5c1ab032111fe1c8847e8fcb0a043f247e389be1572017c3830fc5005e01780168e1b100438647bd8c8a1ef241dc1c30f0520662c988189073137c27946018c8218023bbc64520511c9e1fc87268c0f19147df45498c86181a19dc33b0eed06be2a481ae8f0b450c3c248379e0e3ac241ac28f05223622419c00d1e310b6616c8fde8a5714ac82242f385360bcc14f47c5801a1f12418c4e3002607da132c26506051c5638a80388b070c5c2c1482f80a207da416ca1703de27e22f8c5f1007102de0e580b701ed209e413882d1bda081c66b482d8412083464b48279d1a37541058cc88f131e246ea8daf040637b23c4c827041207ec71a46c982ca1e22177c2ef03263e22152c1ef054a1b247dd47f1819607d23f7d1390fdd0e2e11887f11a7a350c1c58c808fe3082c3f88c7e905334341178dc2904f38840ff8e8c904b01cc25a859c904708b465b48218362025c09147f38fe608ac6578cba902f02bc0598816903f32ac229cfed195e08bc229481d99a617ac1158cb890330c04080826e902f048c00f802302020afa1f0c1ff07c1201e22680448d2b1a544038d0a902b0f0c69f4813a1f23e32000cf411e9600022e5cd39045a3972022c0450b951f863f08a5e902300bc67a480f892611b2291c5b70a4520367118dd703fe3a5a405c203041236c2404c1fb1c89201e34a91a08da71b4c68448059c9234ac1168dd68cb717ec32d4803997a1fde3fb839507223a5a3fbcccb071e33423fac4e306fd049e1128091024e437a3f9cca719391fbe3f782248fe30e2463e47ef8122167486f47eb9bd21c646f343a99ef20f641d447e387861c662a3808307b21c647bc47e183de2aba27ac3d900fa13d23ecc2210262097a2e9cd471c1e08b4736452b8ba614ac1458da48b6b16d47c847d78122434a2a1c5430eb91f4e28187a08fa3140c2b045438a863cc23dfc6450b991ef6323863f167d1ee605a80b102411eb62818f8f21e2184430681bc8d871b0c12f447d9cde417476e42fb9d2a171c763418985f611f40c447a79e3a1e8e7d9905a8f430eb42af44ef89de44848918dfe8b7316e476743dd806643641ee479b8ab615642da4131802604c2000c00106fd0fae1da8f0280a7014c1f580228867193c219477f80a207ca3b6cfa106f51dae226837e8eb316d401c47579bc6372c1408d5086f300041bc474f819607e23a4c039019616d40fc4741855e00e238ac7bd0b6e13ca2dcc16706f516d62dc85b509e51c4e7a2841321cd1b8e322864715f1188e3118d308263006409846c385ee008a2edc60d0c2200e2223c5d50bb600e2029c053088d188e697838f1a550e1631191a51d660e1475646979c9239441c78e4e8b5716ac2ef468f814a028c44c467b9a8a34ba329c5bd070d194645088cf11f6160c481463d812642020d4c51f03510206040855e8c7307e43c78123004518d62278fb08c5f18c431485de8bd744042f58c99072a37da2f5c38f0722328a0c6c18d030e008a2e9c52b1ab10ea61d484228b9704c401144d19d1e0a546be414f89a23ad2040c5ab010105260a78149037517168a6878a8b3b052c0a880228b170a346f7406f80de3de2079c0f301d6008a10fc21f20c1159648f891b1246249c1f389288a8718340b544d5882e135229bc0ff026114ae144828d1c1913561ff8ab880ef169403b44d1852a3642267c10f04d5132e20083ff167d12e620089e4896f12dc25c840116d512e625b8a91082e2a3a23ac47511490ede2f8816e802300441db809684e712e414482731aed12e66c2827d1ce112de53f8a79080a29f225ac16902ca007a223c447119111d650689ff02fa280a03bc1ef059201da1a8c1ad1fd50bbe092802285db15b48bf41158aca1e846a9403d8bd6070c69b872f0e4a1d3c1a8815b08ea1cc42f786d10e661b1c19c864702fe2fa417782ed21262a8c03e81050206) (ReplayFast.packedGroup 6 0x21c412286a686430e0427f8285008e095c783824910e2091471c867b04f238b40bb86fb000505860b08190855726b444a841d13550a5e4d78a3d149622dc526828783822f72134c26b160a09a2124c87105160a1a123cddd192a3a52113c54f1ee63fe20dac45d036907ae6e083e0836b06d414e82ab20ca13ac2b181eb0c9a0b5c0fcc257068a09241238227170a16f4222843c83d7158c27581b5053a0aac32c82d70b1613fc8328257068a07e438981ea849f18ec1cf41eb8516009c14e82710bfe0e042268b650b7a0e1c12790c905d20c8436e86db0dda1a641af81eb1be907e683284eb04ae0d142aa80db01fe0a5c0fc458ba0e202f4792826e844f089c01c441393822d4a00ec01d106a104c20888b4886f183c305868f070d0aae14f81b588ca117415581b5008e19642c582c1086e158c05e88810516122c83e878d23362a1c297885c910324745068881141d1e364638aa11512253c0518aca8557095c0da8437008e19642c580bd0f1a0914155867b1c5a220c4a3478d886e0a2c155ca0d2336283a0dac5630c9a13ac08a828505ce0aac154878d04ae0d142ba80db036913462a78ff922722d547b943cd838e2d82145c28b09a20f32589c09f1409225e051889684a3094489c4acb8c8e3bea41ac8b3082a29222c5c4a30ac51346118822b1a490a2e6888dc7045e37aa143c91d141e28345658a0683f3426c1b4857516a2004c0fc428585160a0e14182850b16354a142c287050a3572145c4d1106a378c1498d50815b00ac056428985122e54143828b1bd50a265ca8b131bb90a0e14482830516365217dc2fb1d892dbe2978b6e84ef09dc655497b92f6379a474cf471f26094a1f5c3eb16ea29fa3c6c713029d18ee77a900a81b33c1c75880d8805b1e3478140278c76009c0168d108c7735640148cfe8bf7338c31d44ff89fe17ec6fc84f71bed0fde20683f7081e23a23e1cb8f10e10fae1f588c708322a821f5c41b082e231206bc01f01ae0faa1bcc7c306f1014602881f6952b2e2c5c8838f072233ca515cd971b460e4c64448558b462dba427c953154e2a5402d82de8eef231c3bb8897118a070c262463b971a3b9c20a841111ad15c62b8884f082232b206cc3ef07da036431d471390aa1c4c5154b93836606b40c8408f811e420250ec2a9055606d618081b5004509ee13d8a1c96ff0a4c6ad4a1d852233cc0fe8e4484f70a4410581ff196909de5bf827704f628746d582051ba12e4667083951d952bb65808afd080a2bb2253c4a712fe10244c74a2b9456239c1fd90e6971f233c2cc88ea8f3b1ef43218649168515de2bb803881af035c3ce4b8d99c63bac56f4b8b9dc63b1c1c98cee970b03fc10e4b8182ee356a44ec40511392dfe655827714ad2de60a78291051e449a5bac8bd083a29f2437c86f1ced1456281851496e70a3c1488d9a8aef032c2bb4b6f8c8a431c3df4b6b96d60e3c1c88ce896d73b5c1c98ce696d33b041e28d3a82d705ac798430180460c0457342bf82460afa27fc5fb09fe13ec7654b659bd63e047544841908207da13bc2770522331c1058e86961f082c66a4adb8a5e15fa565c1c717b91dde2978776903307d43bf88190195295e6528e13040a36ea50ecca504f6324a071c0a101c527966f4905d1b7d25ee75781ff1c61228e6dd84711c01227e6fc82931aa918663b8861890df21bc8b548639096227c20489e48be73e7477a8b528aab2d4c77a8bc6886f1554431414f886e053a2aacadb161d10de52b8e0d052635621dbc1f5019617cc0fa81f30efe032c0098015076d0bfe189831f1595089e2aa82ff044e0872046c08d086d0b0e1618047059227fa23cc4791ec51a3e2208b4e88f31a3c23c47b782321eda203c9ab112a101c4d3412d93460c5c50e4057825a036402b4821836e2082441c0a3014a228c1698882928f1bec4a382cf12f514de29b843c96c707044474b618392070c4414b5f86262b5a43ec31f062a272a433c87d10cd1c666ec8dbd1bba36b438c8dda96bb3a5c665820b1bad014600a805096b714c45264b598d7209025abc0cb105d0af684382bc96ab03fc13542c3859e0b0c50d46b18aea2f1c06d86b0946f378464a8e96924b24ac815892c919328dc169892486ef232449782c9123d0af67748377213e147415e47f9a10a1fe41294b538aea2d4606d8252906309143968299044620c4110472d848a1cb25a7c03902ce16f2028c01302de01424b9c9710a5e25ca5a6c1b304a52d2e07f826e968f016c0e282de906f20dc7c94b458c821dca58dcea1199e082c6ee4b1385223a2a32cc5f70fa118260e3864709ce0c7c3048f610e6a171c30f865895d7145c859495795d60b0c166895696231bec4b982cf128927b62b689ec82ff027c0bf453b8df624bc167891c8a2b145429d4b0582020c22575ca6f058e251226dc4db099113462688dd495cf03fc1364ae583a6193c1a44ae39ee2158a43ec6fb059e21f256dc4150822231255ccd631c5d2ac671c852f192a382a331c6631e0d2a8e75f829109dd2a3e43d810709711fae6df87eb1b5d2a0618a8f6094af0a448ba414f829e37aa515c41522ed233e4678a2b11fe10245924a2b880a107447649eb88220fec54745358a0614d404042799aca368c0ff8d58822b09e408a4815879220524f3c83d1bd907ae42b81ea9383))))) (q (q (q (ReplayFast.packedGroup 6 0x1d8c51848238392208c784846500b6241a411c5670e6a28c240cc9ad0c9215a44d1840b21b614c45be4813933615d44d3481188c626ba3facaa323491ee62ee82e68ed71dac3a0c51d0a321b8e1c390f0810306bc0404679804e19e2364c39d0a7e17443649129070d1b261ce84da8d87215c4084679923a280c4f98a0f0cfa283233aca2d0336248a140c2812181198e56f88d108122b62329ca2911521074513400f801e005403845eb9ab6078c6d345d3855e07d221ecbfb087a08c441143bb8c8e174a1bcc3790776288a033c06719863a0c1c98e7c8ba7192452645918c421d4a2bbc1fd1ac1102e20589a28aab009c547440b882e26b2148c2911c0e0a4c6ab429185220a3c6d043f596e6227a1f3c08912010eee5148411144d0d9e1b38dfe86fb072c1dd437986fa0de21ddcf4103210df6205840d14910de6519841714690486154812086eb21fc09781218242008a17fc3e714050bf6013892485df13ac832865285b3059c1be42c3909a275c29789d484f32e1414d42739d9e07ec277425f8cc617ca0e7c1c3065506ee04983ba82f70eb40afc6110c1a176c126857682ab0ee429941018202011c4ce8a0f13e62834297817a829b09343a0412181220bf48478ae68203281c5068405141d018e07f8100804f018c07680270b3a137c0af4063804e018c05780b3029a137c090414d804e018c075814d0319018e0e7806321f20552031c027039e03dc19f8b92804f009c078806282d33acc5878dea80ef0b6c7c48fdf0c561644177834880c7154c01380f100c601dc14f82e100ef018c26f8027039e01dc3dc8ae280ef05a4233846108ca114403181cf04aa0d1c0dd888b008e294c5378a7b0dc601da0ddc1bb103204520ddc53f037609ec12f83190a65097e4e889b313ae27544e186e30a5e01da0ddc53f195505a60a6846708ca009c2308063039e06ec29f80eb04aa336477a8169201612dc480881d141e105c506416999a62de42f5406780ce33141c78cc080cf0e541c88e7e80c7009c078833f08ce11943d68f7f039e09543bf8352804f0de401381b701da3e32013c02706f20a7c8cc806708ca009c26f8063104a052c233846108a20de40e7816906923dc412a862b21e23dba0b4c53f06923dc412a862d21e2097c142905111160fcc25b82c2825b04b417f89d9062a2722096c12d145904065aa914d099d01ae13983f4804f01ac01380ed0b3901ae1bc8812804f11847a0837902d206c40e7845100d62fdc878905104aa3f6c2b183c10fbe0dd40d986c308ce14fc138806700c604cc1a1829b05e604041e7866505b2035c31880270a6619d43648b87176e0e0c277810d83f638ea013c4ff004e254408682790ba61bd43fa4279840608242e38dba821b1554369880515e21c64372822d0caa392c7268f791c29009e0138e391c5a09e41b086ef0cf2043407d85d3040639023face131bee356c07d87ce8a6722842998b5a82d33d04309816885873a847058d431cd208b4161416986ea05a21bcc15306f1088e41e8aef13cd05a60b483368443088411180130fe9205e7d8825316a6459240acf4b06690de6170846508ce14fc7a6814d08c211440e79199036603440698379067e336416d81f31956402c25b84b906322eda1f3ca07141227fc1f389f28fb721cc4f5886a8f972aec2008ab684f709ec5bf8a568ceb3b547688d9d0cea37fa364c2791c1644f4771416982d21b223ddc67f0e423f445cd90408f3b06fc5b147938a3a0dfa3c6c87d16be27c21acc4f906b11dde231833f050d07ae0f581948b97172c6fa46f9942628344ce858314011b766908de48db717a454046a783de44422dcc5b910b91a3e1d685768ce732146c9820b1aa502b657883c9015919661018e0a8c73191432089f08b7320545b44571963608346768209193d083610682071c150dc61b88848866b0cd42b8455189761e72128c55104a1049e89c81268aab0e042dc453d83c218e212ec0ef04b90f860e58816879b12bc3e5434f895a1e4a155c34f0df10a5e20d867280ff0a0403f4229869e08a2143c465023d093e729822d1a65047e22e811e84932c54884853d1165091e1e68d3683f327b45ee89f6823f06d424f8247023e06d41248257203a155431d838121e21f7c3ae88cf063e093c1cc84ff07820f3c1ea829f05ae0d1c7bb8e2f12f60d64372865503f206541f08f791bd1093e1cf8cab104e01543dd4247823e06d41248257203a0f0424f88eb05560b4c58a852f04e20e043ae8a3705ae21442d28b6f089a15ac47d88ac823f0924123811f05820a7a123c49f0369047e0da8249023e1d743ef90f107aa0a2c4188e2d05ae0d1c0fcc1f90539047e0da824904ae40742aa829704e20f041c08659050e0b4c12382d7093e0e0413890f10eba093c7bb8ab11492047c50c46599356466c4d64287910a249c4968287125518ee4258863083a212c44e886285572c5415588848b1731fc1058d42887b405c64b43219e562bc2155c41d094d092622e81b507aa06d42aa832105820f041c083cf093e1d7427f82ab008e1ef412b843d1e0e21c412488810eee09144a082791c7203ec7d287db038a0c7c42742ab85ce04540a782a704ae3c1c5c788cf1c6e0c7418d82aa8aab12840da4321836a0f540da83cf03ae127c142875d064210f612b8f070492) (q (ReplayFast.packedGroup 6 0x1e5458c80d71656090420286b90e6e44320a0c06900ca009c07680f501e20b0412a8191026e418c26f82c70c720ba40df81a106ee27f41da856d028223248c4840c8283009c12a80f113fa0ddc09b82e903220b04032806901ae28f40668141081b117452541418c82056419c82c10282101412c8aa91e42290a0d0c2c709be06fc16081a1081a296410b8493163a2af2206c1a105d20ed420641a18c8206843bd80a514c9103617480d7081a19943d48493186e29a2332ca67042e124c58e8b228c730ba45268a6b16862afc1898ffd042e0ed436a86ab0d6e08dc1208b1701ae2c9a09bc1370df60b1c3e741378df60b1c16090630322009c12a80650d921e3c09b81f306ee2ab418f83230f1104de160906303220194034856301da03d4160825520c60a641da878f01e228840b8878d108a19043db856d037e035c5668137090630dc31c4137837e2b44545915f1f5e1a2c3bc813720ad035e3f680d6876b0064131812915261e14315884081af007c06b83b5104219923e7cad505322afa0c8c0f501e21bec163806500d206444e3832f0fc506460c886fb09be0a6434d89ca8f6f297414c8a588f1f2b5c14c8ac08c732af414c8ad2832303c407a806500d2137c37d8639032202e231cc2c10df6418c26f825501e203d40c88638834315b40d0463985d2009c4f789b70f1a2e7431c876f842e17a4188820904061ca611986b305d91a6e034806501e203d40c8c78f065e0642340c39907e519c63a3857c8c0717a432290490e8e1dbc2be85c70c0518660e3832a8ba73f6c7b890f0826304c404645b58c6218ac06585d28317371472d85b51c32062c65d86190d36399a30cc6710317399430c8d230a021a0457886ef0d3a1ca4726833f1caa08c40c58d6c8e531b241048e668d030e441c78cbb0d92399a30cc6811cce186465d85b51c321a6e28b82071c991a0630c8671841632ea30cc5b51c32009c39e45b58b6a07f465d45b58d9207fc733451783c2145c2da824d010116d628b8f6b05ba3cc2274c28d0f9d0bde6e982f71c3e07ec73a81fd0c32331a17cc0490a09020628180811e610bde17c8e870a2e0bdc1268f31083e0d9217ccdd30ce2374c30c82091ce90bde17b81e10d02331c7ed904b09b2138c16d85b485ef1edc2748681198e412c17b84330a76186473a42f78d3634a46e98231045a1ca473d8e4705ee0be41a0834316ad1ede14e833f05351ca66e9822d1ff2391a340c4e90d023a1a34dc4e91d0e374c34d873d0ce11b862d888748d37009c12b46818416374a338c20b198d13a628b81f51e62107c274407180e2009c039462187aa3ca20a4c149106518660a986210c3201d2310c7770c331b247438e850c320e04078833f1ba634a473d84fb04620454370869b0dda2bc474046199d0a1b24743802701ba3a0427c838f01e2437c19f8dd31a5209547a18e7b006208c41e48af1213a391a0dcc03321b21f1439481b88b9f27fc5018a13141a22943db891c8b1f3ba475890188a4f072c03480650fc50d86361836089a324740e38a0f09a2149c297916e8a4f10742088405114a2814503852f0b46071c3238f150b9a01643b38bf10e6e42ec05c44d18b7e14ea259c345004512be191816e88b708b4728440d8ad615b4533440b89a2101e090822686df207c5014243943a2d5211cc4dd09b2301a0a1c09f047102e605c8907004e22542328461134626ac20c89ad028626bc05c8907004e22540e4910d0e6a1d3456d4143903202e605c89a3048626ac20581c7135a186488640b9848626ac0a18463135e02e44d4840d080e0dbc8a2440d88c626bc16982431356191c0e384c50e661d844d6852f0f7e18847e640b985a6090c4d581c7017245bc29789ac81730b4c12189ab0c8e050c20389ad0a5e101405c4407912a090c4d5841d13590a5e0cf8526848711744d184070486266c14b889500ba03140e2844b1352046c1698493154a2694340840f1f9d0a5e14b840788be26ba14bc9ad0a62112c4d4814305a619142e780b98172269c1b183b0852b046c8c94243848626b422f89af08962fac4d4424384aa22520a1c9ad081a116c4d78407134615a489587510e6e050c44a8295120e090c38689a908ae130c4d5429582862254206845b135e15a420389a322561d44338805d038a0a5c78480c51025050e257840d08b626bc2b48407134644ac3a587610a5a1914013890721f6267c350867f00c20b4c109858f0d1a050c0f689a9052a1c444ce44af881a116c4d78569080e268c895874b0ec2009c2138906881b101c4d1840b135626b420684931349116e22d845f1355116e25d8824880f2044259845b004e11ac20389ab134e208c44a445b88b612ba259c90708ba12ca412c4b31033119c48344b3935612cc4d78463103112ce4d589ad038e15a488389a3038e118c4d689af0a5e0b4c22684b28ec719242028fbd0c0d12ce4d484af227e45ba257c9a907ae26b422e89ab095e107444a8027120e118c4d785a30a5e0b4c4f444af935a20442d18763112a009c48390dd0e661d8429782d30f7d090e4d385751336031448382430ec626aa121c57513360cf44d686450ad218dc2358457134626a4895852d048612bc2d1874b1dfe07b43b0868d05823f7c4cf82c5133a12cc5fb89a10bd226c23b1c9a70aea266c4d686450392) (ReplayFast.packedGroup 6 0x2a7419e856f037e0d3a021c5a30b9a1d9c3af87690e463cd43518213042207ac05582151e86023481b81130dca10fc32a869f0086143c238824103e105b60138a9912962a3454b89bd0a5e2182055ce2f04623472022c02701fe02ac02280bf096a1f7c5a54041808204de3ef80d7893e13aa020c041007e0cfc26f80f501da019403480d7026e05b416b8b4b053905b6020802701e200fc19f852701720d1c07a80ed00ca01a40b08115123a06fc0b68a0504aa27cc507845d0cd628320b6c49f01af0104078803f067e149c26f834701ea03b4032806901ae11740b081150df212d4181416189be03fc1368095096a3ffa06bc027007e0cfc26f80f501da019403482d7053a03fc5a584b5100d010601380f5007e03c412a8f43011a0cfc29380b901da019403480d70552113402040d7804e03d412a8f43011a044c2a78ff9042a0cfc14e822702da0c1408a891d13e6158c5058633037e1aec0ad8a0720ae2d62055c0ff043a12d40224095821e090a020c4df0fb204c425a8537161500fe01f80110d9201041cc8e9a80f300a41169060808300fc008804107323762020c1ff007e035c00883991c4900fe06b801100f236b43648e2b09f638a45f280f11a320d8c06e8381012a02ac71383c500fa0f64711903701521b9437386550de21c3c37983ab0846108401f80410af2454204ace291a320374049cdad1c2a08b403d8e2b09f6024c1e48e2280f3035c00880f10d921b4c03c80110d92025473981ff1b9502561b180d7002203c43648381012a02ac1b1823500de38b40b090371019058637286551ef207fc74f406f9bba375c015806e81570f3c42c409581ae00443648095061a02ac03d81011c5a05840ff8bc11bc6203412e8d5082c3035c00886c901ba0e046f081751d2d04061e08f28815700446de86c90dad025600886c9012a1b5c6de409581ae1b243c4807b01ae004436480dd070208bc1758e2d101a0f24015886d099a087a049c86d101901e61cc801101e203d4076806500d201e404a8235012502560f28095118101be6f08dd91b5a376c27c806e81271b2400880d701e21b4c716807900d2079403280ed01ea03fc00f809522ce153c1c0846308ba02ac250849f04aa0bc43c480dd01260a7c0238101046237846ec8dad0752376a055c4eb18f2158a049c27117120a1203cc0d700220194034838102c21b24406802701da03d436480f11c5a037407f81e5003e1b4c03c834d005605d438c8de11b7a37646d6809309f20774283804315e21cac37286ef0dda195434f86671e5e02ac21a8045054207c410c86910856377a0bac02b206e1bbc33386d9015505ce0ff8e1482c30f0407a80ed09d6158c07f8c788283011c50684d11411035e06b80f504aa174a09bc4b51ec9035e0f080ed04aa3f6c26c84e506e2147c271815f21e1025e3278791086609e2008c463004e0b0407a80ed0d9204dc00890631ee214ec433832704aa009c04b82cf1266253c4a1856d0c8a14bc10b80d705da3cd433840d7858207b40fd8ee91c1637242ab87ed04420d9c4a44097861a009c4ca893d008e259c0f38217012e07b41018e0b1b92155c3f6898306ce0dd41104097842e079c3944011826e009c12a82c101ea019403484df01ae265449e892f133215b40a08967096a0044433895f064607bc0eb8349132218a43168309042a155c11f84e11e6a260c3a384050ef9004601380f501da137c4ca8255127a03c449789990282259c25a8023022615b419e864105821b2414c80470246079c18d85c905620c9448b85630022080c2be86af1a26356c3a8823d02ea05cc0d340118022085411986b3047d004677980970022260c1d0898d1f7611cc78741418c820c543b740d7804e04dc0788255058203d4076806500d20b3c1648141132e25844a98299076a0584197891901ae11744c940d792d2191449884df038611243b1897d01ae26120b0c931127e25a410b81d70692264c3168681130a09042028f350e8e181a0a0c02709be04dc0788255058203d4076806500d208dc0eb81410a760ddc48d892d12560a641da833d0ada248422685e912520f3417e841101ae23220a0c02701ea0b0411b83490c5a18a40eb863f0592137c09b825500ca01a40b0893512b625742b684ab0a5e05042be89550e8e12d41848f35042a155c12084e112b1058611b8191063e0c5401380f5059e137c09b80f101da019403481a1096a0a64011890b02c2048a0d0c02709be04dc07880f500ca01a42ae890c832308dc26f813704aa0b0407a80ed00ca01a436482b103221a6c0d042b1869218a425a8309060e0ac43c442378c7e0b3c013813704aa08dc19183251266253c485856d0a5e15f43a8873708ba20ec4a64237861a009c09b82550d92064419781a11242246c496856d0a5e19842f486030b8218020d0c2c9004e137c0788255058203d4076806500d2068449d891512ca257410b8ffd0f520ed436a89810d56035c11b8978834318fc01382550a5e068449b890d0ada15f43a8873708ba20ec4b141a18d92198401382550282242422e85831271064616780270a7624cc4a789430a5e19840a0c6450ada0c542f486030b860c4209bc2d30df60b048318191026e0ba40df80f104aa03d4076806500d2137c163863902822b045288a6d076a085c2b6845d1682))) (q (q (ReplayFast.packedGroup 6 0x27347928ac282872b7c12a8a5f0ada0114160802712d61ebc16b8ae1108e2abc3f081f50b4a04646dc8e35045645ea054c1430152288a0a1c56311a20ccc1938331139a02f423c8ac302b2070453b8a23061a050c0f386ad1a2a1a2419f8179051a3422054c563066229dc193802712d6079c1668ac3067e095452f8ff90e15012e8328563009601cc022825501e2200465581f505ae0a9c08a8a7680e702642b18adf017a234424e8add09221afc1a5905315b23c1c52f404b809601f40eb880100e6150203ec5fb051501ce42383b900ea46a421e404ba0ca158c022825510021504423804b05ba07d40ca406380c61b741c782ee80971f8416e8846806f00dc1e0801b01aa0f5c3648011004e437c03989010042012c36e82ef09f20e3c1ae86e50de201f41e789e480fb006c06a80270022437c480803700961b7436482ef071e037427c81e51a0e35340bb80a900fa0f3c0c541e587821b7436482ef071e006c1eb8027002201cc01084f906ba1b94378822f20ba0f3c687406380c634841158231071e349a031c541071e093a025c6c900963ac40f5404b8036035436483f3229207aa01bc3c1003603541eb86c9006e004c0258049120207ac14886dd00c60ab41178de703ca37b2156cdc31b92079637984f90641018e6898d0d05da1bca00dc6c90022009c19a83c100c610d400d80f1067e437c12a82ad176e3d0c0f2804b009206540f586dd05920bac1178d131a1a3cbc176c6550dca0d62175c3c1079e1faa164c3c11a0e372401584f905da0d720f2c0270036095400890df066a03c419f82ad176e3d0c031843507821b2403981e500420b2436e82eb1fb60bb41ae84f905df344c6e4822f0a810bb60ca83c10dca19541e78f2f10521faa175c2c90036004419f8255066a0ab45db81e500c61b242db90f1094a12e41758523017e12dc2aa83191aa50bae8a483868593009c00d801104aa437c078833f055a2edc7a186c903d6079c8258c8f096d0ab600880f1004e006c12a90df067e1b240938f430522012c0f2429189de0e14690822b071e0e0c73141e58e820dea093d0f707fd006e031844f00c600440138127057a006a093c01112a2018c19a83c1004e21ec36480dd01e203d486f825520960ab414882cb1d9e188c0f2804b06f6138c093869700f22034158c6670dde12a2156cbb705a61b4c7a18093055214bc55981ef14c50aa622d8de0852313543e5425d865e12ba04bc25d15d9018e0e98011004e21ec03182c10d920b3416984b712a203b404b42798aaa12da031c01100c612dc0e986c9004e09e4076846d012f2b94191809684f3004403184b7004e0b8c236406380c60044250833480c7004484b80270aaa11b4076825500221b24031833f1aa2360413c83891b0d09e60f38bb680c7193c13881d315ca0b74031811484bb132c5948417164909467cb90830e5a024415684b28487322c1c78c86848325bc443841d12e108e66c5838f1b2504360868df6846f08dc70584f91be908de27d85011d8908d645e809f1371088627184d906e5087601980f116cd0856198806980d21d7206ccd9b1b4a085410e80d8842b35746468215040e362210fc56309d641c419680bc842b323410a820b1b4d085628b81fd1acd036610a822101b20f3c6d04215844208542fd8563093a087c23c8d02842b1b246d382211aba03c468183c9144608c46ca833f042908861c8838f191a1b246d3421f8bf6127405e40d9874203646b38d5d0d9207fc6d340d99b4208746ae804901b201c43cc800d0066367c8418d0307b235c41168a24843b00443648da71aba1ddc10ac2091b1107c601986e883cb375c6f0838f1bb906867378d4b045a384a0c8c48108d905d62f38f60800b1bc432a803b07b200141b5404f9f622d4c027881682db12742b14161805631c2090c59b0b0e1e2a055c3ed04a20fba034c5d70ba21f4a032c203041236ca028c80b10190116326804080870954758403f8c26183c020803f0946127c245860b0c1e032c3098043075a216c2b0823903a609541828050808709542da403f8c26127c01f87d10bee2004572403f807e00441cf403f8c26183c01f804183a60d2201fc49f007e02fc226846305ae0bba01fc1d30c16183c0138167093e00fc06880d501a60dfc8ca8b0d007100fe013849f1002182c30781670c26122c008838108c603dc173905304aa101c2268027093e128c07b9155058212542ff837f09c215a401f8041008e32ac284900b0fe608ac6508a570786196c5428a890b4e2dba020c14f19561fcc18c827b07ea0f0c421403f828232ac805827b07ea0a441e1883e8023009c07a803f01da0044021833f04aa118c173840707321174020806500d20e0424f86c909fe0cfc078828b0bfe0d1c12a80f501da41942758fdb02c204543ed83d703d6065436e86c306be1b9437586550e86228c23891791bf9010e01f833f09be0d1c07a80ed00ca01a416b844d0085004601f833f09be0d1c07a80ed00ca01a4226801105ae010e022829c8023009c01f87df068e0cfc07a80ed00ca01a4231801105ce045409081608023113401380f1007e158c25083cf09120f0412a90f11fb61174020833f002203d4364805907020e64231916705ce011c15087bd02da168c055852f008502ae0138aa114aa253c4df8aa71522) (ReplayFast.packedGroup 6 0xfca040c06304aa00440a9803521be0cfc06a890105ae412c17182710faa0f0407880110926128401b80b90a662ae45fc8d13170237b2031c06304f2054c19f84a1068e124c1a28255002200d486f80d5120203ac07887d5006e020405c833f15720f0416084ff022a0d8404a849f0dca1bbc378869d026219d451341318ae6053c1eb838f0fea41441f4843508fa1ce414985eb0261018e0a9827904aa004401a90df067e03ac07887d500c504c667b8cf503fe3402031c25501aa240403181310519018e0f580630ac6012c24583690d290a361bc814f0cf109e60a98238848709348a442398eee01d2117c1c51fe9060681886cb0e461a0c7f1838d1fa105560e381bf13bd033e883852d082e1642055c41b0802237a016c3b3005901e600c80bc80533e742ab80aa801b194c87788b4800b00141178c851b16003410e8242801b00146c58cfb07923642002c00d1aa606046c98209000a35f2006c22f190a354c0678cfb005206046c984fb03fe35840248071001a420c6c582391ad60d7411686ef0cce01e406e815500e908e611c8d90819f08bc6428d530302364c1ea80cf041235f2117cd530302082c6c941818d9206046be8c85040e354a0c0c181000b362c1c08777003200446b58c8504f23634117828d1aa6363c81b80830dca00146c8428d8eee004433983cf100109e63bb8011190a09546a98eb10aed08be11787768487363c1e18d90845f0f040fcc03f0ac5073e1698b6e835f0b4487241698f161e420b2c5c701b1052627c873a812703c400886c901ba203471686d300560f240a4838f026e1b9437786f10cce006404981ff1b7a4184117878902ca184c2b190f1079e430c0374165803236f400883d720ba376c1e7804a82931b2407886d301ba00646f08e2d101a0f240158e5105520ac48304137a06e0d7427c8de0825b1c7c6af40eb9d6221da068d1a900be018444440cf9e4e03c40a4406d802201b2066c3451e9600d2048ca2b1cbe28ac1ca824280c7018c1454035819a034401a4081806e19e201ac0eb03a6024407b80cf21e2456c113833f06fa0334040801919b200d440f8cab06de28b418e80b8819f0334040833f019e04b424c809106fa03ac01a816904f219ca067c0cd0932024404080eb00320cfc12a8eb1019d04b609680cd0932074c0488f41010203ac00c833f04aa00d40678c9b0efe0a9c1c581150cf104b619f8091019a12641be80eb025a289c05c8a29039e2892096c019067e02447a08f65019a12640e980f701860df40758255004e04b448789d5139e18644e9412d86320c4c5398a5b15922b1456382d7080a19247198aaa819b41940e98091019a03dc113833f1002158c0758019092a033a066c563092a033201ac33f05ae020404880eb006a034624980cc806b0f3c00c84df04aa074c07b8f4106fa00d43c3877f02ca034466c8cab019e126409640d181a2456c1ef8ebb0dc503ae040809103a600441cf80f701a21daa066c01b0122006419f828b0199033e067881f024e402a040c4df04aa06bc26485c50102144c1c3409187aa03ac0488563026204da048c0f109be0d1c12a81d3004e07e480581af099220042e28081016202d414682e301210a368058513012a0afc3dc41f9868e09542da868f0c660f541c38562832f018410840cd858209540cb81f905c60b5c14682a5052227e451c882d149603343cf429184aa0b0417182d7051a0a44152ca3b13f6293450c81190b4a0a92148c291051b009c146892e85230b041488a3d13fa0b2450d42918582191456d852f0e961d8486691a3089628520fcc2eb032e07e4160825505220ab4176804713e614bc2b6857b05da011c2d1844b14110bb619f814e855b065c19f814f14190a46160825505ba0a444fc8a39105a285c0668fbb0b020464156429185ba0cfc12a846908aa053c17f41f985820954013892b125a249c2b581f9125e11a416e84550ac907e65b785a3089624a20cbc33f04aa009c148864903f2065c0e3891b1c66247c16b814f12390a4625d8255004e24b417582e305ae0a4452642eb867e053c50742c9823207bc0668fbb1c660ab635a861722090a464fd8a490d4e2862146c027125a249c48d891f0c0e1d1c133cf350d8a17b2132c85313e900de01b828a849f048c0794235804e203a03bc1d100ed089e02683f082cb0594132422583861e720f2c5ff0ca107562c98300832b10541fe8ae88317179c46a4179882229fa0a1c235140504de01f8334826312542b140cfa0160d4c19f8cab068a114c7a58bb6815319143208b028033095400c4091807e14fa03ec3651e2d006600c85630122074c03e40918a9e00443f740198a9e184c00c82251ff2089c048911904ce02342a7913903a6102a046c6130089006630980270a9e08941138019011a04c40ea8613004e127c01f813708da09ac45585d5053d02362a782250032184c113849f026e09ac455844503a6023203ec54f1f2e452a039c61303ad012e2758563019e02a442f804b00ea003c22c83b905c20b6c4238a7704d6088a025c85f0ac6033c039804b00fa127423c83d080fb033c025885f0bf6402a025c5631446033c054807304ae091421e807d009646a46298a76819f074c0548a230ac613ac832804504aa20040a18a7700963d0c067840a809702a40258319061e)) (q (ReplayFast.packedGroup 6 0x15a45b740dd81ba0554232891082ab0b4c08e40dd81ba047206fc155138a11344e6811d02da226c01389e101ba244429680df0ed21a8c0308213042207b438880b903ce26ea0b6c44d023a037422689cd023a112c4ef81c9019e27820aac44d139a04740aa8911004e226c0be845713bd055608e89cd13c2068c44d8155139a047416589e10b4a14b43df82670ebd055612a89b4823b05b425d87c1122204744da825502aa226a08ec16d13c2278c33e811c82db278c22f89de80bf11ac02f415593c2277c261841d0e6a1d342bf88430a62047623189cc81bf04744ef8155019d0376169891100bf03744e689e10a5a16fc06f89cd13c214b4013889b05b60b844e289bb00be05f44ef811d0ed21a8c10981e701710476346844b13b9037e013889b139a278420d853f1d41037616789bb17ee158a068c75b1d49031e70e81ff1ce5026e1018dba8057072419540038b7e03740018f310eba14fc28985110bb6047a001c02b0006066429780df00be25bc02f80dd142214bc3228257013615fc3a8870501a23c1c4b680c70ad61c24487849b02d9034606e83a1079e3bdc068409b8812026a06fc0dd00ea33b412b84090836026e20a896d203a25aa015c0dd000601d4297805b168e0b4c6688257067e335c6518ced08361054025802b04620f54640402ba03a2892001c0dd0c8a14bc001805b184e2d1c169825708ba06643bb8cd107323e7421740038136000c015409b88ba016406e8257033214bc04d8f070eee060c1e980590ae2037c08e418392ee10542b8411d9a62081c689409b833203744bf84a70ad614bc1068855089a261a001c19901ba11744958257070214bc322839900c63e744bf84a7018e15ac7628ea1046e1c2416780031b4500ae0cc80dd08ba11344c385a30f921f1c4958257070214bc0c187670eca1c8c3a68adb082a129c4bb8f071f3a3f5c1e983631312337c640843b087e00ac1ad809b085204747e34183833224ac29786450b7e03742e682cf129a047c198832f061a158c4c98913044a027c0c182df13123f5c4bf419983321dc426141d58bbe18bc2d887f0806700cc84c41c58c8e016c16982971fed06c63588256834f032c0fb407980f2069a0d2c0790cbd067e03c873e801b00343298419083629220ccc41d15b5054e75f90c3152903be05180b880f3054c03c858d0b7616cc33684fd01dd054e03c858d0b76067c33085c903321a640f1815283331c040cc419f8a9a0f3c3e840ef878e29d460c40798b1a03bc03c83d31e7219b433085c9006203c43348393088616a203cc5b300f217841d786ff0e0216340cccbb90b5103be03c8099033e19b40cc80ef0c0906662b183c10bc216cc1d786f10dca12a42e440ef81de18942568199034a186c255849d09222cdc41588f4833f414c1e98b7b0ac5054e25e833f0412189a03cc099003201e40a980890a9e3e5c003821d07a619a43e885c9041619820a9c0ef0c4a12c40cc81a50c3612ac473882b164101e67aa8019013203bc31284b1095a06640d2861b00f20f4c783815311ca20ac58f407982da01e20a9c019090e1812042c63103aa0aea028c08500a1051616088670686461a074c0e915cd01960328050826f18cc1de8f02826301740e287330e6a19fc2b38145033e08ba086c061059a21e207ac759099d03b63ab80ed01b209f417b40ed84fe1eaa047c1070009021e33d8087011e171c8448a60811f383411690891cd5021e705822d211239a2042c06300de0194013801101261b7c042838f0706054c0438027046a3ba443387e720c61f7a043c01116da0f6a042c06301260044013808516220f8c4ab408581da03d40318065010a021c011801101da018c037906321e2438c04784930035023e1e783ee810f00440d880871706418c3ef82f2810f009c00890df0dbe01bc1e791670036120c12e408580c60a7a032c10d00c60194008809303d6012c1c7838302a60044013808720ca251c82885af07b50196031813707020e640378065010a1b9432a81fb1c563a6c2388f7907ae3a7c31e808f02624202042c063026e0e040428081021a1bf20fdc06300de019409b839907020214040810d04423e74232883304e642040fd8e3f1c7a0f6446f8975145e0b4c166809f16122a0c8d389da8443018c0378065026e0e641c08085021a08e44198f4304e61bd4434822084e736e46ff847107ae42041b3423988ca04da110c6f5192901be0f58e2c80cb095c08681370702018c0428081005613e41ae86e50de20e647ce84651066420403780650412080c6da83d920ba25d46d482c7059a315455a8299150501be840806f03fe389471383d920ba237c5178e15013e08c40f38c5513b61e241948a82826f018c08682391c5a04dc1c7804a826f018c11c8e2d0f8a01d40428081005604347158273026e1b9432a82211d3611c47bc83d721023a7a139c063047201d41108ece847301d4086806303d6012c1c7838302a60886228822120a1054e1398e3c821b018c1e08051010a02040a983c903d5020604086d280a30144406408581e20212028c051021907ae0f581fb0412390a0f5c6591b6d020604081fb0412347a0a9ce2d07921b4a043d0630ac502167938085010e04c62ce88328103344c1018d0480c7054c11c806305ae0b8c01a80d50102158c27580bf086e) (ReplayFast.packedGroup 6 0x1402580df06f209545f880eb0125012e1c08005039a09c486d87330cfe1a84025864f0b6211bc12a82010b1e014c15182b9022606dc094812b1fe20f843d288e080a7071c0f68061052a08442988a408097436c39986a10702001425d813308da3ba40f68533032d00d632180350096436c399867f04aa42b4132404b859a0e0401a8005033602e432181c70976105c06f83791432095406a8bf113f600dc364811103de29347158181089e290201ac2cd0c86007c0e388a7215a3eac3c1401f883204c48194005806a001c002808b009603540138121068e074c00f81370896064424b84f122aa0b6200fc0d522950016002804b004e14fc0038121006a035419f84df04aa074c02982d7006e402c236837900ae02c405a801f01fe0a72029c0270a660484173867904460a9c13d8caa8097117c12a82e3000e0cfc0028679029e0f541bc400780c60332002c027000a095401a855701aa0f9c00390df019900160318005019a44a40294005819a095401a80d5000a00dc19f807920161424115881d1942014c03f87f307860f54025407fa016074c82983d3204e012c2b184eb1696121405f827702f229f2029c03501aa074c1f984e120a60f4c2b185f108f6014a03cc255006a03540028df3006f3ac48ce83f2800b095419f802705ae0b7429f8037019a2074002888b00f20b0c18c808f12e501e626f80dc800b14fc0028223054e32ac0608d5b0526384a002c53f004e0b040238a53128a206c53f856d0c8a15f43a587510e8e1a843b08f35234629ec09780f302ae01e40f480e91956001472c82a70432085c5b784271cf2168403f4079867a328c6e48d5b041e04d409c823d00f103a61158cbf03fa08fa01bc2dd0a7e0b5c01a8255067e03c401b888b0a820bbc11582311a4d00de07880370a820bbc060c22b051e35ba01bc0f101d603540e980c1092e00dc08a84eb035603a2060c2c306320302090c0f100e9032e142829f07d5006e00d8ebc8183018c3c4407196062bec4eb90b715fd01b6036807080fb1164231811e805b3dc40d68503005a002c12b849f0ff100b603e8f71035a140c26f82570aea3c0c79c854d1f3a14d429c802c80fb3dc40d6807d225214541f9407d83ae3af428187dd0d9232c2009c013001601f42ad871300dd01f603e800b1ee2004c0d682570ff2156422c864d09be16ac08f407d8016004c22c807506a5004e005803500e6004c364801b00dd004e01a814d0c1a0954005864d09be0d4c0b585c506c9002e32681e10016095401a81d3029a302c306817b076e032c0d38b570f363f6c1df400b83c2193412b824d0016012400985590ab61d240a480c08027002c09090651eee004c091861308b200bc03a4013867e0b7416d801280170524005814902c215642a58257049a01f40aa4161893e1f44005815580e61c4c2b8400b8eee002a0a6c0350089052628d851f070d004e08f80748017095c85990870c9a0cfc122824d0026152c2a68559075a05340054013849a09141a28fa3044e008c326833f09be05242ad80c109e61d240878013002a3e2c24784a502dd05261268245068a3e8c11380232166421c19f81bb029218c4157800b83523ddc0058cd900961a542dc820b087a111c2994149849a0e1a077c0a101dd04b632484c10ee215f202fc05f112e02e2093c413048a17ca091c6e10ac5047683d829b008d040633b84a6815b018478a4089838e191c26287330e42410433f85a31fa20e343a9408386ca06f203dc0af02460612027c03905ea076a019c551098900c61598b54805f158c30981b4804b264c59a8beb168100666c28d7f005e3544641804f005e320c6a8802519f200c40fe8d690032357a012cd51005e320c01980251afa08ac6b48089210607f46af404f8416361a019c02f19060e446a88621050a3e02018c07b0a0208b423f402f806604b401880331abe140c1cd8d7f210a3ce46c08d691b0600bc6c240318066357c6a883c1025a140c1cd8d7f1b0214040188d8507060d7437286551ef20f3c6c14033824200cc1e08082806704846c380331afe0e3c6c240339b0a354400c8d69006633e4116804f144604046bf404f9aa200646b4803319f208b40908d8709f601240088d7f009e052464a86e5050a03b435280ad023900ce00c8d69009200cc6a841219f723f7478b841f049a193c0c740ad8c2218343a781a7056609342ed40839aa2012400c8d69015a33e4019c21d0a0a1cf46bf8d851b060e0401980830a8e17d46c0401980323c02056c0ad1b0d0476116807b17f2058413880ed02e20cdc17482f50686086c11d81a6815b3544116807b09f60f3c6bf8d851b0605241c78c950dca02b413882850d4a05c430990a11ebd013e1e083c9078633e40f88d8280670e646a8842d1ad236147588027009e00cc22b8cf9045a0032080c3c30792360c10e8cf8804b047408080d91afe1404012835d0dd61d0c26f81fd00d2357c2ff860d1e2e01f42df8120823b35fc1c88d8481bf049c5db40558a42015429e40dd830e02cc057824e80bf04742df884313c2037406f89dd0b461efc3b3873702aa226c5f584c31222017c4ef415581ba047406f89dd0b4616fc42180271222055422e89e913bd05564f080dd023a037c4ee85a30b7e210c3df87670e46009c488904106c6273438689db0762)))) (q (q (ReplayFast.packedGroup 6 0x2e4199803f023d017e2498a4900b2007c52085a3007a27a4496405b807a0434496405980b2127c5274059949a016405c84931492160c020c01f148200f4496883b0e6619fc327811b143e017c50782e306460a640208a19116a0b1c02d901080bf00f449682cd033501668d38a0f092629242528a4f006b00f4496803508c628a2024c45f149900f6230805f00de283c5fb8a4f05c2074403a8027116a29240e480770e5e1cd4368856700ca0d24315803d143204942a982990576119402c8a1f04b2003402480e6807b009c45a803d14910196507832f00ca02e203bc02714621194006406f9492009c45a8467149a01bc524801f1482119c52683bb04e2009c45a81c908ca28a400690330e661cd435086c70ec2159c03f8a190aa6016407380c300ee07b429982cf042101fe162801917562a7a03ac30d00ea283c5fb8a4f14920ee452683bb004e22d42328a29206601fc7a48a1f053205f450c407f80ea283c5fb87ff017101d6524830d07720eec52681d1004e22d40e4801f148201d47b88a4f0b320a0c01c407594920c341dc8a4d004e22d4037c2db143200f60be84651451007e00f84511259007e01e801f089601ba01ec01f116a113c526844b038a292200fc44f149a112c00f844d000a14cc29f82d31d4212841bc401f8896007c52780b91492190c01e844f149a139c399867f0d8e1d8403a82d700fd01d600f8a4f149202e401e844f149a139c39786d10e661d84363867f0c8601d403fcd7b143101d60368f20807b292405c801f149e283c598844f1499007e2278075149a007c50780b9077612ec0df843500fe2864040867f022e1cd42b382d70532122c8318a1f148a22d401e844d14520034276805d01ce05dc09f407f80fe0206399811680ff1b1c80a825906ad01d62258a48803f02e408382cd003e11340028018803f0b3422588b51492113c1dd801f089a28a2037c44d001901b612c82611ed2287a032ca0f0b060c8c50f4061953e1b3469b405f88ce2932028c05f00fe022a027c04f0a9a1324025404f87da118c319862d001e05ac1cf404b801e0e7a024c19d206900e68068f871a6d00862078194802f153c128400f80c6003c364801700ea0954010843300723ba40758fdb001643c201cc46d00631254014c4930ac50086007801700ea095482586c900a1005e231800f002e004408f40178042003c00888330d920e641a083dd002e0124121908300da00a4226845d08660d041a1838104ae3e74125800b009600e4159829b0061012e3ef85630866152c24481890bfa038419180318f8614ac08e82fb0282298437d80870b8e1fa474140298686029c5b88f768047133c159804e802f008400883990d92118c22e801706460c9c12b8f9d0061005e22e8463001e00442a2801700460d041ee883307321b2462a8029066206c403780810c76233c124810111d6027c16981e50a5e0aa2014c26d01ae0cda011c3430666461c10081db04da13748a34017801e0d0400883dd0686008441983810d920a6c011817104023154231845d089a00a40a2801901da05044028017018e372a014c333056e0ae40db86370942094c0304023801e0d0400883dd004220cc1cc86c90702118c22e844d0052008c0404029853631540148327006300c45c7852a806321c403740238536008c433801901da0504154880508721b9430986bd066e012c17482811b95008e15b82b9036e18dc12982568043003c008854510661b2427f839907020194024873d0486420c03682571f3a092c00587df0ac643c47bb8433023e0d0c1a0802300420a6c15980e1031200e2010c02105ee00c4027402185420f0401080d901f20f3c04786c101fa096c7708ec91da63b6c7088d4909a613d2047c6ed0cba0d747618f6d20ba3982011c285068209c4049810f032609ac02782b50045003e232800e810f35641048da280cb03440478209013501861ce81091fb60192007c46100c20214058814b02a2009c043800e810b1eb489484db0ba2176a007c2570372003c1a18085064e029421987910c5e133c0538b4d0615029605280aa8163153c7cb87d70b3902962b1852b203a006a042c2570f8a315405280ab0a56006c7ce80db0aea097c5bb8085007102ae1f58047111619ec7058e69045a2294506871b141d029612b84330c5e097c0538ebd00dd024e06c82f704ea03b2043c02704ae01840dc87c5001e09c45fb829b042a0cbc19187df0ac643c41378433012614cc05283cf1e0e3af40a9808700e301c446d40a5812614cc013800f0fbe09bc150856307821f1462a8257037204cc1e78f071d7a298404385cb05aa082436790731ab1024e2b183c1004e024c0068e0b1dc6368c8768ec48127009c3e28c550ac6095c0dc81a1079e08ec7838ebd1a86382c6d18e690a523b5a030c02703ae0a1414f8061077211643ae82870ac6222c1e087c50196382c7718da300de0be484182fb051643b2047c8091c25022e58988be80ff017c07780a5114901e619a83b10bf50186142829f0772011a02bc64b0f6200e2029c66301562c1c20188e2809708b40b940358c860b340cd80b9006a012c00f81c700a60b7445b80cf1169014e09983811422190c00f84bb00a63ba40f6800d116a436c2988a710e65014e09983811422190c25d88af001a4312025c4bb0702) (q (ReplayFast.packedGroup 6 0x43c200ec1e1003a006c0e5800f01ee02cc057807b00aa0e7c013401d8036072c014800f003a011401b8043016e01ba021c1b301a61dfa013c1cb0052012400780b700f218b41a4401d801e3bd41a9401b808a006c021805f00c6000412a8eb1004e07d400e90f0804f00a4013913680c7010c02f804504aa0d0c0ea4043861a0114007802903a609541a48eb10c5a0ec41cf80768037003c1a980010086012403e801b0f220ec2021c043008b003c1a940438002010c0078b5d004e00a40229137006d0116013802908da10d40228005001e0124772887b12a214bc6688e9b1bc240dc372865506da143428581ce808b003c3fb80488053124c031401f83b20774119400580fe0124014808115ee001400f815702b605744ea8ac909420c940b18201066a17e431684e0803f00a400f804514521ffc58089d5063e01b2022c07f001e0954531833d03a600a457c802712e2071c024801f1602020457b8099102a03dc25080c3008a05d203fc08115ee007c58085e700522be432188d9039201fc56f85fb01121c9c23b8ae907423c1c53180c5010d02260148af903920674043c0e50146002203fc08115ee12844ea802915f2236400f8b010c861dcc514404581022bdc4ea815b00522be400f8b010c860c7418b8a7f15920a64559804512e204643c0404593aa2c0418b8ac9063a29fc14c8ab300522be40408af700fe2bfc228833b15e5007e24f8adf094627540148af9003e23642fd80a1017a016a00fc255000a298c0228a29064e007c5644029805212545804081891612242b1407f861a0ee203ec4630c6901de02480df097201dc18f8045012d01de007882680eb002c0eb406f8092003c1cf833480db2be44ea86871601019e22087928093002c024406580ce02443f28a948093003c0244063811a158a024c001009215c2030c899083a275202fc00f0016209a02ec13b09d1016e02e8d1100b6177469782070d9231fa02dc05b1a21017602e8d1100be34441cb83990b150176688806100960e7402e8c7e80c3344402fc53f00b5017600582071a5d016e6a1858b0412018c69740298bfe00a202cc18b11b900460088240809b18cc316863700160d4c126868e8037117c00d8ebd04aa193c00281d506a500de7ce80368093002c281800680830004005807c807f430c01a403980163a546fa803900163a546fa86c9040e336a01ec001050d00e61048ec4805b118c26d800b15ca00b2010c8eb10e218ec080810705a2006200fc2170892445c0ac83130c2a1a1200bc02100a5002e00584950052002e00f800f009200e412b824d04960cfc1a28347002e00fc020828b00160b9416d82e1007a02544374041809200e412b824b07aa18148328fa30319002e024803904ae0934125833f068a0d1c00b8041007e0b045088ced0a660b8c16e80950be621bc00585ce8093003c020803f2015011e007900a808317743e6403f803e00e475e8fd3079e00e42fd4013802642cc89485ad0bb600b2009c4df04ae192c2ef86e10f62184c0eb80130916049a01bc1f3009a00da01ec475008d00ee5a28b38807300040024035801e336200fc0010eed004600884190836263a008c891082e223a003c5710fba32c2000c01f00220e7c226800703a600d40008007003e00440fc839f089a0f4c41b8352806b147487885190bb60112003c03f0ac60f54003401f807e01a200ec0270662219a004c03d125a002400f803500b2007445a803d125a06fc51a84631452017420780e30ace1cd422f84bf14910076004801d08c600f400f892c803b002401e892d003a007e1698a4c803b016401a801d149200f449681bf14520de425f872f0da21ccc33f80090582193c572825500b6283c16383311432293c0368bb4803b002403280488013002424a8a4f08be293431f845d149a00f44968035037e007c5208a290a6602b2004c03d125a00d402c8a35003e29043fe87fb14920074527883b0c861cc43a28009149a2f540204009837e20ec399867f1fa21cc4381872f0e4a1d8439090670206041432185a303be16542cb902f2082468c01d838d0a0e00e43cb871d0e2e1c0400486570dd6135c04e836b06be0e9c1fc83ca80733c3c62483a50555007602f8a49006a016451a801f148200f449681bf02361ff43fd85ff091629140ad801d149a0eec2d180391a6e3be404089e90e5e0414081867f0e4213dc3838fd1208202ec2cf803b071a1bdc3aa83a307f21c9c0648146803b017c5078a49006a016401e892d037e1ebc45a801d097e118c0988a2880bf292401a8059003e290401e892d0236041c77c8fad149a118c1bc40358172018405c805f149a469c507845f006a292202fc0b900be125c524405f80be01862518a4e80bf191c01e892d038e007c5208e030e661d840d78a0f065e017c50c82cb205a018202fc03d125a016451a8e03003e290432387330ec206bc507872120820d8c3978725038e046c14c8355143e18b419c848d148a1ecc337815d14760e841f281a480b3017c52784931492016401e892d038e128469b80b90e662cc433f86c70ec2283c0378a190532160c50f406f85962ccc81082050279019601e82d31259017e02c803d125a0b4c02c803d125a124c52481c7003e290402f852500ca28a4044839507122a6a032c6470b7e071c3dd87332176) (ReplayFast.packedGroup 5 0x1e4003804b012d008e30680970046004c2ac855b00160e5c1cc8167009a024c1a98099048a23a2011c6110c9600f200ac007012e010400380130ab2156c04b86110c1a005403c804a802b001c04b839702ce0e6441c804d021d001e005852b000e00fc015802f0ab2008c00a860d0c2201942ac8381021e026402b809d169e020c01a40238056001c1998007007e00ac011802f0ab200543068611008e029405b80658c6e057c04640478046016c02380ba805f004c059849d005d008e005852a802b00ac003803f0ab6005400980b3093a016c22e80a6802b140c26e84d9007e002c1c08035057a1db2003c0070a060192003c02b007e0d0c8a3800b000e008c0078cb0800f00ac1a187a100160054033800f00d2012c003402b80160a2401580130ac6127404a802e805700ac231803c8057127c03985030fbe43c40058289007e01ac135801506f600d403a802a80e71f7c01f855f02162d241348073007a193c43240738fbe00fc0858b4904d201ae0058289057a136c01a81d700550196005800f0ae100fe035846101561364281806b008e00e483d800b03ae01cc310856300b60f0424d80bb007e0192055c06b008e131c055907b0016075c03986210ac6136c3d0805b0936203c05d8441006902ae22f806a80cb0194401406b80d6023600780aa80d7011c005908700d600ac5758034805700140468a7d005629e2023c047089a118c7c98f170095011e055839d008d02ae0058cb080a33c1c049402f80a2016a009c00f0026118c01780138156158c00580130a7e15c203cc46508c6150c0564061948e05d4528401982ca006200bc01700a60fec03c40018002018202cc00100b100460008010817f00048704071800201c2010c001004102f600083f6802f000400b40138002004a05dc0010285015e26f805680a30004028402f800200ba05bc4df01e90036000800c816b137c0b440538002014a059c001043d02c60008224815f000412340ad8002047a055c0010bf5029e0008478814b000434940a38002233a050c00110e1027626f87588137000431d409989be1c5204bc0011d79025600080bc8127000412b408f8002232a046c0011179022e00088c48113000445c4087800222ca042c0011175020600088ec80ff0004449407d800223f203dc00111b901e600088d280ef000446b406f800223c2036c00111dd018e00088b080bf0004447405580022412024c0011205011600088fe808700044794037800223da016c001118500a600088f4804f0004446401d8002233200dc8f90003002c00d8001010a00b429f401b801e0d4c00d81cb003a06cc069882f1816))) (q (q (ReplayFast.packedGroup 4 0x8600f87de80330744005801906a2154c5a5401f893e004a00ec00b00963e4c1a9401b8912004a00cc00b0536001a00bc0b10046005c010855109821cc42f78019003605d402a40198b0a05fc59d40178046005c00c801d004a2cfa00ec7bd0ee62cb44c48beb166d00663de80b121e200a4022805f00de3ebc3ba846d1e620b4c3dd40178f7a008c05887df0056002c26087310bde00b400b809f0b0a05fc7e48a9d159e0a643f3401781621ef426087310d52007c3a287330e421cbc0058017005e15240ba86db0c3e178c2f2806d004e00dc00e812d00324104304832304523a22017c7bd010a01fc0218049067a27b42b685a32082105c051819f06c6013c02c402d81621ef426087350ace1cc43a285ef0e661c84011802d005e01fc021804920820cac1b18f9d010100be2a481750c3a187c01381cf006d00b604f858502fe406c58f8b2f1316036c2ba906d2081008e0588009004600b4001806302ea0222016ca3f12562fac043402b84e2001a011c061149500865a08b3d007601f2003c0070ac640740494017811e00b40ba808a802b2bf420e807a800f001c00a80170926025a00ac015000e002c22e846508c6008200ac7ff000e0054050845d017d005e02980bd002d005624a8014802f005c0024015802a001c04b81150046) (ReplayFast.packedGroup 3 0x24454a80fb0b1210c421285d8801b001c0078009086a004c27c838f19d60f3c1ea8b6b00b6322454a87a318c10026003800f086a004c1e08cdf19e2322c3d38cf28007001c2268007089e006405c801b001a002400f800708a2000c01987350e9a14cc2bf40038012292c00180868037070c0e08086803312840094017889a001e00b801f000d005e00983cf00a2006400b83970732007200bc00b0046006400d801f08c600f41a1830d21e21194010804f004a140c1ce8f850f4216f41318017013632c2012c04b0031008e197829e8033003c010801f0026002c1e7829f064643c426d801908da02d486b80970ae1)) (q (ReplayFast.packedGroup 2 0x1c4054800b015e1cc43a2852f000a006400f91830e36000400a80590f69002e00c801f15fa2bd44e9877300ed002600780130782002c4018009001a00441c88edf1b462a5407d805c8023003c00588030012003400384510072004409d8d98801b0e541c980388013001c007800b100610d4004800d19ba) (ReplayFast.packedGroup 1 0x62005c000801f09b5000600b80130912000c004800708a2113c00c801f000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23852 : (runProg 6 (evenMask 217) (s23852,get4 s23852 0) p23852).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H3_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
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
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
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
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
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
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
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
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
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
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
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
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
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
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3894 := (m.poolC true [7] [16, 32] 0 1 (by decide))
  have Z3918 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [44] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4185 := (m.poolC true [13, 61] [16] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4383 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [35, 38] [16] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5926 := (m.poolC false [39] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5950 := (m.poolC false [57] [30, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6185 := (m.poolC false [17, 27] [30] 0 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6245 := (m.poolC false [18, 27] [30] 0 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  intro h20 h82 h84 h86 h88 h96 h104 h106 h108 h110 h118 h120
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u32 := (R u96 Z1606 96)
  have u42 := (R u106 Z2136 106)
  have u105 := (R u110 (R u108 (R u106 Z2163 106) 108) 110)
  have u98 := (R u110 (R u108 (R u106 Z2173 106) 108) 110)
  have u122 := (R u110 (R u108 (R u106 Z2174 106) 108) 110)
  have u74 := (R u110 (R u108 (R u106 Z2175 106) 108) 110)
  have u44 := (R u108 Z2242 108)
  have u46 := (R u110 Z2348 110)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have good : Claims4 f s23852 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4308 u86 86),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u20 Z978 20),(R Z5328 u86 86),(R u20 Z978 20),(R u20 Z978 20)⟩,⟨Z2036,Z6320,Z2036,Z2036⟩,⟨(R (R Z3198 u46 46) u54 54),(R (R Z7264 u82 82) u122 122),(R (R Z3198 u46 46) u54 54),(R (R Z3198 u46 46) u54 54)⟩⟩,⟨⟨(R u1 Z207 1),(R Z4724 u120 120),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1298,Z5549,Z1298,Z1298⟩,⟨(R u110 (R u106 Z2375 106) 110),Z6728,(R u110 (R u106 Z2375 106) 110),(R u110 (R u106 Z2375 106) 110)⟩,⟨Z3436,(R (R Z7596 u98 98) u122 122),Z3436,Z3436⟩⟩,⟨⟨(R u65 Z449 65),(R Z4901 u120 120),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1492,(R Z5787 u120 120),Z1492,Z1492⟩,⟨(R u49 Z2551 49),(R Z6898 u74 74),(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3668⟩,⟨⟨(R Z696 u46 46),(R Z5033 u120 120),(R Z696 u46 46),(R Z696 u46 46)⟩,⟨Z1818,Z6060,Z1818,Z1818⟩,⟨(R (R Z2883 u24 24) u54 54),(R Z7109 u74 74),(R (R Z2883 u24 24) u54 54),(R (R Z2883 u24 24) u54 54)⟩,Z3882⟩⟩,⟨⟨⟨Z35,Z4392,Z35,Z35⟩,⟨(R Z1070 u86 86),(R Z5361 u86 86),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2052,Z6504,Z2052,Z2052⟩,⟨(R u63 Z3241 63),Z7332,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z262,(R Z4765 u120 120),Z262,Z262⟩,⟨Z1341,(R Z5581 u120 120),Z1341,Z1341⟩,⟨(R u110 (R u106 Z2392 106) 110),(R (R Z6758 u82 82) u105 105),(R u110 (R u106 Z2392 106) 110),(R u110 (R u106 Z2392 106) 110)⟩,⟨Z3510,(R Z7670 u104 104),Z3510,Z3510⟩⟩,⟨⟨(R u79 Z539 79),(R Z4940 u86 86),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R Z1522 u32 32),(R Z5832 u120 120),(R Z1522 u32 32),(R Z1522 u32 32)⟩,⟨(R u113 Z2636 113),(R Z6936 u98 98),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3719⟩,⟨⟨(R u15 Z737 15),(R Z5076 u86 86),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1871,(R Z6108 u74 74),Z1871,Z1871⟩,⟨(R u63 Z3023 63),(R (R Z7151 u74 74) u122 122),(R u63 Z3023 63),(R u63 Z3023 63)⟩,Z4032⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4496,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z1153 u24 24),(R (R Z5405 u86 86) u120 120),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u108 Z2223 108),Z6572,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u63 Z3266 63),(R (R Z7377 u104 104) u105 105),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R Z299 u86 86),Z4818,(R Z299 u86 86),(R Z299 u86 86)⟩,⟨Z1394,Z5652,Z1394,Z1394⟩,⟨(R (R Z2477 u44 44) u46 46),(R Z6808 u98 98),(R (R Z2477 u44 44) u46 46),(R (R Z2477 u44 44) u46 46)⟩,⟨Z3560,(R Z7745 u98 98),Z3560,Z3560⟩⟩,⟨⟨(R Z588 u44 44),Z4966,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u96 (R u88 Z1646 88) 96),Z5871,(R u96 (R u88 Z1646 88) 96),(R u96 (R u88 Z1646 88) 96)⟩,⟨(R (R Z2699 u84 84) u120 120),(R (R Z7016 u104 104) u105 105),(R (R Z2699 u84 84) u120 120),(R (R Z2699 u84 84) u120 120)⟩,Z3773⟩,⟨⟨(R u15 Z760 15),Z5113,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1924,(R Z6185 u82 82),Z1924,Z1924⟩,⟨Z3075,(R (R Z7192 u82 82) u98 98),Z3075,Z3075⟩,Z4098⟩⟩,⟨⟨⟨(R u20 Z161 20),Z4620,(R u20 Z161 20),(R u20 Z161 20)⟩,⟨Z1262,Z5469,Z1262,Z1262⟩,⟨(R u108 (R u106 Z2281 106) 108),(R Z6644 u104 104),(R u108 (R u106 Z2281 106) 108),(R u108 (R u106 Z2281 106) 108)⟩,⟨Z3335,(R (R Z7452 u98 98) u122 122),Z3335,Z3335⟩⟩,⟨⟨(R Z374 u24 24),Z4872,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨(R u96 Z1432 96),Z5759,(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨(R u113 Z2529 113),(R (R Z6847 u98 98) u122 122),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3613,(R (R (R Z7822 u104 104) u105 105) u122 122),Z3613,Z3613⟩⟩,⟨⟨(R u79 Z646 79),Z4990,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R Z1737 u42 42),Z6000,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R (R u118 (R Z2802 u86 86) 118) u120 120),(R Z7057 u74 74),(R (R u118 (R Z2802 u86 86) 118) u120 120),(R (R u118 (R Z2802 u86 86) 118) u120 120)⟩,Z3860⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z5162 u120 120),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1993,Z6236,Z1993,Z1993⟩,⟨Z3124,(R Z7235 u82 82),Z3124,Z3124⟩,Z4160⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4332,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u20 Z985 20),(R Z5334 u86 86),(R u20 Z985 20),(R u20 Z985 20)⟩,⟨Z2040,Z6420,Z2040,Z2040⟩,⟨(R (R Z3203 u46 46) u54 54),(R (R (R Z7272 u82 82) u104 104) u105 105),(R (R Z3203 u46 46) u54 54),(R (R Z3203 u46 46) u54 54)⟩⟩,⟨⟨(R u65 Z226 65),Z4742,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1302,(R Z5556 u120 120),Z1302,Z1302⟩,⟨(R u110 (R u106 Z2379 106) 110),(R (R Z6741 u74 74) u104 104),(R u110 (R u106 Z2379 106) 110),(R u110 (R u106 Z2379 106) 110)⟩,⟨Z3456,(R Z7633 u98 98),Z3456,Z3456⟩⟩,⟨⟨(R Z481 u42 42),Z4906,(R Z481 u42 42),(R Z481 u42 42)⟩,⟨(R Z1497 u95 95),Z5794,(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨(R u49 Z2598 49),(R Z6905 u82 82),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3683⟩,⟨⟨(R u110 Z707 110),Z5047,(R u110 Z707 110),(R u110 Z707 110)⟩,⟨Z1824,Z6068,Z1824,Z1824⟩,⟨(R u49 Z2920 49),(R (R Z7117 u74 74) u122 122),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3954⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4413,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1075,(R (R Z5379 u86 86) u120 120),Z1075,Z1075⟩,⟨Z2096,(R Z6532 u122 122),Z2096,Z2096⟩,⟨(R u127 Z3248 127),(R Z7336 u104 104),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z269,(R Z4789 u86 86),Z269,Z269⟩,⟨Z1370,Z5586,Z1370,Z1370⟩,⟨Z2401,Z6767,Z2401,Z2401⟩,⟨Z3528,(R (R Z7690 u98 98) u104 104),Z3528,Z3528⟩⟩,⟨⟨(R u79 Z550 79),(R Z4946 u86 86),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1532,(R Z5836 u120 120),Z1532,Z1532⟩,⟨(R u20 Z2656 20),(R Z6970 u122 122),(R u20 Z2656 20),(R u20 Z2656 20)⟩,Z3739⟩,⟨⟨(R u79 Z742 79),(R Z5082 u86 86),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1892,(R Z6128 u74 74),Z1892,Z1892⟩,⟨(R u63 Z3037 63),(R Z7173 u82 82),(R u63 Z3037 63),(R u63 Z3037 63)⟩,Z4044⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4556,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u88 Z1159 88),(R (R Z5412 u86 86) u120 120),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R Z2241 u105 105),(R Z6599 u122 122),(R Z2241 u105 105),(R Z2241 u105 105)⟩,⟨(R u63 Z3272 63),(R Z7424 u98 98),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u15 Z315 15),Z4824,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R u20 Z1403 20),(R Z5669 u120 120),(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨(R u110 (R u108 Z2493 108) 110),Z6818,(R u110 (R u108 Z2493 108) 110),(R u110 (R u108 Z2493 108) 110)⟩,⟨Z3577,(R (R (R Z7758 u98 98) u105 105) u122 122),Z3577,Z3577⟩⟩,⟨⟨Z599,Z4971,Z599,Z599⟩,⟨(R u96 (R Z1655 u95 95) 96),Z5942,(R u96 (R Z1655 u95 95) 96),(R u96 (R Z1655 u95 95) 96)⟩,⟨(R u118 (R u113 Z2727 113) 118),(R (R Z7026 u105 105) u122 122),(R u118 (R u113 Z2727 113) 118),(R u118 (R u113 Z2727 113) 118)⟩,Z3827⟩,⟨⟨(R u15 Z767 15),Z5128,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1937,(R (R Z6196 u82 82) u98 98),Z1937,Z1937⟩,⟨(R Z3094 u44 44),(R Z7199 u82 82),(R Z3094 u44 44),(R Z3094 u44 44)⟩,Z4107⟩⟩,⟨⟨⟨Z180,(R Z4640 u120 120),Z180,Z180⟩,⟨Z1283,Z5504,Z1283,Z1283⟩,⟨(R u108 Z2285 108),(R Z6664 u105 105),(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨Z3392,(R Z7471 u104 104),Z3392,Z3392⟩⟩,⟨⟨(R Z379 u24 24),(R Z4880 u120 120),(R Z379 u24 24),(R Z379 u24 24)⟩,⟨Z1447,(R Z5765 u120 120),Z1447,Z1447⟩,⟨(R u113 Z2533 113),Z6860,(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3635⟩,⟨⟨(R u79 Z658 79),Z5001,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1787,(R Z6008 u105 105),Z1787,Z1787⟩,⟨Z2806,(R Z7070 u74 74),Z2806,Z2806⟩,Z3864⟩,⟨⟨(R u20 Z877 20),Z5171,(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z2015,Z6252,Z2015,Z2015⟩,⟨(R u63 Z3128 63),(R Z7240 u82 82),(R u63 Z3128 63),(R u63 Z3128 63)⟩,(R Z4180 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4352,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R u20 Z995 20) u24 24),(R Z5338 u86 86),(R (R u20 Z995 20) u24 24),(R (R u20 Z995 20) u24 24)⟩,⟨Z2044,Z6464,Z2044,Z2044⟩,⟨(R u118 Z3218 118),(R (R (R Z7282 u82 82) u105 105) u122 122),(R u118 Z3218 118),(R u118 Z3218 118)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4748 u120 120),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1306,(R Z5563 u120 120),Z1306,Z1306⟩,⟨(R u110 Z2384 110),(R Z6749 u82 82),(R u110 Z2384 110),(R u110 Z2384 110)⟩,⟨Z3465,(R Z7643 u98 98),Z3465,Z3465⟩⟩,⟨⟨(R Z485 u42 42),Z4912,(R Z485 u42 42),(R Z485 u42 42)⟩,⟨Z1506,(R Z5811 u120 120),Z1506,Z1506⟩,⟨(R u113 Z2621 113),(R (R Z6910 u82 82) u104 104),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3691⟩,⟨⟨(R Z718 u74 74),Z5052,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨Z1831,(R Z6079 u105 105),Z1831,Z1831⟩,⟨(R u113 Z2953 113),(R (R Z7121 u74 74) u104 104),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3996⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4440,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1093,(R Z5384 u86 86),Z1093,Z1093⟩,⟨(R Z2107 u42 42),(R Z6540 u98 98),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u127 Z3253 127),Z7344,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z277,(R Z4794 u86 86),Z277,Z277⟩,⟨Z1381,Z5613,Z1381,Z1381⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6772 u104 104),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3536,Z7709,Z3536,Z3536⟩⟩,⟨⟨Z562,(R Z4951 u86 86),Z562,Z562⟩,⟨(R u96 Z1539 96),(R Z5857 u120 120),(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨(R u20 Z2666 20),Z6979,(R u20 Z2666 20),(R u20 Z2666 20)⟩,Z3759⟩,⟨⟨(R u79 Z747 79),(R Z5087 u86 86),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1899,(R Z6140 u74 74),Z1899,Z1899⟩,⟨(R u127 Z3051 127),(R (R Z7178 u82 82) u98 98),(R u127 Z3051 127),(R u127 Z3051 127)⟩,(R Z4060 u86 86)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4572,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1171,(R Z5417 u86 86),Z1171,Z1171⟩,⟨(R u108 (R u106 Z2272 106) 108),(R Z6608 u105 105),(R u108 (R u106 Z2272 106) 108),(R u108 (R u106 Z2272 106) 108)⟩,⟨(R u127 (R u96 Z3300 96) 127),Z7431,(R u127 (R u96 Z3300 96) 127),(R u127 (R u96 Z3300 96) 127)⟩⟩,⟨⟨(R u79 Z331 79),Z4859,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1410,Z5700,Z1410,Z1410⟩,⟨(R u49 Z2515 49),Z6826,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3589,(R Z7784 u105 105),Z3589,Z3589⟩⟩,⟨⟨(R u108 Z609 108),Z4977,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5964 u82 82),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2739 113),(R (R Z7041 u74 74) u82 82),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3831⟩,⟨⟨(R u96 (R u79 Z790 79) 96),Z5151,(R u96 (R u79 Z790 79) 96),(R u96 (R u79 Z790 79) 96)⟩,⟨(R u110 Z1959 110),(R (R Z6207 u82 82) u104 104),(R u110 Z1959 110),(R u110 Z1959 110)⟩,⟨(R u108 Z3105 108),(R Z7224 u82 82),(R u108 Z3105 108),(R u108 Z3105 108)⟩,Z4120⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4688,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1288,Z5519,Z1288,Z1288⟩,⟨Z2313,(R Z6708 u122 122),Z2313,Z2313⟩,⟨Z3397,(R Z7571 u104 104),Z3397,Z3397⟩⟩,⟨⟨(R u88 Z391 88),Z4890,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1478,Z5775,Z1478,Z1478⟩,⟨(R u113 Z2537 113),(R Z6871 u105 105),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3642⟩,⟨⟨Z671,(R Z5018 u120 120),Z671,Z671⟩,⟨Z1797,(R Z6031 u74 74),Z1797,Z1797⟩,⟨(R u127 Z2846 127),(R (R Z7081 u74 74) u122 122),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3874⟩,⟨⟨Z943,Z5192,Z943,Z943⟩,⟨(R Z2027 u104 104),Z6264,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u127 Z3153 127),(R (R Z7248 u82 82) u98 98),(R u127 Z3153 127),(R u127 Z3153 127)⟩,(R Z4276 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4376,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1027,(R (R Z5349 u86 86) u120 120),Z1027,Z1027⟩,⟨Z2048,Z6483,Z2048,Z2048⟩,⟨(R u63 Z3234 63),Z7299,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z247,Z4758,Z247,Z247⟩,⟨(R (R Z1337 u74 74) u122 122),(R Z5574 u120 120),(R (R Z1337 u74 74) u122 122),(R (R Z1337 u74 74) u122 122)⟩,⟨(R u110 Z2388 110),(R (R Z6754 u82 82) u98 98),(R u110 Z2388 110),(R u110 Z2388 110)⟩,⟨Z3493,(R Z7653 u104 104),Z3493,Z3493⟩⟩,⟨⟨(R u15 Z518 15),Z4920,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1517,Z5816,Z1517,Z1517⟩,⟨(R u113 Z2632 113),Z6920,(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3703⟩,⟨⟨(R u15 Z730 15),Z5056,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u108 Z1853 108),(R Z6099 u122 122),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z2978,(R (R Z7134 u74 74) u98 98),Z2978,Z2978⟩,Z4016⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4460 u120 120),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R Z1102 u24 24) u54 54),(R Z5393 u86 86),(R (R Z1102 u24 24) u54 54),(R (R Z1102 u24 24) u54 54)⟩,⟨Z2204,(R Z6559 u98 98),Z2204,Z2204⟩,⟨(R u127 Z3258 127),(R (R Z7355 u98 98) u104 104),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R Z294 u86 86),(R Z4798 u86 86),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R Z1389 u95 95),(R Z5629 u120 120),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6783 u98 98),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3542,(R Z7731 u122 122),Z3542,Z3542⟩⟩,⟨⟨Z576,Z4962,Z576,Z576⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5864,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R (R Z2695 u84 84) u120 120),(R (R Z6994 u98 98) u104 104),(R (R Z2695 u84 84) u120 120),(R (R Z2695 u84 84) u120 120)⟩,Z3763⟩,⟨⟨(R u79 Z753 79),Z5105,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1918,(R (R Z6167 u74 74) u122 122),Z1918,Z1918⟩,⟨(R u127 Z3062 127),(R Z7185 u82 82),(R u127 Z3062 127),(R u127 Z3062 127)⟩,Z4084⟩⟩,⟨⟨⟨Z141,Z4584,Z141,Z141⟩,⟨Z1235,Z5441,Z1235,Z1235⟩,⟨(R u108 Z2276 108),(R Z6628 u122 122),(R u108 Z2276 108),(R u108 Z2276 108)⟩,⟨Z3323,Z7441,Z3323,Z3323⟩⟩,⟨⟨(R u79 Z344 79),(R Z4865 u120 120),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1423,Z5753,Z1423,Z1423⟩,⟨(R u113 Z2525 113),(R Z6839 u98 98),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3596,(R (R Z7802 u104 104) u122 122),Z3596,Z3596⟩⟩,⟨⟨(R u15 Z621 15),Z4983,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1733 u42 42),Z5988,(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u118 Z2787 118),(R (R (R Z7046 u74 74) u82 82) u104 104),(R u118 Z2787 118),(R u118 Z2787 118)⟩,Z3848⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z5156,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1978,(R Z6223 u82 82),Z1978,Z1978⟩,⟨Z3115,(R Z7229 u82 82),Z3115,Z3115⟩,Z4140⟩⟩,⟨⟨⟨Z194,Z4704,Z194,Z194⟩,⟨Z1294,Z5543,Z1294,Z1294⟩,⟨(R u110 Z2329 110),Z6719,(R u110 Z2329 110),(R u110 Z2329 110)⟩,⟨Z3420,Z7585,Z3420,Z3420⟩⟩,⟨⟨(R u1 Z414 1),Z4896,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1482,(R Z5783 u120 120),Z1482,Z1482⟩,⟨(R u49 Z2544 49),(R Z6889 u74 74),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3649⟩,⟨⟨Z692,(R Z5026 u120 120),Z692,Z692⟩,⟨Z1813,Z6040,Z1813,Z1813⟩,⟨Z2876,(R Z7104 u74 74),Z2876,Z2876⟩,Z3878⟩,⟨⟨(R Z967 u84 84),(R Z5323 u86 86),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2032,(R Z6292 u122 122),Z2032,Z2032⟩,⟨(R u127 Z3165 127),(R (R (R Z7256 u82 82) u98 98) u122 122),(R u127 Z3165 127),(R u127 Z3165 127)⟩,(R Z4300 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4316,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u20 Z979 20),(R Z5330 u86 86),(R u20 Z979 20),(R u20 Z979 20)⟩,⟨Z2037,(R Z6323 u104 104),Z2037,Z2037⟩,⟨(R Z3199 u54 54),(R (R Z7265 u82 82) u104 104),(R Z3199 u54 54),(R Z3199 u54 54)⟩⟩,⟨⟨(R u1 Z213 1),Z4733,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1299,Z5551,Z1299,Z1299⟩,⟨(R u110 Z2376 110),(R Z6736 u74 74),(R u110 Z2376 110),(R u110 Z2376 110)⟩,⟨Z3437,(R Z7615 u104 104),Z3437,Z3437⟩⟩,⟨⟨Z460,(R Z4902 u120 120),Z460,Z460⟩,⟨(R Z1494 u95 95),Z5788,(R Z1494 u95 95),(R Z1494 u95 95)⟩,⟨(R u118 (R u113 Z2568 113) 118),(R (R Z6900 u74 74) u122 122),(R u118 (R u113 Z2568 113) 118),(R u118 (R u113 Z2568 113) 118)⟩,Z3672⟩,⟨⟨(R Z697 u46 46),Z5034,(R Z697 u46 46),(R Z697 u46 46)⟩,⟨Z1819,(R Z6063 u98 98),Z1819,Z1819⟩,⟨(R Z2884 u24 24),(R Z7110 u74 74),(R Z2884 u24 24),(R Z2884 u24 24)⟩,Z3885⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4404,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1071 u86 86),(R Z5373 u86 86),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2053,(R Z6507 u104 104),Z2053,Z2053⟩,⟨(R u63 Z3242 63),(R Z7333 u98 98),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z263,Z4766,Z263,Z263⟩,⟨Z1364,Z5582,Z1364,Z1364⟩,⟨(R u110 (R u106 Z2393 106) 110),(R Z6761 u82 82),(R u110 (R u106 Z2393 106) 110),(R u110 (R u106 Z2393 106) 110)⟩,⟨Z3515,(R (R Z7672 u104 104) u122 122),Z3515,Z3515⟩⟩,⟨⟨(R u79 Z543 79),(R Z4942 u86 86),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R u96 Z1527 96),Z5833,(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨Z2645,Z6938,Z2645,Z2645⟩,Z3722⟩,⟨⟨(R u15 Z738 15),(R Z5078 u86 86),(R u15 Z738 15),(R u15 Z738 15)⟩,⟨Z1873,(R Z6112 u74 74),Z1873,Z1873⟩,⟨(R u63 Z3024 63),(R (R Z7155 u74 74) u104 104),(R u63 Z3024 63),(R u63 Z3024 63)⟩,Z4034⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4504 u120 120),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1154 u24 24),(R Z5406 u86 86),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u108 Z2224 108),(R Z6576 u104 104),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u63 Z3267 63),(R Z7380 u104 104),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z300,Z4821,Z300,Z300⟩,⟨(R u20 Z1396 20),Z5663,(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨(R Z2478 u46 46),(R Z6811 u104 104),(R Z2478 u46 46),(R Z2478 u46 46)⟩,⟨Z3561,(R (R Z7747 u98 98) u122 122),Z3561,Z3561⟩⟩,⟨⟨(R Z589 u44 44),Z4967,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u96 (R u88 Z1647 88) 96),(R Z5872 u120 120),(R u96 (R u88 Z1647 88) 96),(R u96 (R u88 Z1647 88) 96)⟩,⟨Z2700,(R Z7019 u104 104),Z2700,Z2700⟩,Z3774⟩,⟨⟨(R u15 Z762 15),Z5117,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1925,(R Z6188 u82 82),Z1925,Z1925⟩,⟨Z3080,(R Z7193 u82 82),Z3080,Z3080⟩,Z4100⟩⟩,⟨⟨⟨Z172,Z4628,Z172,Z172⟩,⟨Z1264,(R Z5470 u120 120),Z1264,Z1264⟩,⟨(R u108 (R u106 Z2282 106) 108),(R (R Z6651 u104 104) u122 122),(R u108 (R u106 Z2282 106) 108),(R u108 (R u106 Z2282 106) 108)⟩,⟨Z3372,Z7458,Z3372,Z3372⟩⟩,⟨⟨(R Z376 u24 24),(R Z4873 u120 120),(R Z376 u24 24),(R Z376 u24 24)⟩,⟨(R u96 Z1433 96),Z5762,(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R u113 Z2530 113),(R Z6849 u104 104),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3620,(R (R Z7831 u104 104) u122 122),Z3620,Z3620⟩⟩,⟨⟨(R u79 Z647 79),Z4998,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1765,(R Z6003 u104 104),Z1765,Z1765⟩,⟨(R (R u118 (R Z2803 u86 86) 118) u120 120),(R (R Z7058 u74 74) u98 98),(R (R u118 (R Z2803 u86 86) 118) u120 120),(R (R u118 (R Z2803 u86 86) 118) u120 120)⟩,Z3861⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z5163,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1996,Z6244,Z1996,Z1996⟩,⟨(R u63 Z3125 63),(R (R Z7237 u82 82) u122 122),(R u63 Z3125 63),(R u63 Z3125 63)⟩,Z4168⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4336,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u20 Z986 20),(R Z5335 u86 86),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨Z2041,(R Z6455 u98 98),Z2041,Z2041⟩,⟨(R u118 (R u110 Z3211 110) 118),(R (R Z7275 u82 82) u104 104),(R u118 (R u110 Z3211 110) 118),(R u118 (R u110 Z3211 110) 118)⟩⟩,⟨⟨(R u65 Z227 65),Z4743,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1303,Z5557,Z1303,Z1303⟩,⟨(R u110 (R u106 Z2380 106) 110),(R Z6745 u74 74),(R u110 (R u106 Z2380 106) 110),(R u110 (R u106 Z2380 106) 110)⟩,⟨Z3458,(R Z7636 u104 104),Z3458,Z3458⟩⟩,⟨⟨(R Z482 u42 42),Z4907,(R Z482 u42 42),(R Z482 u42 42)⟩,⟨(R Z1499 u95 95),Z5802,(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u49 Z2606 49),(R (R Z6907 u82 82) u98 98),(R u49 Z2606 49),(R u49 Z2606 49)⟩,Z3684⟩,⟨⟨Z711,(R Z5048 u120 120),Z711,Z711⟩,⟨Z1825,Z6071,Z1825,Z1825⟩,⟨(R u49 Z2921 49),(R (R Z7118 u74 74) u98 98),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3976⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4415,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1081,(R Z5380 u86 86),Z1081,Z1081⟩,⟨Z2099,(R Z6535 u98 98),Z2099,Z2099⟩,⟨(R u127 Z3249 127),Z7340,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z270,(R Z4790 u86 86),Z270,Z270⟩,⟨Z1371,Z5588,Z1371,Z1371⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6768,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3531,(R Z7694 u98 98),Z3531,Z3531⟩⟩,⟨⟨(R u79 Z555 79),(R Z4948 u86 86),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1533,Z5837,Z1533,Z1533⟩,⟨(R u20 Z2657 20),(R Z6972 u98 98),(R u20 Z2657 20),(R u20 Z2657 20)⟩,Z3741⟩,⟨⟨(R u79 Z743 79),(R Z5084 u86 86),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1893,(R (R Z6131 u74 74) u98 98),Z1893,Z1893⟩,⟨(R u127 Z3045 127),(R Z7175 u82 82),(R u127 Z3045 127),(R u127 Z3045 127)⟩,Z4048⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4557,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u88 Z1161 88),(R Z5413 u86 86),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u108 (R u106 Z2269 106) 108),(R Z6600 u122 122),(R u108 (R u106 Z2269 106) 108),(R u108 (R u106 Z2269 106) 108)⟩,⟨(R u127 Z3291 127),Z7425,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u15 Z318 15),Z4825,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1404,Z5671,Z1404,Z1404⟩,⟨(R u49 Z2509 49),(R Z6819 u98 98),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3578,(R (R Z7767 u98 98) u122 122),Z3578,Z3578⟩⟩,⟨⟨(R u108 Z600 108),Z4973,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1659,(R Z5950 u122 122),Z1659,Z1659⟩,⟨(R u118 (R u113 Z2731 113) 118),(R Z7035 u122 122),(R u118 (R u113 Z2731 113) 118),(R u118 (R u113 Z2731 113) 118)⟩,Z3828⟩,⟨⟨(R u79 Z786 79),Z5136,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R Z1946 u46 46),(R Z6200 u82 82),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R Z3095 u44 44),(R Z7215 u82 82),(R Z3095 u44 44),(R Z3095 u44 44)⟩,Z4108⟩⟩,⟨⟨⟨Z185,Z4644,Z185,Z185⟩,⟨Z1285,(R Z5506 u120 120),Z1285,Z1285⟩,⟨(R u108 Z2286 108),(R (R Z6671 u105 105) u122 122),(R u108 Z2286 108),(R u108 Z2286 108)⟩,⟨Z3393,(R (R Z7473 u104 104) u122 122),Z3393,Z3393⟩⟩,⟨⟨(R u88 Z382 88),Z4881,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1452,Z5766,Z1452,Z1452⟩,⟨(R u113 Z2534 113),(R (R Z6863 u104 104) u105 105),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3637⟩,⟨⟨(R u79 Z659 79),Z5012,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1788,Z6019,Z1788,Z1788⟩,⟨(R u63 Z2814 63),(R Z7071 u74 74),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3866⟩,⟨⟨Z889,(R Z5187 u120 120),Z889,Z889⟩,⟨Z2016,(R Z6255 u98 98),Z2016,Z2016⟩,⟨(R u63 Z3140 63),(R (R Z7241 u82 82) u104 104),(R u63 Z3140 63),(R u63 Z3140 63)⟩,Z4184⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4356,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R u20 Z996 20) u24 24),(R Z5339 u86 86),(R (R u20 Z996 20) u24 24),(R (R u20 Z996 20) u24 24)⟩,⟨Z2045,(R Z6467 u104 104),Z2045,Z2045⟩,⟨(R u118 (R u110 Z3223 110) 118),(R (R Z7291 u82 82) u122 122),(R u118 (R u110 Z3223 110) 118),(R u118 (R u110 Z3223 110) 118)⟩⟩,⟨⟨(R u65 Z238 65),Z4750,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1307,Z5564,Z1307,Z1307⟩,⟨(R u110 (R u106 Z2385 106) 110),(R Z6751 u82 82),(R u110 (R u106 Z2385 106) 110),(R u110 (R u106 Z2385 106) 110)⟩,⟨Z3467,(R Z7644 u98 98),Z3467,Z3467⟩⟩,⟨⟨Z512,Z4917,Z512,Z512⟩,⟨Z1508,Z5812,Z1508,Z1508⟩,⟨(R u113 Z2622 113),(R Z6914 u82 82),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3694⟩,⟨⟨(R u15 Z726 15),Z5053,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1834,(R Z6080 u105 105),Z1834,Z1834⟩,⟨(R u113 Z2956 113),(R Z7125 u74 74),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z4000⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4448,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z1098 u24 24) u54 54),(R Z5386 u86 86),(R (R Z1098 u24 24) u54 54),(R (R Z1098 u24 24) u54 54)⟩,⟨(R Z2108 u42 42),(R (R Z6543 u98 98) u104 104),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u127 Z3254 127),(R Z7346 u104 104),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z284,(R Z4795 u86 86),Z284,Z284⟩,⟨Z1382,(R Z5614 u120 120),Z1382,Z1382⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6776,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3538,(R Z7715 u104 104),Z3538,Z3538⟩⟩,⟨⟨Z565,Z4952,Z565,Z565⟩,⟨(R u96 Z1542 96),Z5858,(R u96 Z1542 96),(R u96 Z1542 96)⟩,⟨(R u20 Z2667 20),(R Z6982 u98 98),(R u20 Z2667 20),(R u20 Z2667 20)⟩,Z3760⟩,⟨⟨(R u79 Z748 79),Z5092,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1900,(R (R Z6144 u74 74) u104 104),Z1900,Z1900⟩,⟨(R u127 Z3056 127),(R Z7179 u82 82),(R u127 Z3056 127),(R u127 Z3056 127)⟩,Z4064⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4574,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1181 u95 95),Z5421,(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨(R u108 Z2273 108),Z6619,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨Z3317,(R Z7434 u98 98),Z3317,Z3317⟩⟩,⟨⟨(R u79 Z334 79),Z4860,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u20 Z1414 20),Z5703,(R u20 Z1414 20),(R u20 Z1414 20)⟩,⟨(R u49 Z2518 49),(R Z6829 u98 98),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3591,(R (R Z7786 u105 105) u122 122),Z3591,Z3591⟩⟩,⟨⟨(R u108 Z611 108),Z4978,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5968,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2743 113),(R (R Z7042 u74 74) u82 82),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3832⟩,⟨⟨(R u96 (R u79 Z792 79) 96),Z5153,(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨(R u118 Z1960 118),(R (R Z6208 u82 82) u104 104),(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨Z3106,(R (R Z7226 u82 82) u122 122),Z3106,Z3106⟩,(R Z4128 u86 86)⟩⟩,⟨⟨⟨(R Z191 u84 84),Z4694,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1290,Z5522,Z1290,Z1290⟩,⟨Z2315,(R Z6714 u82 82),Z2315,Z2315⟩,⟨Z3399,Z7575,Z3399,Z3399⟩⟩,⟨⟨(R u88 Z393 88),Z4893,(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1479,(R Z5776 u120 120),Z1479,Z1479⟩,⟨(R u113 Z2540 113),(R Z6882 u122 122),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3644⟩,⟨⟨Z676,Z5019,Z676,Z676⟩,⟨Z1808,(R Z6032 u74 74),Z1808,Z1808⟩,⟨(R u127 Z2849 127),(R Z7095 u74 74),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3875⟩,⟨⟨(R Z964 u84 84),(R Z5313 u86 86),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z2028 u104 104),(R Z6268 u104 104),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u127 Z3154 127),(R (R Z7249 u82 82) u98 98),(R u127 Z3154 127),(R u127 Z3154 127)⟩,(R Z4284 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4383,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1044,(R Z5350 u86 86),Z1044,Z1044⟩,⟨Z2049,(R Z6492 u122 122),Z2049,Z2049⟩,⟨(R u63 Z3235 63),Z7304,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z250,Z4759,Z250,Z250⟩,⟨(R (R (R Z1338 u74 74) u82 82) u122 122),Z5575,(R (R (R Z1338 u74 74) u82 82) u122 122),(R (R (R Z1338 u74 74) u82 82) u122 122)⟩,⟨(R u110 Z2389 110),(R Z6755 u82 82),(R u110 Z2389 110),(R u110 Z2389 110)⟩,⟨Z3495,Z7657,Z3495,Z3495⟩⟩,⟨⟨(R u15 Z519 15),(R Z4937 u86 86),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1518,Z5824,Z1518,Z1518⟩,⟨(R u113 Z2633 113),Z6921,(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3704⟩,⟨⟨(R u15 Z731 15),(R Z5073 u86 86),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1854,(R Z6100 u122 122),Z1854,Z1854⟩,⟨(R Z2986 u42 42),(R (R (R Z7136 u74 74) u98 98) u122 122),(R Z2986 u42 42),(R Z2986 u42 42)⟩,Z4017⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4464,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1129,(R (R Z5394 u86 86) u120 120),Z1129,Z1129⟩,⟨(R Z2210 u44 44),(R Z6560 u98 98),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u127 Z3260 127),(R Z7359 u98 98),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R Z296 u86 86),Z4812,(R Z296 u86 86),(R Z296 u86 86)⟩,⟨(R Z1390 u95 95),(R Z5647 u120 120),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨Z2454,Z6785,Z2454,Z2454⟩,⟨Z3543,(R (R Z7734 u98 98) u104 104),Z3543,Z3543⟩⟩,⟨⟨Z579,(R Z4963 u120 120),Z579,Z579⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5866 u120 120),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R (R Z2696 u84 84) u120 120),(R Z6998 u98 98),(R (R Z2696 u84 84) u120 120),(R (R Z2696 u84 84) u120 120)⟩,Z3764⟩,⟨⟨(R u79 Z755 79),Z5106,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1920,(R (R Z6168 u74 74) u122 122),Z1920,Z1920⟩,⟨(R u127 Z3063 127),(R (R Z7187 u82 82) u122 122),(R u127 Z3063 127),(R u127 Z3063 127)⟩,Z4086⟩⟩,⟨⟨⟨(R u20 Z158 20),Z4592,(R u20 Z158 20),(R u20 Z158 20)⟩,⟨Z1259,Z5444,Z1259,Z1259⟩,⟨(R u108 Z2277 108),(R (R Z6631 u104 104) u105 105),(R u108 Z2277 108),(R u108 Z2277 108)⟩,⟨Z3324,(R Z7445 u98 98),Z3324,Z3324⟩⟩,⟨⟨(R u79 Z346 79),Z4866,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u96 Z1426 96),Z5756,(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨(R u113 Z2526 113),(R (R Z6841 u98 98) u104 104),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3602,(R (R Z7807 u105 105) u122 122),Z3602,Z3602⟩⟩,⟨⟨(R u15 Z622 15),Z4987,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1734 u42 42),(R Z5991 u98 98),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u118 Z2796 118),(R (R Z7050 u74 74) u82 82),(R u118 Z2796 118),(R u118 Z2796 118)⟩,Z3849⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z5157,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1984,(R Z6224 u82 82),Z1984,Z1984⟩,⟨(R u108 Z3116 108),(R Z7230 u82 82),(R u108 Z3116 108),(R u108 Z3116 108)⟩,Z4144⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4712 u120 120),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1295,Z5545,Z1295,Z1295⟩,⟨(R u110 Z2330 110),Z6720,(R u110 Z2330 110),(R u110 Z2330 110)⟩,⟨Z3432,(R Z7587 u122 122),Z3432,Z3432⟩⟩,⟨⟨(R u1 Z415 1),(R Z4898 u120 120),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1483,Z5784,Z1483,Z1483⟩,⟨(R u49 Z2545 49),(R Z6890 u74 74),(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3661⟩,⟨⟨(R Z693 u46 46),Z5027,(R Z693 u46 46),(R Z693 u46 46)⟩,⟨Z1814,Z6043,Z1814,Z1814⟩,⟨(R Z2880 u54 54),(R (R Z7106 u74 74) u122 122),(R Z2880 u54 54),(R Z2880 u54 54)⟩,Z3879⟩,⟨⟨(R u20 Z972 20),(R (R Z5324 u86 86) u120 120),(R u20 Z972 20),(R u20 Z972 20)⟩,⟨Z2033,(R Z6311 u98 98),Z2033,Z2033⟩,⟨(R u127 Z3166 127),(R (R Z7258 u82 82) u104 104),(R u127 Z3166 127),(R u127 Z3166 127)⟩,(R (R Z4301 u86 86) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4320,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u20 Z980 20),(R Z5331 u86 86),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z2038,(R Z6328 u105 105),Z2038,Z2038⟩,⟨(R Z3200 u46 46),(R Z7269 u82 82),(R Z3200 u46 46),(R Z3200 u46 46)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4735 u86 86),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1300,Z5553,Z1300,Z1300⟩,⟨(R u110 Z2377 110),(R Z6737 u74 74),(R u110 Z2377 110),(R u110 Z2377 110)⟩,⟨Z3451,(R (R Z7617 u104 104) u122 122),Z3451,Z3451⟩⟩,⟨⟨Z470,Z4903,Z470,Z470⟩,⟨(R Z1495 u95 95),Z5792,(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨Z2594,(R Z6901 u82 82),Z2594,Z2594⟩,Z3677⟩,⟨⟨Z705,Z5035,Z705,Z705⟩,⟨Z1821,(R Z6064 u98 98),Z1821,Z1821⟩,⟨(R (R Z2885 u24 24) u54 54),(R (R Z7111 u74 74) u104 104),(R (R Z2885 u24 24) u54 54),(R (R Z2885 u24 24) u54 54)⟩,Z3894⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4408,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1072 u86 86),(R Z5374 u86 86),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2055,(R Z6511 u105 105),Z2055,Z2055⟩,⟨(R u63 Z3244 63),Z7334,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z267,(R Z4785 u86 86),Z267,Z267⟩,⟨Z1366,(R Z5584 u120 120),Z1366,Z1366⟩,⟨(R u110 Z2394 110),(R (R Z6763 u82 82) u122 122),(R u110 Z2394 110),(R u110 Z2394 110)⟩,⟨Z3517,(R Z7686 u122 122),Z3517,Z3517⟩⟩,⟨⟨(R u79 Z544 79),(R Z4943 u86 86),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u96 Z1529 96),Z5834,(R u96 Z1529 96),(R u96 Z1529 96)⟩,⟨Z2647,(R Z6939 u104 104),Z2647,Z2647⟩,Z3733⟩,⟨⟨(R u15 Z739 15),(R Z5079 u86 86),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1879,(R Z6120 u74 74),Z1879,Z1879⟩,⟨(R u63 Z3025 63),(R (R (R Z7157 u74 74) u104 104) u122 122),(R u63 Z3025 63),(R u63 Z3025 63)⟩,Z4036⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4506,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u88 Z1156 88),(R (R Z5409 u86 86) u120 120),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R u108 Z2225 108),(R Z6580 u105 105),(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u63 Z3269 63),(R Z7396 u122 122),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z308 15),Z4822,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1398,Z5664,Z1398,Z1398⟩,⟨(R Z2479 u44 44),Z6815,(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨Z3572,(R (R Z7751 u98 98) u104 104),Z3572,Z3572⟩⟩,⟨⟨(R Z590 u44 44),Z4969,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u96 (R u88 Z1649 88) 96),(R Z5886 u82 82),(R u96 (R u88 Z1649 88) 96),(R u96 (R u88 Z1649 88) 96)⟩,⟨(R u49 Z2712 49),(R (R Z7021 u104 104) u122 122),(R u49 Z2712 49),(R u49 Z2712 49)⟩,Z3823⟩,⟨⟨(R u15 Z763 15),Z5118,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1928,(R Z6192 u82 82),Z1928,Z1928⟩,⟨Z3082,(R Z7194 u82 82),Z3082,Z3082⟩,Z4104⟩⟩,⟨⟨⟨Z174,Z4632,Z174,Z174⟩,⟨Z1267,Z5479,Z1267,Z1267⟩,⟨(R u108 (R u106 Z2283 106) 108),(R (R Z6652 u104 104) u122 122),(R u108 (R u106 Z2283 106) 108),(R u108 (R u106 Z2283 106) 108)⟩,⟨Z3375,(R Z7461 u104 104),Z3375,Z3375⟩⟩,⟨⟨(R Z377 u24 24),Z4878,(R Z377 u24 24),(R Z377 u24 24)⟩,⟨(R u96 Z1439 96),Z5763,(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R u113 Z2531 113),Z6853,(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3632⟩,⟨⟨(R u79 Z656 79),(R Z4999 u120 120),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1770,(R Z6004 u104 104),Z1770,Z1770⟩,⟨(R u118 (R Z2804 u86 86) 118),(R (R Z7061 u74 74) u104 104),(R u118 (R Z2804 u86 86) 118),(R u118 (R Z2804 u86 86) 118)⟩,Z3862⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z5168,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2001,Z6245,Z2001,Z2001⟩,⟨(R u63 Z3126 63),(R (R Z7238 u82 82) u98 98),(R u63 Z3126 63),(R u63 Z3126 63)⟩,Z4172⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4340,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u20 Z990 20),(R Z5336 u86 86),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z2042,(R Z6456 u98 98),Z2042,Z2042⟩,⟨(R u118 Z3212 118),(R (R (R Z7277 u82 82) u104 104) u122 122),(R u118 Z3212 118),(R u118 Z3212 118)⟩⟩,⟨⟨(R u65 Z232 65),Z4746,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1304,Z5560,Z1304,Z1304⟩,⟨(R u110 (R u106 Z2381 106) 110),(R (R Z6747 u74 74) u122 122),(R u110 (R u106 Z2381 106) 110),(R u110 (R u106 Z2381 106) 110)⟩,⟨Z3460,Z7640,Z3460,Z3460⟩⟩,⟨⟨(R Z483 u42 42),Z4909,(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1500,Z5803,Z1500,Z1500⟩,⟨(R u49 Z2608 49),(R Z6908 u82 82),(R u49 Z2608 49),(R u49 Z2608 49)⟩,Z3686⟩,⟨⟨(R u110 Z712 110),Z5049,(R u110 Z712 110),(R u110 Z712 110)⟩,⟨Z1828,Z6072,Z1828,Z1828⟩,⟨(R u49 Z2929 49),(R Z7119 u74 74),(R u49 Z2929 49),(R u49 Z2929 49)⟩,Z3980⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4432,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1082,(R Z5381 u86 86),Z1082,Z1082⟩,⟨(R Z2104 u42 42),(R Z6536 u98 98),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u127 Z3250 127),(R Z7342 u122 122),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z272,(R Z4791 u86 86),Z272,Z272⟩,⟨Z1375,Z5596,Z1375,Z1375⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6769 u98 98),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3533,(R Z7698 u104 104),Z3533,Z3533⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4949 u86 86) u120 120),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1536,Z5853,Z1536,Z1536⟩,⟨Z2664,Z6974,Z2664,Z2664⟩,Z3756⟩,⟨⟨(R u79 Z744 79),(R (R Z5085 u86 86) u120 120),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1894,(R (R Z6132 u74 74) u98 98),Z1894,Z1894⟩,⟨(R u127 Z3049 127),(R Z7176 u82 82),(R u127 Z3049 127),(R u127 Z3049 127)⟩,Z4052⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4560,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u88 Z1162 88),(R (R Z5415 u86 86) u120 120),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u108 (R u106 Z2270 106) 108),(R Z6603 u104 104),(R u108 (R u106 Z2270 106) 108),(R u108 (R u106 Z2270 106) 108)⟩,⟨(R u127 (R u96 Z3294 96) 127),Z7426,(R u127 (R u96 Z3294 96) 127),(R u127 (R u96 Z3294 96) 127)⟩⟩,⟨⟨(R u15 Z320 15),Z4844,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u20 Z1408 20),Z5685,(R u20 Z1408 20),(R u20 Z1408 20)⟩,⟨(R u49 Z2510 49),Z6820,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3579,(R Z7779 u104 104),Z3579,Z3579⟩⟩,⟨⟨(R u108 Z601 108),Z4975,(R u108 Z601 108),(R u108 Z601 108)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5956,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u118 (R u113 Z2732 113) 118),(R (R Z7038 u74 74) u82 82),(R u118 (R u113 Z2732 113) 118),(R u118 (R u113 Z2732 113) 118)⟩,Z3829⟩,⟨⟨(R u96 (R u79 Z787 79) 96),Z5148,(R u96 (R u79 Z787 79) 96),(R u96 (R u79 Z787 79) 96)⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z6203 u82 82),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R Z3096 u44 44),(R Z7216 u82 82),(R Z3096 u44 44),(R Z3096 u44 44)⟩,(R Z4112 u120 120)⟩⟩,⟨⟨⟨(R Z188 u84 84),Z4680,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1286,Z5508,Z1286,Z1286⟩,⟨(R u108 Z2293 108),(R (R Z6672 u105 105) u122 122),(R u108 Z2293 108),(R u108 Z2293 108)⟩,⟨Z3394,(R Z7476 u105 105),Z3394,Z3394⟩⟩,⟨⟨(R u88 Z385 88),Z4882,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1470,Z5767,Z1470,Z1470⟩,⟨(R u113 Z2535 113),(R Z6866 u104 104),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3639⟩,⟨⟨(R u79 Z660 79),Z5013,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1789,(R Z6027 u122 122),Z1789,Z1789⟩,⟨(R u63 Z2815 63),(R Z7074 u74 74),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3868⟩,⟨⟨Z917,Z5189,Z917,Z917⟩,⟨(R Z2024 u104 104),(R Z6256 u98 98),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u127 Z3151 127),(R Z7245 u82 82),(R u127 Z3151 127),(R u127 Z3151 127)⟩,Z4185⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4360 u120 120),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1023,(R Z5346 u86 86),Z1023,Z1023⟩,⟨Z2046,(R Z6468 u104 104),Z2046,Z2046⟩,⟨(R u63 Z3232 63),Z7295,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4752 u86 86),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1308,Z5565,Z1308,Z1308⟩,⟨(R u110 (R u106 Z2386 106) 110),(R Z6752 u82 82),(R u110 (R u106 Z2386 106) 110),(R u110 (R u106 Z2386 106) 110)⟩,⟨Z3488,(R (R Z7645 u98 98) u104 104),Z3488,Z3488⟩⟩,⟨⟨(R u15 Z513 15),(R Z4918 u120 120),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1509,Z5813,Z1509,Z1509⟩,⟨(R u113 Z2623 113),(R (R Z6916 u82 82) u122 122),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3697⟩,⟨⟨(R u15 Z727 15),(R Z5054 u120 120),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1837,Z6091,Z1837,Z1837⟩,⟨Z2966,(R (R Z7127 u74 74) u122 122),Z2966,Z2966⟩,Z4004⟩⟩,⟨⟨⟨(R (R (R Z87 u74 74) u82 82) u98 98),Z4452,(R (R (R Z87 u74 74) u82 82) u98 98),(R (R (R Z87 u74 74) u82 82) u98 98)⟩,⟨(R (R Z1099 u24 24) u54 54),(R (R Z5387 u86 86) u120 120),(R (R Z1099 u24 24) u54 54),(R (R Z1099 u24 24) u54 54)⟩,⟨Z2189,(R (R Z6544 u98 98) u104 104),Z2189,Z2189⟩,⟨(R u127 Z3255 127),Z7350,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z286,(R (R Z4796 u86 86) u120 120),Z286,Z286⟩,⟨Z1383,Z5617,Z1383,Z1383⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6778 u122 122),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3539,(R (R Z7717 u104 104) u122 122),Z3539,Z3539⟩⟩,⟨⟨Z567,Z4953,Z567,Z567⟩,⟨Z1545,Z5859,Z1545,Z1545⟩,⟨Z2681,(R Z6985 u104 104),Z2681,Z2681⟩,Z3761⟩,⟨⟨(R u79 Z750 79),Z5093,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1901,(R Z6159 u74 74),Z1901,Z1901⟩,⟨(R u127 Z3057 127),(R Z7180 u82 82),(R u127 Z3057 127),(R u127 Z3057 127)⟩,Z4068⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4576,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u96 (R u88 Z1216 88) 96),(R Z5428 u120 120),(R u96 (R u88 Z1216 88) 96),(R u96 (R u88 Z1216 88) 96)⟩,⟨(R u108 Z2274 108),Z6620,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3318,Z7436,Z3318,Z3318⟩⟩,⟨⟨(R u79 Z335 79),Z4863,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R Z1417 u32 32),(R Z5705 u120 120),(R Z1417 u32 32),(R Z1417 u32 32)⟩,⟨(R u49 Z2520 49),(R Z6832 u104 104),(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨Z3594,(R Z7795 u122 122),Z3594,Z3594⟩⟩,⟨⟨(R Z612 u74 74),Z4979,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5972,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2744 113),(R (R (R Z7043 u74 74) u82 82) u98 98),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3842⟩,⟨⟨(R u79 Z793 79),(R Z5154 u120 120),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u118 (R u110 Z1970 110) 118),(R (R Z6211 u82 82) u105 105),(R u118 (R u110 Z1970 110) 118),(R u118 (R u110 Z1970 110) 118)⟩,⟨(R u108 Z3107 108),(R Z7227 u82 82),(R u108 Z3107 108),(R u108 Z3107 108)⟩,Z4132⟩⟩,⟨⟨⟨(R Z192 u84 84),Z4696,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1291,Z5530,Z1291,Z1291⟩,⟨(R Z2318 u46 46),Z6715,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3417,(R Z7577 u122 122),Z3417,Z3417⟩⟩,⟨⟨(R u88 Z396 88),Z4894,(R u88 Z396 88),(R u88 Z396 88)⟩,⟨Z1480,Z5779,Z1480,Z1480⟩,⟨Z2541,(R (R Z6884 u74 74) u82 82),Z2541,Z2541⟩,Z3645⟩,⟨⟨Z682,Z5021,Z682,Z682⟩,⟨Z1809,(R Z6036 u82 82),Z1809,Z1809⟩,⟨(R u127 Z2852 127),(R Z7096 u74 74),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3876⟩,⟨⟨(R Z965 u84 84),(R Z5314 u86 86),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z2029,(R Z6272 u105 105),Z2029,Z2029⟩,⟨(R u127 Z3162 127),(R (R (R Z7250 u82 82) u98 98) u104 104),(R u127 Z3162 127),(R u127 Z3162 127)⟩,(R Z4292 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4384,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1046,(R Z5353 u86 86),Z1046,Z1046⟩,⟨Z2050,(R Z6495 u98 98),Z2050,Z2050⟩,⟨(R u63 Z3237 63),Z7320,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z256,Z4760,Z256,Z256⟩,⟨(R (R (R Z1339 u74 74) u82 82) u122 122),(R Z5578 u120 120),(R (R (R Z1339 u74 74) u82 82) u122 122),(R (R (R Z1339 u74 74) u82 82) u122 122)⟩,⟨(R u110 Z2390 110),(R Z6756 u82 82),(R u110 Z2390 110),(R u110 Z2390 110)⟩,⟨Z3496,(R Z7660 u104 104),Z3496,Z3496⟩⟩,⟨⟨(R u15 Z530 15),(R Z4938 u86 86),(R u15 Z530 15),(R u15 Z530 15)⟩,⟨Z1519,Z5828,Z1519,Z1519⟩,⟨(R u113 Z2634 113),(R Z6922 u98 98),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3706⟩,⟨⟨(R u15 Z732 15),(R Z5074 u86 86),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u108 Z1864 108),(R (R Z6103 u74 74) u82 82),(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨(R Z2989 u42 42),(R Z7142 u74 74),(R Z2989 u42 42),(R Z2989 u42 42)⟩,Z4020⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4476,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1141,(R Z5395 u86 86),Z1141,Z1141⟩,⟨(R Z2212 u44 44),(R (R Z6567 u98 98) u122 122),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 (R Z3263 u95 95) 127),Z7367,(R u127 (R Z3263 u95 95) 127),(R u127 (R Z3263 u95 95) 127)⟩⟩,⟨⟨(R Z297 u86 86),Z4816,(R Z297 u86 86),(R Z297 u86 86)⟩,⟨(R Z1392 u95 95),Z5648,(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨(R (R Z2475 u44 44) u46 46),(R Z6786 u104 104),(R (R Z2475 u44 44) u46 46),(R (R Z2475 u44 44) u46 46)⟩,⟨Z3553,(R Z7738 u98 98),Z3553,Z3553⟩⟩,⟨⟨Z586,Z4964,Z586,Z586⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5869 u120 120),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R Z2697 u84 84),Z7006,(R Z2697 u84 84),(R Z2697 u84 84)⟩,Z3765⟩,⟨⟨(R (R u79 Z757 79) u95 95),Z5109,(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨Z1922,(R Z6172 u82 82),Z1922,Z1922⟩,⟨Z3068,(R Z7190 u82 82),Z3068,Z3068⟩,Z4088⟩⟩,⟨⟨⟨Z159,Z4606,Z159,Z159⟩,⟨Z1260,Z5452,Z1260,Z1260⟩,⟨(R u108 (R u106 Z2279 106) 108),(R (R Z6632 u104 104) u105 105),(R u108 (R u106 Z2279 106) 108),(R u108 (R u106 Z2279 106) 108)⟩,⟨Z3326,(R (R Z7446 u98 98) u104 104),Z3326,Z3326⟩⟩,⟨⟨Z353,Z4867,Z353,Z353⟩,⟨(R u96 Z1427 96),Z5757,(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R u113 Z2527 113),(R (R Z6842 u98 98) u105 105),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3603,(R Z7816 u122 122),Z3603,Z3603⟩⟩,⟨⟨(R u15 Z634 15),(R Z4988 u120 120),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1735,(R Z5992 u98 98),Z1735,Z1735⟩,⟨(R (R u118 Z2800 118) u120 120),(R (R (R Z7052 u74 74) u82 82) u122 122),(R (R u118 Z2800 118) u120 120),(R (R u118 Z2800 118) u120 120)⟩,Z3854⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z5159,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1989,(R (R Z6231 u82 82) u122 122),Z1989,Z1989⟩,⟨(R u108 Z3117 108),(R (R Z7231 u82 82) u104 104),(R u108 Z3117 108),(R u108 Z3117 108)⟩,Z4152⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4716,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1296,Z5547,Z1296,Z1296⟩,⟨(R u110 Z2331 110),Z6722,(R u110 Z2331 110),(R u110 Z2331 110)⟩,⟨Z3433,(R (R Z7590 u98 98) u104 104),Z3433,Z3433⟩⟩,⟨⟨(R u1 Z426 1),Z4899,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1490,Z5785,Z1490,Z1490⟩,⟨(R u49 Z2549 49),(R (R Z6891 u74 74) u98 98),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3663⟩,⟨⟨(R Z694 u46 46),Z5028,(R Z694 u46 46),(R Z694 u46 46)⟩,⟨Z1815,Z6044,Z1815,Z1815⟩,⟨(R (R Z2881 u24 24) u54 54),(R Z7107 u74 74),(R (R Z2881 u24 24) u54 54),(R (R Z2881 u24 24) u54 54)⟩,Z3880⟩,⟨⟨(R u20 Z973 20),(R Z5325 u86 86),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z2034,(R Z6312 u98 98),Z2034,Z2034⟩,⟨Z3175,(R (R Z7259 u82 82) u105 105),Z3175,Z3175⟩,(R (R Z4303 u86 86) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4324,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u20 Z984 20),(R Z5332 u86 86),(R u20 Z984 20),(R u20 Z984 20)⟩,⟨Z2039,Z6416,Z2039,Z2039⟩,⟨(R (R Z3201 u46 46) u54 54),(R (R Z7271 u82 82) u122 122),(R (R Z3201 u46 46) u54 54),(R (R Z3201 u46 46) u54 54)⟩⟩,⟨⟨(R u65 Z225 65),Z4741,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1301,Z5555,Z1301,Z1301⟩,⟨(R u110 Z2378 110),(R (R Z6738 u74 74) u98 98),(R u110 Z2378 110),(R u110 Z2378 110)⟩,⟨Z3452,(R Z7631 u122 122),Z3452,Z3452⟩⟩,⟨⟨Z471,(R Z4905 u86 86),Z471,Z471⟩,⟨(R Z1496 u95 95),(R Z5793 u120 120),(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨(R u49 Z2597 49),(R Z6902 u82 82),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3680⟩,⟨⟨(R u110 Z706 110),Z5043,(R u110 Z706 110),(R u110 Z706 110)⟩,⟨Z1822,Z6067,Z1822,Z1822⟩,⟨Z2912,(R Z7115 u74 74),Z2912,Z2912⟩,Z3918⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4412 u120 120),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1074 u86 86),(R Z5378 u86 86),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2095,Z6524,Z2095,Z2095⟩,⟨(R u63 Z3247 63),Z7335,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z268,(R Z4786 u86 86),Z268,Z268⟩,⟨Z1369,(R Z5585 u120 120),Z1369,Z1369⟩,⟨(R u110 Z2398 110),Z6764,(R u110 Z2398 110),(R u110 Z2398 110)⟩,⟨Z3524,(R Z7688 u98 98),Z3524,Z3524⟩⟩,⟨⟨(R u79 Z545 79),(R Z4944 u86 86),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R u96 Z1530 96),(R Z5835 u120 120),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R u20 Z2654 20),Z6943,(R u20 Z2654 20),(R u20 Z2654 20)⟩,Z3735⟩,⟨⟨(R u15 Z741 15),(R Z5080 u86 86),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1881,(R Z6124 u74 74),Z1881,Z1881⟩,⟨(R u63 Z3030 63),(R (R Z7171 u74 74) u122 122),(R u63 Z3030 63),(R u63 Z3030 63)⟩,(R Z4040 u120 120)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4508,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u88 Z1158 88),(R Z5410 u86 86),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2235,Z6591,Z2235,Z2235⟩,⟨(R u63 Z3270 63),(R Z7422 u122 122),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4823 u120 120),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u20 Z1402 20),Z5668,(R u20 Z1402 20),(R u20 Z1402 20)⟩,⟨(R u110 (R u108 Z2492 108) 110),(R Z6817 u122 122),(R u110 (R u108 Z2492 108) 110),(R u110 (R u108 Z2492 108) 110)⟩,⟨Z3575,(R (R (R Z7753 u98 98) u104 104) u122 122),Z3575,Z3575⟩⟩,⟨⟨(R Z591 u44 44),Z4970,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R u96 (R u88 Z1650 88) 96),(R Z5926 u104 104),(R u96 (R u88 Z1650 88) 96),(R u96 (R u88 Z1650 88) 96)⟩,⟨(R u49 Z2719 49),(R Z7024 u105 105),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3826⟩,⟨⟨(R u15 Z765 15),Z5125,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1931,(R (R Z6195 u82 82) u98 98),Z1931,Z1931⟩,⟨Z3086,(R (R Z7195 u82 82) u104 104),Z3086,Z3086⟩,Z4105⟩⟩,⟨⟨⟨Z178,Z4636,Z178,Z178⟩,⟨Z1274,Z5486,Z1274,Z1274⟩,⟨(R u108 (R u106 Z2284 106) 108),(R Z6663 u105 105),(R u108 (R u106 Z2284 106) 108),(R u108 (R u106 Z2284 106) 108)⟩,⟨Z3380,Z7465,Z3380,Z3380⟩⟩,⟨⟨(R Z378 u24 24),Z4879,(R Z378 u24 24),(R Z378 u24 24)⟩,⟨(R Z1444 u84 84),Z5764,(R Z1444 u84 84),(R Z1444 u84 84)⟩,⟨(R u113 Z2532 113),(R Z6856 u104 104),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3633⟩,⟨⟨(R u79 Z657 79),Z5000,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1786,(R Z6007 u105 105),Z1786,Z1786⟩,⟨(R (R u118 (R Z2805 u86 86) 118) u120 120),(R (R Z7067 u74 74) u122 122),(R (R u118 (R Z2805 u86 86) 118) u120 120),(R (R u118 (R Z2805 u86 86) 118) u120 120)⟩,Z3863⟩,⟨⟨(R u20 Z875 20),(R Z5169 u120 120),(R u20 Z875 20),(R u20 Z875 20)⟩,⟨Z2002,Z6248,Z2002,Z2002⟩,⟨(R u63 Z3127 63),(R Z7239 u82 82),(R u63 Z3127 63),(R u63 Z3127 63)⟩,Z4176⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4348,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R u20 Z992 20) u24 24),(R (R Z5337 u86 86) u120 120),(R (R u20 Z992 20) u24 24),(R (R u20 Z992 20) u24 24)⟩,⟨Z2043,Z6460,Z2043,Z2043⟩,⟨(R u118 (R u110 Z3217 110) 118),(R (R Z7280 u82 82) u105 105),(R u118 (R u110 Z3217 110) 118),(R u118 (R u110 Z3217 110) 118)⟩⟩,⟨⟨(R u65 Z233 65),Z4747,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1305,Z5562,Z1305,Z1305⟩,⟨(R u110 Z2382 110),(R Z6748 u82 82),(R u110 Z2382 110),(R u110 Z2382 110)⟩,⟨Z3462,(R Z7642 u122 122),Z3462,Z3462⟩⟩,⟨⟨(R Z484 u42 42),Z4911,(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1505,Z5807,Z1505,Z1505⟩,⟨(R u49 Z2610 49),(R Z6909 u82 82),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3690⟩,⟨⟨(R u110 Z717 110),(R Z5051 u120 120),(R u110 Z717 110),(R u110 Z717 110)⟩,⟨Z1830,(R Z6075 u104 104),Z1830,Z1830⟩,⟨(R u49 Z2932 49),(R Z7120 u74 74),(R u49 Z2932 49),(R u49 Z2932 49)⟩,(R Z3988 u86 86)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4436,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1084,(R Z5382 u86 86),Z1084,Z1084⟩,⟨(R Z2105 u42 42),(R Z6539 u98 98),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u127 Z3251 127),(R Z7343 u98 98),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z275,(R Z4793 u86 86),Z275,Z275⟩,⟨Z1376,Z5608,Z1376,Z1376⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6771,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3534,Z7702,Z3534,Z3534⟩⟩,⟨⟨(R u79 Z557 79),(R Z4950 u86 86),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u96 Z1538 96),(R Z5854 u120 120),(R u96 Z1538 96),(R u96 Z1538 96)⟩,⟨(R u20 Z2665 20),(R Z6975 u104 104),(R u20 Z2665 20),(R u20 Z2665 20)⟩,Z3758⟩,⟨⟨(R u79 Z746 79),(R Z5086 u86 86),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1897,(R Z6136 u74 74),Z1897,Z1897⟩,⟨(R u127 Z3050 127),(R Z7177 u82 82),(R u127 Z3050 127),(R u127 Z3050 127)⟩,(R Z4058 u86 86)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4568,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u88 Z1165 88),(R (R Z5416 u86 86) u120 120),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R u108 (R u106 Z2271 106) 108),(R Z6607 u105 105),(R u108 (R u106 Z2271 106) 108),(R u108 (R u106 Z2271 106) 108)⟩,⟨(R u127 (R u96 Z3297 96) 127),(R Z7427 u104 104),(R u127 (R u96 Z3297 96) 127),(R u127 (R u96 Z3297 96) 127)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4846 u120 120),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u20 Z1409 20),(R Z5699 u120 120),(R u20 Z1409 20),(R u20 Z1409 20)⟩,⟨(R u49 Z2514 49),(R Z6822 u104 104),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3586,(R (R Z7781 u104 104) u122 122),Z3586,Z3586⟩⟩,⟨⟨Z608,(R Z4976 u120 120),Z608,Z608⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5960 u74 74),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u118 (R u113 Z2733 113) 118),(R (R Z7040 u74 74) u82 82),(R u118 (R u113 Z2733 113) 118),(R u118 (R u113 Z2733 113) 118)⟩,Z3830⟩,⟨⟨(R u79 Z789 79),Z5149,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R u118 (R u110 Z1958 110) 118),(R Z6204 u82 82),(R u118 (R u110 Z1958 110) 118),(R u118 (R u110 Z1958 110) 118)⟩,⟨(R Z3097 u44 44),(R (R Z7220 u82 82) u104 104),(R Z3097 u44 44),(R Z3097 u44 44)⟩,Z4116⟩⟩,⟨⟨⟨Z189,(R Z4684 u120 120),Z189,Z189⟩,⟨Z1287,Z5511,Z1287,Z1287⟩,⟨Z2312,(R Z6707 u122 122),Z2312,Z2312⟩,⟨Z3395,(R Z7487 u122 122),Z3395,Z3395⟩⟩,⟨⟨Z390,Z4889,Z390,Z390⟩,⟨Z1471,Z5774,Z1471,Z1471⟩,⟨(R u113 Z2536 113),(R (R Z6868 u104 104) u122 122),(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3641⟩,⟨⟨Z669,Z5017,Z669,Z669⟩,⟨Z1796,(R Z6028 u122 122),Z1796,Z1796⟩,⟨(R u63 Z2826 63),(R Z7079 u74 74),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3873⟩,⟨⟨(R u20 Z922 20),(R Z5190 u120 120),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨(R Z2025 u104 104),Z6260,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u127 Z3152 127),(R (R Z7247 u82 82) u122 122),(R u127 Z3152 127),(R u127 Z3152 127)⟩,Z4188⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4364,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1025,(R Z5348 u86 86),Z1025,Z1025⟩,⟨Z2047,(R Z6472 u105 105),Z2047,Z2047⟩,⟨(R u63 Z3233 63),Z7296,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z244,Z4754,Z244,Z244⟩,⟨Z1315,Z5573,Z1315,Z1315⟩,⟨(R u110 (R u106 Z2387 106) 110),(R Z6753 u82 82),(R u110 (R u106 Z2387 106) 110),(R u110 (R u106 Z2387 106) 110)⟩,⟨Z3491,(R Z7649 u98 98),Z3491,Z3491⟩⟩,⟨⟨(R u15 Z517 15),Z4919,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1510,(R Z5814 u120 120),Z1510,Z1510⟩,⟨(R u113 Z2624 113),Z6917,(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3699⟩,⟨⟨(R u15 Z728 15),(R Z5055 u120 120),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u108 Z1852 108),Z6092,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨Z2976,(R (R (R Z7130 u74 74) u98 98) u104 104),Z2976,Z2976⟩,Z4012⟩⟩,⟨⟨⟨Z88,Z4456,Z88,Z88⟩,⟨(R (R Z1100 u24 24) u54 54),(R Z5388 u86 86),(R (R Z1100 u24 24) u54 54),(R (R Z1100 u24 24) u54 54)⟩,⟨Z2203,(R (R Z6547 u98 98) u105 105),Z2203,Z2203⟩,⟨(R u127 Z3257 127),(R Z7352 u122 122),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z288,(R Z4797 u86 86),Z288,Z288⟩,⟨(R Z1388 u95 95),Z5628,(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6782,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3540,(R Z7720 u105 105),Z3540,Z3540⟩⟩,⟨⟨Z568,Z4954,Z568,Z568⟩,⟨(R Z1551 u86 86),(R Z5863 u120 120),(R Z1551 u86 86),(R Z1551 u86 86)⟩,⟨(R Z2694 u120 120),Z6989,(R Z2694 u120 120),(R Z2694 u120 120)⟩,Z3762⟩,⟨⟨(R u79 Z751 79),Z5100,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1906,(R Z6160 u74 74),Z1906,Z1906⟩,⟨(R u127 Z3061 127),(R (R Z7181 u82 82) u104 104),(R u127 Z3061 127),(R u127 Z3061 127)⟩,Z4072⟩⟩,⟨⟨⟨Z139,(R Z4580 u120 120),Z139,Z139⟩,⟨(R (R u88 (R (R Z1231 u84 84) u86 86) 88) u120 120),Z5429,(R (R u88 (R (R Z1231 u84 84) u86 86) 88) u120 120),(R (R u88 (R (R Z1231 u84 84) u86 86) 88) u120 120)⟩,⟨(R u108 Z2275 108),(R Z6627 u122 122),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨Z3320,(R Z7437 u104 104),Z3320,Z3320⟩⟩,⟨⟨(R u79 Z341 79),Z4864,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u96 Z1421 96),Z5707,(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨(R u49 Z2524 49),Z6836,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3595,(R Z7800 u104 104),Z3595,Z3595⟩⟩,⟨⟨Z618,Z4981,Z618,Z618⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5984,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2745 113),(R (R Z7045 u74 74) u82 82),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3847⟩,⟨⟨(R u96 (R u79 Z794 79) 96),Z5155,(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,⟨Z1977,(R (R Z6212 u82 82) u105 105),Z1977,Z1977⟩,⟨(R u108 Z3114 108),(R (R Z7228 u82 82) u98 98),(R u108 Z3114 108),(R u108 Z3114 108)⟩,Z4136⟩⟩,⟨⟨⟨(R Z193 u84 84),(R Z4700 u120 120),(R Z193 u84 84),(R Z193 u84 84)⟩,⟨Z1293,Z5542,Z1293,Z1293⟩,⟨(R Z2319 u46 46),Z6716,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3418,(R Z7581 u104 104),Z3418,Z3418⟩⟩,⟨⟨(R Z401 u104 104),(R Z4895 u120 120),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1481,(R Z5780 u120 120),Z1481,Z1481⟩,⟨(R u49 Z2543 49),(R Z6885 u74 74),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3647⟩,⟨⟨Z688,Z5025,Z688,Z688⟩,⟨Z1812,Z6039,Z1812,Z1812⟩,⟨(R Z2855 u120 120),(R (R Z7100 u74 74) u104 104),(R Z2855 u120 120),(R Z2855 u120 120)⟩,Z3877⟩,⟨⟨(R Z966 u84 84),(R Z5319 u86 86),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2031,Z6284,Z2031,Z2031⟩,⟨(R u127 Z3164 127),(R (R Z7254 u82 82) u98 98),(R u127 Z3164 127),(R u127 Z3164 127)⟩,(R Z4298 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z4388,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1048,(R (R Z5360 u86 86) u120 120),Z1048,Z1048⟩,⟨Z2051,(R Z6496 u98 98),Z2051,Z2051⟩,⟨(R u63 Z3238 63),(R Z7331 u122 122),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z261,Z4764,Z261,Z261⟩,⟨(R (R (R Z1340 u74 74) u82 82) u122 122),Z5579,(R (R (R Z1340 u74 74) u82 82) u122 122),(R (R (R Z1340 u74 74) u82 82) u122 122)⟩,⟨(R u110 (R u106 Z2391 106) 110),(R (R Z6757 u82 82) u104 104),(R u110 (R u106 Z2391 106) 110),(R u110 (R u106 Z2391 106) 110)⟩,⟨Z3498,Z7664,Z3498,Z3498⟩⟩,⟨⟨(R u15 Z531 15),(R Z4939 u86 86),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1520,(R Z5829 u120 120),Z1520,Z1520⟩,⟨(R u113 Z2635 113),Z6929,(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3716⟩,⟨⟨(R u15 Z735 15),(R Z5075 u86 86),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R (R Z1867 u98 98) u104 104),(R (R Z6104 u74 74) u82 82),(R (R Z1867 u98 98) u104 104),(R (R Z1867 u98 98) u104 104)⟩,⟨(R Z2990 u42 42),(R (R Z7144 u74 74) u122 122),(R Z2990 u42 42),(R Z2990 u42 42)⟩,Z4028⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4484,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1151 u24 24),(R Z5404 u86 86),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R Z2214 u44 44),(R (R Z6568 u98 98) u122 122),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u63 Z3265 63),Z7374,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R Z298 u86 86),Z4817,(R Z298 u86 86),(R Z298 u86 86)⟩,⟨(R Z1393 u95 95),(R Z5650 u120 120),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R (R Z2476 u44 44) u46 46),Z6790,(R (R Z2476 u44 44) u46 46),(R (R Z2476 u44 44) u46 46)⟩,⟨Z3559,(R (R Z7740 u98 98) u122 122),Z3559,Z3559⟩⟩,⟨⟨(R Z587 u44 44),Z4965,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R u96 (R u88 Z1643 88) 96),(R Z5870 u120 120),(R u96 (R u88 Z1643 88) 96),(R u96 (R u88 Z1643 88) 96)⟩,⟨(R (R Z2698 u84 84) u120 120),Z7013,(R (R Z2698 u84 84) u120 120),(R (R Z2698 u84 84) u120 120)⟩,Z3771⟩,⟨⟨(R u15 Z759 15),(R Z5112 u120 120),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1923,(R Z6176 u82 82),Z1923,Z1923⟩,⟨Z3071,(R Z7191 u82 82),Z3071,Z3071⟩,Z4092⟩⟩,⟨⟨⟨(R u20 Z160 20),Z4608,(R u20 Z160 20),(R u20 Z160 20)⟩,⟨Z1261,Z5464,Z1261,Z1261⟩,⟨(R u108 (R u106 Z2280 106) 108),(R Z6643 u104 104),(R u108 (R u106 Z2280 106) 108),(R u108 (R u106 Z2280 106) 108)⟩,⟨Z3327,(R Z7450 u98 98),Z3327,Z3327⟩⟩,⟨⟨Z366,Z4868,Z366,Z366⟩,⟨Z1430,(R Z5758 u120 120),Z1430,Z1430⟩,⟨(R u113 Z2528 113),(R Z6845 u98 98),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3604,(R (R Z7820 u104 104) u105 105),Z3604,Z3604⟩⟩,⟨⟨(R u79 Z645 79),Z4989,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1736 u42 42),Z5996,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R (R u118 (R Z2801 u86 86) 118) u120 120),(R Z7056 u74 74),(R (R u118 (R Z2801 u86 86) 118) u120 120),(R (R u118 (R Z2801 u86 86) 118) u120 120)⟩,Z3858⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z5161,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1990,(R (R Z6232 u82 82) u122 122),Z1990,Z1990⟩,⟨(R Z3119 u122 122),(R (R Z7232 u82 82) u105 105),(R Z3119 u122 122),(R Z3119 u122 122)⟩,Z4156⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4718,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1297,(R Z5548 u120 120),Z1297,Z1297⟩,⟨(R Z2347 u105 105),(R Z6724 u104 104),(R Z2347 u105 105),(R Z2347 u105 105)⟩,⟨Z3434,(R Z7594 u98 98),Z3434,Z3434⟩⟩,⟨⟨(R u65 Z446 65),Z4900,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1491,(R Z5786 u120 120),Z1491,Z1491⟩,⟨(R u49 Z2550 49),(R (R Z6894 u74 74) u104 104),(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3666⟩,⟨⟨(R Z695 u46 46),Z5032,(R Z695 u46 46),(R Z695 u46 46)⟩,⟨Z1817,Z6056,Z1817,Z1817⟩,⟨(R (R Z2882 u24 24) u54 54),(R (R Z7108 u74 74) u98 98),(R (R Z2882 u24 24) u54 54),(R (R Z2882 u24 24) u54 54)⟩,Z3881⟩,⟨⟨(R u20 Z974 20),(R Z5327 u86 86),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z2035,Z6316,Z2035,Z2035⟩,⟨Z3177,(R Z7262 u82 82),Z3177,Z3177⟩,(R (R Z4304 u86 86) u120 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23852 ok23852)
