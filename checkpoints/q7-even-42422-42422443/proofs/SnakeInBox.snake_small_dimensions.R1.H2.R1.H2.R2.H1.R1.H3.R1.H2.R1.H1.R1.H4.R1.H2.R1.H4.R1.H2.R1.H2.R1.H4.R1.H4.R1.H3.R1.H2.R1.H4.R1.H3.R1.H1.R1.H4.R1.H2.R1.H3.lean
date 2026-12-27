import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1_H4_R1_H2_R1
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
private def s34515 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3260747) (lf 101158828195876) (lf 57349)) (node (lf 4362346521) (lf 7600869285471334072336) (lf 4362346521) (lf 4362346521)) (node (lf 1646665) (lf 8043699249423435006004) (lf 1646665) (lf 1646665)) (node (lf 13429788193594314408012) (lf 1044957722384859206) (lf 13429788193594314408012) (lf 13429788193594314408012))) (node (node (lf 110510650499205) (lf 3187075) (lf 945847187119161382) (lf 110510650499205)) (node (lf 25841409253391) (lf 1080947480969150488) (lf 25841409253391) (lf 25841409253391)) (node (lf 7583948817) (lf 8043744296414825070664) (lf 7583948817) (lf 7583948817)) (node (lf 8121147479) (lf 990866690986508296) (lf 8121147479) (lf 8121147479))) (node (node (lf 12013723795) (lf 95668450738216) (lf 1098979471933505592) (lf 12013723795)) (node (lf 65424633258007) (lf 981870486713860124) (lf 65424633258007) (lf 65424633258007)) (node (lf 51133398278219) (lf 1044940126038065160) (lf 51133398278219) (lf 51133398278219)) (node (lf 2105591) (lf 91262015537164) (lf 2105591) (lf 2105591))) (node (node (lf 101715631349909) (lf 927853684363739212) (lf 101715631349909) (lf 101715631349909)) (node (lf 1581237) (lf 102262634922024) (lf 1581237) (lf 1581237)) (node (lf 1089999768121016482) (lf 120959097602084) (lf 1089999768121016482) (lf 1089999768121016482)) (node (lf 3490073) (lf 81371108507668) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1335431) (lf 3490135) (lf 909828284765110308) (lf 1335431)) (node (lf 1368227) (lf 7600923328666862616592) (lf 1368227) (lf 1368227)) (node (lf 1663051) (lf 900819989085880374) (lf 1663051) (lf 1663051)) (node (lf 16040943791) (lf 1099000918718709842) (lf 16040943791) (lf 16040943791))) (node (node (lf 13624270987) (lf 89620667195420) (lf 101160975794218) (lf 13624270987)) (node (lf 131954281660560) (lf 7379517368183718068248) (lf 131954281660560) (lf 131954281660560)) (node (lf 12470512451469747699730) (lf 8855401037858544992332) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 66528305946681) (lf 74774038790152) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 10182836931263069331460) (lf 810743601377476654) (lf 9003056051943247773766) (lf 10182836931263069331460)) (node (lf 9076653868811560468630) (lf 864776898415689756) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9224371956382669815962) (lf 122607894986764) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 8658067569) (lf 1098969576328445964) (lf 8658067569) (lf 8658067569))) (node (node (lf 12550643867) (lf 684626310882066448) (lf 12550643867) (lf 12550643867)) (node (lf 1564855) (lf 927853678659469352) (lf 1564855) (lf 1564855)) (node (lf 6912794663) (lf 945860936248999974) (lf 6912794663) (lf 6912794663)) (node (lf 3162407) (lf 6789203541226405904404) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1006706695) (lf 3228003) (lf 1098989367538040868) (lf 1006706695)) (node (lf 56628540137479) (lf 918813496874467344) (lf 56628540137479) (lf 56628540137479)) (node (lf 1053962173398212746) (lf 7527172407557188288576) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 7986896947) (lf 1099005867393450088) (lf 7986896947) (lf 7986896947))) (node (node (lf 5301985295) (lf 89619862323216) (lf 8560181060790966075442) (lf 5301985295)) (node (lf 8929061901273753084066) (lf 9298023787849274884120) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 16443400341) (lf 1080981566367072342) (lf 16443400341) (lf 16443400341)) (node (lf 16980599027) (lf 9002839845076273135624) (lf 16980599027) (lf 16980599027))) (node (node (lf 5838675991) (lf 927840490224205876) (lf 120953527566424) (lf 5838675991)) (node (lf 66524279119913) (lf 8855364982673246896156) (lf 66524279119913) (lf 66524279119913)) (node (lf 16980353229) (lf 1004393986301149204) (lf 16980353229) (lf 16980353229)) (node (lf 3260675) (lf 1044936275599491084) (lf 3260675) (lf 3260675))) (node (node (lf 14832345243) (lf 7379400270195359711248) (lf 14832345243) (lf 14832345243)) (node (lf 13758963845) (lf 6715425586424339398702) (lf 13758963845) (lf 13758963845)) (node (lf 66528037642281) (lf 14965997610) (lf 66528037642281) (lf 66528037642281)) (node (lf 3227955) (lf 891794095985967124) (lf 3227955) (lf 3227955)))) (node (node (node (lf 7305658333200028598407) (lf 3375473) (lf 1044926379994726438) (lf 7305658333200028598407)) (node (lf 57727112241161) (lf 7600761203478323494936) (lf 57727112241161) (lf 57727112241161)) (node (lf 5302181903) (lf 981890279936835648) (lf 5302181903) (lf 5302181903)) (node (lf 68727329415221) (lf 666607514460258312) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 10805715081) (lf 1134996726496591896) (lf 1098976173398786098) (lf 10805715081)) (node (lf 11363716797751741530148) (lf 927825094175735832) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 1108007568553951430) (lf 105012487602184) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 14020102025499227619420) (lf 990866692060708872) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 1253401) (lf 918839888039215168) (lf 1253401) (lf 1253401)) (node (lf 32439015923739) (lf 900818886352863272) (lf 32439015923739) (lf 32439015923739)) (node (lf 942183) (lf 105014500835364) (lf 942183) (lf 942183)) (node (lf 3244301) (lf 134148203937804) (lf 3244301) (lf 3244301))) (node (node (lf 1269911) (lf 1080943082922639376) (lf 1269911) (lf 1269911)) (node (lf 98530627489893313900199942) (lf 6863008549512073887796) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 131957033566408) (lf 1099000916571226162) (lf 131957033566408) (lf 131957033566408)) (node (lf 3375425) (lf 9003001981259928535060) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 90119) (lf 3490127) (lf 127550328487972) (lf 90119)) (node (lf 532513) (lf 9297969740255699828752) (lf 532513) (lf 532513)) (node (lf 57730333745223) (lf 8855364995867386429492) (lf 57730333745223) (lf 57730333745223)) (node (lf 7584211047) (lf 1004418179181199434) (lf 7584211047) (lf 7584211047))) (node (node (lf 7379382255801213173892) (lf 3416479) (lf 91266713583654) (lf 7379382255801213173892)) (node (lf 11142328850567594819598) (lf 7895990173451506008088) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 7583932433) (lf 8855419050058031251528) (lf 7583932433) (lf 7583932433)) (node (lf 7986798647) (lf 747672307753074696) (lf 7986798647) (lf 7986798647))) (node (node (lf 14161436819) (lf 105557411561507) (lf 1044936275868319800) (lf 14161436819)) (node (lf 101717107957927) (lf 7527055294175667142684) (lf 101717107957927) (lf 101717107957927)) (node (lf 12765696388745191309338) (lf 1098953083654234120) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 2056439) (lf 115454224138252) (lf 2056439) (lf 2056439))) (node (node (lf 720660063086346376) (lf 1080976068271767587) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 2072769) (lf 963875879145439272) (lf 2072769) (lf 2072769)) (node (lf 7047258149) (lf 12818677796) (lf 7047258149) (lf 7047258149)) (node (lf 3522845) (lf 6789149498030877360148) (lf 3522845) (lf 3522845)))) (node (node (node (lf 729663413244969092) (lf 3440987) (lf 101162317971492) (lf 729663413244969092)) (node (lf 10773132748219717271556) (lf 9298023783451228373008) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 120410416455883) (lf 918834387595395126) (lf 120410416455883) (lf 120410416455883)) (node (lf 8855513644349823500462) (lf 127558314950744) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 15944059559941) (lf 10939727939) (lf 120952453791786) (lf 15944059559941)) (node (lf 63225878454323) (lf 819738703118647320) (lf 63225878454323) (lf 63225878454323)) (node (lf 14430134419) (lf 981896877006602316) (lf 14430134419) (lf 14430134419)) (node (lf 113643749955258445950812216) (lf 7748434226463977652232) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 12147925139) (lf 900815593925050414) (lf 990902974870650954) (lf 12147925139)) (node (lf 31339772813337) (lf 7896107269240841109532) (lf 31339772813337) (lf 31339772813337)) (node (lf 6241869853) (lf 12818513932) (lf 6241869853) (lf 6241869853)) (node (lf 1056889) (lf 127550328487948) (lf 1056889) (lf 1056889))) (node (node (lf 12550627467) (lf 7084234350616960499728) (lf 12550627467) (lf 12550627467)) (node (lf 11806492703664705568800) (lf 1135019264605519912) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 15638257831) (lf 990896932522786854) (lf 15638257831) (lf 15638257831)) (node (lf 3162411) (lf 801722103438393364) (lf 3162411) (lf 3162411)))) (node (node (node (lf 4764852231) (lf 3178857) (lf 120952453791780) (lf 4764852231)) (node (lf 127005875364007) (lf 8855364976076177129488) (lf 127005875364007) (lf 127005875364007)) (node (lf 59929625469003) (lf 8855337980866691924032) (lf 59929625469003) (lf 59929625469003)) (node (lf 16846332147) (lf 74769206706184) (lf 16846332147) (lf 16846332147))) (node (node (lf 13892722831) (lf 783715955561054232) (lf 9002920932959310135346) (lf 13892722831)) (node (lf 1482805) (lf 8043681219631762702360) (lf 1482805) (lf 1482805)) (node (lf 2007189) (lf 1135026961187274842) (lf 2007189) (lf 2007189)) (node (lf 16846315739) (lf 891787500258377736) (lf 16846315739) (lf 16846315739))) (node (node (lf 5838659591) (lf 900819991971561526) (lf 134148204101720) (lf 5838659591)) (node (lf 66524816023577) (lf 963856090218020892) (lf 66524816023577) (lf 66524816023577)) (node (lf 1827035) (lf 1004411578487455764) (lf 1827035) (lf 1827035)) (node (lf 3326211) (lf 108857557303308) (lf 3326211) (lf 3326211))) (node (node (lf 990879889489084564) (lf 8043483056850111528976) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 1679493) (lf 7527136368864564609070) (lf 1679493) (lf 1679493)) (node (lf 108807751488355205487820840) (lf 14966161450) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3375413) (lf 909808494495481876) (lf 3375413) (lf 3375413)))) (node (node (node (lf 40134926016521) (lf 3539313) (lf 8560090982201348735014) (lf 40134926016521)) (node (lf 57728185999369) (lf 702645112806801432) (lf 57728185999369) (lf 57728185999369)) (node (lf 131405532717199) (lf 1135012667536113728) (lf 131405532717199) (lf 131405532717199)) (node (lf 68727329300533) (lf 7453151213295266594824) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 1812111379) (lf 819744752848519196) (lf 891813888537444408) (lf 1812111379)) (node (lf 101716973740181) (lf 9298122867041077215256) (lf 101716973740181) (lf 101716973740181)) (node (lf 9076798001593970114710) (lf 860288693024784392) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 17249050869) (lf 1098953083654602760) (lf 17249050869) (lf 17249050869))) (node (node (lf 48929945329673) (lf 105564055994432) (lf 48929945329673) (lf 48929945329673)) (node (lf 11585104751532957909018) (lf 864791188308672552) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 942115) (lf 105015306240036) (lf 942115) (lf 942115)) (node (lf 3490065) (lf 1099005860212703244) (lf 3490065) (lf 3490065))) (node (node (lf 1237135) (lf 7084333429808762830864) (lf 1237135) (lf 1237135)) (node (lf 127007486189767) (lf 7527136372163099492404) (lf 127007486189767) (lf 127007486189767)) (node (lf 7449960491) (lf 105015709204536) (lf 7449960491) (lf 7449960491)) (node (lf 3506497) (lf 91262283989028) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 286739) (lf 3162451) (lf 891810587452260388) (lf 286739)) (node (lf 12953329817) (lf 7600878292670588829712) (lf 12953329817) (lf 12953329817)) (node (lf 5973286921) (lf 7379562420672666271798) (lf 5973286921) (lf 5973286921)) (node (lf 7449960495) (lf 1099000918181838922) (lf 7449960495) (lf 7449960495))) (node (node (lf 900803498022609028) (lf 3539325) (lf 9003001991155533185062) (lf 900803498022609028)) (node (lf 1581231) (lf 7084360455804573614104) (lf 1581231) (lf 1581231)) (node (lf 12396716463577138528272) (lf 9298239987019668127816) (lf 12396716463577138528272) (lf 12396716463577138528272)) (node (lf 16577781975) (lf 8560036922513145774088) (lf 16577781975) (lf 16577781975))) (node (node (lf 29138736029715) (lf 112161125400616) (lf 9002920943954426413126) (lf 29138736029715)) (node (lf 135802102669479) (lf 7527091322972686172188) (lf 135802102669479) (lf 135802102669479)) (node (lf 138003407855819) (lf 122605478772748) (lf 138003407855819) (lf 138003407855819)) (node (lf 2023663) (lf 7248052236) (lf 2023663) (lf 2023663))) (node (node (lf 828750302635262088) (lf 113260637388878) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 2072733) (lf 1135012667535654952) (lf 2072733) (lf 2072733)) (node (lf 16443580645) (lf 105014500868134) (lf 16443580645) (lf 16443580645)) (node (lf 3490079) (lf 8560036929110215540756) (lf 3490079) (lf 3490079)))) (node (node (node (lf 2483101701) (lf 3375457) (lf 108857557303332) (lf 2483101701)) (node (lf 10773348927598900822020) (lf 8043681215233716191248) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 120410282221707) (lf 7527136375461634375738) (lf 120410282221707) (lf 120410282221707)) (node (lf 7584194665) (lf 134155384815704) (lf 7584194665) (lf 7584194665))) (node (node (lf 9887797105876965343236) (lf 783715955024183312) (lf 7305739413381651562546) (lf 9887797105876965343236)) (node (lf 92487031319405306755432466) (lf 837753101628162072) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 133605361377491) (lf 1135019264605880396) (lf 133605361377491) (lf 133605361377491)) (node (lf 2056315) (lf 801715507710803976) (lf 2056315) (lf 2056315))) (node (node (lf 12147957909) (lf 981880387217866798) (lf 990902975944425546) (lf 12147957909)) (node (lf 66524816023607) (lf 9298059818845317169180) (lf 66524816023607) (lf 66524816023607)) (node (lf 8389369885) (lf 127558314950668) (lf 8389369885) (lf 8389369885)) (node (lf 17249050865) (lf 1044932977064558604) (lf 17249050865) (lf 17249050865))) (node (node (lf 1286173) (lf 7895891089861657165840) (lf 1286173) (lf 1286173)) (node (lf 17248559289) (lf 1080981565829988392) (lf 17248559289) (lf 17248559289)) (node (lf 16577781927) (lf 122606687453222) (lf 16577781927) (lf 16577781927)) (node (lf 3326251) (lf 7305739396888977145876) (lf 3326251) (lf 3326251)))) (node (node (node (lf 10134560903) (lf 3342697) (lf 1044956066809085988) (lf 10134560903)) (node (lf 1035923583015338118) (lf 963849493148254224) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 6241755149) (lf 7896125303430559924288) (lf 6241755149) (lf 6241755149)) (node (lf 16577880243) (lf 891787497707765768) (lf 16577880243) (lf 16577880243))) (node (node (lf 13892706439) (lf 864774695634100248) (lf 990889780731117618) (lf 13892706439)) (node (lf 29140480991253) (lf 7600977376260437671960) (lf 29140480991253) (lf 29140480991253)) (node (lf 48934106587159) (lf 105012487356424) (lf 48934106587159) (lf 48934106587159)) (node (lf 16846119099) (lf 9002920909869565952008) (lf 16846119099) (lf 16846119099))) (node (node (lf 10268893319) (lf 1080963977066709046) (lf 1099005860212736104) (lf 10268893319)) (node (lf 106115288719513) (lf 1080949680529866780) (lf 106115288719513) (lf 106115288719513)) (node (lf 1056861) (lf 122605479329812) (lf 1056861) (lf 1056861)) (node (lf 3457287) (lf 1044946171204288524) (lf 3457287) (lf 3457287))) (node (node (lf 221199) (lf 783705503087001616) (lf 221199) (lf 221199)) (node (lf 1630279) (lf 8855337970971087274030) (lf 1630279) (lf 1630279)) (node (lf 108807751488355205353373736) (lf 1004418177570586674) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3506487) (lf 945837292856688660) (lf 3506487) (lf 3506487)))) (node (node (node (lf 79791760605864921497911300) (lf 3309941) (lf 7748461264554416341030) (lf 79791760605864921497911300)) (node (lf 10920940896786378440712) (lf 819738698689347608) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 1071978770998018190) (lf 8855355999663247949896) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 13724936103172250566708) (lf 9002677715489687502856) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 5570224147) (lf 918823944650850332) (lf 909828287046959160) (lf 5570224147)) (node (lf 134702322573461) (lf 9298239960631389061144) (lf 134702322573461) (lf 134702322573461)) (node (lf 48934106505241) (lf 1004413776705437704) (lf 48934106505241) (lf 48934106505241)) (node (lf 1056891) (lf 828743699054886924) (lf 1056891) (lf 1056891))) (node (node (lf 84628054252200188107210772) (lf 927851485340483656) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 16845856923) (lf 1080963973643681832) (lf 16845856923) (lf 16845856923)) (node (lf 1990885) (lf 108864469516324) (lf 1990885) (lf 1990885)) (node (lf 3227925) (lf 801722100888141844) (lf 3227925) (lf 3227925))) (node (node (lf 1826959) (lf 7895990169053459496976) (lf 1826959) (lf 1826959)) (node (lf 127008023109831) (lf 7600959377255090946100) (lf 127008023109831) (lf 127008023109831)) (node (lf 16846250187) (lf 1044957721445335096) (lf 16846250187) (lf 16846250187)) (node (lf 3211591) (lf 909818389160312868) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1204357) (lf 3293523) (lf 1044932977064558628) (lf 1204357)) (node (lf 303139) (lf 7527109330774125920272) (lf 303139) (lf 303139)) (node (lf 13490512009) (lf 7527172402059630149686) (lf 13490512009) (lf 13490512009)) (node (lf 16175194343) (lf 1044950575089516626) (lf 16175194343) (lf 16175194343))) (node (node (lf 5033271307) (lf 3441023) (lf 1044932977064558634) (lf 5033271307)) (node (lf 16174817455) (lf 8043591147639215128600) (lf 16174817455) (lf 16174817455)) (node (lf 63227757748243) (lf 8855365009061525962828) (lf 63227757748243) (lf 63227757748243)) (node (lf 66528440393817) (lf 891787497708011528) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 10182728842672787832836) (lf 119857706909736) (lf 108858899628102) (lf 10182728842672787832836)) (node (lf 7010591510958326464662) (lf 7527136358968959959068) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9224371956933029675210) (lf 122606686879756) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1958079) (lf 945847186716147724) (lf 1958079) (lf 1958079))) (node (node (lf 3959644179) (lf 131952335061104) (lf 3959644179) (lf 3959644179)) (node (lf 516151) (lf 981894675969933352) (lf 516151) (lf 516151)) (node (lf 7047274567) (lf 860288695038050342) (lf 7047274567) (lf 7047274567)) (node (lf 3227941) (lf 828743699055067156) (lf 3227941) (lf 3227941)))) (node (node (node (lf 10000343173) (lf 3514795) (lf 1098987168514752548) (lf 10000343173)) (node (lf 56628003282983) (lf 7600977371862391160848) (lf 56628003282983) (lf 56628003282983)) (node (lf 1053962173398221003) (lf 8855337977568157040698) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 140753663541480) (lf 1099000919389798492) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 1171471) (lf 900809545336029200) (lf 828760195219259442) (lf 1171471)) (node (lf 102816619585683) (lf 7896071238244798824472) (lf 102816619585683) (lf 102816619585683)) (node (lf 16443482323) (lf 981897976518230094) (lf 16443482323) (lf 16443482323)) (node (lf 8389615675) (lf 828737104132898824) (lf 8389615675) (lf 8389615675))) (node (node (lf 1237015) (lf 819754099167117364) (lf 115455969394770) (lf 1237015)) (node (lf 35737953542185) (lf 8855355975473992138780) (lf 35737953542185) (lf 35737953542185)) (node (lf 14832853149) (lf 134155384815628) (lf 14832853149) (lf 14832853149)) (node (lf 3187075) (lf 909828284765110284) (lf 3187075) (lf 3187075))) (node (node (lf 10477894764999764770828) (lf 702640709391581200) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 614467) (lf 1135026961187029032) (lf 614467) (lf 614467)) (node (lf 66527500754985) (lf 122607894986794) (lf 66527500754985) (lf 66527500754985)) (node (lf 3457327) (lf 828743702544842772) (lf 3457327) (lf 3457327)))) (node (node (node (lf 13355835527) (lf 3260781) (lf 1099005860212703268) (lf 13355835527)) (node (lf 22542605918217) (lf 702645107438092312) (lf 22542605918217) (lf 22542605918217)) (node (lf 14765629642) (lf 9298077853035035983936) (lf 14765629642) (lf 14765629642)) (node (lf 9224480056519836713138) (lf 74774038544392) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1140973581) (lf 963859940656201752) (lf 990889781804892210) (lf 1140973581)) (node (lf 64325255864357) (lf 918817894920978456) (lf 64325255864357) (lf 64325255864357)) (node (lf 12618104419557713690646) (lf 1004384089891045384) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 68727732084829) (lf 1044909887320686600) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 14429642899) (lf 963872585778118714) (lf 14429642899) (lf 14429642899)) (node (lf 864792845495992472) (lf 918829986595848232) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 843877) (lf 1044957719029415956) (lf 843877) (lf 843877)) (node (lf 3293449) (lf 115455969345548) (lf 3293449) (lf 3293449))) (node (node (lf 1319063) (lf 900799095143464976) (lf 1319063) (lf 1319063)) (node (lf 47834057990151) (lf 8855355985369596788782) (lf 47834057990151) (lf 47834057990151)) (node (lf 131957033582820) (lf 1004423675128807474) (lf 131957033582820) (lf 131957033582820)) (node (lf 3440955) (lf 81371108933652) (lf 3440955) (lf 3440955)))) (node (node (node (lf 84122371432583) (lf 3424633) (lf 828753598149492774) (lf 84122371432583)) (node (lf 10994736874783047434250) (lf 918817891967893528) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 5302231057) (lf 8043708267617806041160) (lf 5302231057) (lf 5302231057)) (node (lf 1135041812513980596) (lf 828737101985251336) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 10134659219) (lf 963859940924637212) (lf 945857084065988664) (lf 10134659219)) (node (lf 16443154581) (lf 900805692213231644) (lf 16443154581) (lf 16443154581)) (node (lf 8120901657) (lf 105012487979016) (lf 8120901657) (lf 8120901657)) (node (lf 974959) (lf 81369766199308) (lf 974959) (lf 974959))) (node (node (lf 84122774184073) (lf 1080973872671359048) (lf 84122774184073) (lf 84122774184073)) (node (lf 1532085) (lf 900822184887795752) (lf 1532085) (lf 1532085)) (node (lf 1892515) (lf 115461539381284) (lf 1892515) (lf 1892515)) (node (lf 3277079) (lf 945837291111481364) (lf 3277079) (lf 3277079))) (node (node (lf 2214830097) (lf 6715425569931664982032) (lf 2214830097) (lf 2214830097)) (node (lf 963883583378350214) (lf 900818889574252596) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 68727060930637) (lf 1004418178912763974) (lf 68727060930637) (lf 68727060930637)) (node (lf 3342663) (lf 1044926379994693668) (lf 3342663) (lf 3342663)))))) (node (node (node (node (node (lf 90117) (lf 3293515) (lf 108856349114404) (lf 90117)) (node (lf 270361) (lf 7896017190651223769104) (lf 270361) (lf 270361)) (node (lf 5973286983) (lf 8855355988668131672116) (lf 5973286983) (lf 5973286983)) (node (lf 13429788191944845590604) (lf 122608834936902) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 110511187370117) (lf 3219847) (lf 8560235097389424853030) (lf 110511187370117)) (node (lf 61026049810471) (lf 83570937102360) (lf 61026049810471) (lf 61026049810471)) (node (lf 630857) (lf 8855401035659521736776) (lf 630857) (lf 630857)) (node (lf 8121147447) (lf 1044909887320260616) (lf 8121147447) (lf 8121147447))) (node (node (lf 14161207443) (lf 98966985670696) (lf 8560280143281303289912) (lf 14161207443)) (node (lf 93696104730989123407855654) (lf 1080949679992406044) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 67626206978131) (lf 1044957718224109576) (lf 67626206978131) (lf 67626206978131)) (node (lf 2105583) (lf 97859890610188) (lf 2105583) (lf 2105583))) (node (node (lf 101715094446217) (lf 927853678659469379) (lf 101715094446217) (lf 101715094446217)) (node (lf 12953493661) (lf 900825483422728232) (lf 12953493661) (lf 12953493661)) (node (lf 1876069) (lf 122610311200804) (lf 1876069) (lf 1876069)) (node (lf 3375389) (lf 1098959680723779604) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1204363) (lf 3277145) (lf 101160975794212) (lf 1204363)) (node (lf 1466531) (lf 7896071233846752313360) (lf 1466531) (lf 1466531)) (node (lf 50033081294923) (lf 9298059833138968330294) (lf 50033081294923) (lf 50033081294923)) (node (lf 16040911055) (lf 120959097602136) (lf 16040911055) (lf 16040911055))) (node (node (lf 13624369291) (lf 95668450910254) (lf 1044936275599491114) (lf 13624369291)) (node (lf 1466419) (lf 7527091320773662916632) (lf 1466419) (lf 1466419)) (node (lf 12470512453668770955282) (lf 963882478497087564) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 70926621024345) (lf 1098953083654062088) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 99516071190675) (lf 819750800632234030) (lf 1098987168515063878) (lf 99516071190675)) (node (lf 1515577) (lf 9298023790048298139676) (lf 1515577) (lf 1515577)) (node (lf 1810525) (lf 122608834625548) (lf 1810525) (lf 1810525)) (node (lf 1056893) (lf 97859890659340) (lf 1056893) (lf 1056893))) (node (node (lf 14698127515) (lf 6420151563962208682000) (lf 14698127515) (lf 14698127515)) (node (lf 1564847) (lf 963882476215304232) (lf 1564847) (lf 1564847)) (node (lf 16040927463) (lf 1004418176765280294) (lf 16040927463) (lf 16040927463)) (node (lf 3211559) (lf 7305712375291212873748) (lf 3211559) (lf 3211559)))) (node (node (node (lf 2617319431) (lf 3260771) (lf 115454627168292) (lf 2617319431)) (node (lf 88859811084653856798556166) (lf 9298077826646756917264) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1679437) (lf 7600959383852160712768) (lf 1679437) (lf 1679437)) (node (lf 8255332435) (lf 134153237332076) (lf 8255332435) (lf 8255332435))) (node (node (lf 9731956875) (lf 1134996725959720976) (lf 9002902918560800620594) (lf 9731956875)) (node (lf 8929043885775664726162) (lf 7527172385566955733016) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 2007261) (lf 1135024762164019286) (lf 2007261) (lf 2007261)) (node (lf 16980599019) (lf 891787498916200456) (lf 16980599019) (lf 16980599019))) (node (node (lf 3691175955) (lf 1080962877555081268) (lf 1098999263142838360) (lf 3691175955)) (node (lf 66524279119897) (lf 927827293198991388) (lf 66524279119897) (lf 66524279119897)) (node (lf 14832738461) (lf 122605478952980) (lf 14832738461) (lf 14832738461)) (node (lf 3285391) (lf 101162317971468) (lf 3285391) (lf 3285391))) (node (node (lf 10805813397) (lf 7526974222785304559632) (lf 10805813397) (lf 10805813397)) (node (lf 1876169) (lf 819750797746552878) (lf 1876169) (lf 1876169)) (node (lf 62129453998121) (lf 122610311200810) (lf 62129453998121) (lf 62129453998121)) (node (lf 3277107) (lf 891794097328144404) (lf 3277107) (lf 3277107)))) (node (node (node (lf 1122313) (lf 3441009) (lf 1098969576328478758) (lf 1122313)) (node (lf 31338833158153) (lf 7895909108658213191704) (lf 31338833158153) (lf 31338833158153)) (node (lf 12322920480632667160590) (lf 9298140903429819285568) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 68727597867109) (lf 6567707497755597504520) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 87970662170760) (lf 1134990677303123992) (lf 7453376419664914595896) (lf 87970662170760)) (node (lf 11363716797751741530132) (lf 9298086838244058185752) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 999917328870719638) (lf 122604673646600) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 14020102025499227553884) (lf 9003001974662858768392) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 13745439023113) (lf 963875884313002048) (lf 13745439023113) (lf 13745439023113)) (node (lf 67623924949035) (lf 918833285130780712) (lf 67623924949035) (lf 67623924949035)) (node (lf 843843) (lf 122606686879780) (lf 843843) (lf 843843)) (node (lf 3260685) (lf 1044956066809085964) (lf 3260685) (lf 3260685))) (node (node (lf 1269903) (lf 79172890591248) (lf 1269903) (lf 1269903)) (node (lf 98531217785703672605851654) (lf 7084369478396991160372) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1925227) (lf 1004411580903374904) (lf 1925227) (lf 1925227)) (node (lf 3408193) (lf 1044916484659019796) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 155655) (lf 3211601) (lf 7248101412) (lf 155655)) (node (lf 10805813401) (lf 7084369458605781860368) (lf 10805813401) (lf 10805813401)) (node (lf 48933166964745) (lf 9298086853637220974644) (lf 48933166964745) (lf 48933166964745)) (node (lf 7584211023) (lf 122609103208522) (lf 7584211023) (lf 7584211023))) (node (node (lf 900799099506311300) (lf 3441021) (lf 1098969576328855590) (lf 900799099506311300)) (node (lf 11745419407) (lf 8855220865286147522584) (lf 11745419407) (lf 11745419407)) (node (lf 925769) (lf 981894677983346760) (lf 925769) (lf 925769)) (node (lf 7986667575) (lf 6789149491433807593480) (lf 7986667575) (lf 7986667575))) (node (node (lf 7748434236364146507923) (lf 105564055535656) (lf 9003056044246666379320) (lf 7748434236364146507923)) (node (lf 101717107957911) (lf 7379508363183486566428) (lf 101717107957911) (lf 101717107957911)) (node (lf 121510733439179) (lf 1098983321566609416) (lf 121510733439179) (lf 121510733439179)) (node (lf 2056431) (lf 5905874956) (lf 2056431) (lf 2056431))) (node (node (lf 828750302635278484) (lf 1080976071694614604) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 1482909) (lf 981890277923356712) (lf 1482909) (lf 1482909)) (node (lf 7852630117) (lf 14966161444) (lf 7852630117) (lf 7852630117)) (node (lf 3359007) (lf 7748380189865518874644) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1089541) (lf 3490139) (lf 1098979471933243428) (lf 1089541)) (node (lf 10773348927599102173218) (lf 7527172381168909221904) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 129206509478091) (lf 8855364996966898057270) (lf 129206509478091) (lf 129206509478091)) (node (lf 1974385) (lf 12818677848) (lf 1974385) (lf 1974385))) (node (node (lf 42333143965709) (lf 734170311808974864) (lf 127550328864810) (lf 42333143965709)) (node (lf 32439284424723) (lf 9297978751853001097240) (lf 32439284424723) (lf 32439284424723)) (node (lf 16309248211) (lf 9298140910026889052236) (lf 16309248211) (lf 16309248211)) (node (lf 113643491687329514818043960) (lf 801715506368626696) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 10537345173) (lf 918829992434565166) (lf 1044946171204403274) (lf 10537345173)) (node (lf 66524279136309) (lf 8043681221830785957916) (lf 66524279136309) (lf 66524279136309)) (node (lf 68725718605853) (lf 14965997580) (lf 68725718605853) (lf 68725718605853)) (node (lf 8658034753) (lf 134148203560972) (lf 8658034753) (lf 8658034753))) (node (node (lf 14698111115) (lf 7379382255796850196496) (lf 14698111115) (lf 14698111115)) (node (lf 1441222253865320480) (lf 963883575726948392) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 16040911047) (lf 1004423674323501094) (lf 16040911047) (lf 16040911047)) (node (lf 3244331) (lf 8560090972305744085012) (lf 3244331) (lf 3244331)))) (node (node (node (lf 4765048839) (lf 3211625) (lf 127550328864804) (lf 4765048839)) (node (lf 127005875298439) (lf 927820696129224720) (lf 127005875298439) (lf 127005875298439)) (node (lf 51132458688525) (lf 900825486644019264) (lf 51132458688525) (lf 51132458688525)) (node (lf 16443662547) (lf 747672307484426248) (lf 16443662547) (lf 16443662547))) (node (node (lf 11745222795) (lf 810737553325326360) (lf 945853784188928050) (lf 11745222795)) (node (lf 31339638579237) (lf 8855337958876459368472) (lf 31339638579237) (lf 31339638579237)) (node (lf 134155184259220) (lf 1135039055815180400) (lf 134155184259220) (lf 134155184259220)) (node (lf 16846315707) (lf 9002902895471056437256) (lf 16846315707) (lf 16846315707))) (node (node (lf 5838921751) (lf 918834390481076278) (lf 1044956067077619804) (lf 5838921751)) (node (lf 66524279021593) (lf 8855419025868775440412) (lf 66524279021593) (lf 66524279021593)) (node (lf 1827031) (lf 1004413777510744084) (lf 1827031) (lf 1827031)) (node (lf 3416479) (lf 108858899480588) (lf 3416479) (lf 3416479))) (node (node (lf 270363) (lf 8855139796094808195088) (lf 270363) (lf 270363)) (node (lf 15369609349) (lf 864786794020339758) (lf 15369609349) (lf 15369609349)) (node (lf 108807456308923179341512744) (lf 1004403883919212594) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3424565) (lf 8560199058696801173524) (lf 3424565) (lf 3424565)))) (node (node (node (lf 40134926082057) (lf 3178869) (lf 801732000385220646) (lf 40134926082057)) (node (lf 10920724715757726105608) (lf 9297861658262689251352) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 1071978770998051014) (lf 7600977402648716738632) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 13724936103172250681444) (lf 666607517547266056) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 3422724115) (lf 837759151358033948) (lf 9002902921859335503928) (lf 3422724115)) (node (lf 134702591025331) (lf 981868289704280088) (lf 134702591025331) (lf 134702591025331)) (node (lf 5973401673) (lf 1004403881100640264) (lf 5973401673) (lf 5973401673)) (node (lf 17249050845) (lf 81366276538380) (lf 17249050845) (lf 17249050845))) (node (node (lf 48932092846101) (lf 1135012670153392192) (lf 48932092846101) (lf 48932092846101)) (node (lf 11585104751532957843482) (lf 900819985864507432) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 106994141370981130044981282) (lf 122607492284452) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3424531) (lf 134148204101644) (lf 3424531) (lf 3424531))) (node (node (lf 1564823) (lf 7379481334988652527632) (lf 1564823) (lf 1564823)) (node (lf 113812943986823) (lf 7600923348458071916596) (lf 113812943986823) (lf 113812943986823)) (node (lf 8255266859) (lf 122607895248952) (lf 8255266859) (lf 8255266859)) (node (lf 3522881) (lf 801731996492808228) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3195219) (lf 945853783786012708) (lf 77978150488493595035746308)) (node (lf 12953329809) (lf 819734305072136208) (lf 12953329809) (lf 12953329809)) (node (lf 7047028745) (lf 7527136373262611120182) (lf 7047028745) (lf 7047028745)) (node (lf 7449927727) (lf 115461539430482) (lf 7449927727) (lf 7449927727))) (node (node (lf 1138699) (lf 3359103) (lf 1044926380263669798) (lf 1138699)) (node (lf 1433745) (lf 7379508360984463310872) (lf 1433745) (lf 1433745)) (node (lf 1728595) (lf 1135017065582624840) (lf 1728595) (lf 1728595)) (node (lf 16577781943) (lf 747672312182259720) (lf 16577781943) (lf 16577781943))) (node (node (lf 15944596496389) (lf 112155286855720) (lf 945864780647383110) (lf 15944596496389)) (node (lf 100617327796375) (lf 7600878299267658596380) (lf 100617327796375) (lf 100617327796375)) (node (lf 120410684874907) (lf 12818087948) (lf 120410684874907) (lf 120410684874907)) (node (lf 2023647) (lf 134148203511820) (lf 2023647) (lf 2023647))) (node (node (lf 1269787) (lf 1080981569252753494) (lf 1269787) (lf 1269787)) (node (lf 1135012671697354908) (lf 918844280247222312) (lf 1135012671697354908) (lf 1135012671697354908)) (node (lf 1908965) (lf 122606686912550) (lf 1908965) (lf 1908965)) (node (lf 3522847) (lf 747678909252026388) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1409392645) (lf 3408225) (lf 990900775847247908) (lf 1409392645)) (node (lf 1368103) (lf 8855337954478412857360) (lf 1368103) (lf 1368103)) (node (lf 129207314800843) (lf 864793391090106426) (lf 129207314800843) (lf 129207314800843)) (node (lf 13577380161132323242088) (lf 1044956072647655516) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 9887797112474236461066) (lf 783705504496336912) (lf 828760193877082162) (lf 9887797112474236461066)) (node (lf 102816619602099) (lf 7379562404179991855128) (lf 102816619602099) (lf 102816619602099)) (node (lf 133605092909203) (lf 8043744299713359953998) (lf 133605092909203) (lf 133605092909203)) (node (lf 8389615731) (lf 9002812823478508863496) (lf 8389615731) (lf 8389615731))) (node (node (lf 10537312389) (lf 1080959579020197934) (lf 1044946171472969802) (lf 10537312389)) (node (lf 31339772715033) (lf 7600977378459460927516) (lf 31339772715033) (lf 31339772715033)) (node (lf 68725718491165) (lf 12818677772) (lf 68725718491165) (lf 68725718491165)) (node (lf 17248952513) (lf 97863783038988) (lf 17248952513) (lf 17248952513))) (node (node (lf 15944730714125) (lf 8855121781696298680336) (lf 15944730714125) (lf 15944730714125)) (node (lf 2105537) (lf 117655797940264) (lf 2105537) (lf 2105537)) (node (lf 15503777959) (lf 1098983323579875366) (lf 15503777959) (lf 15503777959)) (node (lf 3359023) (lf 828743701202665492) (lf 3359023) (lf 3359023)))) (node (node (node (lf 11208302727) (lf 3178861) (lf 120953527566372) (lf 11208302727)) (node (lf 1035927981061849222) (lf 8855419019271705673744) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 7315496973) (lf 8043699256020504772672) (lf 7315496973) (lf 7315496973)) (node (lf 16846315731) (lf 945830694041518088) (lf 16846315731) (lf 16846315731))) (node (node (lf 13892968591) (lf 864780748853870616) (lf 1044932977064869938) (lf 13892968591)) (node (lf 64324987412517) (lf 7896125281440327368728) (lf 64324987412517) (lf 64324987412517)) (node (lf 47834326425623) (lf 122604673400840) (lf 47834326425623) (lf 47834326425623)) (node (lf 9298289549712696230074) (lf 945830695786921992) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 12282175639) (lf 100066497855542) (lf 12282175639) (lf 12282175639)) (node (lf 106115288703129) (lf 9298239962830412316700) (lf 106115288703129) (lf 106115288703129)) (node (lf 761889) (lf 990896931314827284) (lf 761889) (lf 761889)) (node (lf 3178761) (lf 1098989367538040844) (lf 3178761) (lf 3178761))) (node (node (lf 188431) (lf 819734300642836496) (lf 188431) (lf 188431)) (node (lf 47834058006599) (lf 900815591039369262) (lf 47834058006599) (lf 47834058006599)) (node (lf 132506789404873) (lf 105015306551346) (lf 132506789404873) (lf 132506789404873)) (node (lf 3522871) (lf 9002956945263654748180) (lf 3522871) (lf 3522871)))) (node (node (node (lf 79791760605869319544422404) (lf 3342709) (lf 828753596807315494) (lf 79791760605869319544422404)) (node (lf 10920940896786378424328) (lf 837753097467265048) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 8781650092016033906830) (lf 918844283200045128) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16980549875) (lf 747672307484622856) (lf 16980549875) (lf 16980549875))) (node (node (lf 5570256915) (lf 918820090991370268) (lf 9002920936257845018680) (lf 5570256915)) (node (lf 12416622741) (lf 1134990677303558168) (lf 12416622741) (lf 12416622741)) (node (lf 66526426882073) (lf 945860934235734024) (lf 66526426882073) (lf 66526426882073)) (node (lf 1056887) (lf 891794094777597964) (lf 1056887) (lf 1056887))) (node (node (lf 84628054252196339615170568) (lf 963880282359513160) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 138001260109979) (lf 100063611633704) (lf 138001260109979) (lf 138001260109979)) (node (lf 1876131) (lf 122608834625572) (lf 1876131) (lf 1876131)) (node (lf 3277077) (lf 828743699055018004) (lf 3277077) (lf 3277077))) (node (node (lf 8191210140627507527822) (lf 8855220860888101011472) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 118211393151111) (lf 7896107282434980642868) (lf 118211393151111) (lf 118211393151111)) (node (lf 137454927306954) (lf 122607895412792) (lf 137454927306954) (lf 137454927306954)) (node (lf 3227975) (lf 945847186716147748) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 1335429) (lf 3342675) (lf 97863783039012) (lf 1335429)) (node (lf 319523) (lf 7600896307069098344464) (lf 319523) (lf 319523)) (node (lf 128106595147913) (lf 7600959378354602573878) (lf 128106595147913) (lf 128106595147913)) (node (lf 16175194319) (lf 1044957723190165586) (lf 16175194319) (lf 16175194319))) (node (node (lf 2885804043) (lf 3473791) (lf 1098976173398310954) (lf 2885804043)) (node (lf 1581201) (lf 810731503863889944) (lf 1581201) (lf 1581201)) (node (lf 63228026183699) (lf 927853681478058060) (lf 63228026183699) (lf 63228026183699)) (node (lf 66528440295513) (lf 74772696612872) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 10182836931263069331474) (lf 131952334995496) (lf 1098987168514900038) (lf 10182836931263069331474)) (node (lf 9076653869361651925158) (lf 7600923335263932383260) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8191345281055680184474) (lf 105015306240012) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 9445859000902036996286) (lf 91265370996748) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 6107389979) (lf 1135039058432458864) (lf 6107389979) (lf 6107389979)) (node (lf 516143) (lf 1080973869248479272) (lf 516143) (lf 516143)) (node (lf 7047274535) (lf 1004403883113906214) (lf 7047274535) (lf 7047274535)) (node (lf 3260709) (lf 81369766379540) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1122437) (lf 3539297) (lf 945866977925742628) (lf 1122437)) (node (lf 30239321546759) (lf 7896125277042280857616) (lf 30239321546759) (lf 30239321546759)) (node (lf 981897982156300426) (lf 7600977394952135344186) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 1990771) (lf 127556167499880) (lf 1990771) (lf 1990771))) (node (node (lf 3154255887) (lf 927831143100301328) (lf 9002839868166017318962) (lf 3154255887)) (node (lf 133603213631667) (lf 8043645190834743672856) (lf 133603213631667) (lf 133603213631667)) (node (lf 14832787605) (lf 1080977168320561230) (lf 14832787605) (lf 14832787605)) (node (lf 8255332411) (lf 8117396129536604045320) (lf 8255332411) (lf 8255332411))) (node (node (lf 1677910035) (lf 864790095440904244) (lf 9003056058540317540434) (lf 1677910035)) (node (lf 35737953542169) (lf 918820093944234012) (lf 35737953542169) (lf 35737953542169)) (node (lf 139103053766861) (lf 105013292859412) (lf 139103053766861) (lf 139103053766861)) (node (lf 3219847) (lf 945857082320945164) (lf 3219847) (lf 3219847))) (node (node (lf 10478164982626875818004) (lf 6420169578360718196752) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 680003) (lf 131949449314344) (lf 680003) (lf 680003)) (node (lf 62129454227497) (lf 122608834625578) (lf 62129454227497) (lf 62129454227497)) (node (lf 3506479) (lf 9002839851673342902292) (lf 3506479) (lf 3506479)))) (node (node (node (lf 11208417415) (lf 3309933) (lf 134148204101668) (lf 11208417415)) (node (lf 57727112241189) (lf 7084252369413516525592) (lf 57727112241189) (lf 57727112241189)) (node (lf 1695823) (lf 8855365002464456196160) (lf 1695823) (lf 1695823)) (node (lf 2007157) (lf 1098953083653816328) (lf 2007157) (lf 2007157))) (node (node (lf 1140957193) (lf 1080953530968047640) (lf 9003001997752602951730) (lf 1140957193)) (node (lf 64325255864341) (lf 9298077831044803428376) (lf 64325255864341) (lf 64325255864341)) (node (lf 135804116164807) (lf 105012487553032) (lf 135804116164807) (lf 135804116164807)) (node (lf 70926889558125) (lf 74774039166984) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 12282159239) (lf 102265521111098) (lf 12282159239) (lf 12282159239)) (node (lf 105565532897432) (lf 95665565057064) (lf 105565532897432) (lf 105565532897432)) (node (lf 876645) (lf 105013293449236) (lf 876645) (lf 876645)) (node (lf 3326217) (lf 120952453791756) (lf 3326217) (lf 3326217))) (node (node (lf 1319055) (lf 918813493921382416) (lf 1319055) (lf 1319055)) (node (lf 56630151012359) (lf 9298077843139431333934) (lf 56630151012359) (lf 56630151012359)) (node (lf 1080992019110461640) (lf 1044940128856637490) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3506491) (lf 1098959680724205588) (lf 3506491) (lf 3506491)))) (node (node (node (lf 110510650499207) (lf 3449251) (lf 9002839861568947552294) (lf 110510650499207)) (node (lf 10994736881380117200906) (lf 927825091356852248) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 647241) (lf 8855365006862502707272) (lf 647241) (lf 647241)) (node (lf 2023543) (lf 891787497707962376) (lf 2023543) (lf 2023543))) (node (node (lf 10403094675) (lf 1080953531236483100) (lf 990893079266000952) (lf 10403094675)) (node (lf 1098979476296319124) (lf 918820090991149084) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 66526426767385) (lf 122604674023432) (lf 66526426767385) (lf 66526426767385)) (node (lf 974911) (lf 990873288056143884) (lf 974911) (lf 974911))) (node (node (lf 101715094462613) (lf 1080973869248479299) (lf 101715094462613) (lf 101715094462613)) (node (lf 12550840477) (lf 918836583665713192) (lf 12550840477) (lf 12550840477)) (node (lf 1990891) (lf 122609640030244) (lf 1990891) (lf 1990891)) (node (lf 3375385) (lf 81369766330388) (lf 3375385) (lf 3375385))) (node (node (lf 4362346525) (lf 7084360451406527102992) (lf 4362346525) (lf 4362346525)) (node (lf 1035941177416278150) (lf 9298059832039456702516) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 110016824881924623630630988) (lf 122608834773062) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (node (lf 3162443) (lf 91266713174052) (lf 3162443) (lf 3162443)))))) (node (node (node (node (node (lf 155653) (lf 3342667) (lf 5905924132) (lf 155653)) (node (lf 4362346513) (lf 8855247882485865283600) (lf 4362346513) (lf 4362346513)) (node (lf 7047028807) (lf 918833288083767348) (lf 7047028807) (lf 7047028807)) (node (lf 13429788193594314358860) (lf 1098987173548294214) (lf 13429788193594314358860) (lf 13429788193594314358860))) (node (node (lf 110511187435657) (lf 3375485) (lf 990883183661350950) (lf 110511187435657)) (node (lf 61026049810447) (lf 1134990677302902808) (lf 61026049810447) (lf 61026049810447)) (node (lf 925773) (lf 963880279473832008) (lf 925773) (lf 925773)) (node (lf 7986896983) (lf 74774038741000) (lf 7986896983) (lf 7986896983))) (node (node (lf 12013756563) (lf 100066497314856) (lf 990893080339775544) (lf 12013756563)) (node (lf 93696104730989123407855638) (lf 85769960357916) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 51133398278171) (lf 105012488142856) (lf 51133398278171) (lf 51133398278171)) (node (lf 2105567) (lf 101158828146700) (lf 2105567) (lf 2105567))) (node (node (lf 101715631349897) (lf 963882481382768716) (lf 101715631349897) (lf 101715631349897)) (node (lf 16980123829) (lf 918839882200645672) (lf 16980123829) (lf 16980123829)) (node (lf 7315726437) (lf 127556167467044) (lf 7315726437) (lf 7315726437)) (node (lf 3391773) (lf 747678904822841364) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1335435) (lf 3359067) (lf 990893079265738788) (lf 1335435)) (node (lf 29139809902597) (lf 8855301925681393827856) (lf 29139809902597) (lf 29139809902597)) (node (lf 99740291179273090748661770) (lf 7600977392753112088630) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16040911023) (lf 122610311200856) (lf 16040911023) (lf 16040911023))) (node (node (lf 111061010333835) (lf 100066497421366) (lf 101162317971498) (lf 111061010333835)) (node (lf 32439284441139) (lf 7896026202248525037592) (lf 32439284441139) (lf 32439284441139)) (node (lf 14698602707) (lf 9298122895628379537484) (lf 14698602707) (lf 14698602707)) (node (lf 66527500640313) (lf 6789203534629336137736) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 10268876947) (lf 837765199141748782) (lf 945866979670638666) (lf 10268876947)) (node (lf 35737953558581) (lf 7527172387765978988572) (lf 35737953558581) (lf 35737953558581)) (node (lf 6241869901) (lf 115461539381260) (lf 6241869901) (lf 6241869901)) (node (lf 8658067521) (lf 101158828195852) (lf 8658067521) (lf 8658067521))) (node (node (lf 12550627475) (lf 6641512492847125954576) (lf 12550627475) (lf 12550627475)) (node (lf 1581121) (lf 1080976068271767592) (lf 1581121) (lf 1581121)) (node (lf 16577798375) (lf 105014501244966) (lf 16577798375) (lf 16577798375)) (node (lf 3309863) (lf 7453286327881157722132) (lf 3309863) (lf 3309863)))) (node (node (node (lf 4764803079) (lf 3309923) (lf 115455969345572) (lf 4764803079)) (node (lf 88859811120682653817520134) (lf 7896134284241535614992) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 7315497035) (lf 7896107289032050409536) (lf 7315497035) (lf 7315497035)) (node (lf 7718199347) (lf 134155384815724) (lf 7718199347) (lf 7718199347))) (node (node (lf 9731956871) (lf 734172511369134104) (lf 7748542335944778924082) (lf 9731956871)) (node (lf 8929061900174174208146) (lf 7600959361861928157208) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 1810581) (lf 1080983765390327898) (lf 1810581) (lf 1810581)) (node (lf 16980599003) (lf 8117459179931387346952) (lf 16980599003) (lf 16980599003))) (node (node (lf 5838659603) (lf 837769597188259894) (lf 127550597431384) (lf 5838659603)) (node (lf 35737953443865) (lf 9298086840443081441308) (lf 35737953443865) (lf 35737953443865)) (node (lf 16980353181) (lf 1004400583371014164) (lf 16980353181) (lf 16980353181)) (node (lf 3293443) (lf 1098979471933243404) (lf 3293443) (lf 3293443))) (node (node (lf 14832378013) (lf 7600761199080276983824) (lf 14832378013) (lf 14832378013)) (node (lf 1646725) (lf 7527109347266800336942) (lf 1646725) (lf 1646725)) (node (lf 66527500509225) (lf 127556167467050) (lf 66527500509225) (lf 66527500509225)) (node (lf 3309875) (lf 9002902902068126203924) (lf 3309875) (lf 3309875)))) (node (node (node (lf 22541666230281) (lf 3457393) (lf 6789203551122010554406) (lf 22541666230281)) (node (lf 57728185999397) (lf 8043483061248158040088) (lf 57728185999397) (lf 57728185999397)) (node (lf 131405532717255) (lf 1080969471739166784) (lf 131405532717255) (lf 131405532717255)) (node (lf 68727597867061) (lf 6789068426640514777096) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1204243) (lf 89620666974236) (lf 891813887195267128) (lf 1204243)) (node (lf 11363716797751741415444) (lf 8855401009271242670104) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 1108007568553951382) (lf 860285394489851912) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16980599029) (lf 1044909887589253128) (lf 16980599029) (lf 16980599029))) (node (node (lf 48929945346069) (lf 981890282822516800) (lf 48929945346069) (lf 48929945346069)) (node (lf 11584834533905444192282) (lf 963869282075574312) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 843811) (lf 12818137124) (lf 843811) (lf 843811)) (node (lf 3293453) (lf 120953527566348) (lf 3293453) (lf 3293453))) (node (node (lf 1564827) (lf 1134986279256391696) (lf 1564827) (lf 1564827)) (node (lf 98531217821732469624815622) (lf 7379517383576880857140) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7315742795) (lf 1004418177973239864) (lf 7315742795) (lf 7315742795)) (node (lf 3440961) (lf 9003056024455457079316) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 548871) (lf 3244369) (lf 134148203560996) (lf 548871)) (node (lf 10805813393) (lf 7379517363785671557136) (lf 10805813393) (lf 10805813393)) (node (lf 57729259986953) (lf 9298140896832749518900) (lf 57729259986953) (lf 57729259986953)) (node (lf 7584210991) (lf 1004423676739420234) (lf 7584210991) (lf 7584210991))) (node (node (lf 900803497552822404) (lf 3473789) (lf 8560280133385698639910) (lf 900803497552822404)) (node (lf 16040452263) (lf 783709906099617816) (lf 16040452263) (lf 16040452263)) (node (lf 598033) (lf 9298140907827865796680) (lf 598033) (lf 598033)) (node (lf 16577880279) (lf 747672310840082440) (lf 16577880279) (lf 16577880279))) (node (node (lf 1220629) (lf 105557613084712) (lf 1098979471933669432) (lf 1220629)) (node (lf 135802102669491) (lf 7527082315773431414812) (lf 135802102669491) (lf 135802102669491)) (node (lf 138003542139083) (lf 1099000913752653832) (lf 138003542139083) (lf 138003542139083)) (node (lf 2056415) (lf 120952453365772) (lf 2056415) (lf 2056415))) (node (node (lf 828746454143238280) (lf 112161125761100) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 2072757) (lf 1080969471201902632) (lf 2072757) (lf 2072757)) (node (lf 7315693605) (lf 134153237332004) (lf 7315693605) (lf 7315693605)) (node (lf 3408159) (lf 747678907909849108) (lf 3408159) (lf 3408159)))) (node (node (node (lf 872488965) (lf 3539291) (lf 909835981346619428) (lf 872488965)) (node (lf 10773348921001831055364) (lf 7600959357463881646096) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 113813212455051) (lf 1080963974181027894) (lf 113813212455051) (lf 113813212455051)) (node (lf 62129856946281) (lf 14966161496) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 9887580933094851559428) (lf 734172510832263184) (lf 7248478250) (lf 9887580933094851559428)) (node (lf 63225878470707) (lf 7084387477402337886232) (lf 63225878470707) (lf 63225878470707)) (node (lf 14698569875) (lf 1080976068808933452) (lf 14698569875) (lf 14698569875)) (node (lf 113643749955258445145505848) (lf 8117369107938839773192) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 99516071190661) (lf 927837191689322542) (lf 111057922883658) (lf 99516071190661)) (node (lf 35737953558569) (lf 8855337961075482624028) (lf 35737953558569) (lf 35737953558569)) (node (lf 8389369933) (lf 122610311200780) (lf 8389369933) (lf 8389369933)) (node (lf 8657969217) (lf 891810587452260364) (lf 8657969217) (lf 8657969217))) (node (node (lf 14698373275) (lf 7526956208386795044880) (lf 14698373275) (lf 14698373275)) (node (lf 1581241) (lf 1080977167783411752) (lf 1581241) (lf 1581241)) (node (lf 16040911015) (lf 1044957720237375526) (lf 16040911015) (lf 16040911015)) (node (lf 3260715) (lf 801722104780570644) (lf 3260715) (lf 3260715)))) (node (node (node (lf 79187223900077411688054791) (lf 3228009) (lf 7248478244) (lf 79187223900077411688054791)) (node (lf 819750800901554310) (lf 9298086833846011674640) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 59928551710733) (lf 9298059838636526469184) (lf 59928551710733) (lf 59928551710733)) (node (lf 16443662515) (lf 801715503818178568) (lf 16443662515) (lf 16443662515))) (node (node (lf 13892706443) (lf 819744752580083736) (lf 945853785531105330) (lf 13892706443)) (node (lf 31339638579221) (lf 900803496411463704) (lf 31339638579221) (lf 31339638579221)) (node (lf 1761367) (lf 14965997631) (lf 1761367) (lf 1761367)) (node (lf 16846250203) (lf 909801897425715208) (lf 16846250203) (lf 16846250203))) (node (node (lf 84023517546404981246148614) (lf 927841589735833654) (lf 9003056064037875679324) (lf 84023517546404981246148614)) (node (lf 106115288719541) (lf 981870488727535644) (lf 106115288719541) (lf 106115288719541)) (node (lf 1827023) (lf 1004418175557320724) (lf 1827023) (lf 1827023)) (node (lf 3383707) (lf 111056580591628) (lf 3383707) (lf 3383707))) (node (node (lf 270359) (lf 702640714760290320) (lf 270359) (lf 270359)) (node (lf 1876101) (lf 7600959373956556062766) (lf 1876101) (lf 1876101)) (node (lf 108807751456828358694338600) (lf 1004411580500721714) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3359031) (lf 909808495837659156) (lf 3359031) (lf 3359031)))) (node (node (node (lf 79790579942186610048679940) (lf 3228021) (lf 9002812839971183280166) (lf 79790579942186610048679940)) (node (lf 10920940896786378440740) (lf 783709901133512728) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 999912930287337614) (lf 7896125307828606435400) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 13724918087124272316468) (lf 8559955857719852957704) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 5570207763) (lf 864780749122306076) (lf 909828285704781880) (lf 5570207763)) (node (lf 12148170901) (lf 9298140881439586730008) (lf 12148170901) (lf 12148170901)) (node (lf 8120901719) (lf 1004411577682149384) (lf 8120901719) (lf 8120901719)) (node (lf 16980549853) (lf 747678904554258444) (lf 16980549853) (lf 16980549853))) (node (node (lf 48932092846089) (lf 918844280247222307) (lf 48932092846089) (lf 48932092846089)) (node (lf 12550824091) (lf 918834384642424872) (lf 12550824091) (lf 12550824091)) (node (lf 1892581) (lf 105015708942372) (lf 1892581) (lf 1892581)) (node (lf 3178773) (lf 747678904554389524) (lf 3178773) (lf 3178773))) (node (node (lf 1826967) (lf 7527055287578597376016) (lf 1826967) (lf 1826967)) (node (lf 127008023060679) (lf 8855301945472603127860) (lf 127008023060679) (lf 127008023060679)) (node (lf 7181262891) (lf 1004423675531460664) (lf 7181262891) (lf 7181262891)) (node (lf 3547567) (lf 828753594659684388) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1106053) (lf 3227987) (lf 97862440861732) (lf 1106053)) (node (lf 864779649611399312) (lf 7084387473004291375120) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 57730333745161) (lf 864791192066850870) (lf 57730333745161) (lf 57730333745161)) (node (lf 7449731119) (lf 122609640079442) (lf 7449731119) (lf 7449731119))) (node (node (lf 1812045835) (lf 3383707) (lf 9003056034351061729318) (lf 1812045835)) (node (lf 1974447) (lf 7527082313574408159256) (lf 1974447) (lf 1974447)) (node (lf 63228026216531) (lf 7896134317226884448332) (lf 63228026216531) (lf 63228026216531)) (node (lf 16577650871) (lf 9002758780282980319240) (lf 16577650871) (lf 16577650871))) (node (node (lf 29139004497941) (lf 113260637044776) (lf 990900775847395398) (lf 29139004497941)) (node (lf 135801968418983) (lf 819740902141902876) (lf 135801968418983) (lf 135801968418983)) (node (lf 138003407855771) (lf 14965571596) (lf 138003407855771) (lf 138003407855771)) (node (lf 2023615) (lf 801731996492808204) (lf 2023615) (lf 2023615))) (node (node (lf 3959660571) (lf 117658683899990) (lf 3959660571) (lf 3959660571)) (node (lf 532543) (lf 927851479636181032) (lf 532543) (lf 532543)) (node (lf 2007269) (lf 860285396503117862) (lf 2007269) (lf 2007269)) (node (lf 3178789) (lf 9002758786880050085908) (lf 3178789) (lf 3178789)))) (node (node (node (lf 2483134469) (lf 3440993) (lf 1044943972181000228) (lf 2483134469)) (node (lf 30239724216359) (lf 900799098364952592) (lf 30239724216359) (lf 30239724216359)) (node (lf 120410416439435) (lf 7600959380553625829434) (lf 120410416439435) (lf 120410416439435)) (node (lf 16175194345) (lf 1044957723861254236) (lf 16175194345) (lf 16175194345))) (node (node (lf 9887797112474035109892) (lf 819744752043212816) (lf 8117396152626348228658) (lf 9887797112474035109892)) (node (lf 100617462112403) (lf 7527136356769936703512) (lf 100617462112403) (lf 100617462112403)) (node (lf 1089990970954113170) (lf 8855401038958056620110) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 8389615723) (lf 7305739390291907379208) (lf 8389615723) (lf 8389615723))) (node (node (lf 12147990677) (lf 95668451344430) (lf 1098989367538319434) (lf 12147990677)) (node (lf 66524279136297) (lf 7896125283639350624284) (lf 66524279136297) (lf 66524279136297)) (node (lf 14832853197) (lf 14966161420) (lf 14832853197) (lf 14832853197)) (node (lf 141304157569216) (lf 1098976173398310924) (lf 141304157569216) (lf 141304157569216))) (node (node (lf 18143888187405) (lf 684626316250775568) (lf 18143888187405) (lf 18143888187405)) (node (lf 12953526433) (lf 1135024762163740712) (lf 12953526433) (lf 12953526433)) (node (lf 9076870068535266164902) (lf 1099000915765919782) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3408175) (lf 8117396136133673811988) (lf 3408175) (lf 3408175)))) (node (node (node (lf 13355786375) (lf 3195245) (lf 1098999263142838308) (lf 13355786375)) (node (lf 8486322024707295297670) (lf 9298140877041540218896) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 59929625468941) (lf 8855355995265201438784) (lf 59929625468941) (lf 59929625468941)) (node (lf 16846315699) (lf 74772696367112) (lf 16846315699) (lf 16846315699))) (node (node (lf 7600842263877932630150) (lf 864774695835664408) (lf 1098976173398622258) (lf 7600842263877932630150)) (node (lf 64324987412501) (lf 8043699234030272217112) (lf 64324987412501) (lf 64324987412501)) (node (lf 65426780905495) (lf 666607515869544456) (lf 65426780905495) (lf 65426780905495)) (node (lf 2072701) (lf 9002956938666584981512) (lf 2072701) (lf 2072701))) (node (node (lf 14429659287) (lf 1135007172595253302) (lf 14429659287) (lf 14429659287)) (node (lf 864792845495992472) (lf 1134992876326813724) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1056857) (lf 1004423673115541524) (lf 1056857) (lf 1056857)) (node (lf 3211529) (lf 115454627168268) (lf 3211529) (lf 3211529))) (node (node (lf 10551816850932691550222) (lf 837748699420753936) (lf 10551816850932691550222) (lf 10551816850932691550222)) (node (lf 56630151028807) (lf 9298059828740921819182) (lf 56630151028807) (lf 56630151028807)) (node (lf 132506789388489) (lf 122607492595762) (lf 132506789388489) (lf 132506789388489)) (node (lf 3359035) (lf 990873288056700948) (lf 3359035) (lf 3359035)))) (node (node (node (lf 79791760605869320014209030) (lf 3252619) (lf 8117396146029278461990) (lf 79791760605869320014209030)) (node (lf 32438747488267) (lf 864774695634141208) (lf 32438747488267) (lf 32438747488267)) (node (lf 647245) (lf 9298077857433082495048) (lf 647245) (lf 647245)) (node (lf 16980549861) (lf 74769609555976) (lf 16980549861) (lf 16980549861))) (node (node (lf 5570453523) (lf 927827290380066844) (lf 945857082723811384) (lf 5570453523)) (node (lf 16443187381) (lf 819740897712603164) (lf 16443187381) (lf 16443187381)) (node (lf 8120901705) (lf 1004418174752014344) (lf 8120901705) (lf 8120901705)) (node (lf 1007735) (lf 909808493555515404) (lf 1007735) (lf 1007735))) (node (node (lf 84628054252200188107210760) (lf 981894680869027912) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1126004372998078618) (lf 1135007169977434152) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1925351) (lf 111063492804644) (lf 1925351) (lf 1925351)) (node (lf 3293461) (lf 891794094777729044) (lf 3293461) (lf 3293461))) (node (node (lf 1318945) (lf 783705508053106704) (lf 1318945) (lf 1318945)) (node (lf 127007486173319) (lf 8043681235024925491252) (lf 127007486173319) (lf 127007486173319)) (node (lf 68727060930667) (lf 1099000916973879352) (lf 68727060930667) (lf 68727060930667)) (node (lf 3260743) (lf 91265370996772) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 1138823) (lf 3359063) (lf 1098976173398310948) (lf 1138823)) (node (lf 352291) (lf 7379562399781945344016) (lf 352291) (lf 352291)) (node (lf 15638012041) (lf 7896107283534492270646) (lf 15638012041) (lf 15638012041)) (node (lf 16175194287) (lf 115461539594322) (lf 16175194287) (lf 16175194287))) (node (node (lf 2885902347) (lf 3506559) (lf 891813885987192874) (lf 2885902347)) (node (lf 1974465) (lf 9297969744653746339864) (lf 1974465) (lf 1974465)) (node (lf 12470512453668972421186) (lf 9298086866831360507980) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 66528306077785) (lf 990866690986557448) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 10182836929063844724740) (lf 10939727912) (lf 8560280150977884684358) (lf 10182836929063844724740)) (node (lf 9076653869361651925142) (lf 8043645193033766928412) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9224371956933029675162) (lf 122607492284428) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2105473) (lf 990883183660941324) (lf 2105473) (lf 2105473))) (node (node (lf 10537361555) (lf 138549404860536) (lf 10537361555) (lf 10537361555)) (node (lf 1581247) (lf 109959216431144) (lf 1581247) (lf 1581247)) (node (lf 7986798663) (lf 1004411579695415334) (lf 7986798663) (lf 7986798663)) (node (lf 3309861) (lf 1044916484390076436) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1220741) (lf 3162467) (lf 111056580591652) (lf 1220741)) (node (lf 56628540153895) (lf 8043699229632225706000) (lf 56628540153895) (lf 56628540153895)) (node (lf 1053955576194228362) (lf 7896125300132025040954) (lf 1053955576194228362) (lf 1053955576194228362)) (node (lf 7852679251) (lf 127558314983528) (lf 7852679251) (lf 7852679251))) (node (node (lf 5301739535) (lf 963859940119330832) (lf 7453376416366379712562) (lf 5301739535)) (node (lf 133602945163411) (lf 8855301930079440338968) (lf 133602945163411) (lf 133602945163411)) (node (lf 2007251) (lf 9298239990318203011150) (lf 2007251) (lf 2007251)) (node (lf 8255266875) (lf 8560117987306438590472) (lf 8255266875) (lf 8255266875))) (node (node (lf 1677910023) (lf 900818892459933748) (lf 1098993765584830546) (lf 1677910023)) (node (lf 66524816023605) (lf 9298077833243826683932) (lf 66524816023605) (lf 66524816023605)) (node (lf 121510733389981) (lf 122605478903828) (lf 121510733389981) (lf 121510733389981)) (node (lf 3227907) (lf 101160975794188) (lf 3227907) (lf 3227907))) (node (node (lf 10478164982626875817996) (lf 6862891436130552741904) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 1679561) (lf 1135039055815114792) (lf 1679561) (lf 1679561)) (node (lf 66527500738601) (lf 122609640030250) (lf 66527500738601) (lf 66527500738601)) (node (lf 3522863) (lf 7453376399873705295892) (lf 3522863) (lf 3522863)))) (node (node (node (lf 13355901063) (lf 3342701) (lf 801731996492840998) (lf 13355901063)) (node (lf 31338833174537) (lf 7379400274593406222360) (lf 31338833174537) (lf 31338833174537)) (node (lf 5302214727) (lf 927847084408291392) (lf 5302214727) (lf 5302214727)) (node (lf 68727597867123) (lf 666607514057605128) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 10035172900632860393480) (lf 89620399194136) (lf 1044932977333436466) (lf 10035172900632860393480)) (node (lf 64324987297813) (lf 7896134288639582126104) (lf 64324987297813) (lf 64324987297813)) (node (lf 118211661586583) (lf 122604673597448) (lf 118211661586583) (lf 118211661586583)) (node (lf 68727329366109) (lf 1098953083654438920) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 14429642887) (lf 1135009371618508858) (lf 14429642887) (lf 14429642887)) (node (lf 105565532881048) (lf 819754091852234792) (lf 105565532881048) (lf 105565532881048)) (node (lf 942181) (lf 122605479493652) (lf 942181) (lf 942181)) (node (lf 3178765) (lf 127550328864780) (lf 3178765) (lf 3178765))) (node (node (lf 1564833) (lf 927820693310341136) (lf 1564833) (lf 1564833)) (node (lf 56630687883271) (lf 963865985822670894) (lf 56630687883271) (lf 56630687883271)) (node (lf 128108541542600) (lf 1044957721042681906) (lf 128108541542600) (lf 128108541542600)) (node (lf 3522875) (lf 8560280123490093989908) (lf 3522875) (lf 3522875)))) (node (node (node (lf 110511187370119) (lf 3506553) (lf 8560181054193896308774) (lf 110511187370119)) (node (lf 90068884532267569981440010) (lf 963853888912687128) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 925775) (lf 927851482454802504) (lf 925775) (lf 925775)) (node (lf 8121147507) (lf 909801896485879816) (lf 8121147507) (lf 8121147507))) (node (node (lf 12013707411) (lf 89620667629596) (lf 1044936275599753272) (lf 12013707411)) (node (lf 1499191) (lf 927827290380107804) (lf 1499191) (lf 1499191)) (node (lf 12691900403601495359512) (lf 990896930509520904) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 14093889000144529899582) (lf 1044916484389896204) (lf 14093889000144529899582) (lf 14093889000144529899582))) (node (node (lf 101715094462601) (lf 109962102505544) (lf 101715094462601) (lf 101715094462601)) (node (lf 1532061) (lf 963872580610506792) (lf 1532061) (lf 1532061)) (node (lf 1925283) (lf 12818513956) (lf 1925283) (lf 1925283)) (node (lf 3408153) (lf 990873288056274964) (lf 3408153) (lf 3408153))) (node (node (lf 270365) (lf 7379508356586416799760) (lf 270365) (lf 270365)) (node (lf 1035945575462789254) (lf 7600977391653600460852) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 13429788193594314408036) (lf 1004423676470984774) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3195211) (lf 1098969576328445988) (lf 3195211) (lf 3195211)))))) (node (node (node (node (node (lf 548869) (lf 3359055) (lf 120952453414948) (lf 548869)) (node (lf 270353) (lf 810727105817378832) (lf 270353) (lf 270353)) (node (lf 4899528713) (lf 9298077846437966217268) (lf 4899528713) (lf 4899528713)) (node (lf 1957999) (lf 1099000917913403462) (lf 1957999) (lf 1957999))) (node (node (lf 684626317392527492) (lf 3391869) (lf 1044926379995103270) (lf 684626317392527492)) (node (lf 11142328850567594852366) (lf 7084333434206809341976) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 630801) (lf 9298122893429356281928) (lf 630801) (lf 630801)) (node (lf 7986798679) (lf 1098953083654012936) (lf 7986798679) (lf 7986798679))) (node (node (lf 14161240211) (lf 102265520603176) (lf 9003002001051137835064) (lf 14161240211)) (node (lf 93696104730989123407757334) (lf 1134992876326158364) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 12765696388745191374874) (lf 122604674187272) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 2105535) (lf 108856349065228) (lf 2105535) (lf 2105535))) (node (node (lf 6789122479188201341064) (lf 981896879892283468) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1581213) (lf 927847081589604392) (lf 1581213) (lf 1581213)) (node (lf 7852597349) (lf 127558314950692) (lf 7852597349) (lf 7852597349)) (node (lf 3490077) (lf 6567788569145960087572) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1335443) (lf 3391835) (lf 1044936275599491108) (lf 1335443)) (node (lf 55528894308389) (lf 864770301345923088) (lf 55528894308389) (lf 55528894308389)) (node (lf 99740291233316286277107722) (lf 8855355989767643299894) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16040714415) (lf 127556167467096) (lf 16040714415) (lf 16040714415))) (node (node (lf 15944059559947) (lf 105564055560256) (lf 111056580591658) (lf 15944059559947)) (node (lf 32439150206995) (lf 8043600154838469885976) (lf 32439150206995) (lf 32439150206995)) (node (lf 16309215443) (lf 8855419052257054507084) (lf 16309215443) (lf 16309215443)) (node (lf 113643749955258445950943288) (lf 7305712368694143107080) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 10537312403) (lf 864786796906020910) (lf 9002956974950468698186) (lf 10537312403)) (node (lf 31339772813353) (lf 7600959364060951412764) (lf 31339772813353) (lf 31339772813353)) (node (lf 8389369947) (lf 122609640030220) (lf 8389369947) (lf 8389369947)) (node (lf 8658034801) (lf 5905924108) (lf 8658034801) (lf 8658034801))) (node (node (lf 14698111123) (lf 6862873421732043227152) (lf 14698111123) (lf 14698111123)) (node (lf 1441187619047669792) (lf 112158239719464) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 15638257863) (lf 122606687289382) (lf 15638257863) (lf 15638257863)) (node (lf 3424553) (lf 7748434233061047418900) (lf 3424553) (lf 3424553)))) (node (node (node (lf 2617368583) (lf 3342691) (lf 1098993765584617508) (lf 2617368583)) (node (lf 100617059360903) (lf 8043708236831480463376) (lf 100617059360903) (lf 100617059360903)) (node (lf 5167996941) (lf 8043681241621995257920) (lf 5167996941) (lf 5167996941)) (node (lf 16577896691) (lf 666607512983797768) (lf 16577896691) (lf 16577896691))) (node (node (lf 11745239183) (lf 89620398538776) (lf 909824987169898546) (lf 11745239183)) (node (lf 8929061901273685835922) (lf 7896107267041817853976) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 16443482261) (lf 9298239996915272777818) (lf 16443482261) (lf 16443482261)) (node (lf 16980598971) (lf 8560181037701221892104) (lf 16980598971) (lf 16980598971))) (node (node (lf 3691175943) (lf 864791194952532022) (lf 1099005860212703320) (lf 3691175943)) (node (lf 66524816023593) (lf 8043744272225569259548) (lf 66524816023593) (lf 66524816023593)) (node (lf 1135028616763637916) (lf 1004403881905946644) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 3318163) (lf 945864778902454284) (lf 3318163) (lf 3318163))) (node (node (lf 14832345237) (lf 7895909104260166680592) (lf 14832345237) (lf 14832345237)) (node (lf 1876173) (lf 7379562416274619760686) (lf 1876173) (lf 1876173)) (node (lf 108807751488355205487820872) (lf 127558314950698) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3326259) (lf 7748542319452104507412) (lf 3326259) (lf 3326259)))) (node (node (node (lf 40133852274697) (lf 3482023) (lf 801731999043043366) (lf 40133852274697)) (node (lf 57727112224777) (lf 8855139800492854706200) (lf 57727112224777) (lf 57727112224777)) (node (lf 113813078204559) (lf 9298239982621621616704) (lf 113813078204559) (lf 113813078204559)) (node (lf 66528306044981) (lf 7305577260705321746440) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 1543675923) (lf 783715955829489692) (lf 8560181064089500958776) (lf 1543675923)) (node (lf 12416622771) (lf 963853891194765336) (lf 12416622771) (lf 12416622771)) (node (lf 1108007568553853078) (lf 1004400582565707784) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16980599005) (lf 9003056017858387312648) (lf 16980599005) (lf 16980599005))) (node (node (lf 31337759285257) (lf 1080969474624847936) (lf 31337759285257) (lf 31337759285257)) (node (lf 11585104751532957909034) (lf 1080962874132037672) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 942187) (lf 14965620772) (lf 942187) (lf 942187)) (node (lf 3326221) (lf 127550597431308) (lf 3326221) (lf 3326221))) (node (node (lf 1826971) (lf 6862972500923845558288) (lf 1826971) (lf 1826971)) (node (lf 118211393167559) (lf 7379562419573154644020) (lf 118211393167559) (lf 118211393167559)) (node (lf 7315742763) (lf 101160975851576) (lf 7315742763) (lf 7315742763)) (node (lf 3473729) (lf 1098959680724369428) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 155659) (lf 3342673) (lf 828760191729549348) (lf 155659)) (node (lf 10805780625) (lf 7527091316375616405520) (lf 10805780625) (lf 10805780625)) (node (lf 7047159881) (lf 1080962874669400116) (lf 7047159881) (lf 7047159881)) (node (lf 7449960527) (lf 1044957722653294666) (lf 7449960527) (lf 7449960527))) (node (node (lf 900803498022609030) (lf 3506557) (lf 990883184735125542) (lf 900803498022609030)) (node (lf 1071961176664227982) (lf 6715425574329711493144) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 925713) (lf 1080973869785677896) (lf 925713) (lf 925713)) (node (lf 16577880247) (lf 8117315064743311228936) (lf 16577880247) (lf 16577880247))) (node (node (lf 15944596496403) (lf 109962102112296) (lf 909835983628353606) (lf 15944596496403)) (node (lf 101717107859607) (lf 7084369465202851627036) (lf 101717107859607) (lf 101717107859607)) (node (lf 121510733373595) (lf 105013292728332) (lf 121510733373595) (lf 121510733373595)) (node (lf 2056383) (lf 127550328438796) (lf 2056383) (lf 2056383))) (node (node (lf 828750302635278472) (lf 1080977171206242382) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 16980025501) (lf 105561169854504) (lf 16980025501) (lf 16980025501)) (node (lf 7852564517) (lf 134155384815652) (lf 7852564517) (lf 7852564517)) (node (lf 3440927) (lf 8117315071340380995604) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1409359877) (lf 3318163) (lf 945864778902454308) (lf 1409359877)) (node (lf 88255274414891845003001860) (lf 7896107262643771342864) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 129207314784459) (lf 7379562422871689527354) (lf 129207314784459) (lf 129207314784459)) (node (lf 7584211049) (lf 134153237332056) (lf 7584211049) (lf 7584211049))) (node (node (lf 81000833945388945089052676) (lf 89619861667856) (lf 1099005860212703274) (lf 81000833945388945089052676)) (node (lf 92487031301390908245950482) (lf 7600896311467144855576) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 16309182611) (lf 9298239989218691383372) (lf 16309182611) (lf 16309182611)) (node (lf 113643749955257345633878072) (lf 8560090965708674318344) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 10268876933) (lf 963865988708352046) (lf 1098989367538155594) (lf 10268876933)) (node (lf 35737953558553) (lf 900805695434719260) (lf 35737953558553) (lf 35737953558553)) (node (lf 6241755165) (lf 127556167467020) (lf 6241755165) (lf 6241755165)) (node (lf 1056833) (lf 97862440861708) (lf 1056833) (lf 1056833))) (node (node (lf 8043618171440365453450) (lf 7600743184681767469072) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12953526433) (lf 113257751363624) (lf 12953526433) (lf 12953526433)) (node (lf 16577781959) (lf 105014501408806) (lf 16577781959) (lf 16577781959)) (node (lf 3309867) (lf 9002812830075578630164) (lf 3309867) (lf 3309867)))) (node (node (node (lf 9597689991) (lf 3309929) (lf 134148203937828) (lf 9597689991)) (node (lf 1035927981531652258) (lf 8855401004873196158992) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 7315628109) (lf 7600977398250670227520) (lf 7315628109) (lf 7315628109)) (node (lf 16577880275) (lf 828737101985054728) (lf 16577880275) (lf 16577880275))) (node (node (lf 11745222791) (lf 837759151089598488) (lf 9002956961756329164850) (lf 11745222791)) (node (lf 64325255864371) (lf 9298059816646293913624) (lf 64325255864371) (lf 64325255864371)) (node (lf 48934106587207) (lf 122610311200831) (lf 48934106587207) (lf 48934106587207)) (node (lf 16846250171) (lf 8560199052099731406856) (lf 16846250171) (lf 16846250171))) (node (node (lf 10268893331) (lf 963870386754863158) (lf 1098999263142969436) (lf 10268893331)) (node (lf 101717107974297) (lf 9298140883638609985564) (lf 101717107974297) (lf 101717107974297)) (node (lf 761945) (lf 105013293285396) (lf 761945) (lf 761945)) (node (lf 3408135) (lf 990902974870536204) (lf 3408135) (lf 3408135))) (node (node (lf 221207) (lf 9297861653864642740240) (lf 221207) (lf 221207)) (node (lf 125358017413252) (lf 7896107279136445759534) (lf 125358017413252) (lf 125358017413252)) (node (lf 108807751488355205487591464) (lf 1004413779524010034) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3424567) (lf 9002920916466635718676) (lf 3424567) (lf 3424567)))) (node (node (node (lf 79791760533807327459983364) (lf 3277173) (lf 7305739406784581795878) (lf 79791760533807327459983364)) (node (lf 10920940888539839889416) (lf 810731499300388888) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 1071978770998050958) (lf 8043699260418551283784) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 13724936101522781798452) (lf 666607518889443336) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 3422740499) (lf 918820090991108124) (lf 8560199078488010473528) (lf 3422740499)) (node (lf 16443154611) (lf 1080947481506611224) (lf 16443154611) (lf 16443154611)) (node (lf 5973401625) (lf 909832137216704520) (lf 5973401625) (lf 5973401625)) (node (lf 1153060609606975708) (lf 81366679191564) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 84626873552489231146975240) (lf 918844286085726280) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 16845856947) (lf 963870381587218472) (lf 16845856947) (lf 16845856947)) (node (lf 1925349) (lf 122607894986788) (lf 1925349) (lf 1925349)) (node (lf 3195157) (lf 81366679322644) (lf 3195157) (lf 3195157))) (node (node (lf 1564815) (lf 7600842263873569800208) (lf 1564815) (lf 1564815)) (node (lf 118210990497927) (lf 7527172400960118521908) (lf 118210990497927) (lf 118210990497927)) (node (lf 16040943819) (lf 1044940129259290680) (lf 16040943819) (lf 16040943819)) (node (lf 3162439) (lf 891803990382395428) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1138821) (lf 3277139) (lf 990889780730806308) (lf 1138821)) (node (lf 1335331) (lf 7379535378184181071888) (lf 1335331) (lf 1335331)) (node (lf 15638012103) (lf 9298023804341949300790) (lf 15638012103) (lf 15638012103)) (node (lf 16175194347) (lf 1004423677276291154) (lf 16175194347) (lf 16175194347))) (node (node (lf 2885787659) (lf 3408255) (lf 1098969576329019430) (lf 2885787659)) (node (lf 12953444497) (lf 7896017195049270280216) (lf 12953444497) (lf 12953444497)) (node (lf 50033618214931) (lf 8043708269816829296716) (lf 50033618214931) (lf 50033618214931)) (node (lf 1112522164304265398) (lf 828737101985300488) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 83417800140907063963435012) (lf 117658683621416) (lf 1044943972181147718) (lf 83417800140907063963435012)) (node (lf 135801968418967) (lf 7379562406379015110684) (lf 135801968418967) (lf 135801968418967)) (node (lf 138003407790235) (lf 105014500835340) (lf 138003407790235) (lf 138003407790235)) (node (lf 1958111) (lf 828753594659684364) (lf 1958111) (lf 1958111))) (node (node (lf 6107144219) (lf 1135024764781297750) (lf 6107144219) (lf 6107144219)) (node (lf 516155) (lf 963880277192015912) (lf 516155) (lf 516155)) (node (lf 1892455) (lf 1004400584578973734) (lf 1892455) (lf 1892455)) (node (lf 3195173) (lf 801722100888190996) (lf 3195173) (lf 3195173)))) (node (node (node (lf 2483200005) (lf 3490145) (lf 108858899480612) (lf 2483200005)) (node (lf 25841275035655) (lf 9298059812248247402512) (lf 25841275035655) (lf 25841275035655)) (node (lf 129206509461643) (lf 7896107285733515526202) (lf 129206509461643) (lf 129206509461643)) (node (lf 17248952553) (lf 122610311331932) (lf 17248952553) (lf 17248952553))) (node (node (lf 9887797112474236461060) (lf 864780748316999696) (lf 8560118010396182773810) (lf 9887797112474236461060)) (node (lf 133602945179827) (lf 7600923333064909127704) (lf 133602945179827) (lf 133602945179827)) (node (lf 1810643) (lf 963883578008715342) (lf 1810643) (lf 1810643)) (node (lf 8389615707) (lf 7748461248061741924360) (lf 8389615707) (lf 8389615707))) (node (node (lf 6641530511650192507012) (lf 1135002774548742190) (lf 1044950569250914386) (lf 6641530511650192507012)) (node (lf 66524279136281) (lf 8043699236229295472668) (lf 66524279136281) (lf 66524279136281)) (node (lf 16980353243) (lf 134153237331980) (lf 16980353243) (lf 16980353243)) (node (lf 3162371) (lf 891813885987192844) (lf 3162371) (lf 3162371))) (node (node (lf 51129237020685) (lf 9297843639466133225488) (lf 51129237020685) (lf 51129237020685)) (node (lf 581699) (lf 1080983764853276712) (lf 581699) (lf 581699)) (node (lf 1908841) (lf 105015708942378) (lf 1908841) (lf 1908841)) (node (lf 3440943) (lf 8560117993903508357140) (lf 3440943) (lf 3440943)))) (node (node (node (lf 11208351879) (lf 3244397) (lf 127550597431332) (lf 11208351879)) (node (lf 31338833174565) (lf 1080943083460100112) (lf 31338833174565) (lf 31338833174565)) (node (lf 14832738507) (lf 918839885153534016) (lf 14832738507) (lf 14832738507)) (node (lf 16309182643) (lf 1044909887320064008) (lf 16309182643) (lf 16309182643))) (node (node (lf 1187857) (lf 918823944382414872) (lf 8560280139982768406578) (lf 1187857)) (node (lf 31339638464533) (lf 8855355973274968883224) (lf 31339638464533) (lf 31339638464533)) (node (lf 12618104419557713788950) (lf 860268901815189512) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 68727732084845) (lf 990866690986934280) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 12282159251) (lf 864793393975787578) (lf 12282159251) (lf 12282159251)) (node (lf 105565532897460) (lf 864786790262095912) (lf 105565532897460) (lf 105565532897460)) (node (lf 1585337443753328672) (lf 1044940126843371540) (lf 1585337443753328672) (lf 1585337443753328672)) (node (lf 3260681) (lf 1044950569250865164) (lf 3260681) (lf 3260681))) (node (node (lf 1319067) (lf 864770297587630096) (lf 1319067) (lf 1319067)) (node (lf 56630687948871) (lf 7600977388355065577518) (lf 56630687948871) (lf 56630687948871)) (node (lf 1080992019110461640) (lf 990896933328093234) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3391803) (lf 1044916484390453268) (lf 3391803) (lf 3391803)))) (node (node (node (lf 79791760605869320014209028) (lf 3375481) (lf 8560118003799113007142) (lf 79791760605869320014209028)) (node (lf 58827831894059) (lf 900803493189976088) (lf 58827831894059) (lf 58827831894059)) (node (lf 7583948877) (lf 7896134315027861192776) (lf 7583948877) (lf 7583948877)) (node (lf 16980549813) (lf 801715503818375176) (lf 16980549813) (lf 16980549813))) (node (node (lf 82814444134824463330082835) (lf 927827290380328988) (lf 8560235107285029503032) (lf 82814444134824463330082835)) (node (lf 134702591025301) (lf 864776894657396764) (lf 134702591025301) (lf 134702591025301)) (node (lf 5973286937) (lf 74772696784904) (lf 5973286937) (lf 5973286937)) (node (lf 1007727) (lf 945837291111350284) (lf 1007727) (lf 1007727))) (node (node (lf 84628054252200188107194376) (lf 1080973869248479267) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 1581243) (lf 864793387331960872) (lf 1581243) (lf 1581243)) (node (lf 1990887) (lf 122609103093796) (lf 1990887) (lf 1990887)) (node (lf 3326229) (lf 909808493555646484) (lf 3326229) (lf 3326229))) (node (node (lf 2214830105) (lf 9297942718657935556624) (lf 2214830105) (lf 2214830105)) (node (lf 1035945575865450695) (lf 8855337974269622157364) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 68727060930661) (lf 1004413780866187334) (lf 68727060930661) (lf 68727060930661)) (node (lf 3293511) (lf 990883183660941348) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1204359) (lf 3424599) (lf 891813885987192868) (lf 1204359)) (node (lf 417827) (lf 7527136352371890192400) (lf 417827) (lf 417827)) (node (lf 127556839325832) (lf 8855337975369133785142) (lf 127556839325832) (lf 127556839325832)) (node (lf 16040943823) (lf 122609640243282) (lf 16040943823) (lf 16040943823))) (node (node (lf 5033517067) (lf 3539327) (lf 909828284765110314) (lf 5033517067)) (node (lf 1974417) (lf 7084369463003828371480) (lf 1974417) (lf 1974417)) (node (lf 12470404365078690807826) (lf 8043744298613848326220) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 66528306077753) (lf 1044909887320309768) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10182836931262867980292) (lf 138549404860456) (lf 1044943972449714246) (lf 10182836931262867980292)) (node (lf 9076653869361651826838) (lf 8855301932278463594524) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9224371956933029609626) (lf 105015708942348) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 8658067577) (lf 1044926379994693644) (lf 8658067577) (lf 8658067577))) (node (node (lf 10537361547) (lf 5756068777307456864272) (lf 10537361547) (lf 10537361547)) (node (lf 1564859) (lf 1135017065582231592) (lf 1564859) (lf 1564859)) (node (lf 7986798631) (lf 1004413778718703654) (lf 7986798631) (lf 7986798631)) (node (lf 3326245) (lf 1098959680723828756) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1105927) (lf 3195235) (lf 1044946171204288548) (lf 1105927)) (node (lf 56628003266567) (lf 8855355968876922372112) (lf 56628003266567) (lf 56628003266567)) (node (lf 1053962173263995018) (lf 1080966173204283450) (lf 1053962173263995018) (lf 1053962173263995018)) (node (lf 7852679219) (lf 1099005865245966440) (lf 7852679219) (lf 7852679219))) (node (node (lf 3154239495) (lf 1080953530431176720) (lf 891810588660383794) (lf 3154239495)) (node (lf 6863008549520194945170) (lf 864774699392434200) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1728661) (lf 981902374564741206) (lf 1728661) (lf 1728661)) (node (lf 8255135803) (lf 828737105475076104) (lf 8255135803) (lf 8255135803))) (node (node (lf 3691192343) (lf 918833285130903604) (lf 1044956066809086040) (lf 3691192343)) (node (lf 31339638497305) (lf 7896134290838605381660) (lf 31339638497305) (lf 31339638497305)) (node (lf 139103053766813) (lf 860278798225293332) (lf 139103053766813) (lf 139103053766813)) (node (lf 3252619) (lf 990893079265738764) (lf 3252619) (lf 3252619))) (node (node (lf 10537361557) (lf 7084252365015470014480) (lf 10537361557) (lf 10537361557)) (node (lf 15369609417) (lf 138546787581992) (lf 15369609417) (lf 15369609417)) (node (lf 66528037642313) (lf 12818513962) (lf 66528037642313) (lf 66528037642313)) (node (lf 3162419) (lf 7748524305053594992660) (lf 3162419) (lf 3162419)))) (node (node (node (lf 13356032135) (lf 3285391) (lf 828753594659717158) (lf 13356032135)) (node (lf 57728185999399) (lf 7526974227183351070744) (lf 57728185999399) (lf 57728185999399)) (node (lf 7449731147) (lf 963875881427320896) (lf 7449731147) (lf 7449731147)) (node (lf 66528306159669) (lf 6124985639985762959368) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 9731956873) (lf 1134990677302861848) (lf 9003056040948131495986) (lf 9731956873)) (node (lf 11363446580124630417428) (lf 8855364980474223640600) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 135804116066455) (lf 1004393985495842824) (lf 135804116066455) (lf 135804116066455)) (node (lf 14020102025499227619436) (lf 8560280116893024223240) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 14429905047) (lf 900825489529700416) (lf 14429905047) (lf 14429905047)) (node (lf 1531963) (lf 864790088797028392) (lf 1531963) (lf 1531963)) (node (lf 876647) (lf 1099000914557960212) (lf 876647) (lf 876647)) (node (lf 3195149) (lf 7248478220) (lf 3195149) (lf 3195149))) (node (node (lf 1826977) (lf 963849490866176016) (lf 1826977) (lf 1826977)) (node (lf 98531217821735768226848834) (lf 1080959576134516782) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 131957033582792) (lf 122607492759602) (lf 131957033582792) (lf 131957033582792)) (node (lf 3350935) (lf 990873289130475540) (lf 3350935) (lf 3350935)))) (node (node (node (lf 84122371432581) (lf 3539321) (lf 909818391442309158) (lf 84122371432581)) (node (lf 1433647) (lf 981868287690604568) (lf 1433647) (lf 1433647)) (node (lf 647185) (lf 9298086864632337252424) (lf 647185) (lf 647185)) (node (lf 8121147495) (lf 74772696563720) (lf 8121147495) (lf 8121147495))) (node (node (lf 14161191059) (lf 1134996726765027356) (lf 101162318233656) (lf 14161191059)) (node (lf 31339772796967) (lf 963856087935942684) (lf 31339772796967) (lf 31339772796967)) (node (lf 1794139) (lf 1004423672310235144) (lf 1794139) (lf 1794139)) (node (lf 2105595) (lf 1098959680723648524) (lf 2105595) (lf 2105595))) (node (node (lf 88520954912905) (lf 1135017068199903304) (lf 88520954912905) (lf 88520954912905)) (node (lf 2072763) (lf 1080966172666970152) (lf 2072763) (lf 2072763)) (node (lf 1990819) (lf 14965997604) (lf 1990819) (lf 1990819)) (node (lf 3424537) (lf 1044916484390027284) (lf 3424537) (lf 3424537))) (node (node (lf 2214797329) (lf 7527082309176361648144) (lf 2214797329) (lf 2214797329)) (node (lf 1035945575865442438) (lf 7896125296833490157620) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 13429734148749317144652) (lf 1044943978019749958) (lf 13429734148749317144652) (lf 13429734148749317144652)) (node (lf 3244363) (lf 97859890659364) (lf 3244363) (lf 3244363)))))))
set_option maxRecDepth 524288 in
private def p34515 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xea28f4c0970e99479e2c685e7043a025c8db8279230e1e528f2c63f01d6047415791e3a3ba1db28f0c54d0a960ffa8efc1690239477644087bea3b7083c0c8c0c901c506360c681d90321476608484b4860b0e641825153872a454a8ebc30922d547560d1819f0875474e247847d147147463f087b3912a1eca8e7c1dd03de038a8e6c8330f0b22243c251cb82aa063a360c6c30d8216028e4c5ef0c5109461108250a2d708848b551c78be210f421c80250d9216028e2c5910bb1470e0cb8508a383183411a828888df1534069846ea37f1b24255851ca37b1fa441bc839106d46ee0a9821106a2063a8d5c6bf03360da28cdc6170e35379e2a4839f0da21c6a49fc03d079d215e32b810905851fee2b5893f0c051dce2c4822e8eab168402583e48e870694014473fa2be1cee03885838f2e01064418754801b00342c990fc801b003475c91ab0e7643b487f85832046099c8af87990e7e215c2f280410c6217f239cc16100e501060068eb92046099c8d5858321fe457c3cd87430ee61e5439c88110e6e1cec876859522023cf404c85e504320ee46f386dd21f612dc26290f51f6618f4076919b0ff60b740208197094546ae0189022902f1cc4377473b902e003475c85952202160c2b7902321fe099c8dd843d1e7a116c133915f0f2e1cec405841308a646aa8ddc44308ae43ec36e863122be156c8dcd1ad0f3146c640e88950ef546ae06d8631092146a6133915e902f003475c8f3d005a024c2c1902321fe099c8af87a98f321cfc3b0874c8f431b7422a86028e9b00b4229822d81b602c2006c595220215cc2b8856d1bd208b400e8023012600342b085670ad218f431f90f52166408c87f90a11e7a00d48d487950e721e843d4827b102e0d7c83982c704b60bf4122804b21ca10641fe84dd09b60c7a006d0ff204608b42c18219001a0ee42f2874d0832439422286310b3217fc8cec56b127f214c440883c8e9b1794222874c801b1654880858321da3cf401a800d20e6205c3d487390f2a46a48db82d32165205e11690a10bce0864049801d0ae615b413c827f04a100361168f3d006a42842f385950432024c011801d2202160c2b985710ada166c12d915f0f2a1ce43d087a9107a09ec2b5835f001a0edc1dd824521ca43d417e841907f60b1c21690b305a612fc22982fb127d08b62ca91010b0615cc2b791ab204608648d8803b21fe00a48ce8fb3006e46e48dd90730b3608b43ca879b0e721d0c41e886f236a43ec40b83b90bca15aa8ddc595220246ac2b99023236200ec01491b9233a3ecc01b90ff0432160c2b7856d04a2428413f85e704621e543cd87390e861ea44378279236a027c87d8817a1da115c40b51b98c7a18fc87a8109216546d636e866e902f205c21f519d8b2a44048d59023236215cc01d802901fa42cc31f858321fe46748da822b843208aa8ced023235615cc2b68de91bd6096c8398251051646728dbc219006a08c28dac79b0e8621bc33786dd098a43ea8d9c5e50bfd46c62b982dd05a63ecc859803922b946be2f385fea35746ac81180351e7946ae8d58053045a41ca8d6c87510ad08b610d85832046096c11651aba046007c01f805521ca43fc3ca8739107a1ea43d0805320e6086c2cc83b70b2a44042c185730ae2096c12282fd2142179c2b5863f21660b1c1af827b012e3cf28cec573007200a407c817f01c2021a40bc81710de467433786dd21f546a62c990fd0432160c2b985710ada37a46f591a322be08c47d9826704b60b2401e80fd1d7241cc16282c300a60c4c128836d0052032c0f981c302fe04da3bec69502be0c723a6d0ff0b2643f42c1856d01260ee4318874d0bfe200c212474d803a116c22e83fb21c91d2e0bf817903e5010608f811d002607dc09e81bd0f061e143a6874b0f161df40ea804102e9469e32a86d105894696076811ea347163c16e8230a3431a540af84e4a33f07f40ea85570f162254418519d89fe142c87a83bb0c7a03b4251519b8432130c25b910121ea0b7407682312333047c8cbc79b232b217c3b947fb8b1a00d410c83b9089a465488082dd04621e543cc87390e7e1fec3b08857084a120605884810bfd46561dc84bd098643d487d8501036e112c21380b523271fec440875c8c0b050434081750d5a18063c0883910f90246362851c811f024400a808e8ab718142ad8600a32346440c08136a32303e40f9817b026d463e2f284490c0546362af85ca81f303ec07c81f2a2f71efc440886a88df189c237516384460bc48b14007800e000c8bd518b8a9a11ba3fbc82f0fed462644087fa8fdf1ce43f7518791021ea28c2c7f10ff9460e1d6835ca30305540f9517f8e86205a8bec59907c5212e39d884a8f871d0c3e147f18e761fc28bdc5e5084945e621287470f5d45de30188038ff6220442947a391061e8a3a3c747100545d644087a08f831f043d5c8750f5545ce0ac815d005145c60ad8157005145be0a8814f005145b636281a30a3945ae02f8252a2d31524214846e87570e541d5516785d203f41615165a2ca0cf4192833916e545968b28c15064e2e3a8b2c32b06822da28b1c0fd0c9a0b0a8b0cad909de328a8afc2190459457607e8028a2b7123c5155159890e28ca8abd15522ae00b40188eeaa2af455472e80351c8d45560178033006e39228a9c2090751) (ReplayFast.packedGroup 6 0x136292cc1530639303e3c48890980b19cc3774bf983361422503cc0f053e49645038bf9090e0ef4602528f83b607a40c4528d82a60c7a945c05304a14a262d48250a50f49941d55285828205d293ec725075549ee0d1851e981f49f493d8c0ea50716cc1fe528183c6038a93fc1970a561adc284527d981e1214602527b89160ef45fc52798852147a8edc08523b549de2c69275a37e49ce8dc8602a4e3082c09581c8a4df10b4052526d885211ba935c1ad0da2147a934c3e708e21c44273526783f61cb41d552658ed21fa2931c72f0755498633a86eea4bf06340a9835690d31fac434525d868a0e9a3c0c7810fd1496e8f9808aa4b3122c2468c0f053e281a927c29b011d48ee207841104e548be30a8288a4531adc2835225823e003c05a521b83d2063a909c7b10f15483e41e8830a3e7013c02881f2a3d7049c01451e58e8a1de28efc1d5108146d630d8470a3470074043519b841649328bec20b249d45e630d8638a2bb0f9c2734c158e462a7e2988556913f042432b82c4913b1b842c586e2913708749144899844248ba44bc3a124252256206921a912708849124889843e4792302c4f30c09221e01791de9107162c8da47a18b161e82440c22322b921ee2a4923a8d871b0c8cd4875813e45e2437c39b241d219e54f8c1490730e548f5482f843247ca415c3b722f91fb601b91a28ee708643b94229843208a2143c39b050d09ee10e827a84fb087413e4279843a09e21efc3b707bd0f961db83e4860f0e64183424584360912121c21b04850a261cd8288884b0ee4212430387320c0a1b3c39706cd08be10c822e8463086411842b1843e0ac21d4c39507510e9e1ca83a689430eec25043e1876e0f821f1c3b707c512761dd849c893f0eec24f476b8fda1daa3f5c7ed0fd51f763f687dc8fa71fb43e947bd8fda1ef20eac83903a91e1e41c8786901320e440447df907220aa3b4c8390ed11e0641c878080271f7c009479f8fbe1e7a3b3c7df0ecd1d6e3ef875a8f8f1f7c3e34745905e1d123b2c82f0ec9206641788188e93219c3a4486590ce21923dcc8670f7103de43d80f68f9721ec3e5481f90f6207a42fc889110d209e44488268faf22243eb483d912a20f23a7c8950e9d209644a8824903b225440e4807912a201a3eac8950fa91f3644a87cc829b217c0a6484790be21ba411c85f1045203643a880c8fff21d43ff476190ea1d82405c88310151e3e440878e8e6f220439b48119102204237ec89b0df9211644f86fc9087225c37e4841913a1bf241fc8990df920f644986fc8ad7210c2b54793908215aa3c8c83f0ad51e3e41e856a8f17211c2b54779908a15aa0eac79103a91dae3c981d48ea31e3c0ea474f8f1607520a6c779029903de3b580f6809b1d3c02647498ea20132009c74900251d163a280128e831d04009473d8e7a004a39bc73700250d961cb836486d30e5c1b4436b872e0daa213c3b9084d128e1dd84a2a483082492040918a920242910c221244147ee2a591faa3af16cc8eb52578e5e454a8fbc5ed23ed476632b91d8a37f16348db51a78446469a8d5c39723551d561db8754a2db15248df453f8a7e45b2147c3a3051d11ce2a684728a33152428c51678446459a236c54d08d911ae2a6846a88e31534238431b87420c6a18fc3a1063d0c861d0832086eb0e7c1ba42538442094a127c221049d09561108254857f088c15f42c384460b0a126c221049913a62a584e889cf152c27344e58a96139218cc3a106310c761d0831c858f088c16342c184460b02162c223058913862a584e089c7152c27152558c3645a2290c5490a4114762a4851c8a37152428d451f8a92147a8d0c54b2341215e11188568efb0e843be52538072488c09b52518b2219e23bfc87b0efd493e0a9924d825606223c6c78d03a9492e2c885d9249315dc33c47bf855e1efc440886b0cd91e9e43d87a6a45f05549178188904320e441047cf90f61f3a923d17b055d49163ba8870a487017c2d983fe819f033c0658028a4831cbc2ab51d3890a474a91fc1fb247b06540dd523b8356030c0f947898fda1e22915c209245548e62d485dca46f186430b858096d30e840a9831890f321ec43c4a9f953e2da453a833114e12da61a4833716d12a7e1a58335068e2a7a91ac5a90bb148ce0298039010d489e38087090ddd305660a9226a463152c34883ed09cd48be2a5916b24421a44273522d959a019451a522b8e5e155c8de83aaa453179c04b856b04f2211c3d8c7df0f61305660a8345065e2dca60acb8f06663052913caa915060cb455f5225a43e4882911c01f010d48860298252a43f16c42d6871a855f087c157521d8416061a8cdc7312335486e2cc8045243317340399217909e1d664178758a42b083c0c75213863e054c0ad808ca42308842d4824ea41f02ec144520d8e3e1994370520b812e179c0569209a402481a310c6250c42160227ec4cf09f9481e10e809704f54816902816d02d23bc2902cf3d02ce3be2901c5e7043a025c8f4827b2403461c3ae51ff994e149c65751fd8e421b828fdc15509c945e61dc85ed22f247da8fcc1d703c206228fbc21d013e09ea8fac1d703c2063a8f9c0ed006e0b748d191f1a32e04723bac82f0ee947be31b86350e351dde3ef87768da715d42bb86d2a3db15bc2b886d2a2d716cc8b551eb8e4a)) (q (ReplayFast.packedGroup 6 0x4b1c0dd4da182da01ca6ccc0db00e1365602a83fc9b2336849c8879523ba1e6c4238bc10592358401b879d0eea047c08e93bd1b2236946d94d919b2207ec5e082c924e619bc336872506920ea46cc87e505ce1f3c6ca9349055d4ef66b093bd1b52163c2618db2a723358401b8bc105924e4411853bd9ac208646d28db30fda36946d9927317820b243cd8847277936966d08d61006e2f041648da51b5e0bd42c68d9902d64e3a9dec8831b5d4ede34e866c9b2335849c893b71b6635845e082c91b2200dc118879d0eea368408e8bc105ea36640b58da4a76f49cc6b08bc10592364401b82310f36211c3ce8775276e4ef2939c63f24e636529decd911b42358401b8bc105920e841ce866d023a4ef460983bd1b4a13ec6084da181da03ac6d093bb1b294ef65e082c90cda358401b811d277a0cdc6cc53bd9ac200dc5e082c907420e7408e816106b54ede9db8d16a7770e7c1d093b98212195c16353b788a636ba9dac41d275b00ec1e75273873e0e8431d863d058e04246d04d919a2e34fc5e08daf2766358417c8db30b1e0bb46ca82c9237e4eb493987990dba46b42ff8d91237e1e743b28795230e00d48f39207012e4e941b0860d016207e443781bb0f0e1eea939d3b31ac22f0416491bf275a49ca9d9c5e71b214ec68d685fc845308a49d7d3a101614eb622a84c51b511ef63de8844a757491408e53a9823a491433653a78c9a0b029d2c09701694e8e2f39206a7431d843cc539f8d3a281a9cec11d232e1dca9cdc40d0b3201141f25399806e04748cb822ea72b169c1fe53938c8a03d4250538382d604729bfca990a4e2a725e0c39f07420e749c18d6117823654160885726024dfc3268da11a7e2f8c5ae8db3105e05841a29394978335849c183a1073a2f046d982d317c62d745f08d9927030d1c5034be187420e741ab4bc19ac20e841ce938107424e0c1d18bc1073e2f846b093931a2e36bc6c88035237e09dc13a879d0f321d948d6939908aa130c6d45399873e0e7430180b50daa4e5e0d88392a72b0d546cc53939ac24e462c68daea71f04748ca879b04614e3631f866ca717163c31f93898cda4e1e43993858f3e08c2962c0d725894e0e9c183a1073a281c1ab8d9906620cd45af5383a6fe36541d0839d1ac24e0616583571b314dfe1cf83a105824c043268d3f1b660b746b0537d87420e8c9bdc0530499135e27984d6a6f30e5c35c883c945b4de4247847d14594de6519847f18f54dde246847b14894dd625984e8a577195495d537397d2121c4fd53718d060a941958302a6df1ae4371536d806e08a29b5c0ab03f206f29b4c6730cea18829b3d17f0ad54d960aa8188a6c700c4131858f05b24d860398583045d4d7e0d686d10a394d7606180c5005106760cf819d26b701fc03c8028a4cb49941d45359832a1ae41b453578d260c820a5c68b02960c1a9aac5310379135e0a0868109ad4d4e2938ca8a6a313e42778cc2a69f45c401482b506394c96992848b08fa31f29a6c48b08f62d029a5c47d16594d2619b813f0d060c1a99fd33f22121a848a8533f8d3a1a94886533ba6764cfa9a3c2b524b14d162df8bbea6874d0c9a284ed1916149c6495345965214c4643534389ea13ac65f852719854cee27b933a94d7149c5355341840605d299fd33d190a13e4563533d89da13bc566533b89ea13ac57353398d021aa299bc4f922c1040e083810303e54cd62768a62a6672dfc5de92ab16052d3e296852f0a4a2d3a998c4a509c14cbe997852d0a62297a997cadb0a5e29aa996c2010e4a0cec1d4532b890e11d452552cd81a2186c966419b8d6e1cbc0cd8509105a20943f587dd110a454c8d582cf0dc14ca6579852715d5493610592f924994c9e2a1929da53a4c1c0145325991e11ec65d5323a646295c23f8cbaa647123c23e8a4aa643189c0698470a4df0334937531f8fae1f8a931c20924c52fe635f8bf8a63b4c74525847b14694c76246847f18f94c6e23a8487090628b298cd31914ae12145205319890e123c6565317864a284a2efc5df0ada17823e8c14b0d1607543e88304a62b04940978028a62712942725311822a07dc0dd530f8d6e1b8a974d2e903754c36298852d1675469e16291a70cae1472985c15706314c262a19307833a049c0e4530582820752981c2a523554c0607e82bea5ff057c27352fd82aa139a97dc7d310894be62a181e124e14bde16791aaa5eb007c09b52f388524bba973d2e702e94bc60d381f2a5df1bfc38192ed8a3e078c8c552eb981e06f2974c7870fb54b9e3bf8750a5cb05548ae52e3872e1f543a7836902720a8c18e52e183c6147a96fc4a523414b763a287aea5b718ec3c752d9807247cc01452d7a3e6021a96ac5af07f94b4e3c281bca5a345ac20f52cf82a6062a966c3eb08e14b2e1d592c9837a4b1e3c387e8a58b18ac15047c38d7e470a09dc13d02760abc3e18740a58706740cf8028a583180c95fc76710b94af6346871aa577194438d52b98c2a0a1a95bc5cd256b212c3cb52b3894a147438484e4a5631cdc3ca8230a55f06540de52ad8e220a3a955c1950d720daa8c0c54b23014aa639292a787564a9637192a390be1f8a950c12b031949e60d19278a53f12948fd529d8266072294dc84b10a94a661518368a52f07a40c3529587521e040ba5293a2e20c7a948c68b0296) (q (ReplayFast.packedGroup 6 0x15dc10c82c506be47dc730449d8c7a13fc251881b0f62120212ac1650b1e086431e83c5079a00ec01e802b003200541dd80f501da398c12a87950462457c16c8e651cde109c2bb859728521eac3c985e71cc1109e2ee8e6d04b6508c72f43d58b52508a12ac017007a00ec02680ed01ea398c00781650b1e086431e83c9078a006400a83bb0926461c8c4881104aa0b647328e6f285215dc328849d087e39a42f2844d283e109c3c7845b092e0fec73384e107aa31b224ec63d078a00ec01e801509fe127426683fd1cce133c73542558c7a163c015803d007603b4118879b108e19b412a83dd1cc9095600c803d007603b407a8e63230e0954240d4291cdd095601d803d0c7a163c01582310f36211c33683c5079a15dc12a8e6a87bb1a8473542558d3a1782026c04d02c908fe04c844b27ed03ce1e2803b002a12846848e7e817f11342c584810fd901362bd85e30c7a0f141e6803b007a00ac00c801507761f0c12a82a301e639747428e7501da162c10e80971da2481c13c835f058a0b9c73c80bf009a1e3a05fc03b007a3974015876d023a05ac73f404d8776204439b84a30942052405f823f07ba46ac3eb804c81e709541518015003200ac01e803b079a0f143e185e30c7a0eec10c858f0e9208c407680f30f2a1e6c66a8e6f1cc2461c3c7884723ce481c337866d0c261ae438f867f1087210c3eb836884ab00ec01e82550e9203d40768e628e93163c00a8019005600f401d83cd078a1f0c31e82310f36211c336866f0e3e08642f183bb0f2a1e3c40885750946128426686b707fa50843a48e99099e3a6a3a4c6870432025c8f387370736184c0a480bf047e0f743a486fca8433a84764809707ba1cda12ac015003200ac01e803b079a0f143e185750bc618f41dd8e5d1d0a39d473b80ed0b16087404b8ed104f209fc73f8d090942206c8bf87c7002615ac157823f05fa09547394d09899a133c6844ed18aea178c1dd87af0f5620643a28793094213341ee8d088f830ac43e093a28f871f0c6f3cde705a60b5472e4de79cc60b7473b47c3859215ec2ba863d07760b14161835f0f8639747428e7501da0b6c10e8097274639e43d7830910321d1473984a100961334684c3fd1cf51f0e2ba85e304320b742c782d91cde398473293a306121eac72f87930b3617862ee8e6c82cb0f241e283cd007600f40158019002e00547388e87288e3b4477481650f2a46fca1082c905a23b9c75985e10f8615d42ee47c3887a10fc30d85dd0aee169416286371bcd059601d803d1ce203b47438ee9288e3b441e48019002e461c408816505920b4475987c3087e13fc251863b28851f0e2bd944282cb20448c3803b005600f473880ed1d0e3ba4a2382191a120eeca2091f1036a06cc0db8edd02ca3a8c04b93a323ce1cdc05f81d50ed61f6c416944b0f86128aa23c03b288e3ba2a25c6430c8a0da2a23c03b007a39c474383c5079a00ac00c80150b1a511ca24c44d0901511e04c844d0b1a03b42f282190776508477385e10c5617fc42987370bba16a42d38e9500963b2a240c0990bca1202a21c2c506be510aa22c5a707f5510e9d18ea2a88346648df543f87f239eaa1ec3fb1cf550ee3858518a87320643e254378e2218e2a1ad19d285950862c4823122be0b4416b825b1d663b0474a8309284215dc12954338cd617e42e354318b0a4fc4a17d2b522bd50b622986310bfd50ae04c844d01614f462f2863127a1507e04c85e5283d50a617382c506be4e8c730542786be4e8c73a542589464ecc41554238612094a9fdc41327f5508616482d705860c24760541f889a10928f8d1f1237d507600e843ca2ef02642f2844d22ee1092a0dc23d04615066157823da3ba1e5211dc21b047608f48f252cb83f64b2aa0bc0f50c8a128aa0ac16900e5504e3f5887ea8230e841ce835490b3211c42c540f85621f1c3c5540d8e561aa4a05c87f0fd60ea204dc72b0751011e10d809b008e004aa04c5010945501e39b876ca80b15dc2b885dca8070e7c1d0864d05d60b02a00c4d907a211c29ffc29f0bb54ff634f866ca7f718c42e553f98bce1e829fbc501084d4fd68dc85fea7e3166431893f0a7e70e8c1ce82a0a7e310142e553ef80e2485c2e547a9812e1ea29f6c7650e9937162f38dc4a7d716642e55185a30a216a9f4c5850b32101431885cb253617fa8c2c76527a5345e8c2842497832f0468b937d0e321c1c9f3c3a3073a473c9f2c63905414f8e1d1839d239e0a829f0c0ed02394f7e07580ed1ad24eec6bc52138fee1de28fbc5ed242647da9eec62b0b954f6e0228072a7b315ec33c53d784564ad42e453d585820afc2bb801f04a94f4e04b80b0a7a311142ff53cfa56a172a9e6c5e70f1d4f2e9e2933715a5345e68b8bc0a79300541e753c78bda10929e2c4cd09da45829e1c0eb05aa36a49e0d245110d36a62c382d51b514efe1f293bd89424ece8bf87f4a56f162495b8772a73b149457553918b1e0b4c1174a5194a213bc4da48958b0e1a7444a5273818207526d9c07300821e5c8af4daf81d60b449ce4da98c7e4eda6c8c58f1c7d358640c879c9a7f1c3c0f284bd0986147268bc3a1074648425e0cdaf1a2e4ecc6b092731b52364469f8bc1059246fc3cc91ad0f420be46d952739b22131469f44818f2a1e743cc91890eca46b424084249b4b) (ReplayFast.packedGroup 6 0x35c0434d039c52340c698800702c207c42a581df01c6036c1e647ff877a28e23e1c73d0ffe507a260c0070a96152471484f909de32fa224c05523c1049e3bb8118800f001c70d8dc71c8238f42608e0f0f861c3438285491c52049c2628e350dde140436e84ed1991049e0038e1b024e1f0c0f681df1c52062426787631c01001e71e8dc71c82162c2608e0f0bca0ee409387c303da152c0ef854923b212fc6ee8d59043e18fc07582d5096e38d40c4844911061d8c43588711c0246243c7877507ae001c08e47638a9615343b14df1961a14a46004dc7824e1f0c0f6854b03be153425e84c91c3638a40c484cf1c021d8e02a841907f113062608e1b1b0e1d8c25f8d589b0f152c2a4854d087610e401188e38af612d23b1c4431a6200cc6e380970a9615242608e1b23b2377407584571c6a06dc05a8763232a0462260cd311b0e238c6ac8e3d098211542628e348983049c4718d590256238c6ac8e3d0b1a371c2f384c10eba1d9c3b2918710ba1e749d18603237e0d7c6f844c1806a4f4c26080db1a0513063e184c11c5137c616486d507260eb46f882d9059639046ee80fd1cd719341624e698c7202fa471c10d024e1f0c0f681df1c520624260c4cf1c02106454e41279c52238c09387c30a96153426284c3096e115c1de8d591c82130470d8d311c7a383c73483bb092e133c01980990bca162c700924307ee0fe46d68597007e086c8f24e698a96152424a863f1c3647646ee48e38e2e1c1431c88e31cc711d423e8ad691c7153446fcad1090a2b7a260c5490f86398c71441279c6a1524260804d03be079c0e484c91c6a390409386dd1c79049e7358d591c6a1524260804d1a6239f47348e4103621f0c2a68aed11be238c5718525024e361c16980351bba399c70d84970a02383c74c82c50aee15ec2208093003a47846e38e01274a0f644b64e999c6a13042a4837d009939f67358d591c6a15242608135009939ae0ef8e350a92130402681e7021a0722734c54926fd399e2a5854923b12a762a585490a9a0fdc1fc8575003a1102260c4c1153a0e241ae4e6389da2baa54eca9d09812aee075863f0b1e00dc08e8aa7a48a19ba54ec70d0e0a0bd43774a998a922bac294838f14d11306260870d0e0a1bbc2608e411c6a15245539329153a149c3328a98953b37c454e834115092a9e71a8a9b8a9201340ef81e7026a0722260ce350a92130454d8aa70cee013602685290a622bb2553c4c1153637c471a81ed0e2615241c782ef07060c747318aa715760cc45754e638a92149c5608aab06624ca254dc7c3153613b471444c18f86361c6f881ed0a961c4c2a682d7059635646ee91631c52130418f92431c36133c7004d0981824ae267bc54b0a92327c2938ca499ab0c7c1604a6b8a9615242938531168d1f0e3e187170e0a18e2532c54d0a964ddc5178a5188fe31da527c4c503111f0e3e1888f911e152c2a68cb514a211fc5274a518a9a152c65a81f103be11ec0718085190525b63b0873c911f07c42a581df0a9a11f4247848b18ee291404280e2902b1cb48a947c38a961c5c38287c30c722b923e1c54b0a9a11f456e479384121cbc35b852710721d2695186e08cff13d4714841319f5194607f84b48bc30c241aa456b85360d72251c2fd055d127616e822e8903348c9218d1888d301541fc43db8e4a1adc953416585aa46aa079c05f250502fe9a6934b164d01365358a648093075c940402b8076012473f8049007600f472e8165009a120416d8e791bce0b240768cdb19ba18f41e48019002e124c265802b1cfa10f421f84ff0a1e14e428685370946206c3d880bf284e3a1205fc2bf07260c3418583af076207cc234871a805700ec01e8e5d01da18f41e2802b002a0eec04c80bf103620548bf87ff1d0a162c2f2941f01e6087473a40f388b6004c1ed856a817f00ec01e8e5d0902379c16480ed0c7a00641dd84a1017e03cc2678e730aee165c73d821b058a169c1af8e831cea161c8fb4481807600f472e80ed0c7a0f241e28017002a3a1424088190e8e128c25084ff099a10fc73e8e7f283e133c22d943e890300ec742858b007a3974076863d07920f140158017002a0eec438866d1cfe095474184811cfa127425080f3099e169c73d449d889a179404c881b102a45fc3bb87ff023a507c27d845b12da1d043bc83db8b2e0f6ca1e448181da18f421f84ff0946206c3bb84f902390f3627c8a5084ab161c9db40bf807600f472e80ed094203cc26785b31cf50126026816504aa0f3402482dd0b1e18f41e4803b0056005c8df87950f3a1e6c4088847094619b427f8427087e086405f8ecc809300ac12a81650b1e0f3416e82190c7a00ec1dd87ed105e1e543ce879b10221dd442384a309424694337866d028206d40d981b70e3e1adc21386810dc6222c447881f0fbe136428480990e8a012467b81d4884f1dd440c811d09e612821eec04b04850f3612a81650b1e18f41e2803b007a00ac00a83cd1bce08c43ca879b1022211c250866d099a39ac267869d1cce4e5473643cd82ca163c31e803b007a00ac1e68e6505b208c43cd884707ba19b21e6c017007a00ec026825502ca163c31e83c9078a0f340158019002a109c8af8795230e204425084cd1cd6133c73383fd0aee1202213c4270b1e18f41dd8577093a10fc73482e70b2e)))) (q (q (ReplayFast.packedGroup 6 0x1a942a58ae709d62b342a48aeb0ab215841de93c50a4a380426184811c5200cc9d593b6a77f152c2a68da3248637e29cfc54b0a9a0fdc8f08401007e01ca9cac54b0a9a33b49218cdea6ff16642cd939f1c81366e2a5854d1bc6490c6cd44818a9615342405377808636ca9b0c25b04ce337a768c54b0a9a3b429a6c54b0a9a11a29a5c75b0ff14cf60219360952f13b427c8a96a6531324688c4231a2148ce6a691d91a89458e10e85852799458619d8e0f82e2331e3c083a896a7331c5a94d0781ea1914a074423884634f46838423000e359c2628d83097e35ec6bf8e0f0992363a707c5850d3a18f49fc88591b3137ce2fa85c69b7b166c2cc8e409b331b743354d318bce4fa2683c4231b15338e31e866c8847108c0038ce31a6235746a18d07097e387a6a1c54b0a9a166c2cc91609a0f350c01a8dbd1a0e458c13391a90f3a1d646cc4dbd8a92153410c85891c1e36f42f184390886350c01a8df322be1e743cb876510964f4c2e580d70c560ef45164df384ca096c6f9934b1b61383e04b80350b1215242a6875d0f2a457c6ac91a904ca096c1648d071be636c401c81832466035c9e980ad088606c421d8dc9804604da6dec3bb230e1e3c90386450c7a0d7c6ef82f11c89350e2008a9d1c0610247164d3199c6001c6a18d311a9a0eec70785e7006a162410c942d286a214c42e863b0c8a18f48c3879f1a8a357c9d1915f05de0d7c132825b0582351c1848d409a63350c67185e7012e108c01a80070b121c5c3828d87088650b431c885310b621748c387650f3e09e49e9915f04fe035c1328d310541350e67184231b7a15242a684390aea10ec011801d002e001c22985e70b1237246a187989b93179c01a858922be46fc8d4826504b60b24a16809710a6216c8c3876504f24e9413f81b104a204dc66f81831b3536f62218ce30bce00d400385891b7a4e943b3885d285936f62118ce308ae110c2f38097006a001c2c487170e0a152431c8631285a214c42d885d230e1d943cf827927a6457c13f80d704ca0a841c483ad1bda14c4663c529198d36e61d682a09a8746b4a164ce38846350c6e48007267a162410c85490a9a338c6c3843b087236f400e85e30aea47846dd85990776372400387170e0a152c2a486390c6250d46508495194d338e01a8dc9000e4cf42628dc32652162431885310ab621743cf915f2352099412d8ce31b72364c9a5c3bd1c794cf622a84c51b854ca601a85890a92153499e80350b12457c8df8265059236e41d69328a67b1e743cc8765235a02d404984410bc650b2994c0352352338c0c1835ca54f060c09b5283a79e457a940c0fd026d491607a82b0a483117426051f7a7a2462622e88532312507a8dec7631ae546de95f874ca35316248d451a58b12457a8b1c54b0a9a011402191619c06490c6d8467f8306021a211c67f098a108a768c59b0b3220066b192431ae5126e104872f075246f492044238cfe352c24d80071002130c6af8d510d3a12dc21184cf1a9932e627685c6900310246a8449b9a9619fc0038d49100235742a6854b248635043b18cd90086098401684b71a9a086c04c83b91c1e16142f2849b10924fea24dc73709361e3a400cd49000e07b42a581df0a9235443b181890986357c34e8cbf09de2baa33fc1df03ce200433f8d551a96072465c4e0f8a9615342cd85991a82490c6a44cb98896357c0038d510d3a321465c8b2f077a463a65cc415081233643b18d48965f14a45974c858a96152465f8ca909d60ef4645467f9c1e39f433f844b097e001c65c84bf0a963b442809163190a0ef48b0812b231f14a459d5163882a102467a87631bf13b462a58549195232fc1de84eb190932e622585490a9a38542808ca919720ef423d8c8a8cff383c4008e7d089612fc0038ed10d3a3854280867f0a92153464b845d1bf607c40ef85490ec633ec07180db147919fe28081f103be15242a683bd0cfe31e422e8dfb0ec633ec07180db146119fe003867f0ec610146fd4ed19c623884280854b0a9213b427a8c81077a327a74cce990d3e1a746f54e999c621a946fa4df799e21d8c6fb4c858a9615246458c85267a14a40958b2e9cfb153c70543d9892e0f6439b4e418a9615346d392431bf538f601c81831c6b014c0464e298a9615346da92431c0d19462a585490ca1386e07e82c49c1f20040038e0d1c72383c0038e390b0e12fc70b8e250d3a386c20a840919fe1d8c6fe4e1b9c02152c2a68423099e37f492187631b5633fc02182610b9a213c3ac84ef00e5108e2a585490a9a32fc6428cb7077a108c6514e0f9c020004002802d19fe12fc3b18e171c4a37f431e84cf08124efa700c54b0a9a166c2cc8ddd9b56490c6fe4801899235546a588011ab935662c491b69a630eb46a34801900212f46a648018bca140411f8801231245fc42994171a8a165432680070b0a463c36a82ef0cf10bc632680fd05e20b12681c54b08fa320a003c0071c52130c70044c1809616841f14007800e34c42298e3c800f39046988d031c5213046ac8e0f000e377422b8e018a9e38d26eec1610a964cda6acc7631c02001c6ac8e35096e386c267845d0a9615346e3c4f9196d356604c87631c020edc01d800702c2152c2a485011c36476425f8ddd1ab2087c16a80eb006606dc08f876d0ee21cdc3b0803f015e) (ReplayFast.packedGroup 6 0x291aa31c2d705b63a1aa30c06b06664d02a2fc5c50b7e246aa2ec05d07f1516e0f081d9039151662f78440a8af1234245847b1491515602c81f2a8a7120c246847b14715146246848b090628faa27c487091e31c2a26c0c10c2a118a437c3a723a221baa23c20d018a07caa21c4072069090e2cd82429f473e8c16982d11f893e8e7d182dd21855106a2090df05ba3eaaa20c2d305a23f92a1fcbc104b6095c6f7543d83ce0794a1ad2bb058950a62a680c903e5509e1008170a84314a42ab541b91b21602a04c1fb040a08044cf53c5a78a13e4569524789da491a9fbc4ef13294f3615282e2a76f187c2c053ab8e061c2c377539f841e21ec978935aa73b065439481fd0a52155c41a8831106621e43ea87850d5e46ac16a81baa5e315249785383841a06429b3c19726cd4dfe0fe81baa6cf07f40de534b83f64aba923c72926713466222845d19312d1e25b8e24958f18fc157444b8a922cac2988c8c87b30b7416a8d6a847f12041db81df03ce15242a685b7097a08fc6958e15084600cc08684c3039238940db8ac7168e112c705843b1b82024c716821d08aa02d459b8b3307b21d72225c50108962cda563c5b7084638940db85b71a3108fe25e854f047e130c70b423f899216dc24084cf1a2203b426185b71a221204204854f248e1d1c6968ac700a600ec6c1823f269605841de808ca69700cc8f88e36958f07b42a581df031233fc0b483bd158d491e26192470a96153464a87170e0a11f431c8ca0a48f482c6965221a69601ba905c4531c6d327e5a3854b0a9214bc2948c9e968f152c2a48b350a4a2d1a8fbc52919012b6e2938adaa35303b4a04519990221282768c4cf272539a617582c29c8303b40758dd09c030d440c54ded8a96152432584b49b7b11fc0374db18c9a19e26cfc037233208ba6ccc2d119cd207640e88769b2f0b5c1174d9385ea460a3a3c7471b4d346638b87050a9a0ef47344cb388fa31da3a3c481076e11242db8d93043a34642118cb31b6216142f384c3096e36d46d180ed099e18f49b384a086ab03ac31f92471b5108fe16482dd05ae0b4411f8db51bea378414bc30904fb0eb41ab423f847e0b4416b82c90b2a09f46e5864d0cf21bb42a78dec84fb0b4416484c30e8e130c13e803b1966014c1848087049a0a5c1aa4cb38a9e36aa3a3c54f1bb109f626184bd0902102413e83091b46133c6d88dab021a152c0ef81e7039234640db845516520ef459a427d8c9a130c01d80370a92153416182c10046007c1af827d087611041de85750116508c06b8dab1b2634646d881b7241509f626184bd0902152c2a4854d04fa368c6d58d9f099e140422e8cb284fb1934161801f097a093414a8d97099e223a11fc2d105ae0b242a4854d1bd6369c6ea80531cce19341849423049a385416182c10aea09fc011835f0882370470585ed013e09f43d787470986389411f8d2a9b2f16246938e0923ee387a240c481100117861d685e09003152c2a68800890316dc9e684811c81350e01891a895370c241ab4753a32e4fa2240c481272a05a4133810d03be07b40c48752953300c4428879f23511d4e2a5856594fa13b4541448189021d8c6ce8d730b12014c2db84231c0636ec04b85e7285a214c42e91870f3e09e46ac827f05a20b5c1268a9b0612366a2b1c0ed2705128e23d8bac889316dc2cb859b0b32128c2b1939508921d4c6888ed11532159454d4a998b6e165c2cd85990ac64e5422487531a2250846cd8a991b2d1d4e2cd85990ac64e5425185971b3a3b4416882d71536506c6cd45638ac6099c768456585a6365a2b1c59b0b32158c54d84a30b6e3b4416882d31b2e34422b1cdbd082a018c2cc859b03da077c2a485631b36063c0b68a990d4a2b3471483bd15b2130c9ce8e008ac736f403185990b3607b40ef8d43021a05a40c485631c521a7454145638c9a166c2cc8e67277e350c0768dbd02d200bc25182c90ac615942cb854b0a9a366492191e1273e00fc3a984810e6e025c6c94d999b3a0c24161801f2845350e2cc859b0b6e34446a18d97899238a26a1c5b71da200c46a18d111b7a15642b0869d22be1e6c4238d99276d2a6e2a5854d1b2d2a6625182d91da1128e2cc859b094639023e2c267045d128e25185990b361f14714869d26fe16dc54d8d110262131454c4a9b894616642cd87c51c521a749bf93ab0b2e04349fb9221096e2a667008a99153548860f681df03120d3c3b192211b394fde25185990b361f14714869d0ab2158433688710eea4efc76880ed27d1128e9d585990b36165c9fb816909464e54a10c7631b3a506e0299422a7ef166c2cc85b72799128e2cc859b0f8a38a434e85590ac219b443591dd0b2e05a49ca87631b3a373491080eb09451f162cc859b0f8a12f49df47c5a75616642cd85590ac2165c2db87c51da24ca4076803702d24e543b18d9d24420bf41848dcd28360aba3e2c7c527ee3b42a0bc0410edd4fde2cd8599272a10542ac85b70062099c117879d0eea1d64039800b27ed1f169d585990b3615842cb85b70ec63674910805328460bf46e68ed101ea0abc3e2877527ef4ca49f4c03702394eae2cd85990b6e4eac9e6c42309014ede2628e00a757166c2cc854b0a9215349d580ed01d64efc8ec8d979b9a490c6cb53ab83da077c086818b0b32166c7208d9b02d6)) (q (ReplayFast.packedGroup 6 0x65c294937e988752646218c48a933122ca4c49758a5225d2ab0c47d18d5557e273933aaabb1a0c181555b983e11f460d4c4388fa310aaaccc5509063122aabc8650c6555563968632aaa707640f480e2aaa313e45614c0f8d720654607554f8d6e065c2958506981f303c371554d840207ec534551daa3a32eaa61c5ab29851f760f081e9014a45ba3e9c3970d060cac15288450fa61f740e7c305039e0da2aa5c5370ddd55260d19270aa8f13b4a494a01940211ec4fe554588fe310aaa1d4130d555506a09948a8faf1f5c9ac553f8096091254fc71f09f22a7a707c4f31c1d54f62fc936eaa7748c42c055398eee2142a9bd413267152b610081f7137d2c762938b1ca62f28942428a1e93f327e4a568a2693f34c5c19e833113f14c5e98b8a06aa6b4c6ca298a2aa99b0de4a6655338d060cc4a495531891e121c62a552f88f629323a0c7110e824edaa96ce7f080e40c25eec4ef17b90f360b083cca48b18fc9224c058e161c0c602552b9ef600d477c54db806a536aa80c48b2a0154a67ee905105a2435aa93c72d075154962948c5295e3531c57854afa95e13e42768ae4aa4716ac1ff55219f020b5480d551f8c9a0b0a7d6c2d31f595476242847d1935524e39594908e7f00c439f51178e56524a657ccaf0a622ce2761d1170826101476151179db2101c88b4a5b841207f41018a5aaa372fec2938bf4a97352e482555198a8e12dc2905517a5fe4cea662c5291989318e2d583f68c5315b43144b23964614a46315515a22a44fc2068ed69c1f05047075513867a30825e7c4f509da2f3a5a4c4eb1691544627a84ed1889316e62d847d090a313a314c56f0c51543e33a93aaaa1b07eca7c92c70371542e1ba8392a5f717bc21e49dda5f6277423a89daaa1311ec4ee5507820a0db415f453b8a764eaa5d9c4eb17653306a838cc109d6323aa83c4f509da320a354c4f50d5153960af94e5064125961118965293a255aa82c71f09f214b42ab5355869213e4297849a980314b42938c00a39b14c48e69354aa0720843f4550188fa2b12a7fc5b70d59539e29c94e6a9fb168c2ed54fb80420feaa7cc1fb075153861a794e0a9ef15dc2bd8628a9eb0cec5035273832a49ca0adc31d0636056c12854b18e161c0ca7a4751a9621d42a7ac5410ddd53ce25384e48d531c7c0fe86a8a9e312f42704d07843e341aa77c4ab08521462a76c22104460c6a354c5310cca1aa42ab54eb8b461762974d359032a4ba23a0c3e70e814ede31193b6a9d30cec70754e789565192300c601284d383e10081151c1d539611186570b01538e8d0835aa9c30adc92c54df85aa4052a6ec05d0641536e2c6915ea9b345cc27346af894e47ea355c6af0de61aaa3a0c4a709c105360a68740a9af07f44df46a9906a20cc43c885f0d521bd49065461827e51828d8d1b12681303e60781baa9ab050494a54d383ee18124b6c96d0169534623a89ee97af11fc2438bd6a8e70acc3be544182be0c8297dc48728e547368e68556a023510480892fb20b1533e2778bb2a92f0734a4b54cd858e0bea97dc2d505ba4062345c3990d164bec0a554cb9d060b4c75754c9841a50a2a63c531093552ee09f8304997732ec23a8cac89b31a0426c5011a8823dfa7d1cfa320211deea5d877aa98b13dc27c8c4aa9870f9c31454c18e4a4a52663c201022a331c0b94ecf9dca3b3c2268e56a97f00c46a1840d008a1ceaa5ec15f063d4ec69d8879887bb16841ee54bb8f9a0c1aa5ccfd705a2434aa47c105291d52de0fd8838904f209c3f154b58a8649c2a59c03529664f4a059c035016652ce9d0915ea61f065c975930e9bcf11d45d241cd9bce39c41688eb282ef00dc8af417382ee07340b954b18f9e0c12a57caef09de3302a56ca0b065627ea5b8cb8d06622dc2a55c9e108fa2772a54c34b1579529e02d8252a94b2a045c6832f16e14a561009294a9470b547b75475a8ea412a808d0391eea0b5480854a195022eec2798bb0a93f14ec3774c5b98aa11d462d549d835a0dd2a4dc05f04a1526623d8c5aa92f379c7434a49949211d451f549588fe316aa49c20129230ea4a0986aca91f0db4162548d89ee13e4647548b8e3e19943545489802e0074046548780a6014419051778cca45da3fbc2d51fd51e963d287f70ea952162799284a90703f4161548181f204daa3fc195233d51f634f9148a88b040c25a40b78d061ab2059c0b7000602ca20dc41b00aa5112a3dc05507f50ac631f80eb056151e60758ac69a0f0eec68351f1806a47c2a37c68d28dd4ff62c393fca8c313dca30486f840a21baa3bc03528614fee2c293faa85b1614a164daf806e36ba9aac1fd26a9224e9be889291130b54444544f891a513aa1ec105287950860fe9420a6cf14a49b347c58b121f129f8c03522bd365e01b8d9686ab0b541aa42f785ee2f829e8c58527e14dd62c293d0a4e70e6c93952618a82498292ec1ff24b947061cd91c0a4fb1a349ba527983f649f26d6c53d24f11fb610c87ec8a7f152429f49418e8e36b249ec94108f624f2a3ac40f080a40c2a39c47f174151c604b85e704f151be2bf917300520fbc273546d885a033423652ff8d2a4bfaa35c5a30b4a1c6a9dac593276951a629c9468860b1a0c1825469894a5192523ca471462519e23f8c78945b515c516546583461472523c48d08f6) (q (ReplayFast.packedGroup 6 0xdc2c287cd0fb24d641b483670332179c3e9862d09f204643b891ad0a5a17fa3e6c6650d721c7c152832b039e221436f86e10d0621dc35385850f924f34a4582e1006e1f3c18194bb060a096c2cd81430fa618b429884f5023254e42e541cf8f9a1f540e746f78dbe1bdc31946258746189438d56459c9a396c1698e48ac87169c1fb5637835658da975d2eb0dc14a8e37092a3013558b6b168470ac831b242c084330a3d58fe44887eb075558f62c88638ac77504c353563990a646bab04c7030e025822b1bc1a7005158d6b088580a9fb186ca7e563389c613840f4871108e14a9695283a8ac630fa43118470ac5f11ac23687112c5b07a427452e188d611b438592e0ac5751248df46c98d921b342c056298c36462ab13c0c908e158962d2868d0b01588e149940eac430344014480d901a1fca9fec2db27f9202e40587fcac3f186caf8561d80aa1064046561b80761064af65619a2e6138ab0bc79522bd208e41187f4ac2b09946cb553b877e54ea04ed187013a09ec0cc8736a42b1914157475180f24852073c0e901ce03ac3a84c6baa6a4c6c23f8c6aac27017c2d983faac231a4427355378aea15bc2ee5389a5760b029b6c58f2711194e57c806514b9193e329864f0e350446346871b0ca613a2036c06d02224db2a77c1f703f226b2a1ccac3145601945c954258c92191c38d522f840a1caca9b83a89bd71b24a774de98c7e03d456394390941190e060922e8c5f37ac6f481f28a071cbc10483a90fca21e434086ad0282583c2df83490d021cbc104839508fa18bc24d83a90fca1f843bf881f107a509c26c84d70c86140c07680452849583e1a48780ac1b1e143f183a6ac171a0427986acac130f9c8ae960783d211c28c9d42b2326507ab02c7e524ad1e069a0878124ad13660a084f309b1502e394833d2816491a239c43508e5580e1f39320ac030d2492b55ff9dd60b5478154a3a9463ffa26ed0b322020b4c811407789ba01741fe407580ee000403a4cc78676331aafec5af0e3557eea3585d6abf347e40e455f78b7e2d9aafac221051d4ab6956832080b301641fc55f3840a0eaa8dcd3a127491ef68dc91ae85130e6c30a87bd0511465e0a98186822f465c08b5543840a550a943c205250e0372a7dc57929f557c6045804f00aa11c2af7c3fd00b2462aaf6c0550115561e1a39586abd717c421c55e98ba6175436055e586ba1df2090c15306b9046e11f8006800b0484002811aa9e7451c206911aa95b07fca5654e78d1a53caa5dc33729751f1601887c4a9c31a3ca7054bd8d92539a357c68d0d5d526e34a94bca81f16cca4d527d82b249f2609c21f281d109e0768426827704fc09d4b6d96da57946098c56abcb0cb41a38c2898270cd460955bfab7e5606af28335068e30425d9cbb32b01579e87e902304b641caaf2cc21065a312aaf1c5c10b8a578664485291659577eaef826504be3fd2aefd04b04ae421aaeac453088a3ce2acfd59f2bbe575462b55df868e0d2c55a55dd8e52155a114c03504b608a2aedc25f04ca3fdaaecd07b04b640aa8c7d18f1951575e83a910304b64092aeac34515b1574e00c801f01194fdeae893f711b9574627c84ed2835168e2d185930bb5573e13895cd8f4e1f92ae5c5ef08715396a7291a0ab93122c241847b1931571e00d80210119571623e8978ab870f9c97f55c1a95e12149e555b58a52311aad6c0532b2955e60f0851ca9a7144c0d740af8b82534a007c1b7023e003c0575091a29a415412d90909bcf379c24295b4aaef55dcabc55a5ab5a56941338259211916b62d6824e90d321a4a9355bf97062e741988b6aa99f2e0c5ce834914ed15962b284f9299d56f672b825f1c9556ee098818c96db2e9c5c2833116d93a4e74990292b763a12749d5bd2b76095c74955bd9d7e096483c55bb84c609747fd55b99db23a3412d8e7eab6f03ac8f84e9ba3ce3a6a6f3cde7175956d623e8ba0ab67114c2228f4ca40347a49009470ab3b5674849905704b23b92aced59d1d0a096c749559d84ce5672aaaceb9082643f2434c8692aa956c60358174ab5f54045655561aac231c29e3c09f278d56b67478e8104b63b7aad5cf0f04b23c7a8f2c04b23c956a6725825b1cad569e78782611e01569682882611fed568e5d184ef14f1568646384ef122d567e53c8ba706922e12acecffb04c2415a3d6c8470f59160e018806f0b0608c2acdc58922a13a46acc8e8b1d0639cc12f8e789d173a2c13282571d213a2e7458ebcab335664134825d04c63fe2accd5971fda0984813559784ce096483b55958b5a0942ac9c5ad051a0942745c25b1d15564612d92b69d5318f431f8ea8a0c751e4831473b84b21ceaac7c63f0cdd563674f825b1d11562e31e866eab1304c40c455878b82550aac2ceb9204609648394b7196e22eeaac1c4830916262aac0cb9d09da2e5a5d9c4f5176555fe1ad82e7288155f65cd957b88fa2e5263dc47518f55546aa88c72aaf32e7427c8a76aaef13d427b8a82aaeb2e4c2428b9aaae717142e18cacaae355c413082671fd155c6804825920c11cee021873aaadf3dec0b390228e7700c439d822e88cb11948e44229812e08a2ab6c58d045d4b062f38097258202c2aacd559090a122c620556b832a4b2aab4cf43088e43c2ab3c58d2965550e3959543075155963409492aac7) (ReplayFast.packedGroup 6 0x592e018858d27ea457a8e6c723239954fe2d0953eab570c4412955a7ab4e099cad55649a0aa405c1679024ac8f02ac957562b82aa138aaf5c61b08d556ce735889f020a024299cc19503fa1ca42769421106a20c441988790faa1e148d581bb059a0b5499c558b9fbe436416a914eaa7b13dca63553986960d1c560553589ea2e4aa72d4c715f1534657d94c7175152fe2d786951b2952ee0d480a4a9532de40cc8b9ea94f028c220534189f204fc19b9340a917531c4dc547d86862d7aa20c69529c93ea67ed8f7b05a63ea232cc6ff0cb150f6294849aa86711bc3e953d98ade4f629edc47f17594f4605085f2886f033421b53a9890e28129cdd04b0d3e413a9b6d47d2289032e1d180cb014607ca285c50b0a8d4c3e17992a6a58b026405852bd8d5e160293ac4ed18a112ce1f681590965485e5eb94d0a42b1a7483d44b389ca12cc2c051e5a04e1a7481549d393ae0cc44e951b184fe503a21bc4372315465e276834b028246c426c4e2f8c36548a5f1c33517c538ae0a994a69c4f1a54a204e2387ce589a6f9c211232d36fe0b693da9b43010c6d047d38fa6490a6d0c25d1b41204e00e8017011515a690b85cc8a1b15dc2b885d687cb1434af54011899e16641db869d0c7a15a4008800b07ca1fd43f787f1108e21243c88df30cd515a631e85990b16133c34e84a110262044425886b286515860b480ed077600cc022840b099e36fc2b4856107ca1fe43bb875b00260464053806e9b7f05a40768033008a133c2508dbf1035384e3ba80049ba70b748f84dbf8eee1d6c08c80ab00dd35f605e87e50fd21dfc3b481d502de353e0d980dc9a5314ac9874cf98c360fcc23842f784ce52fa115cd291c5636fc04b8d7d05ee00d4115879d0eca114c05a422b9afa38ac1158bc103d607bc0ee81e507420e74a6d825706ae18ba17bce2b1a5235f42c6870f19f208ac1ce839f03620e4c38386ef1c26388c36a81eb03de07740f283a108aa06dc93a8d4f2602374c16582f70c5d384e2f38dbe99f306c4694822b073a0e7c1c986ed1c5e38ac2c586d51afa00d467c82310f36211c25b958b1c2533e6115839f07424792115c22b1ba607ac0f781dd03ca0e841ce82ed05ce4852115cd7d178207740f281eb03de33e4179862f04ae0bfc17c8e2f0b1e0b24115879523ba2b1c07a84bf1c2533e66948d7d1a9e00dc16483a3073a38ac8df858d0f3a1e643b291ad1b7e025c67c8443235e4b140584cf99afa0b2469491bf0f3246b43ce87650bce33e4a168e2699f34ed48f48cf8a42b18bc0c58866a417477410d863f01d61e3c39b8241158d479616e82d31a9e4c046e951338a964af2731c63d01da4ea20d3c1a7095a146a71cc28b04a138de064955324d1237e73188de9c4b07740f581889c2f1c940cb852b25953836347831f06420adc1ae4dfd84ba09843564ddd8e4254f26ecc34724ad333e2c68cce8f531f2c3d448778d024de443b960a9b8717041384dab81ea48526c1c7112b5a0c7a056c03504624e840564d55868e52a2696caef068a319267fc4472265333e01a962a908756cc7af8447225920a61a28af28fff15d42b785d88fb315e42b985d88fa746848b547c9a5fe503ca4d47a9867a19941714761856a0c6236dc5930b4e105c2ee46018e560504300960a8c5b096c6d746038b1a4fd4a6d459d8b36172a284c39f07420ba415f437382a60e8438d928d06420d3c1b9943c8933179c301407180e2360a24bd2bf27490d9e10e80970e6d08b610d91e4828b0ef499d40f78a96153420b964280e301c467f8d2d006a08b43e493b508b201c467f8d2d006a08b43e493b50886107401d854d083637f41db82190a9210846e18e37012e16342f3859d237e126431591af10a6216c8c3876504f602c405a80d7032a29940458a47007e1afc39b850906ce0a9c0a2849701ee20a224ccdc31c6e179c2c68d2d012e01c467f8035045a1f249da84430b2610742a6841b1bfa0edc10c854b0a92176c51685750aee165c2d480d7088236ac05880232912012c3ae84b5111e1cdc3c784991c2d167604b854d0f3a1e643b291ad016246bc06b862b145908b60388cff1a5a1d8c6fe8e3729b61e5c425822d276a4f44003422d9a5a38dca6d8799235a370c2f3858d088617fc24794b2813b117420184cf18ed01c669687611c72163c0388e0d013a00d48af879d0eca370c8f48e36813b370c04b862d0b1e1f4c01a8219199e152c2a687c904b236ac9218dfd076e036c3ec8443045a02c471b875d0bce4b043d49203240202743c786db0dae46fc15386130b3a210a3ecc5a91b8615242a6843b1c6e0074128827f240101c63b08e390b1e34b42a5854d00e209646d592431bfa10840318d2d03e2077c2a680db0fb2038c223845d0ffd1f660f881df0a9a038c22c953480e302641dc87d3006a08648af87950f3a1cdc3ac876506ce3554211859301b601c40588401088624fa3b0c7610fa7152c2a68043008a37723b0cd2d24161d823e6c4cf27351d866968dc3012e12f470b83bb045a0d9c3e6422d806a086439e876104591f362648d5486cf03b407583668f93001c12d811b1c7218b43e482dd26da1a7471247c9884634b2316c63f0c7a0d9e6ec8e671c2d073e0d3810a83330cac15286830d721c7c33281cf0f9221dc44293cd05c2522c35386e10dbe))))) (q (q (q (ReplayFast.packedGroup 6 0x89415482a704592606242847d130141ce064918a92cb259c2428960926f088c110813f028224147138916926b0d2c4b4493389e605049734931853a0d6a497cb6911a524b6247895086031eec3dc81d506021bf2495c61310dd20fe4ab819511d90a16142883e925314a48e1492785a64e2a492c6b10d6e1ae44b248ad8e4a57cc93c88ac92470a0c41e492185021d3a480c1a30a7249c2403c8af09ab121c4884463900e4de43a784d508c5239e457848f12352326aef95e6917709747fa48b1918e2da448248ab84420eb474848a38afe088c2b9857d044215e47138171069e4fda0b8c2230442389c2bf85730afa15e45b493f68007000c14a817090cb1cc431c47e7831204c41ab41718fce000c0b88865000605c445f847f131d2196247847d11751f9e14980028f6341e488487af84b640a23a2d07304b643f2344c2052a4d198ea2f85c313311826034806b115517ae11085e9ab4e56a472443658442090678b8f0504b2393a0dcc1e9051d05c606986272be9000eb45892702e2239c0fd8003048224ac0dc893706fe1cc41c6892512420654b3083a70fca1fa43f087cb0f9e21e43c387d50a820d942f486ef0d621b141b4893105aa0b4429490548bd35a2c493872f12022484b3082230442196c49a9247125e389c4918357054a1a0c9b8900f04b61a9a1b2d66104460884ab189310d8a5a243774173822a01940b941b9800609040b888e70c565a2c49386d503720de449285310d72065439281fb24f255ac95487e10fc61f5442f836b060f2274b1c94708483000c14f82412d16249c0b888e7116202ac18389370e4a06e41bc956b124906e649b88e72d1606e2183d68b124e05c447381fb06fe0e34492892126965984b06424182e214bc4734171848222c40b88391126e14b4495848d077a24a2120c29f000505c61be892500060e441c58937124205c414f88b082e31ae4b458927040a4cb43f1885f02e1000e00182410722239a120c003071a000c4998241091e5a1c4584241ad16249c49081fb12661cb4b3083a90fc21f543f487870fca1f2c001837f124a065491f82412a1a0da416f83650bd600d404b82790f5e14bc3b2848f27a50906b458927124207ec499872d2cc20ea43f48787247e0a9449182230442389c49785232d16249c0fd89330e5a59841d487e50efe000c49696671192054c913832080075a2c49b91fd11ce000c0dcc921037224c40d6839283735a2c49381fb265a1f8c42f852b0d6e05c69068934800724dcb45892723fa239c0fd969110721f9c43287e10faa1fa43c387e510f20b2449689330e5a228c10b8379124a06549ac92ab2ce20bcc0b888c9069e240449189350b820aac15686830d4e198c12080030c124de2001c7790f161dd43d882790006025c08e81b8848317a42fa863282e35a2c49381fb10721f9443c872d044608840b889231c4e24bc49a965d120105c6b45892703f620e43f087d525564d6435c81950fc6217c3f487870fca1f3c39688a3042e0aac156813f02e2044c29881bd0dc6227404b947111361ebc344874504820c1a0b8d68b124e07ec41c87e90f0e1f943bf923f02e2148c299852b125624c426584a5077a24bc2788928ace35a2c49381fb10721facb385691925a5a2c493822306460bec09888c9069224d28fed1fd2cc20e2c4905661ad165a4449351fd926647f424788b0a3fb59843f1885f0fca1f2c3bf8933126e0e2c1be8925041a24848fe86651269066e293819b279b108422c51fd8d725a2c4938223044247f43c985231262068c93881c9119204349e65661ad16249c40a8932925b24b4b4a96610716239ab30c92d126e196cb4589272cc224c4b4c9696acc35a2c4938933125a24dc32d872d035a249435c85312cc15a6644887eb24f15a5e2959652ad2b15ccb49c57f0cf14cb6b4589270446088441c932d06460c944648b6912455a4619c8900925b196cb45892712661cb41c888e703f60dfc1c6892512425a44464848b1252240419c92670fca21e449a85c108fa502c353892d125e19ec97256918cb65a2c493822304420cecb4892570fca1dfc3e593cdacce4f344978e2712455a4608a867712415a3e0ff806502dd5a36111813105f55a2e14d829d1162123c49956718a621c8c448822324f21fa43c3968b021a0bec32d96530dc224c435c8925035b06b4b38568b8a6207f491e956326fe249449881932ce15a2632d93cd126a248c9238e27125d5a1e23e848b125a24a48ed88c9022a0e34490568583ee4d6429887db25d220dc0b586b4ad070ae41ba40b78e5202dab40cc9b08fa32eab3fc9e309da277ab3ec38d23b60d72b3dc26104ce3fd240ed60b103a1362b33c4ef2ccd59e630e8d82acef166c2c4825b0b99045e16e87ed006e045a76ac03b01151d26392874922a53aa67548eb30c8a3b52b3ac5a1045959ce06d88b8ace3088c3688374acdf07ec0fc88b6acdb58248bc566ba8120e9a35ac7230aad1ace35a86b30f2159a61009526a67314a499c4f979ede3e5c1698f9eaccf0504a135665867e0d2c503550584065412b31c531245559863a49278acbf0d1ca63565d8b82582ab2dd19910d559660f0818aacaf3694af9565583f6065c0dd56538d6e1c943705651a63e4d62b27c1e70e3558e68c39638a563086401a80992561593685982d32201) (ReplayFast.packedGroup 6 0x5360b09597128e23a44a288b512a6498c39281fd0d72065429887e12546595cab587d5006622249ac40ef829a09dc0018237046a09fc1c6838b07020de4150817105e61f640b79597010a251c4aa88e9128a2544ab1872503f649e40ca860d050209d43f480ef0fc105be17a8323044608841ad8e27050605bc4cd88e1132e26742e0820109e655920b7c7d90442088c71382830e4a454c3f287e10efe21e4302867b0dea0c8409c955300c6190434088d911f25304100869902de1a6c7b481b70e9119063ea80030736256c47e954d032a248495546058e4a181446d89931332050427986099bfa4a52302c0030c1a4de44ad89592cba233a141c00312ce25ac4ab88d312d2258c30687270b8221da116c2210446389c001839b114608b44b3896b11da234c4b489630c1a1c9c4928681241e2a7a116c2210446389c11683210cf60a0ca6388c511f623f428188f88507266c470899d0b821f42116c1392aa6018c3c0860511c2597c46241718ae615e42ec800304fe09dc1c082a106f20e2c1c6814d0592088474880850442566400182350736088c0b888a5119a251c4aa88e9128a25444a9886724ce1cb40fd81950c1a170485b8f412146409c3f08097050200d49bc874f0c8204ea0b8c00304fe088c11085791c4e0c640ad81390cf605c43028283045a583c2e089668c0b23744b483450f0108b614187d112d623b44b3872104590a0e469834723f908b60fb87d1069618144b1414d8ae615e42ee8277000608dc11a822d2b2e04c44a4838d07160e041bc895511d2251c4a28725032a07ec1d587e90fc21f549558283050209d4077867d09162542077c6b90faa0da4acb88a502c2000c1cd821722ae254c9bc81d50d0203bc0a6422d84ee000c11a82212b8e3a444558323071a0e2c1168949119a251c4aa953d11d108b6ae3827704423a4417991572ac617ac04b959d0bce0bd4455857300360f3c16480030472088c01085791c4e0ff44b2829f0c1208b412d8585285a3a1c73b8e7b1cba214c1db920a8c131824b39422d84463abc7418ee71cda3b1c2c6863f01d60edc1164965804215e411082231c4e0ff42f38443000609fc15080d72aa64f4c19087670eca1c4442e879d2c4e50b48df881d12bf510c741467d8042006c1b2c29f011509de13b83ad0cfa0d9414f89670916257c14f83bd12c90d9613b83ad0cfa08841118365000609fc15088b706ba054c19089618e021c442b985790c72177424383bd12c119f61b28277075a0c8c001827f0cfa0a844a792630e5e1f9443c835d0442088c71388bd02a60c84460867b0e021c4427694ff0c71253e1d6800304fe0a8411082231c4e0c8c2b98579040a0e9c3f28879090e0d740a983210cf61c0438886390bba253c1de898d09da26124a7c5b70e5e1ab41de898c8cfb09dc1d6867d06b925361be8136929702441c9493b914e25f42768972914f13d427589948cfb0d94110822302a60c84388867b053e1f647138277064600842bc867d07fa589c992872b22a61f9443c881d0b8a13d4356481dab8a25c233ec0210af202148ed83ff083d0d9613e8277800608d413b8939103a22d41b283390cf90d9613b8003046a207449c822106ca229c748492d9f6e096c7b948a78036008404588b5090e229a1b2c003046a22d41b2867d928e0a744964365800608d445a848d1292000c11a827f074a0a844a992630fca21e43d3862b0e5e16dc45a88a5090e10741b2867d01b65634800467d800608e4111821704423a4c1b285e701b63a94139822705a617fc35388530cfa1e3a40ec003046a09dc2b98579053e254440e88cd12764ffc8ed894c9277088474880852419207613b8003046a0a6c4a3893906720a7c4a880210442006c0b0881d1d22023424288a7877a252a40ec1610536251c14f89510e5a253440e894f2ae205043c094e900c64e0c474481d8ae615e49ff841d1c6d09de001823904fe088c11085791c4e2da418c815b28a604e433d88cb053e0a6c3ec9599103a47f40b8950d0f0224ec453896912c609dc4b351fd8fb2000c1cd822311a6237446788db0e5a205430685c10fc220f48518363216d232e110822316d200842b985790036021c74885d9053a0d8440ed66511a60ce44654361844608845b4801b0042021c18c813928a6000c1cd881d11ba25a4460895b040a497405d80650fd23a5c752836103a92076110822316d2389c40e857f0ae615f42bc95d0903b088c1108b6900360084043958484ef170439390a3216e3d04813881d04ee025c8fe5597844608841a78b68982703ac31f8c12a8a7000c13f8223044215e4a29558d84423a5c12b8e88aae32334277894eaac70884aa5d5712b1a39d2a60c9972982258aa86c959119e255c0a08780929b253423e8950a8a70c640ad81e10e120dd29fbc08527594e2e713835aa6e32f046c2825f1ad94cde78b825b1e814cb60f2964ea39b07f48e652e7840a0ea291fc72526dd445e362954a98d7514c6354e8ba47e3a2a707c72b1c1d37ce0d2968299f3034467c476186a237ca3a8c5892c2905460a8875082af055c3b04deb8a6a37aa21bc61f086d142607e8508819f09fc00180ce801f00cc007413b843e04ea707c3491c1d1f461a4911687330e643e8524782c24cda91fc2632b2d2a7e0fb8a9ea41b122c4a451fd844e)) (q (ReplayFast.packedGroup 6 0x3fac229905d060606d42f39277029a1f3c38f86d705090d8e07583630ea61fb21b1c0eb0c7e000c10b82211fd23c047fd80330f8206dc2f3858b023a0d8c7fb876d0eea2044438866f0e3e12dc7f9830187764e4c3c786130d1509b60b882fd02de0eb41ad816106ae0bcc1bc838b071a0b2419180ef044223b447e88a111d623fc18080050e56454c32e82ab0eda1f9408b87a71fd23fec13685b922c508b6110822d1f290d864938277006a3bb2180c22304423c548358feb08a641747c3803323721fb2141c0270442006c493803500623bb49878e4a85033fd4136826b2782095213bc037124d08b6116822304423ff48368f212b6e425a116c223044208b47fe82d120d908b6111822105ba1fda0b8c16f075a03bc0b8895304ee08b4140835d1b260b241798360850303bc11082231e2a3c04acb8a0705a20b4c7768f21098e3c6c2a78f1c84ef05c4077816f0442088c4a98ffb20d609dcacb8a0705a20b4c7c99097098e42242a7908e84ef0eb41ae8d9305920bcc302422d82de0c8c0b883ad12d217ac3f087d50fd2088411189531c4e2654001839b04ee00d4116835d11ba0b241c6838b06f2050410091bf133a23f44ad879d032a4aac3b281d5017623049e9829f0bf22662116c0ef0442088c713959702a60c84388822d01ae0a7c14087d90506558a116d597045a230213bc16f064605c41d689690bd61f943d3895301de088c110827704d60d740a983210e021c441808ff48bd720541d38999040a0a7c460430182de0eb419180ef000609fc3f287e10f4e1ecc13686430b6e10544c8897d23b64f9213bc22104463fac16482f305ea3db47fe80eb0c7e162c3df417182de0eb419180ef044205c44a383570e56454c16482f305ea1f9430283610f4e09dc136826b1ffa1a74b3d417182de0eb4077800304fe008400d8171054218ac18082c905e60bd4acb80870c0a17ac1b0c22304423c0478a8eed06c23c82302c22304423fec8358f93212e0d8607583610fd917ae11084530bd63fa47fe8e730bce162c8f492bf0bfd17ae11182210b1a46fc3ca879923ba46b48d7905d20c63e121b0c63f28310c060b783ad000609fc150822104460d740a983210e021c4431c8221044605bc1d6835d02a60c8433d8e27064616dc11688b7117a0824aa3422d82de0eb41ae800304fe0a84110822302a60c844a7896082e308841118e2701de035c14f87d902e208b4acb815306421c4414095630bd65674141c58d006a179c2bf82230ae6088422992c127a61b543b387650cf221743ce942d237e41a41699094850305bc0778223004208842bc8183010a24ec1fe8f8d20ce589c168893c845b0a7c0b783ad06460d741c6838b045908de0a084f30f0105c614f87d902de0eb419180ef000608847fc86630b8225e44b3872b22a61f943f087a70f6609ac3218063131e59f48ed835d270608b20b7c0ef044608840b78fed1ff608dc0b8829f05361f647fc863112a226645b48d5482e303bc110816f1fda08dc0b8828106960d1c1418381119624e2141c223044224bc4a342818042088400d8a0712a62304acb808711ba0194739417181de08840b78fed046e0b241a088cb12a505be0778223044205bc140823720ca05c4077822102de0a0411b90790b1a417c2f38f1704464194001827f237e1e543cc9187235a4e8c156828306020a843ec838120ee17044a143018442417c3158453235d0a0e0018217140e230445483810f1e24ac4b44237864e0cd41968a07070225a20b7c0ef0446088406b829f0fb205bc1328f1f20d24184849803508a60b2c2c6823127424f4a0b7c0d704423c5c83c823702dd0a06077800304fe088c010822100360a044658b6905920e0404382a11d2618ac1b0858d04c63a2472591bf08a61ef2140c0ef0afe088c2b9822112a60a0414e8381071225443ec89390cf2170483482d30682442a140c003116a254c077827f0afe088c2b98221128e0a841a38205074e1cac8328f1720f221bc3f282770df2181c43c82c905a641ec35386790b6e219213bc58d006a24e48df838d07160e041bc879d0f3225544748947128a1d948d692790fc21f54955827701ae0a7c9e985f912a109de001827f116a0a84055862b235d08de110822320ca3fb43b2879d237e05c616882d31f12132483d416f84423fb401a905f08a64f4a0a6c5e7073600d42c691bf24ee1e543ce8799230e1d948d693a3274a17fc35c81950c1a1c848e087b506021f5a077c27706f203bc14f8003046a09dc0a6817102de000c1cd822304420e341c5838112aa257447f88c3295a25ac713819501760e9c4cb93050fd105c61c689552b2e23820a6c277000608d40a6816f070205c4469834711b905c6acb8947068e254a0b7c0ef068a0a7449a414d81de0a7413b80ef053e000c1c582350736088c110814d02de251c47688b7107e234c4b48e272cde02ec032893312c505be001823504ee03bc14f838b029a0e6c1118221115a50243f4816f12a62374460895b11fa389c05d8195260a26520b7c27701de0a7c001838b115a1fa441b87e510f21f8411a814d0e4a088c110816f1c4e08dc462817111f108de3928a9f0faa000c1cd857f0ae615f42bc941b119e1a0435c8923255505c60a084f30d0218220b7c27700060e2c45687e9106e08d44748a9f1199) (q (ReplayFast.packedGroup 6 0x117473e463b8a92153463c854f1195159e2a78cfa848b33d42808cf0801f003c467824501ee381a122c8cf048a159c382870d0a461bbc00787d70b1e0ef407b8d491c0612fc36e8df91bf618f431d866b10da46b46dd93f91a4523862c782d32b1d233e12285671107220c2a78e2c910708642c688830a9e38c2441c3b70dba153c6d38d510b4212fc70a863d0fae110c6e085e70ff519c631d854b192613ac661463b8a9617ee27a84ed190d09162b3800f1ac634f46c78d8b0dba09142c587d7088619442fd821b1105159e00787d70886159c6c78d631b16162c10d86dd0bf6206431d8d770ce235cc441c3b7119d19c63eb83bd153918ee6c788190436362c338863a903318f431f88e11af519c62d0865181ee35ca31dc3b90bf6363c2c587790f1e206443591a9110635ec73383d88bf7179c6b345678ace16342c78e448acf04342b385fb1cce228c7338de101d600dc118879d0eea047c0db8d388bf704340734567821a148c2b384930995159e3eb83bd05ba00dc00787d7088618ec36e86511106159c2ef862b0bf64e1442e465185ba00dc9c3463b9c3e1f5c291854b0a921534a029537096a008c220845887a7100c92043998a9615246ef91d91c3d003e0078940848b18ec31e86511af5003e00387f70fae148c0ef81e7077a003c68a8423036e04340e48245116a46f400387170a9215342028b2b0a4e02fc4328b30848b1f5c1de8af9048a337420a8d7e848b152c2a683992379003e3eb83bd000e096c007824487332bf41e98afe848b152c5d98e30801f001c12d87d7077a0c8c22181ed0a96003c1218d111a564cec34e818323363214597841519a5090e08682dd006e08bc3cd884701ce399c68e8da91a55039e29184ca801f001c12d84490fae110c29181df03ce108c0db8035021a0b740e48d9f045e002c07580e90f2a1e743cd91750eea1d944238243048a0014007839b017607fc1cc80e714d619c2470ce671ad5236e4e78527139123662df85c31609233e2d087fa917f4d346fd41678c5e33ec0b38d50917b05a40b58cea916b08cc9b0826119b922be8ec8de4915300dcac847b584021ed20dac20909da1a040da48a19ba2133c6e64877993a11fc52147d78fae152445788b50712233c8c7820911b222a464f88770fae1c5c382854909da1a0419e94930b6e18e445048af91b21f5c2a4854d070e0e4445e8cf7115e22fc10484ed0d0206d464e847d08fe47fc14f8a4291b30e341c588b4917322e471848cfaa4a2c62465ce0b0a023852461ca430a4e28f2460c6730b0122fe9a98cb0917b314c2938c5891730b4c6ea48b795b62b5245ac7d70a9222c64588b3d0a4e2cda458c5290a6232aa457c7d70a9222b66008c06915737541688d7e91531f5c2a48df0914b388416e8d7a91470f646af8d3d05a635121ecc3d91bc20b446c748a188fa2ce42948ca690ef1f5c2a4854d192e14a4599483f83da077c2a6810d02d2062446f48078086011424047f78b0e16246c747d7889e114469a47c1863e0c841a782c48f7b02f495c46d7a87e4dc235ad52105ba3eb233ed40f25fd19a663e84f91589198e3318ae109da2b72331c4ef1b8d190606680d126290dc61b8815909c513562c88db086c303bc457836112060e2c1c6838106f2239448f890b120e49e43f487870d6a24441de867c8243048419043618dae0d8419180ef053a198c192833b0f790d8607786d70c820d8414e866307220df4457891f120e13542a1819b08b210a448c436181de1b5c31583610c82116c14e8663115e239410283a70fd21f843f187df0faa217c3e08907035a0dfc48c891f1c2e5a5c93f852b07b602ac334941f100646ca3e0c787040a000c05d80ef11ca0b241cd822304420d7c0ca83930e621f0448281d502720c84913852326d6150448847c1832a088c15287c101564dac2278f328fa30b747d047c1832a0a9498183690d621bbc2a09117130d1efe362949e8f7b088c11088b08f6b05048b047a589e653523a9c20b24e204acb2c44c78a56131a36bc0ef11cd0d8607782c90afe15cc33c86e9100e0d841de86d712f2123445f43618c82186c31c83bd06c11b5e247848b117119f6457848d121d190633e847f0c811ad60fc85332c8d1a6625284e28d1704fc0a082828cfb03bc457466f81de2442331c0ef1215190607789148c130174a2a4607a5b20722302c20d0a8617ae96181c88ba3497c8cd45cf841a07222acc34f259d131e0cb9229104e52da1f1d40f08de584a1b8c4e125fe1a3416140018002002c08e4363a4260f8a1b0c5790ae61772181c37107250c0640c885a850b1adc293883d10621ad2141c7a52a7d0a062e885590b9d09b60179414845b16acafe4217895e193408541b5867a550441c4171952e281a0b7d5ff1e25053601b938e81df05bc1d6817105fa03bc17a835681df05c417e816f075a0d6c0b0835705e60e2c164832301de000c1118217044208b40a68f931eda3e1c7768f850bce162c8df82830c7e1e543cd8799230e204442391ad274619bc9fc86b90e3e3e3c25b83011f1505360b783ad02e20bf41ab82f306f20e34164832301de0884136814d12d226744ad85eb0fca1f843d387d526b218fc1b080eb05010536136817105fa05bc1d6835b02c20d5c164832301de000c1cd822304421a0c1b18f1520d6) (ReplayFast.packedGroup 6 0xef499d8e3105b235fa007c0e7001e112c0038e99140e04d4225824302c2001c3eb854b0a920ef499d823f11f1039e12181610896001c00787d71a22108c0b5811b01ce399c7188167077a37541e482db01d618fc9fe886b23ba0abc17f8e350e8d046e2258d110486108c0b58d7f001e090c2258d11084605ac0b3811b000e097c01b87630e75108e3eb83bd0486058400781f103da152c0ef81e710f9090e00787d703e207b42a581df03ce108c121810d077a062c43ed33b0c5d090e22593290485108e22582432652003c38981ed0896090c08d8233063e001c45c825b0b12365c16b93990f3a03943ba8ded1c82193443e42439172112c00784231a22090c6fa8d21115646543cd87ec8487112c2118d11000e22e42c4826505ae1d443ce8775000a06dc1218d3888471f5c1de844b001e22e4003854b1d32108c5038131267608fc56644238896043421188af05b234e2457c00f1a4122ae007854b0a9206dc0198119115603b44578dca9173112c003800f1ade22e46c788191a2a108c0db93fd05b6384c43848b98fae0ef400781ed0a96077c264818b267635fa455c00f01d6047416682d51be9220ea0b93e890fb4fa40728e4105de0b0a439cd7b27c234f2225c7d7077a112a355c54b0a9a169c1ff444b801e152c0f381f103da077c355862f08961f12322c4cf119e4ecc9c9444b90e6003c35581e703e207b40ef862f0a964cec0b08645089521ce00783650d56378c0f381f103da077c201862e8d571aac455840311521aac439887d001e1c4c0f6831f0896220c1c4958088971524225812b1592149c56748ab8d5622a41b28d9d1ae6095c441c54b176521f62a58161267521ce355800f03da152c0ef87c583164cea355c8a906ca37ec6d386ab1afe38b46a882d7006e095c2a585490b1a55b43ca91752a7e0bfc6ea91d91c2a03b46cf81b71a551c3614f808e8d57043445483651bf635fc26488828c8b148c38687050c771324377448189020cfc19c8ab2890329dc19d8b8282cf07c40f681df03ce059a122c403080e33ea007c245001e23a411984810c89159e14a928a8a0b00e409b42458fae0ef400785230e1a07b4382854b10e638f43e28245000e1aac282933b23361bbc2254505821a108c6954245801e1f144398e3d0a0a152443e82452a36101c2b34245801e1f144398e3d048a22e467d88ab080618ea45cc8b9080e18ee2a68549001e0c2443991670af616a4a11801d088212fc31d48b9801e1f14122854f117122ae68682d319cd22a62c992388f8b08cc3e2811a8c8b001c00786450fad21f6291870d0e0a1bba439c505001e08cc3eb85230e1a1c142a486450236132c43984930cd61bbca8d48738fae003c3228405000d1f162c892388c8b0f1c91c4505801e08843eb85050daa23a41e483c72472001c3e2864500a63b5430284050895191636a852303be079c35586448f8b1414474800f0fae1b541e39239000e04d471e86ab08951416291870d0e0a0bd437785048ce316a42ed45058fae0bcc17a83c707920ef417382c9048a003c28292390ce2001c7188dd511c203ac43888730eea1e7c9f487c502c238d467d46ab8812103467d45058a9e3542280d47922f62382269c8e3088111862ba928a801f003c122c54f1afd049e20a8073282e0462007c5010a9e09144748127000e0d94007865b064607b40ef8da7199a37ec67d8259099212f40c48e150a9615242a68b97172a2e745cc8a7709a61aac101850510fa11840ea45018a9e09144748127000e003ca9b85df097a0d946fd85490a9a18ec220801d07330a7c76a43658a961534b214245801e049c00382190fae110c26484bd01ee09146d38d511c2a37ec0258037077603b46e08d2b012e06dc4b64245824e001c07b800f097a132447487d7088607b42a581df26760624a9b85df048a100c6fc850109ea3212122c40300c61f5c1e485490a9a37dc220801d06c9049e4748127081e08fe2098405117d049e00788fb021a23a429181df03ce152409382eb073208fc5fa811503922caa11fc161097a00dc11f825b0a96091499d873a8c8b072422542458ec62a74465816904890e6600788e911f6043411f825b03da077c32283990ec6062453b46458a922e621ccc00f11d223ec09382a3097a00dc11f825b0c8a37e4a1883988e7737eca188e2c8c8b0eec00788e911f6049c32687d7078e088c38b85b70e2616d42c085e3006e162411f825b0892086432284950f1e585a322c54b172d049e25e8037021a08fc2a585491c8219143168dd51ba21cec4508dcd19021d5429481270ff11cee0f681df0a921d8c54e81891b9e14045644645897a1f5c1e383c9047e11243228763153a1cec27c81691b3222a239dc5890a9215344558cfb1196519c39d46459c8200dc2c4823f04b611242db82190e2e1c4c2da88ff115638546ea88fd0ee6367c1dd864500421e540d8878f0896178c46048ff889213e4b3b88a910920b443f78dd1119e373247ece4103da079c086810b006e162412d82190a9222ac70a8dfb0ee6367c1dd804b0f2a25d439b8093005123ee2db9329001d22fe45f8cfa91f32cbc64548ed8a4e2c02475cd4104b23362474c3bd0fad239e67d8cdf19ea233e26787548897112c2948527166121b60c1808e8cd715242a588a323b222946a6463b8c76)))) (q (q (ReplayFast.packedGroup 6 0x2c40380452732001c07b84c51a91059e15780e70532098c01883230486003c0388e3103ce163c117879d098a1dd40b38d5100024d8a11fc243047e38b214cc82319ba00bc6bf841101ce05b412183f91af6158c3b6876f0fde01046d082fe81cf039c67d8d7f0062090c00780710a92153414c8d2b01b60d947058457087638b404980b1274246fa1b2c243199e38b214ccd2b08a638b2122c79710964faa11fcd2b199e382a0f3c40103ce08fc00341e788020d941228dfa81cf039c0f38299089733742c78243001e01c426284b719b233d401b863d01da112c25084cf19da4e5407b800708921a7445a92b6889703b431e8243103620443bb886b023a13e43364299801e01c40f6854b03be1004262825583124cea0f3c00f00e2130c68640e783ce003c03880e7098a095414c800f00e2152c25c8ae702d2112a25cc4110707090c0078071096e130c7108d8f1abe03b4267803102d21942073c4110972079c121800f00e20e0c27980e7096e130c7108d8f1abe03b426780310ca30474714876f008222aa225c4c31abd0e0e12a82990a96153427c8add077a11d49e5429983da077cac442558486003c03881ed0a96077c12a41e78486003c03881ed0a96077c0f38255940e293c54b41e783ce12e4073844b07f2152c0f681df031209541de838327960f0c2a685650ca2099c12c80070d560a6407b8d9d1a82133c0b483d988ea2b7212ac2431a7a35ec017816901da21cc3b68775102221c42508255099e0f62328c41108960fe40f681df03120ef41c182430cd634f46bd8d6b005e05a418488731ac61db445a87ef000e233c328466b88960fe40f681df03120ef41c1824304ce096400386ab01ee19ac07688870eda204425084cf11420c246ce466b9a8a0c244754383848619ac1c1871302d234446a680f71a92133c6f482fd06b51c4e018835b0546090c0f6854b0e26153417e83211112490c6a68d49099e37a21c1c00f00e215241c183850a8d19ae1218d3d1af600bc0b488730eda1dd440888711da209541ecc3d91ae515761d6835a897715c42ec444b8822090c007807103da077c2ae88190c7e18f425d81890cd605a422584b70d5712ec3358169006237446d193bf06120f0c14c800704ce225214cc5a90bb2484414c835a8cd7152c2a492328977003c03884bb05d23742317c1691cc5178601892b68973104425c4569988a13bc55944b9848607b42a581df267606240988bf303e313b450341e783e207b42a581df03ce1d1c08681870972100443e44b98e8e33ac6b784b9117a079c0f881ed03be18ba25cc031048612e43ab919507f24f846f244b9806222ac6cd804500de036c690444b8062096499e43f9801e12dc03843d981ee001a0b3c16d02cd0f5691a8320852f4a2414a923484870abc14b83d90486039c1ea803f07f2363c6b98cdd100234f4017816901ee001c22487f704c2105434e921887f3039c12183f901ee0abc22543d581ce090c1ec8297055e0f541fc86ab0897352416e8e0687f30a5c073844b006222bc1ec82af0a96001c68884490fee099c20a8807267605a4039875b077a21449ee883e87ab152c2a68d8f1ae633744008d3d23c21aac1fc8597000e10043fb82610d3a15a445c4243855e003c0388243098a19aa121c8bf07b20a5c00780710486102c262844a84870a5c1ec88bf0bc2090c1ea444b855e343416e8cd887ab0abc0078071000e1f3468682dd098a3362121c00f00e213142f083d9119e12e414b88bf099e0abc12188a307aa11741f0803f008a23021eac243001e01c42a4854d08960b746a08d4b11960f52225c2af001e01c42a4854d08963844465c01d08ae10ea460c3d511cd112e1578243089637846868db50f9a0f5400345e181ce1fe43ad83d9099e22fc4578297055e152c2a688a30bc2357c6868169005e01142058dbd15b9178612182c905ba163c66c88c10bc23502460c0310ff21e7c12c915e917f0f6425c82af001e01c46c788191af6133c45f87f522fe128407684c51a7922fe1ec829719ba102c25c8d7b089635ac45782430592233c2f08d62915f0a5c007807103da077c52748a5806209649bb43d987b2039c6a842978486112c164800f00e20a5c4528dd51aa203f40e38039254d229614b82af0486153407388a30cd6357c69e8d11077618f410c858f083622bc6a48d41009616842a68d11083635240078071276a115c6ae8d4b0bca100c22e8362852f0f6414b854d08360abc25c88a50a96107445f84cf080631dc532829f1a0522fe1578e0705ba46f214bc3d904860b242a5854d052e0eb41ae8bb3010a0ef44ee43d9855e38c416e8d7e852f0abc1ec8243059222fc14b8940917f0abc00382430592096c6c78d7f075a1a741ae8161117e10248de48bf855e12e44528d7f023646f245cc8b519ba201c13648af80a60f52455c0310086096403942ff90020bfc0228dbd07c1208e0738d3c8973003c0388493097212ec33547d78b2648d2121c2431ade090c1578df505ba1d1e0078071098a351a39dc4090c8913f64d884ed1369112e151800f00e2039c26188a28847005497a42ff9af6133c40042af801e130c038424381ce003c03884c30486363c16d8d3c84870b5c16c8d5e8237233c41184fc81cf003c2628070801f039c264824302c21f5c2a5800f0846) (ReplayFast.packedGroup 6 0xd8c04e8921125619847d4493d91fa24f47e782d106da432249ec2dd05a60db47d24363928224f41b188eb05a60db47d349419fa6411c168836d219d0d8e16482dd1fe616841b1493d9f8e0b7481d48fd91fa23aa3d5c7ab013a3d2a47fcfcd20fe44d447d910e8f570eec04e91231f8640dc2c780ed25611cf61dc835f01da23fc7f78f07043600cc04c873d0f564e8c80149399dee333c7e343d3999e3d1c1e98f1892570db445c49219fb245247af912d2272413407683b90b1e0b7495848ab912a22ac49086508cd719ac16149218b26107444a805301c2023c0c28907042216dc031893d1459241e94685a50bb922ae20d889500a220fc20e85b700c60e741d183a1127208ac03c933a90db025c0f6451788f6122c65e4515915611ec455848b18110dce20e85df053e0dca283c5f108810dce2c9841d112a013c029808f124218dc31a8507030a0dcc43685170996106c028883f003e16dc01d80630bba50142d284b5052a1454382839d1271145628a932c86e7206c2ee85a506e5145e44a841d011e141c0c289210c6a18dc029804f0b26018c2ee85a5052a145c1b9881a91970bd413e45178b2650142db85170cee225e14e83568c4b285c23f8c348a2f19e41a989388a0f248420e85930bba023c44a80510a0e13240c5821100a600ec2d288970b6e018c49e450788362254028883f083a014c01d85930bba169444b89210c6e16dc03185170cda1894465822b1256141c5d94517883a023c9da8895003a54dc027870f08b2110428b8511120d24f614a89399256141c4444935ab9e0ea2283c48d08f627bc5088507144124ae493892b125e141c499c9d908fe2e52497ca0d08fe306a283c32d046a141a495c9eb08fe2f32493d54514392496491848d2a5d248e51b847f18fd248620e8a2c922b1b2428f4911813207b2483c6c30995241644f926b23b10d8e1b188ff013a413247fc09d0cc3179407683b91fea3c2c8278099006618f42c5967486c70ee48239043208a3fcc22e858b0806179410d804b06c62fc43308c7e91fb40f481d90411fe240b447dc403099e03b431e93bd119d23ae7bb8f7b1ef202747ba48e988ba464a0efc4f503bd239e22484ca91c74d7401484b511c358dc21880a491970e74399867e9183037c0f948bf89721bbc1cf8392917b04ac30248b99f520b7416890d4916b028c22c48b19e0a40940db8f72915f10c428d48ab97ee11f45f848a3853e177a44ac41d112a177a450c14f2999225620e8398912714c42938b2a8e8706a43a1488f8b261074a7e803b06d520feb08883e91131234a8448878a824ed2140c84b0501137e26f92d490fb028c21f4873a6ba038a438c1db252d206e1d0815303e51e16091812d019d031e10780c703e5141e13895cd24ad0daeb1395f08227044c24589d92c4e55ea089cb9b13c211ecb138bac821f5894a6c40478d7e07f427c95dd106220948e183b9032e141c41987850faa20d43e783970e524d9c9bf836b06d2512c98880990226043c09d9393233e206c02387c7269236aa41fc593083a1772411c15503152066067828e80b7016c02b81f2900f03840f9480185aa51e23fbd1730266516a3e6c29909351dbe21e843b0be214723b1c7110b5e41cc1fd416d8ec61dbc0b681691ee51dbe73c816b1cb91d8eab78e7e8c1345945ae8a0706622d7a003c0070c111d5e00392d6845b001c1164607800e181a3a5c00727111d1e00394808197001c0654625800e18921b9c00706e5044600381108e37001ca1a4717800e57ea327c0070c9d1c4e00394248e0b001c92d46c3800e1d2a355c007288d19fe003946a8cdb001c8f7466b800e4aea081c0070205194600391f28a9b001c361454b800e487a2a4c0071125140e003919081f3001c07c44b9800e1c6a0f9c00703e5112e105945b03151126003864f28890fe601c867e8707001c30483fa85332d3c4584243806a00cc7b941b381d206cc08f423f8c6246ba073c3490a0501c60299288801f4cac64d847f1481001e00780710532115c003823f1afd001e073800707060a640078071083a0fe422b8243053e29921c1c0e7000e0abe20e85de8487124c07387630486133c1c18e031a46333c6b94007855e0a6438b87050a9a001c31c869d077a4c92157c3f9001e01c414c845701ce1d8c15787170e0a152c2a68e071c8a384420184cf08ba31dc20e80070c7218c465a43f9801e01c425b800f00e20a6422b82431c3e38246938ccf1af50f66204869d0b0e133c0088ca285330a6407393b50e0a0abc38b8639000e15341ec86311c8a1a74a8e43d98532039c9da8705055e1c5c31c80070ec6152c2a694af19761a747038e451a3238446c3888f099e388214cc0e7276a001c22487170e0a18e43b182af001e15242a68b471c6237ec70a8e2d076e18f43188d191c1610e46e08d2b0bc60a621c1c0e700c637dc2678e0886cb4ebc6ac42ff853e31aa14cd16310a650b20f6d1bf006a4eba0f3c29f13f9077e2768bf282cf13b45e78235183903de2d0878e81cf003c03884c301ee33ec073844b1a19039e20080f701ce0c8c0f6854b03be063c99d8cfa81ef059c07b80e7064607b40ef818f0a96051207bc0e7064607b40ef818f001e01c42a5854d02ce05b420893cb01ee13141c183d881ef039c14c82630486003c038858f26c6)) (q (ReplayFast.packedGroup 6 0x2a126b0c1fb2a66524c3408b6e9abf1c949524d5da2e61392488c44d12212b9ea628ae7156530861018ab482cf13d40b34bd397a608d46104d598d2a4bf26a8c2a326b1011e294804692c7258c25c4d4da6ba46026a5ce2b041e016c06382508a930884384894f0a9135261b782c09a8f028c21d4d4580b609426a0c5d50b010ac615885809a7b503c69a4d3986724e0269ad5b92cf6421c12c904a9a5710147654d27841a038a691d185235d3486395915294d71c245354d1d825a048c01441a5834a4d6a68cd4b110c91ebe3d790789a2b2f0468a825d04ae336a68bc81b01464d6a68acbc119d209646b64d11a04643f41338eb89a1b00d41b24d0784c6095c7464d03aa1e340a2a5cbc10a95340e602923699f7030c062931499ef503c2d394dd07f933d633286b70e91239e1d088e70cfb19f47134cf18dfe1c2c31c45ed8bda2acc1a38acc91fb161c47e4ced91262cc42948c8c99d72e7c2988af899cf07840529170960314942978b0099bf310463a94c7164933761d09171005207cc082832090fb58dc43e4cd98e3e1a04144c0c10511305e5c88333182d2a9e75d910304ce4092355c20d239e554c02480e30d562a9a669c0490b9d333611a864299870acc4ba4cbd98da13b46394111822258d2548d66515220ce41a08abe95232a4450344e3807658720acc15909c532ee1328cab84ae4252548c34b068e2a4264fd3371e0908de53d8b87175e08dc5d54c9797522e145d38a7917461c7c3d24c858c3a56b263ed4d1170931e61cf81f28c1345943044af5960a2bd41988af698ef1c1c38c863898a71c04a1b43ff8aea0ffa61ac4451ea130ae8b8916f06b523f613088fc984b0bbc6d843559e523bbc79183551e5511060519637088130762098e7a983710142038e829827304c88f84131d91304e20284071dc93046abf835c98130d6c508898e980f0ef49e5480b88ba124440593c697e73fd4818809f20792f8e1f78028901b490422e880c8bdb0d2c1a28c4a813f17b404f845d1a2e490207cd16f005203e40c54a6594ca44642088ec894cb100c5324bcfaa5a10442018e7a979b24fc2628458975b027436d888e972b126c5f44b7588ba507c405849096bf5754ab44b53940e13e454a4b4fac260fdca2e93569697389cb0992fe968f29bc53a833d15052cde82582691cfd2cae127824d0ada4f22304c609140e0d1c5f14b1d96ea2e441988bbe8d2f169434b4afd98da31d45f78c41036a31ca573c4f5157d2b764a7831c95b7253c92c495583d2076c0c5495392aa254a507cc2508fe283a56ac56509c712a427144b3a8de12cc93e4ac58cfe471238bd23926ad1b3e39386ac8d971644372871686eb0dd436586ce954f030c9934aa585ce0bcc0854a9d96a614c42938b4a952f169cb084a6b8be65892532c4071db5293e365837494231c245084a498a622c7250bca5b02ea1dfc41a8c15163d28462f9894e9393523457784f515951b46368949c88cf10b48c5405d80ba119c0f9499d9eba1a7c7b0499b983e0664647499980b609324cbc70906de0c82375c6e70dd526564a784b893271c241b7831c932340ac80782d51ee5263e18f8321131b0b9c1ae4987976626165c194e5173d250681489411f7125f616e816e92eb0d3c92c4973865e2dd24b8cb0717222a145df9355175125b62a5825292d70c4425c4969842a0d6c18781f292cf407c22e902086e3215c1b84965821600a24b1d1330d22160245ccfa91172537c8274961890e257623f8c4e92b7080c4d446cf8d9e16024accf5b0d4a3d8a4abd33f26d925569028e4702d63952375c6eb0971254e9028e4e92a33cf434e8f4087f708b41fd494f8d261a3c2c044fd879a13f24a4d6370a3d251e3418aa4928b474c4a245f18be212e24a2c4871491250e0798ec292830b4485c478598220cac62544df83b607a43c2818680bb017426f411f954e047a49ec5b12b5524e623d8a20925756d458b480d901a1242490c2d7273123fe0c2817d03e523f6021859b27dd23ae96181f29157065c35b92ea912b48249e941a183420722443c6c10ddd20fe25e84e28f57028c0f9449d8916127239ec6c90a31198601987750eca48922b1c0ed0ac6133c8cc876c893b11ec615441b8b1e00dc24e40b3836e163405943d3a892536a1ddc58d0b1e3f9a1b9c0352589077e0ef8a0686c7028c05086c2856345b4220423da7a60d9c3ae409d912a014c028801f003a00fc20d93b5083a164c1b984c3110e12dc26285350a86115c41f88ab035e0d7c20d836d06c6027411e8661056244643d5910e85630ac47798ccf1f790ac62c680ed006e08c43ca879d23ba1dd408e8161011e4ffc2cb82b12222491485e42b18b1a0eec2f292b11a0e3cb211ed02f22260ac47df409d86be0edc04e823d11d641147f990472076404c2d0858b0bca304a11ec23d0562449489e8f59219a163c07592b0856300dc2c682310f2a1fbc8ee83d3224e0ac486243d3999e0f4c7aa423d92723f4204ec661047a1cf404e8921199e3be204ec661013a1cf67e48fcd1dea3e948df8d611da108f633080ed006e1cf411e84cf11fe1634118879510223b44250863d219108f61af90c7225e491411e87ec8e7b198401b80ed076e0d7c04e89210b1a08c495887951ec23cbc8ee92448cc323ac47e873d0f5641321b1c93d1f46) (q (ReplayFast.packedGroup 6 0xe841ad498d9f2e384c16882dd21350d968688fd505a2412204fcd9306ba0bcc1ae835b013e023c07080df053e574ca4495c706f226341c584e3007600a471a8d9b0ca21c441b5835b1c4e30ac1ae82c90bbe4cec1b283cf0ade10f44218a1686cb06bc1e3853506ca534c2654a1796e6285a604c49b18812fce242852d19212f5e963931095e332cc6414a958076021a04fcd93013d0a0e2678282942f412c8a28f5d199e44aa49ecc7919b9231e01d94d8813f1074463809f127925c62438475144124f61ad8da106c200ec043917100a638c249bc48709f9231e04f82a106b637346d083610076021c8b880cf00a638341e18621051d21b65eb89ec901b414c12d908e813f027c1ae47a5915a2a52287c25b212d027e271835b25fe027a056cf1304b63c8204fc3bd07160e341ad82f3013e020407080df053e0c8c03187a50a1e132c031829f01be0384040809f05e60d6c1c6838b077a0c8c3d2807b175a143c16480d7020600a405181f302725704463886d101a02b44b885c108a23d72056cc970b8202b2406c4851019143e19185470a1e07cc09c9171086a570472248c7942e2bc2056d0ab20963d747eb8097036e02b2436cf5b2282114c7ad9049215221b48a0409f813e0d723d2c0630442088c077890b118e389c49b95a10f0108dea5d8028813f0e2c04f40af9d1a314204fc35b0592037c271846d010201ec070829f06460a4c1bc838d25fe027c2918459046e339c0f99637015d0d961b2835a815f1164271807b053e035c20087352b8224f405743659b96302204fc4e305ce0a4c1bc838d1d12027a057c84317e636745d6836503da333c04b90a6813f210c1ad80df08da020403d80e1053e10041918063077a08dc3d28c9719ce07ccb1b80af127a151c04f40af8e3a1c041908233196e32a458c8ab5015e315a654d1530fca1e9c6e182712a9a32a4658863107b532de65b8c511a4257346e14e8986b60a7c97f8e889d1b2ad42798c56846f018c077891b046e325a65bcca308ee32da744c3bd2b8139f6149937a9ce7114c2239130901b315c3c08ad886cb3d7c7ae83651e9902b60f680ac86cb3d244068f1a815b00d405683651cd3163c8a84e67993632542798ad09c5f38bc31c4e6386160db40f947ad9b521eb4a384c79804631e40f94a95952a2ffc2778b949c8b316c720c78111bd38c6629898e9c5b2ae42768abe838b07140e081f2901b18c4406423788ee08da715c22325852d76a19940e951f0e846b5930a94231c445084a6f8ada492219bca07151e281c5ae833714dd38a616294f70e3524f649e928b2b5a1b4c25c4d6b820235aa656c91d118e0d2448547a5995a315456b87a51941388630c85b49c3f442c70ac2d3216d2dae5b594a91739173e0d185ce9c27528c8064de186da07041c94a8f86962a3a6efcddf1bc1173e29c85ce94ef2d841a18a769c233edc81382d1216d31e619081a91cd50416a8f864d020a040463c82c09bcb281c6f28b610b822fda6f2c5c52bed2dce6f29573174a16fc5d34aa9864e2aa2194d66506522dca2f8cab708fa2af22f7c5ef0be1383eaba848b17492b7ead7950108f62b7a705d3b72c4d32662f38894947f474c51f847f19313826243848513c1381eae495609c0759dc2c4942e9b33138c4474d738c42360a240cd73090236645f34b4788d23654311907295232a445a38e03069253d2701d47d171d128e24584a2951f0cd45474dfd935a123c56b4dfb9806123c4ff4df988a611147a7448989fa1224a5749718a5a25c26efc5c51bbe31926f0cddf171935562df8b80932b0e844ca4aab868a0cb4555497392e6305a696c693251531a66348a811bc22e32634cd551a5920a64148c689bef126c6244af194ce2bc455e44bb8aee12ea6fac47d0cc5236646c8b510b8a2c0a6f8d4ab27b6123ca554deda76e11c26f4cba5091e276a6f2cb9318e617046384de3967211f45994de186922eea2f6c5ed299d377e2e185bf171d375659c85c11675319e369854a942f1e0450b8c668f4b1cac3d24915929e24526e8c3472645373e4d68a4109e628ea6e6c0192445372e38883209b8f54ac0198f0a847f161411f45e184ce17826dfc40b1b7d1e961a487a48f83054c3e04011881200422a4c7010a9106ce01981b29a93163424c46018692180232ac6551a9130560fe8c14911f223c04e48af8c9a39a20d5c1ab115d031e1d180c689ab0bac26a454b8466152a6bec1ff1af900462c380108c0313cc30040e789e6039a6e0c209281536f610595f89b7753b49a74db588de503a6d3cda708fe326c27c8ad09b4f26b427c8a4092bb257450f409fa1524454842809f2251368e1a58a269b43005c8d14d9f81aa07ca6ced089225a446404f90ac97e72fcc8024b85869e4a325b1ca79170a2e9c5d18afb1c1e2d8a6cdd48719b936661a28a929b2f0c74a76917095bb2b741108318827718fc09d47178e2e17725f4cbe91b2e0cf469c8ba69b2f2e141a08c5697d32d8c69c8be89b1f06a49ad4d8b887210ec2ba8d87803a09426bfc4750cc535ee1a38345151935de1a3834515c135ce2408b60922b53b494945218a4212dc48a478588ea2ada192c785064a544a6b7c64f09c935ae08281f29acf50ac95f91b2961f2c8419a8b0e9ac714c463a411182aa4bf438a8110982f305c560497392e6) (ReplayFast.packedGroup 6 0x3d2e0f4810b1c11298e5318a069e2b18dc2f74ee3a97a59026bec49b143d2c8e0328d7c9493292459149478d02251a756d5a50bd21154ace4d5d804612a46ae4371a5fe0dc26cecf5f1e2533666ce848f2929256e103895a8cd73f443354c59893627ea62bc1bf026d31460db92a8989f3c541c94a039406281a618ce811dc60b4c7564bc998b231446278c3118ae2f2435c8cd899634a2c7a5937a96ab4c345aa8cb0a15713b451d4a438a6214bc52150a985ea492a853c9c30a5a273a847c38707160d722dac7010b69092e1258dba981b4b0c4b24c01a2da0a62456c8ad180214946065087840a499406e5081a66a29a2461d08111852d56986852f16a9280e2768a02a10314b42928a5497fb11fc5fe507f88fe13b464a4e8f8e16147a6fcce8f1dbe099474043e987d237b268bc0a11bd901ce3b98589279d002e3ac800b00e531eeae48c7a8a73113c6fc423f88a608fa1f6c69107d90cde29c833693170d8414f898a92f30d8414f897892370d8414f891a88c70e5c23144b38ae212ca535c71114d5148636485209157083c68b46cb8dd21b2a295c52b1155301e603933a80bb1c5402e49578646255a664c3eb08cd2d366648b550a4e2d320dcc2b7129e0c7c31081b887d70fac7f94fa383c207a47d14dc9802e3722099c13323d533262988529199141ee554831c9ea354c498b415b8aee1a3c0ad4aed8a4a2bb25adc08300fa00a25abc7011ea129b65368b5b06922d5a83ac20729ad41ae01e9280982f305c8765069a20e43ec34e910294170d1c19a8a0aa0cf3f3c2238efe97ff530c27043ed87da13820cfc19f0149298e2768bfe940b462c236862307f927f650289fc94bb298c59484ef14b9418e0298ed4a0bb008c08584ad087d41060f1887d08d940f62079010947f11bca078a3ea07738249db918a9c0f5144703502f9f1a422c4179080a05b19042384edda9e63b7207fc0ff2c31367e6cf8356a0270db41c9500387420d5a7fcc1c3037e19427facd81036e34ea220c1e308e211027f9ce0908e12a762458a9c940b122c2468a049fa30e7c15f44f789ea13dc56c4467805238242334d9d9fa22892181c393073e0c0a1d8c3b10e692f766ce8250860707cc18184b8951b589497e4a8997ba2a245464bdd89f22f72670cce100513ea603291969c0f3ea42429158951313b427c8a8898f7381c2428c7a9fe30c249ea4d9f929e048251fc46d08d60344aca405b80b60c3c6cf4945928a28fa7f7cee704b242527f4c26704b63a527e9ce6d1cbf096c72f4fd188fa123c5104fcd992211f463f4a6389ee13ac5314fc9891a122c4f04fc793b2123c5cd4fc395e614c45344e09819a58826f4ce091bd13ea6a288fa899f7554c10780e319f606227dfc4ed17453ef699d8d349f5b4f2c69a45b58e0616d27d4d15b18e1048609083569f4f3d442724fa5a0323fac1308e769f4702948b94fa181b6336a7cbd1710641319e63382509f1f034c1504f8baa061362550d34517792836550806514190f564a783d49f0f46841ab49638e021c2438889629eef3a1c82c82611ff93d7e34e8f0e9eb33ff426090389eab493c04f49fd97ee123c4fe4f518e121c4438a89629e9f4c848b580d29e9b0d3c1a6809e9bf737ec24293a89aef04ac90e42699c9209a478749719aee31741a589709e9715b42ba85771c362b6a747c26304d24142587c25f04d23a3a57acb0f15e92c5623f8b26961f2c3c1a3832d16293d1e35086a51ed10e0e00381f3070603340144ce1a2de01825f2c94f25190cc66708d04864b0c941988a0689bf137c147433197ca0cc45f34f3381fa1c6a6d1c575283933866738ce09853368c6144f2f891a27ea796c01f01aa35aa673c5e71e3924ce4eb948b13c922264448932955307a46734337895a5192194c32915520cda476c53111d915a62b484f709d62ae2574cae909da2bca795c295281d3ca633986750b013c8e05080d49adf2a5c2c096251add3c762c693f504613c6676082dd1cc9368e78c83451b453c664d48347136925c66bb8ab686530ca419b495d92e2257278ac6d10a8d3a267448b8316c20cf45ce4ef5891a276a777c42b23153b46af796429d93114c76d45638c7a158a763d3b122bd3abe800905f04b23a5a6cec01f1b39305e877869d21e52aae055824092e7305c55589729d4b0cd45514d458a9635121fbd61307ed3a6625f91fa9d1b07740f5818e96cb076c90d49d393a6278a0f8c1f116c93a2669c8c4b06822f9a722ce4f1e82099c7824e3584c241e2718c47101a24a22709c453048122ee45d95849b97253c18f43f7a9360fdca2e85af063d034e31380d29a232e4c59bc48713b10cae6888b3704ca0caa6e1ce7f081a40c2069c0d3051d30a64d089e30692275a566cacd2b7a09a412e8f1e86670ccc6144937926e4f2a6cec01d035e016a6cdc94f0635341e6838e8104ae3a3a683c26304ba3fda566cf411c9e098478b4a7196ba107a163cd6b058d25464a88f448657098c76c432986522a0c1958a7086530d0c1944a93a21a40a416e82d31f72520c85c48bb9a0e22ea53bca772cca2b341a08a9299bb3aec12c907482bb1f24126940f049e0574b084a7794ee2e7265bc5a70bb522ee45d8e7e996735ac1624aa9acca0d045544ca9a76e11aa64bc4590a26132a63cc0eb01da432a04fc09f142f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x47ecb1587010e121c541fd942902ce4eb42b7857310fa1d8a0b3c4570ec5040e081838d064603d40818353069e0694173829f010a12dc03f807902fa059c0f281ef0e32042c9ad81ab275a15b41fe836b18f506ae22b80a4834b0a7c04280ef123a243c472890b28be229c6b0416781ea12dc08182e702fa073c1a783530592021403c83230006083c0b0837901be0a4c0f981930a8e093414f8075096e148c031844308ae2d1c50281a5035a06ac9928c431a421f943d3816704e106b614f8c8b264a17042e28df6834b0a7c06b8bb3130e51d40d59499264a02fc81781a50e5608a496541aba26e451c7eb882f209506966ef88d9154207ec41c87e10faa4ccc9558d5482070a7c042807501ea12dc08183ad1f0d01d62c98074820703d4042800302c20a7c081827d06a206b40d283930daa15040d581df20222dcc2428cc0834b083c06f81a5103506b604280ef120606a4487410381ea021403f817d041e0a7c08183a106a20c340d685410dd64eb42b8948f018e50a431441ad8446083c1c98de105724d7440d4103875a05f4a83820f2006230207ac29f010a03d42ef834f06a60b2400184cb09260c8c1738103094a12a41c684a726b601fc9ae820f010a01e414f81ad053222d48c0871908ce0c0c6978b2f1aad0c0e6768b4d2bc611220d6c20f11320584181844b0359129e07788e512162464263891e88972f046c08dd71aa618b471941ada6b601fc9ae8085041e058414f9181014611640d68fdd20a2435c7b195b7229506b65b9840f0a722034aba410381ea0e3407a829f010a177c1a78003099601fc03c810307462f041158bb3127624ac9a184ab095a238c0b38b54820703d4173829f010a177c1a78353000605f40d6810301de246c1c1c48b19d5040e0be8003099603d41a9834f053e02142ef82e7035a083c1c1829901be040c0f988b526b51126550853111b106b6265808502c20c0c49d838303590c0e7ea9049227e43446d7825b1cfa42120d6c29f0e6a021403c820f01be0a4c08181f3089212d49ad80a3140a53da07ac3ad01e906ae45c8de5228e3f5c8258abb21a503d607a8003099601fc0be835720060bf40d584a7095206b4149867c835b083c11182c506da35320d5c6d5175a000c2658085053e112c0d581ad1bca077c8a38fd72096140486941ad8896021445c893b070624f20d5cbad053e31e40ef9529198218c4ac540f5875a000c265808500fe05f4107835720060e4c0d6856d0ae603d425481ab25fd06b600184cb072606b414f93f70e6a03d425392ff09b60c0c2bc82210afa5102181c20f060503d6265844b01e906b60d683828897088c8ec8383841e12b443d935a8357363c1c141a9a07a22e207ac20f01be1b4408181f3096a06a42bf935a80071324261800308960a6c07a4151a0a2095c84640f5853e16542648003031a021403a84c3097a054433b820f0316063403f859527ee021414f807502a20b24177896d0356054c0b080f515ea14c458e8e7d2bbd03d679e902321ea42cc7d980f523e243fa0d5c15512764d0c0d5916e92db083c0c5815302aa06340428161053e39f465f95bf09163304aef8b7082a3083c0c5815302aa053c0f581e1031a02140a88161053e547c3048cb701221ba4372896d197e2d24662cde503be43f25a4c29f1c2225043188b48997f409485a91031f6a575c6d74cb7829e054ca8f86790c920784a854075996e223a001c4c3099201d46de80750006130c2648595041e01e403f85eb05ea5a4a0d2c1a903490c0e1c9839f01be07cc181845903524edca2c4a9d841e4a3c071407585ea01d2495cbc11b02096c71945d7a3f658ac4958fa6839f083c43d81cf26b501d600185950cf21abc03a84c309920a7c2ca8a6f0bae19e4324857f27b236c4107829b0e6a0d5c6cf83a102a626546a5818903c656b49cf8627153a077c5d993432a52322e66085c126492a7663c8883953a33b2001c3910006220a63cc5df06ca379489f4b2f836e02fa495c69128f601542158762800701d426184bd0992165414f80d71a7e1b14048851903c2078c8fc939f275a15e4001842904fe51ec8e480ef0225220e33b8075098612f4264888307920a6c495493d997e2cba495c20f02c20a7c7e8817d00f22eb41ab8f8705fa24f44958de503be3f5c89b904b21a631e49f491e31b5524ae49583652a52330431888ae927b0d5c1118309061a037c1d0893c972f2e642948af89257196c5a48c8b197e52e44958dc12bc616fc5cb4cbf89ea13b47124c8b891623e25a4d5e1169213d4a5c95e311b214a45db4b49998a2d42597cc8b165e14a45a44c8b991613ac65f4e25a3ee2ca2495d5110bbe52e42df892a9107165410793ad251e47e444148afa0a63f7c16890d880eb132404291f9098649c47af807509920ef4261808523f238945aa82f5010a0a7c537924b1a9656945dd8485174d220e40d888280eb0bd42ca84c9097a130c2008085077a3d7c03a84ed23f2083c9b28e25053e19e4537916d24e20a649258d4b2b4a2ec42428ba280eb4a3c10791f9103606240a788af1c4a058414f80d7215a0d4c33c8a6f249645b46a58d3524e20a641b28074a15b0bd47e8d28f041e47e440d83569ebf1324042928f041e47e440d867711070a6c1ab40759faa3b5c8248c79110601d24adc20912b5) (ReplayFast.packedGroup 6 0x1b6046806d1d6602ce455961a80db01b42218faf00e241b480e825908ae3cd487090db01b602ca036c07120da40749da8eb304b2010c79a80db21c2163449d873e80830ee401b821901320dcc3ae875f0eca1cdc020879d00d9023604690c3111e3acc203807120da012c7d7901d21aa09b40208797016a163487040b5a03a05dc7d7408d80e241b480e8259111e3aca038d0e100e23acc0468f3480e301c405a90df052a0aba046c0b521be01c484d827f203a114c8f382c9011902d6870807104fe426c79a9471230e214c11f407180e2437c20680b48a3300ec045440d8c62438205ac07121be407405a8eb3048a503c86140b580e2437c80e80b5217609942c4928b0b2e3cd49f887971096172435290d4816b02d403890df203a503c86182451d66014c04f829b152909162c482671a86103412240b5a03a01c486f858904420584001940f218620e4759928b2b5a4dec2b685750b622b6c4ba851906a23ebc87082a1006e18ac84d8f35012e114c8d7885310b6461c3b28865116a02d41af939692971624122817690731624133840d008a20e228cc18324b101c679a80711d661464046845321c1146687082c9203a46fc3ce876500e23acc8f4909a811b407401890e10a32503c04690c32176098ca6d879d0eb236fc86a4519a1c209fc900909a811b023480e90e10b1a14641d682a1213618ac8db91ae927b18d47f9408d84420a4c944940f21864354205808d0a33025c84d408d803e00fc00a800301ae407401880b10ebe010428c806f041a05a42118fae8117022c001808c9277104486a492b8ece217411f480781be201a48fc5850b964a6c8d7491d8e021ccc090491988d6462c20c928e922f53646ae8be292231cac353405b80b62662033c06713b5243e2c68ec69217164c3384499a74a4afc24c41d183a203640de49038072062a0a8d5d72bb60542472d1e50d4a1a8482c48e3a6764c54947411f8c7e03ac08f4873840213cc3408349281913c60a084f12b611466455887288d3146423448d9ad0213e446f48c1873a0e8443348bd875a027a45ac5e704f522ae0018d98914f000c450c29b013d226619d878090fb594493c485784123082371c7250dc51d2e25c830d0e9520e60188db2901b006400f808a81ab013c06a480b83c63d2a3eec3f125791d8e188824e8d87126c5c646b5827e556a354c4a50531196638086588d2300f4302462994220c82302c593079d175e5858be7287a2fd22d5c003053e1214565457d89162ce22b9c4830916300a2acc47b1969144e001829f264a13e456f44658b561192283c507082634aa283d121080e3b9a280cc49165a322470b8c9089d339342298eb089a71efc28386ee898f1bd435344ab863234b492c44a7a09618c4826422d845a0ff2234c2992b4911862c6836a835b06b470744498d6a438482d82d11fcd0ffe318880a87f739bc1338f8084bb317423e8c64845f4b1cb2a420f9bf22a9a0d5d0271e82442448890ee83532c3c76f825d21190696146896a820f2d5c27440c7965a12145924075853e01d2042c01d07fd01fe079828f01a6318a03ac19118f5017608380a30a26134a001c05d0256031c001820f053e4a84042807507160e1c3a98543045e4eb203cd16f262a062a02ec1a9010a069402e80c7000604c49d68571041e1564450818a80bb06a404281a5275a15b403c80df05360a4c1288085275a15cc2b8856f053e01d403f8079018e000c107822f024a12fc98a83fb089247ecb158763035621f402e43fb858a0feca5d44498ada36540bc85730ade0c64304800d17661b5c63d90410d8508be2b8818b029e05540a982c30c1200346628a93202218c466041a5834a131409281310352037c117845907f701e403f8881044622ac0519301073e1b0a117c293053606a406f81a5097e13140bc8131018e000c14f808500ea0f1c03c820f045e18241fd91fb0e02175c0779227121e239448e891f0d52240a1fdc131198a13745d9893b179a1b5c3d59314834b06a403f80c70006083c0c58153034a5a341bc82fb2772132c22b87dc834b031c107818b02a60554001829f0352021403a807f02c20a6c149860926f60fec22b81a50fb90fee66284cb10ae32fc2a788b8845f2da42308adc82a30544aeb41ab88d251ec34891fa8353083c0639553031d06769af894a81eb08bc0d540c7853e0fec042807f00f205f407a812b041e173c0ce82231c560b9c30285eb018e4eb42a28571070e0df480191ed058250a41868629076212e20cec3fb00fe083c07a812b00f20a7c042807502fa000c0d493ad0ae606742f584b702164d741d681f30716400a0d4c12b117a03bc487838b0352240a1fdc0f502562a721b5c36b20ae162c82c436b8b12161c2c2905a86073ac474282d31dd109f613e8e7a845f0c0c1fd840b06d506ae76e81ab045e412a0d5c1ab05a63aac20690be81eb11248ed80f5077a060c67d80ef1302246a225d15105a64372224c0f5097e060c098820f053e0eb47c38cfb032215e42b980ef29f6245c48785db09d63b0a1fdd4cb1dcd0dae81a912105a64302181c409082a06ac13ecea705a63b2a117c2d321a5073e828914d05a6435a0d6c4832ae906ae6e18415081239ea0b3c22f2ada39a2081cee71cda0b7474140f5953a021407a84b700fe01e40be820f0206)) (q (ReplayFast.packedGroup 6 0x1d1c62b839106fa071c1de91a70f4906ae8848f431a1a40a20b8c1711e8207b481341718c6206ac0b88f368357090c68680b1125640020b8cc9f1e0a252c778415b814a038406f807b010222ac06b840126fa0a4c9bd928b281e16c40b882c91b76024c11081cb16be06ac0ad8d0d1e6e3c947a183ff1e7108860b8838d05360a7c39a8293251605c41c6937b0ada15d456e81390b620204110940f00f636ec97f83792b26037c238829b046602940318c6711c208dc001829f11be316c6bf8780846f000c14f8c071c822f220b8c0e105264a2c2d885770aea503c9bd807b2b264df411080df010208dc83d844102e229bc37286e91a8905c612980e105264dec94585b1010201ec06f937d0aee08dc110907b2b26503c238829b053e1cd42a5817108ae0f920b8c00301c20a4c9bd928b0b62020403d80df26fa15dc11b8d9701261df4ac9940f08e20294455829f02e213746fa94ae82e3000c06b8a0702e2254483490ff204611540f6425380060384149937b251616c4040807b01be4df42bb82371b2e024c3be80a51156035c1c8874704a63cf487f902309ba114c0f6425380060a7c0b894af128218c47084237844235ac0e582371965072e1108d6b06261eac014419f84a615dc163415ba0523c1480f90210c622dd2052c29b0006219c548819f0466072c12e80a502b60d2c15b897105262f2ca0786430f764bfc62f81410bee09be0fb927282b7097414f800318d2029455f85c10e4e235446880df033e072c1cb82330ec62a44433832300c60a4c0ad8a872516503c306856d0b2e0fa44b892ff0c862ae43db87b30f721a043d388610dfa09bc31986b90d7a1aec2c684770ff5029612e8003010201ec06f80e10ec6219c4608347068a09e453492c303e645c405283d70bea2baa1ebc4ff000601ec12e8347068a09e4534829f033e072c1af829307221cd463342b781be01ec0cf95932c4611c213cc25d068e000c1a2808100f6037c07083231182219c14f8c6915221d8c0cf81cb0e5a0e5c93387e90fc21f7c13c802922e236ec978867b0d262bac94586bf107a182c57083d708dd09e614f800318d2020403d80df01c2067c0e592670fd21f7c3f0825d068e0d143b1872d056e2bacb1b834711c209e405242b78faa0e5c43386bf23560a8c15b8aa907af108449442b790ce230419181f3063a028c33d8a3f107a182c4b8425d8006020403d80df01c2072c3b18a91053e31a443388c10646097453a82b714fa1a543be815f1b760a8c0f9887b03264b0c53f8a590d7e499c98f8368856f0a4c001825d15061a0414f8c690e4e29d406f819f04661d8c54888670646056c536928b0ada0fa453d88390c860e3c3d98a590fc2499a12ec003010201ec06f819f03960e5c119876315220a7c6348867064609745c787270526056c536928b281e15b41f48b870182190c3db881f25fe2e2427986810282135c14484930d721afc5c88b8b071e58dc0488af70a4651fa12ec20106920a7c0018c690e5a037c0cf82330ec62a4443383230526056c536928b0ada0fa45d786430f661f841d541cb8006072c12e8b8116ee0d2453941cb8006072c12ec00306f22a420cfc00315220de41eb819f0397072c1a2834b1865072e55883471559067e1eb80810646000c4338a9102ae01ec3b180290be2526c14f8c69072e067c39385c106960d1ca9c8ab90d721a040e5883d10c218cc2fc959f056e000c271946c83970d1c1a5860b0c1a25c40698a86833f0f5c2f8800310520a4c14f800318d2072c5e5860d0646219c548808102ae01ec3b1819f0ebe567c3c8831b0e22119c12e4791957e2a4415196850bed1d7e6ee85330bef0e2c59045f591c209e621a875e833f0c8c0018867053e31a43908a9102ae1d8c01480df110a1f549bc867b06360a8c9ac91ab164231840cf88e104f1072e00186b9053e31a439083d70646219c6bd860d0bea221444887d526f21fac33d83ab0636072c94c45f580060f5c1a285f1152217d41c58fc28beb0a7c0018c691bba12561de959e87af000c54883790be20f5c5df8b8105262e3c14f800318d21c84541820107561f841918867152229b430693790cf60c6c151887d07162c1213cc43504f10f5e04083230006219c548815700f61d8c01485f129360a7c63480df0e4e223c53a8b8917221a04149837914da2ddc1cd860d0d72210441084d709b222d41e8890d1212219c17e85f70bea17e4acf946d170e0a241eb953f0f4623843c88495171522d635c872726f2218444286330d3e1b7a447c29f000631a4393832310ce17c4a4d834914fa1a0441cc003150a2a4414f8c6905260de45368a730c1a4de43f092628ec703bc65645f180060e3454842b780060a7c2f8415b856e056a3afc003053e09e6acf8c6908ee25c45d7403f801200fc13c873784fe09422e4c7090e02152c3b144e18e020c3433544478e560d1ca48440d891e270a1b9c48d18810abe0ed81e9120509b64b184e0816b003c4ae834713b902ce51a84ed145d01c65548a11063d010602090df00e2103c86a4071a03a01c401a8f34811b015420c808880e3407402090df00e241b412d859b0b124a0c020840d21bd01b62d384170bb5010602090d5098a153c86d40419f5e01c4836901d00da43240468eb304b2010c79a80db088e0102046c0b30119) (q (ReplayFast.packedGroup 6 0xcfe2bd83ea8043008419f46b5802238da270c71109c1023601d808c8ce3015c71c4473819a11ca2bfc0111a4d08261048a5b000641d20dcc223037112ce00e88e087d715fc25942858e460a1219fc01507d505ce19f81728c67169c76840df8d56037c0ba91690e1636b2305c42920e517de35086e08a2b00d478e41e797e2145423f81e68beb10244a5419989da2dbc5da819916f915662438a628a2f2dac5b04513887e345c21c44e392be306c60e44a38946439c2038ebc894710142098eb4893b31d42938c6e87ef145c7e641758022128c0018f5502ea0fdc97f417580220a7c14d8c4300062b7c2718175068a495c24e87e50efe51820bac011053e0a6c621800315be138c1a2820100c6495c3f2877f0a261ad40ba44e38006128c27180030022571ca44829f01ae044c38888c689470a7c008800315be156414d8c43068a128c2ac801105360a7c0018adf18860d14abe45eb853e128a2acc01100060a7c56f829b188608042ac806324ae1f943bf85ea8ab32bc424585588bd713bc94245db841617aa0d9c52308b20a62074c0e9280e06ca2e5c9ab091e2b2a2d1c1b714b9165e394872f1895157e2478c4889bb10442078ebc88ef0a640a843d7853a2db20f6cfc91f8d00fe01f8477175a39c40f684171f8a01147ed8f8307760aa477f403f88ee2eb473883d7007e11da0f6c477175a39c42c981ed1fb610447c184dd0bb6168c2d38fc701ae044a26ec477175a39c42c981ed04b219c47ca447788ee3bfa26bc63108ba4dd41ef885488ef165c7388f8309ae3f3c26e84191f8a11dc7f344dd9fce135c8338fcf1f0600d47f285890c6251246b391a501ae17d226bcfe503da3f9c229863109ba3f8422b84d70bee31c226bcfe50b2e39c47f3863108a63e0c2c484d689bb11447f285971ce23e0c2c4803b0c62157c12d8f9500a6022c26bcfdb0802106426b8fc509ba0f7a2afcfe50c623e0c228858929b6180c3cb855f1096172c2fbc40f1fb517d62cb8e711f063f9412d90631f29165e7f38fe51dfe3e0c2b8c2671a861e5c425841306e115ae2268d6686274afc8d741ed9f3e3f9c2f3831303da39c43158eff08a6592c7c1431383da39c418983d79f76098c7c14313862600fc7f2431383da39c41338f8283db3e0c5d68fe503da014c7ca80551f8a18ac189825b0b121674428879f27e23bfa0f6cbad1fca3e0c2c4862b03da3f141cc84011fce3f6c77f845309ba0f7c26b41ed9dfe07b47c18bad1fca0e6420083d683db2eb47f28f8304b63cac7ca403f8ad63f9c5d68e711f063bfc7cf858d03da114c06d91e9296600fc3ae456b9f3e3f9c13f8bad1ce2480477f42a7800615aa0f6cbad240639c201fd18706be025c5d68e71005a179c12c81ed1f2a0b242d48ff10082503c01f82a71f8a0edc1b3456d9e2a1ffa26ec453076e086420085990c6206ac26b884b0b8e1a8c34d84dd285a214c8c3878f1f3e51c49d186bb051113762f38f9e89af21548d78f9e87bf16643f8884b19720f7a23bc5e508ee39c45d68fe5231250b223bc03501b623a2220c2c906b90ffe029808a87af16249f8879710963f9c1b8c5890c62114c8c68602862710247ed42c795324fea15bc2cb00810aa606d84110e7d01ce2cd807284f3036c47e425d87fa11c2129c0610e8508f62468a0080ff078c0ed81c880b303cc069805900fd08ee45b852d15d908de91a87ff1b3508a66e28e3a844f139460342218416000c1b0808300fa05f40e285ea843f0d846f48cc91be1072e1de8944838f000c1ae4171890a31a20adc475090a2d02008c00311420042052cd9d1e1501c601a93d28023056c05280031156138c00890e921fe41e47a1910908021ec4814858927e21e543f78755099a1592008c00309c601c40ad80a5115610040088171216e419485881ab201d05c60088453043e035c0e583b7038e025c0b890771fda18c42c285991a1a00d405882a9193105c604b83b7009605c4813803503da08f41538c9882e318c42c2823f035605c481141cba1ce41bc80f86310b0a166c12d93cf29b5071e82f90a3200206ae12d947680233cf479b81ab089e3cfc261801083573d042c286311e2e05c48d78f2482e3166c42988550fde212c65c87548163179c8ce91ae812718c481340818c7e087c11d878b0f8e2b1a038c00309c601c203dc03504b6380a038c15b014a22ac14f840100e201ec229844f193e3d0479f8631098625445dd407ba2123d0c81490790f5e43fc228858927e244143cb84c310964cfcb3b401188a6113c7a08f371e7a3d1479f8011096e3cea038c0a50446056c07080df00f6020445580d702e20b2414d83bd03561b5c64f8d6b0052024c03881f30272071c0e590a320ee439c8139109043a179c1db85a1044e089444a80b106be1d7496d82c4839718c43d741c78592000c031829f18aa2b5c44c837109de32820d5c29f01ae2e940d5863103963d0c01a81c6839740048148d31203d071e2c494b3214a50c484e41aba1463d048139567221101c611195070146523c2b8807082e3035c4558003014a056c040822300f6037c07082211ad600a40498401035605c40e381ca84432f046b68def1a3e08a46db41cb81fa0bb44a69300838f000c14d80a50446056c07080df00f6020445580d708020e84547949b0052024c0d5817105da) (ReplayFast.packedGroup 6 0xac4cc40078056001a303c02b0ead17d601586068bc300ac38d45cd8056193a2d1c02b0e25168601587048b3700ac8c04569805619fa2a6c02b0cd9142601586508a0b00ac2a645038056140a25cc02b097107ce01581f289ef141492980112ba5131e01587310d8a19fa213d313094a55e220dc02b053e0d8440b854d1e510ee61dc8939124d0ee6246892685970b2c16b8faa87470b6401f43a1805638a40118f2c873b567c5c28b6c849716c41254359922a219a198c0cd02650bfe17f8c7a858f3c4c72d82591e410aa61da818106b909e60158ac50dca42a212ac1f903f62ad40018a1e845700ac10588ea8453050439784ef29d1089e27b955083df00ec02a41eb8c364c8471841e58dba00fa036c59300d9077635c872503ba0c8c6af41dda6de303c442810d0faa354417d41c98c3618ccaf541878b8a111a093c4c70dbd02763058429287500c6472939b204500ae04e802b00621eec0f581dd0e2a12dc27287c504550276262802a80871a7c01f402b805600c40f5870f0e321c1c0ee8715073a062c2648131025622fa015c02b00621b5c3dd9577045500c60158bc10062500c04e8d851ad2010c01d84bd00aa08ac6bc873b1ae1010e2648d3b27be00ac6c28cdb1a26130c7fa8bc104c2010c093822a813b00c404e8187280613240158bc1073a33446978d1b1a1e027c0b0862c830f00c426181dd099207940e4871503d612f4272809d030e077411587bb03d6335c67e81890b45061e015839d013e000c63b93f2813b00c403187bb099207ac0ee8715097a139412a822a806302740c38031178200ac71f825b073a07bc685809f0f6e000c01f805527e608ac702862b0be907be721802b1c7e2f042cd825b058d00c60c38279013a00ac1548331044e34040188e3b0452457c3cc91ad04f200ac0f78e330f4234ba0f7c02b098a12dc6ab81ef04550cc60158bc104360e7404f87b702c2355c02a882f0fda37fc70c8795076e168411493bb0f1e18fc6ed42a9830e09e45e0839d0b36096c154809f00062f849f9822b059218ac34e93d68553061c13c82a919a20d6466b82dd066234121acc0351782096c2848ce527220b4c3cd88470f724e32198c0350c62114c19842a9830e00c45e0804304b6166c13c83a1073a08ac20a869d0bc21734164884f06b21d6439c4187830e00ac6c28d8d013a1eec5e083a1074601541158d710d3a10245e98b9c830f344c6c6802b1b0a2f0466d8d89005a061a13cc02b0b123642113c02b1782096c12c8d0083df109c70c41878c6209e204ec1eb03ba00ec01e81890ebd00ae5d691cf0055002e16e800a80572eb40f581dd0742027411381ef0552334466b8d050056115c6778ccf0f8e0b740c388cb1a1500ae5d682a919a207bc2c987bb079e130c25b802b19e50aa60f78bad013a089c8ab8bc104b20ee42c682a91a1e12dc69284c30456457c2138d36855302741dc858d1782096402182a904550ee65e0809d04b207bc1138d5b098612dc1158e431c3a163c213841a873f114c78e41efa7e62eb43dd871903de0e7c68a83b911110e7e38783a11196205c04e87190742232c5d681ef073e0ee636d8470873f1eec5e08889124a09646828cfd0dba342a113c70f073e0e8c1ce84c9098a089c150881705e60e4c0959410844f2eb42c987bb03d61c5449f84bf04563a342218226813b02746c44099877202643e1409d975a07bc38c809d231607ac0ee87151a263e8466d8d6508a647a43b3885d0ad2131425b8457045606242728dce8ad3344c3dd81eb03ba079438a8d8127f2363426484bd03923fd4115818909ca297204ecd890f7631ac516809d03d61c3c0ee83a10e2a15a422b86b7102e12f446584e5031e4cec11546b78f7631ac2b48457124a1eec04e83a11b021b746c688cb1a2a22222b4c7bb18d628b4315931b013a164c0f581dd0e2a0e745e684590456062429184b70a6a150c2a084e5148e24942b48a5d24f21c9435b8e170fc6217c7d08d3b22aa35d444e8d668f8f335c16b82dd19d2364c68547bb8f8e34cc3e387bb00c61f9c68f8e8d11811f9e3e387bb08022f041d0839d1a2616341ad816111491f1e3dd806327c61eec06d87bb00c6473c0f587190e0e07741d08715073a18e420b822b09ce1f9c27e47bb8e321c1c3dd841708324f9a3ddc71903de11c43e387bb19a11f1e3e381eb03ba0e8438a839d0456139c6828453180e1f9e3f38e8c8f8f07bc38c84710f77107463b801103951ee634e822a80f71a7403d47b78306027a3d7c92d1f111eae39694f8811322ac20e808887f3014c71e801107f1072e0e58a2c824f00bc0b481268f4b06dc77047a3a87201a403589ac8f230a7c0018a808f1713b4aee4781889a46ca3b1c4cf2cb51d7e1ce8a168ebb07ec04d475b90b236a226bc58509ad1d3600880868ca7194c4e04279882609e2037c0db005a1d6c3b3806f00121d3202ac0550832022a07bc3b701ed1bf618789988de30e8434a854c898f1bc426343ff80760ffa370c4530d7f3c3c2278f630d7e113c7b186e10eba3bf437e87ec8ebb113c2628f628e8f0284704843c8dfb16342138f5c8dc3130c7b446bf896e3d5a35ec2ef1cd5002e01b841b2732002c3ce45838b1a109c3f640018002160a213c79b108e1e7401b82dd0c7a109c67144b388a630d21f5c0250965)))) (q (q (ReplayFast.packedGroup 6 0x5a3a080d2d30f1902de59d80b7166a040457d8159053e270c0a58a5f09e601940ff92850efe1f9404d86f6829702dc59a810104062c6492b87e50f9e2bec59d868102b20a7c4e18191040e111c0c3826102962c4423f8b330c3616dc24d922f10ca2cf40da86dd161a0d3c87f418782b22cec0c88afb016e2cd4340829f1386080c58c8187164a040423f8b33259a186c24d8523040e111c2de85b90b6e495c3f5922f072a1ca447888ef11e645e44328295167a1f3458481b50dba197436c92ef086a02ec5869287108a34743088fd90cc21de2101c29d02b1064605b8b3509da2cea0acc0b7166a2cec2768b39081a2ce40808b3b016e2cd43408afb1baa1b3c43f87eb0f86040434496690e42270a080c15902022c420accb3b066a2bea080c10116322cec0ac8a5f15f60d0458681310c7505663b18b3a82031dbc59d40b7816e2c94246857d053e270a05bcb3b0202270c0c88b1902b2297c1a484f92c02123c3f2847f167221e45998203162202dc2db821284070f9c8da81e90405084e08089c303222c6459d815914be11fc59983e72c021f943bf934100c6107a101c69522b904fe1a58683268204fc11a877a83230a7459c840d02030a7c0c887031c4604020c8cafb053e0404711870b1676000c52f84f904062ce4393801103225774291829b1632155cac3865b0ddd06460018a5f167620ec3f596011632084c0c847c385362c62390c00314bd1bde14e8b188aaf08041a495270fd220dc24584f908fa155c14c80e7164a2ccc59a83e7094a58ca093c7210dee21e409386a7111a1be4aab46f78e42218c44586f68ec70d2c57d415982b21d8a3b7c34715f51d8e3b1962b097e1dba0acc00313860d84041847f16664b941f3871102b23fca3b7d28f0006270c0aa847f24d22cca3b1c00313860f9c23f8b328dbf1cc41e1888683af075cb2c456380060d8495e85a715190156261805519761baa02ace91007601543898035098a12dc36f95df04ae099416c907d1f22158c84146df896e1314748803b00aa1b7c3a287af04b6439c47d90f68dbf130c3a286eb20ee1b7c748803b00aa41bc2c784c5096e1ebc83882dd01da18f43b18ce28e3346249ba46ebabb2442a36fc25b242919d6832825b216d193e12f8ffc8c7708440a98e008c431fac42244b1a3f6538a1d7c4b108020a7414a933b0c42100414f808f0f92219c1d7462188020a741ad86db2a2d13ae1d682e7271512c62009577053e023c99d8295053a12241ad95171e5617a2244c15d1d210ebe36d841108063ad21d1c47103d2139a1d0d02d0f850c96262863a842f085c33c4317997a13ac27a8ca285df0a7c1b08466858b1ca4356425191b614c42948a54847b1234243849c845b290c8534223864a12344fc41e785ae0e8a0adc6c90a3a12c4b204113847a079a080c15b1bc502461778091054e0b02048c22d0cea044c32682ef291e1bb437486e504460b041de84bd053e000c14d8091075e46841c8837f05260b14548801f020209446e587ff1d2215945b18b0121f508b608980110581044e17783a10c4220bc18b830d09121934177948f0dd21b94160829f0006193c99d837f058a007c116829f01ae1bac19581128c430b0437480030c9a0bbc372862106fe1c44162801f0202094418f83ad131d1886111936889130bbc8d0837f113d0ebe17783a186fe4e9a178c489180d0b061d7864d05de0dfc16083a1105e0c5417883891f1d0ebe17881ca87431bb42ca864d05de0dfc162801905e2088c9db95b30046516438c86210dd20e84160889f2342007ca9186df02020e4420f8d73075e061410a471988b20f3a36fc2f10dca1ba42b491c485e31934177837f058a0b0444f82f10b2a523c37686e90dca0e441119237105e1b7c4ca85e3107a00641e783150d2a18ac08080230daa0e243b7841d082e063454891570e32254c0b688411176243c87f4841980e2b542298e928e33063438c8c0721022b5455584fc8e33063445d8fb321f61c6479e476f844645e43b78a10907b0b0434983bd0bba314a41ccb15138109462a5825089df38b427784f918bd20be37486e5097120a64408d968457054c115482192f212144b742d3a20e409416990b4900f12fc8fa851c8ff716442d185808fe315a42ee47e796ae4cc2199c33306963a92199c33315b11f461c382a084f342a437482788f8f3afc2298e4e8f8b3c1422990288f874a3c23847bb99e2205a3dcc205088d1ede0958dbc8f4b07e429547a182aa082c11589032395061e10281868ee71cacb1d875c8ebf164c2ef87310eb31774372856882cf1dcc0b347579e2606dc82a474b93221d2c01f82d100811d2e16987d08e37163438d473b90a621748c3879f28e2428c74b8d4320011ce673787a51cb11c6e2c5902a8e3306dc52c47138e26327a38ac71504ae099484947138e26095c1328f1e8e2b415c12f8ffa8e273c3c12f8f008dfb3bb4775825b1df900ae01586fc8e1f00ac47f419f8056067a383c02b2991088601582208adb00ac2b6436380560d8a382c02b1ff1016e015805a8dd700ac403426d805609b236fc02b0e9508b6015822c8daf00ac73141a580560692365c02b17b91ade0158f328cff00ac6b7466d805632ca0e2c02b038917be01585ee81f300ac07c465180561baa327c02b0d9518ce01589688c5b) (ReplayFast.packedGroup 6 0x56611d8ab500f22b5c53c8ad92b3e17040ad865b0722215c05b847d2b0e1dcc568868302b22a8a0adc07915ae29e456c85c10476567c55a8391016e09541628ac308fa2b440ad839d15a64f2cab2439d9c46580c38893ab0c3e12dc5ff42c580f2122c56b423b8536056e03c8dfc82530f9c70540f9872202da03cc29d2b3e03e414f89ad08fe2b4430d886511ae03e403c8ab50252126c291829f135a11fc568932f0476068c8b692cd078a0f0c67889491dc60cdc219874707d104a603c80f9053e4f2cb368da680f30a7c03c89ac81f30a7c4d6848d158603e423f8ad081f32ad453c829f135a2b646ec87e510f2567c2db88d70ba61754094815b2a86126c07c865b0a46221a0adcad902b20d6c016412995b21cc407c9609279503e655a88d7058a126c3408523265e08ec56981a302b501e62468ac280ab0a540ae402d80aa164c1ce829f005a31ac1e7861b08e2005407c4055873a18ac4c5829f00aa00f40168c6b00f224fc37b861b08e204a42b7874680ab0f5c14f8055005a0634113832a87af0a7c4ed802d091a2e4a1cec6db053e3cacb0d8e91053e586c36d8f2b053a314c1ce800d09ba2e4c016c02d082e314c795829d073a0f5c006439d873a2fa21ebc02d082e106414f8f2b07ae4f2c1f38da687af06342648cf10256131440387bb05323a448348ba6805b0a7c10193b507ae00b4236818d16ca46d425f800f2c5641fc3eb446d853e080c9da83d7005a164c315898b27960f142548da687af0a7414f959f016a2d948da420380aa107a03cc2ff0c3601e423880d101f30a7c76a8b65053a089cacf800c80f30a7cb0d86db053a3cac5f48e91001a54d45d3405580761b4cb0d803b06c201546f489dd0cbe46d202ad61b00760d8402a8c5300f24bf407c87d7040641fc0074333a1ce1a7487542199a062192101c5ab236903e601d961b18a601e41b0800d01f2080c31c8733016a2db45f493471fe503e6006928d07ad01e61b08da1080e5364028805327960c7c199800c80ab00ec4a2931900aa37f4203834b00a2013c006926927950156b0d9321054200ec03e807900aa080c9458a3f049a11c42d880a1105218ea02ad61b00760d8432f932105420e24108836108da03e421a87d10062015423b4079ac364c841508389042201f401d83610b2a132426182190c76062c03c937b28b610d423b47d7a15629023e6c03b080d1f0e16d82d91f011ebe2468c488f472da43478e1a8f1b1c244c9831d05da1ada3bdc5d31a811de631a87fa8edf18f426784a08ecf05ec0c081f28e7f3824014873f23151d8e3b18037006a3bea3b1cf0d00663df23a6d52b006e371a3a2d62702e9187624d8c4c85a7187430c861b1b0e4bea036c06d05a51d0694495950c711cfe05181f28e434cec00640858872021421d47038a7239cc7b246f79c0e57ac63546d98e4a58fcb29450d8a1a49422d6d40f0b5a11c2369c2ff0c96381a0cfc309033d197e0f181db0b56181a254d6330e8212a47f9464b853e587a140c28110a90866654846d0c961934405419f80fa0614126828b0e1e08640cf4603885632a20dac1b5146916ae320895482d705ac49044d581221352203c74d01150b067489576820b084431d89550209086603e80830e8506d62478c8e810f000c2d58ac280db0c8c15b9648801b408c0da90fd0b12428479e8035043201b475c800d21fe18c42f38453047e3c74301824310a6216c42a82c901de1d140d891870eca212c029803b03de481ca388071011643941af827f01ae10041db859925164dec04380b10b8e15d456d8cb10cbe18ec88082c1072501e61b0807904220a820dac06d175a3ae2036c06d21fa018c016406da1fe408c2b88f3c805b00b479e90ff1d72408c036800d036a48d445d402d9e7a43fc2298eb901b600b431590230b1a348c850406d9d723cf4aaa840701b6439403690ff052a114ca07902311761634a5990a0838713240ff41bf837e070c0f946cf8e561ab443f87eb25cd1aee8e38d470876572c9e881f280cf50e43d1806714f11a8e105812b26c91a6e0aa92b28ad31b4c2b446899a0e337445846618e561c9466545b9a42e21b228ec0490a3912e636b866c86df12e41b785e08afb503cad2455794761234636449789062cda1b8d4db256a0dc2223c2ed29050ade16c82b684c3274c5058260881b05a446f4355ab4631f219ac5a50a990cb6a7e846a85130d54793426193c6289c1968a128487125c8d742138f2a05da0ffcef11ee6090c7db82131cca3ee401d81ef1f6206ac7c4805303fe022a121c213175a3992109cfb91ee6163422982131f6e036c7cc91e929661d9c12c885d1f1246bc31587d68427084c7dc41ff9f7207fc73282131de107fe2db83bd03fd084e2b88f7284070a34ad641ff88323ec47dc840103fe080c778829d052a3edc2cc8fb30c6216147cc8f73048608fc48f81ab10a6216c42a87af230e1d9442583df02ba51c49e985c70c2a21bc93a42039f623ecc0ff8ef11f6e16641db86310b0a10044c48f991ee608fc05881ab10a621548c3884b07be51c49d185c70d761a6c351828883ff114c77841f783ee079c78c41f79cf2518c72e41b581b616349f8873f0f3a00249f641878716061a0c8c5930bb9061e14e8a9082b34f14ae18226829701940fb87e50fd21dfc3b481d51a9e)) (q (ReplayFast.packedGroup 6 0x598c5de40c5874a000c63484a5074a000c1c6853e8187030c5d2851d074a000c1c880c5294a129436140c387222ef448d8543018615fc0ac8791173613ec1a440c5977a1c943c8820106fa2dfc48d84f907561f843ea87e50efe1ae4106838b16ce0cec14980c3018a04342e78bb702ca1e4a062c79116ce0cec5bf83a5000603140f9819306d20a8c2ab87b52bca2ec22abc0030cfa5282062c791000604e40af94a1284d030e10681e30186031494e44f98a4648ac252c79109f205621a4c91b2456149c0d680df176d05ce14d8b8c827f0ef45d240e784023e2c04d409d827e28dc14d813f146e0a7c648848518ea31341a484f90c3a039c2918c870aae33b4252809c827f05cc2478c91090e31d409f8557166105ce14e848f192104fe14f8a3709f21ca409f8c8d284220d441d877f0fd658046268b9f069601940b9800d26822fec1a68c22827f0a7c51b847f18fe186c936842917aa11ac1e88b9f00ca3ea409f8c8725be308a04ec29f013a0fda2b9c2b50215155e1c5816109f231341a4853e8a1f503c0f544cd891a122c4d944c187ae4dea1fcc039080e1c1421143dd832a1ae48ef419982b206640f8421388a63d120cfcff3039502360cf905b011a00ec5d6808b22a2014c287419f975a154c01d808d1eaa000c0a6c1ed2c3e2222046d05b083a084c886808d030600fc0b0801106c245440cf814d212d084e191841d22a212741328158833f416c0be8183030a01f401f91490022100420c8bad224645442a8825b04261fbc8ba84c10eaa490446783dd08b6133489a913d04fe017479181f2811b2eb48a8905b033e425c12d8551002210047b58035234a1e543cb87ef10961674046912308fa13020cfc3f9007e416c5d6915100220d842ab8161029b067c020844901d60fe40a6803e8aaf004428dc3610a35154e24e81588aa31634acd433f87820cfca9d452f80060a7c4e4426984d209941318e56829b16240a642db8d721d2207cc74b01f20b6416d452d9fde3dda063c5990b12031a28ec51d072214b21a1c34302b114b6296852e8a7f0d74006452f8a5e121c4f2452f853e14b42428bbc8a4b0a7c0d6451d8a5e149414f851c8a4b1214581451d890e26e228dcdcd1b4200ec029802889e349e4413927e89af14cc96494b68957219c1ad800c8953588c20f43d5aaa6372a182c7ff07a903fe01180fe855754dc91c95bf17ca17b20a1c2ab02860c1218fc7a3063d127699f89570019125e15b964c85df186c17744778b1a46ba015c1e1005503de10d80f687d7005c1f5433f8d1a0cfa202c72d0cc10f7e0488c24811300ec0444021803e0082074c40507bd02c610e80b0812b02540744473805e18ba11bc7d9046d11b6243907e87e3103c26b43e98e2a1ec20e8c1f903a10f5e0a984aa879f0acc18c432f88fe325218ac66b062a0dba16dc2cf05b63dc212ac429147d069e375825504ca193a099c1ff0266099412f8f6c82673dfc12b8f9081f300fc02082cd0e95031e13293cf0ea102fe14a937a810f344424b8ef480f30d8451683c70852069c6f583c9207501de1c680070a4601dc214860b013a4b843858623094a147c6ca804880ef0a7c291817507ee14c405f813519a5001e03c829f0a4603e403b8133000e031c297829b2ab2021c36285510a9e0e345f78cc7022a1ed40318c6d047b129428e41a3812640a2099c079053e0fa40038483016e01e4001829f09162b5c03b80f90266309c197960500f20a7c241848b01f201dc00380b70266309c0018ad70efe51840d641338906122c14f813325be3282099c48300060a7c2458ad704520e342b94077800e01e414f80770916120c6574077800e01e414f80c717e6358a003c079053e01dc17f80c901f2148c0d183f1086a001cb13870b066e08f203bd5831041001e07c82ff0a4601e406483f1086a068c38380070d8a14fc19b80770af208f2003c2ff0a4603e403c80c907e208340d18007086a0a7c1e7958302650f3e29182ff01f201e406483f1079e0f5a1f8d18b0e1649ea1ebc20d0346001c17f8435026704cc2e743cf92fe14b44b7423d841a17d49c1407981f20bfc2918e0700f21b1430d92ed102e10cc1b08f29098e086203cc2ff1c0e0d8407c85510aa6153c2918079091a121c63a8531016e08f42ab83cf07ae0f4414e832318820ea43f2877f103e4a4460c83f1069e2bf21f8c32301c6019c94243d785fe0d8470381a30c3611c423981db01a24a721e7c02d1c0d01e603c852d090628da03cc0f9045a381c1b082ff0a4608f403c802c847b068c30d8cf9094a51a428d87090dfe10d4b16813307e21b24b1e84ca80f3155c2a985510a46381c11680f903460a7450f832307521f943bf8a2b13b613c4938807881f303e41e7823d053e230a07cc46d053e0f5c241848b01f2329a236c3d70906123407c8a3c87af0f5c63780f98a5203e21f4c29b2ab10f5e24384850a4a28c414f8c88879f0f3c242852d090632421e7c49d091647fa1cec1d903d219b2162c3ad1e7d0956655905884771afc7b3415984762eec2458b9d090a056211dc29f13c6121c5d3829f13c612341de8b9c82b30ef45d340e382b2038c997823b156a48ac03c8ad7091e26b446f848b15861ad49e540e380f2237c03c8dfd041a0324071415b8a12101a071c07915ae122c07180111585) (q (ReplayFast.packedGroup 6 0x287451b84f1146113fe8fc87b72a1513862c7855086774c8419d4427884e4cea0adc03b02b5136ea4d82e71c4d1296003922a837f07cc0df90130641113e75f91091c6a154a20ec5770b523352083d5370db6041a206c4ff11da14a458343fb9e22099c7b343ef87f63f8a1f0d3c320b50f569a88ae886b3300433c43498b7e170c0ac432585e6460a129c299077a33b20e3c3ad05e6164c5d6803d0db6071c12980fd09c20b3ca7588191b71094e17983ad06ba05ec095803d02421c0438483252a160e4c0f18252865b163411840018fda1e743ba82dd02d20002167c6350c6e0dba136c30926f509a601d937b00a6101c001863b054108de04b92dd28e1084e63481c3891617b20cfc6af0fba4edc777412999b237446f8402f8f8e04dc25b802f008b13140ff402f805e05a40948f3b1e6e133c0228475090e48841f04137826e114c2289104826f3d0c2278f3e8253114c874856121f1002e38d81ff0f8a1f1c10981691c26002a087c195094902be1348e44804f20342d08813035d009680a82cf209d006e0578389083a177c1de82790b22107491a819f29360094455810f065a003405786730cee0d2432d85b7046e006c09488df004a09e4455832d001a05a40e1401b8036009c09b83d4846f0e44057419f815e0e441a4802504f2043c00683bd27961074a5782931512183427788ab0b2248d42db8a5b10d2114c1208564821f02bc33b8349152100961b08025083a16442ec82a10b4e4c844a28591083a17642d387ff0bbe0d2413c84430782043c11b8127980e0032057cbad0b220f7c1ac819f015e049c20e81e1152e4712093c5b70cb60d24136835904f2164420e9235015e526c006832d024e0be40ff816907aa10341ef8025078a45cc48b883f07de136c4b243d5918a234c46e853f1199049e1ef86790726539c0f08a4e815f09e4196800d083a02bc0b481ff05f2492a057c35904da16441ef841d0692196c0578aef14d22bcc55f87ab0fc6217cb4b8aeb0da22ac429882da815f09e40068359081a09b42c883df083a48d41a4865b0b6e0f54393850d0d4e21fc3f58d2115820ef409385f9015d143633d831b128d0f565338ae50a4a2af21acc41d0702492a136c41d04da0e2c286426d975a16441ef8025083a48d436d84bd078a130c264945b00fe334c0308361181908de20e834904f216443ff923506b1067e20e834904f2164411b8866804b09b414d857f004a008c00b841d0b2253ac0cf426d8b3a09b41a48589004a008c00b841d04f21644a75923510ce0f5440c82a08b3b10743ff440d883a177a136c279001a15fc0128349081a110c60383bd0b2254dc25e826c8b13007400b8406881b162413c841d276a0cb40068349099210340ff45898afe00940118017083a1644a758ff28aff10742d391c4826f05a409b81fe8a7f1a0c3b9441d853e0d842c484bd0afe18dc31a85a30992105c1e2851d04f20ef4016829d0ef602d45af85ef0cf615fc13c829f06c2162425e84c9082e0f1428e83bd005a0a7420e83490cb616dc006832d03fe05a44ad853f0f0916262c883de8b0f24dc006457f869209e42c885dd247216942d3829d0afe0f7c18d457f90ce53c439040798a6a01e22bcce7f1db63a6c72a45578c6a53aa157c0032be20abc2384349975a09e4264818c821747e40854279869209e2085c00306c233848b7810a8a7f1354007434985ea0d2226ac9112826026a1a4c4d50691149634087728693364c14e835702a6000c1b085910e2e174c29293d90691149626485911b260a741ab81530e2e0ef42ab8d93053a0d5c0a98525031207d494786ed0b221c5c2e9800306c257a420d867b0646196c2db83a70fca21e4488853f001d155e6c9829d06ae054c292928f0b221c5c1de8d930b220a741ab81530e2e000c4ae853f882e46d2292cd93053a0d5c2c88153083a1c5a28ec80b236913ee97f893089b3130c22c4403840a07ec4e543d3a7960032196c4c305d33aec2a7800c84fb00d41e94111880222a42c984012a6e18d41968111053e1cc431586d50fe2177436385a705d2110c5d6829d071a2f3c3848361080229942c6855b10ba1e7c26c826d09f24a345b286090caa11c400681130806104413e44f995221c8226cc4bf113e455c07c823085d310042ee85a70e621fc43629537053e0d84a02851308020ba42ee432d8e6216443ac42e98b4e0a7c37b41118c6a1cc420082e9065a0eb408886e7098f164c3f84111853e0d84a0287310dde489c36295370d2218142c986db0996006425a811118210cb617484010c6a0a7c1b09537280a1cc42c887fb098e169c2898635080254dc14f83610ff6169c2c8832d05fd0ba6200875f0c6a0a7c1b087310802164c3f886c70a821c24a9b83ad05d20e3426584d7913e0482174c2e905e6367a0e8c1f9074e1fa43c380ab03a2421a156c2ad113a02c21dac0e7290a01141da44a58156135a1dac725072a582c26c88730d02161c9f585990cba212442587ef0f1e1acc415860f10890da617a882f07250ba617486b686630344198807e80e73d7478580731e3508561da8214810f149404343498c6e1de219dc24d00ae16b20b9c73322f1059613f87c8827f16ac6f640c583c6076c4aa86068187030c06289e1090e04fa062c0c313c212345cd40c382e6030c58184a5018a) (ReplayFast.packedGroup 6 0x4a3c1e3819e814f029c8cd405f991a01b404e8ced00be1a8c053c29f0792587c491405f80da082c3158979013a14a42918205074a048c1d487e90ed21f9440f8c93173e0a7c64385fb0d021ee449185b70b7a0f2430d95f100be029c06e80a926123fca054c0f32b4d029e05c81d32801017e30d83c9041604ac22193070bb63fcc02f91572a961264ace409d853e28dc2438c7480ef34841d38205146901d62ca867880db324c04e8ace802701dc64480d7165a065c0fe95e100ea04bc519806d0422004c1c483770702324461c8bf701b20e5c053935925d21f6c08681d5027202a2053c07500da035c1c08bf7071232441bb8c39014e01dc148821105460a9460f8153063a0c6434986ca802704bc51980771912035c59681972bc201d400993670f061f540788bf707120ddc648815b1872155416292f70f4903c603a806d042201dc64480d7165a065c1c2813106a6056c4118cc080db01b4927807480db03c403a83ad00ee035caf0801307021324835806d17ed03c603a807701ae578400983ad165a030c078820e825f0a6c03a40f192161a2206bc38700e902a603a818b014f0d444cd409980221aaa03ac099072201d47038c490e5e01d451980771912578404c80132be61fa43ef80a708b1026662480771912324429380a9165a01e404c8c708153312464880751466121c63880771912004c1c5837d17ee066c61c40a786fe10845fc8c38813301dc6448c911892004c59693cd09e101d66248003159601dc64480d702ea3244af08b2d0e5e0e345fb8481022a08bca7c401383f63244009800300222b2c04c8c4902ea150c106807481330a6c009ce071466081c0fd8c910a4601dc64484430a862cb40098c490a0213c405383db0db217942c5847f0f02200c212401383f6324451984430a862cb403b8c89032e081c391852305222f44009839b0176026493f954f0a5604048e68d290b1618f407884d123660c042504099840e20b43c481bc802707ec6488a330a862cb406c80a9014e11fc51680771912065c103897917a20e6c0098c15025e1dac416927f2a9e1084249948d159633040aa962f23f60fcc388918b0c820262097c543165a07ec6488a33040e11fc05380a901b22f440098c15291a150c59681fb192228cc103847f014e02a406c8bd1002630546608acb027228b44bc84b72c5613941f987110132049409784668133084476a818880270e6c03b8c890a862cb40cb844303f63244391852312ee25ec41888330f6620943a7885f24fe553c07884930026052409e814719062b2c60f962b23f652fc8dd40138132004c9b7880510ea1094308828683f701dc6448545165a065c0fe8523040228cc0018acb03f6155414d838d18922fdc5eb83aa84031504a2741fba456149206fc20101361f9443c881f0efe1faca428065076901e60fd8e1709e211341ed407780f228cc14d8c4901be01dc648419988523a3c30540df9466000c565817501af25e400886ab041a004403a40778536312429789792456129403b80df17ee2cb40018acb0d8a14dc0088229047a320a03cc0d700f2513a0bac2010e4a0eac3f48837165a2a7c647417187f639620adcb2d239a324200cc00300310386001829f02e2125200cc29f042500460018011249e229c07081ef02b607840ba87450e220064aaf8867001902fe1be846f08860a7c05f82ff0c3600ecaf840bf83320afc03e829f06c2020c961820b025602fa0ccc2bf053e0d8420d856108de110c1c5847b0b0e1cc40068199276a15fa2c8c4530e25161e2378443053e4ed48bc89dd0aff1c4c22983e88ac30afc105812b07164b3c14e860888f70afc105812b259d11be01682bf041604ac2bf42bf8e1a0ef414e838b15220e2c14a829f1b9a11ec14e83f9001a27744ae895b0722003c2c3809b02ba1f243f482bf106e11bc5a984872a0a269215fc56106fa0afa2b0c0f91282006c38984531b4d11ee38692cd0f9911be605847f1411106e095807d0ac10ff62e28934879f1cc43df42c388f62c4a157c541083502fe4aa881b017d070eabb81c300190aae30995f310de1f842cf937884330a7c1b0821884bb1a940ac424b8b2a0f7a0fcc2fd299a0b0a0dac12b07f100562f68003024600542af8a1c824718ac4bc83230246164c155412d9e56526a091c29f002a287462585ed2b7e3a24a70862b12f20c8c629928d024609241dc848708de310421583c70b01048e6298cc3185e0a7c50e815306462f1c1c680bb189a1ae438f81231aee2c5c0fc819525c620c4442859c8247314c946940f053e054cb3c82af077100663138d82802b56fc19185ed00060d847448591036a0f3c98e84870c3631cc00c8015003e33e40688ff32c5203cc21583c717c90066001931d0c3604b400c8023101a048c0ab82b5049621c43be825c825b000c98e861b05de04b42d383fd12aa11c21fec0f307fa16bc94643cf8bda000c0da95bf1d120c8c1a38889010e0f3c2d3d49b1e5635621e7c3cf01e64a3436d8c52879f0f3c5bc861b00060d84990946d08e2078c0688d1d10e20f5c1c694b505462e7c43e8af8879f054c6619473079e314c07981ea836b06d41a381ec8b3b14c42fb8c148b2327641a38a3483f307e41028b168aff4be40c5456192aa1e8229fc4cd0b9511ae6da846a8a4b0a6c624450d9382))))) (q (q (q (ReplayFast.packedGroup 6 0x366a2d4c0031ea1169e00189368b47000c4fe45a18016367a2cfc0031c0d16760058ff288cf002c2334587800637ea2c0c003141907b600181ec8aff000c4994567801619fa2b1c0031e5d0986001826086eb002c1ba4561800622222aac0030b71003e001800e80cf000c0334545800648b229cc003185114be00189448a57002c4ca4527801629aa290c00b0a4114960018dce8a27000c6f445018006204a27fc00312b90ac600582b089fb002c50844ef801630aa26ec00b1551134600184fc898f000c31944a98016253a250c0031be11266005873c892b002c3fb4493800659fa240c0032cd511ee00194ee88e7000c2d0446f800657b21e6c0030799119600189dc889f002ca6c444d8006291a20dc00328ad10360018a2c87f7000c9b943f780164c521f9c00326310f7e00586c087b7002c8b742a180060a821eac00313650f4e00189e6876b000c45943b1800627ea014c00b00510eae00189de874b000c4e843a3800626e21ccc00313ad0e5e0018a14870b000c4ea43838006269a1b0c00b0b010d6600189ba86ab000c4fb4353800627b21a8c00313d10d260018a1a867b000c526431d80062912182c00314950c0600189ee85ef000c4d742eb80062882162c003136d0afe0018a1c854f000c51b42a58006276214fc00313d50a6e0018a2e8527000c5124287800628e2142c003148108f600189a0845f000c51d4229800628d2109c00313e1083600189a2840f000c4fa4205800627fa100c003136107f600189b483f7000c4f241db800626fa0eac0031395074e00189bc8393000c4cf41c3800627320dec003142506b60018a56833f000c4f9419b800626a20ccc0031445065e0018a26831f000c4e340ef80062712064c003139d02660018a1880db000c50f4047800628a2008c00314a5002e1b080038022002c001908e808b151c2be4011808e026400180110016011414d829f018601b4aa983231bce0324934818e81330ef4023404581de0a6c02285930131049e77682591dd5026600580112aa6000c14f835d06b60b9c18240479146011600880450952002c00183ad06b6011cb1192fe808f011c00880032676250a022c00b000600440cb83ad06b60b9c0369553053e13ac19087110132011c093933b008a030c0d690730692115c1c1913e8133002c0cb800309d60eb40368323053e0ef404c818f01850266008800301323eb20cbc2a70015063e24283548003163c00041899e1605a47244047853e011c0094099802204f2024c2f527b1011e023847d053e01241fb806d80160e341534049853e002c14d8c430006207417f832301322c9c33494c6808f002c153800b00220e341bc82e705261214001829b2706296c02483230aba062466f8985024e01b412a8b1715662f1c6268c47189630bc1cd860d050a1a04023406d80160c8c001806d0936148c0cc8892831319f499d4127853e002c2ef8011000613ac7de40e1881a23b45dc4045853e17acabe4019a056099c885400b80220a7c14d800b080200642ef84dd0019006614d800b08020062005c045031200440cb819b001a063c09b802f098a130cb1184170015011614f8127032e000c46f80e1031200340c78011026e1f1c0b48044832f0ef40c44155a1de18c4878412781c206240aa86b50886000c09341558312065c0708003033e296c1648011053e0a4c35a800d07aa4f2ca5784ef151215942fc813716be1f1c0aa860d221a21a428584c50d3a16ec87c847303fd067e008938281c303840c441978be2065a0cdc0031521065e0c483bd032e066c0068011005d066e0c481970336003400881372c46105c262800b8016113a0cdc4c3026d065e00183910312038c05b838d032e04540ff84c900060e440cd80e3016e04540ff8dc90cde00f42629227122d066e00183d2832f000c5a9800c831f000c071829f248e1ad446c418983120a4c14f801300061c8414f85df0022000c24481c28313000c2f6415ba1d20bdc88441558886130c0aa815b026d05d61758db082b7130c2ca84c907be0bd433c864902b60a7427f829d0b2a0bd433c864714de0f7c2b3812082b70bd49ec859507be000c1b084bd0992381c4a283c51016056c387841900fa41020adc59505ea19e426183b10b46000c4a286271bf6381c1ef827909921edc8fc841f06b2119429c88ae82ab130c6c9813682933be42298fd8828f3b2472a413d8bd2114cace408f8022023a097c01b18a503c662084871439036619c833d02b1029e0a8854f1191017e02f8a36813b1cc404e80a718a618e46788619055e0bfa053c205074a048c1d487e510f2027405395370b26158a053c5b7053e4c74528868109da1ab204ec3a50246027436280a70e6245e40e486c72a6e16dc31589790c3650142c98bad0db611c428981e303b6034406688e3264e0e34054849b172e23e43dc8681165230dc9ce8c8081af186c36d847103b607a45d6818e8153077c2eb40a7813a1c2439891790c361b6c1d1409d8e62131c8bc405f840a0e9409183a90fd220dc04e805f192608140538c87053e248c3c592550852148c06881c92bd64bcc71740a780da0a7c491925503c614d434d405f813a08141d2812307521fa43c38c930c5625e414f8c8d00da017c30e85fb1246055467c80a71662065c1cc80a9021a4dfa054c61b0742) (ReplayFast.packedGroup 6 0x132a073c12b0416068206bc6070226199430940cd858a01a454240818916020205cc3b306dd02b61468314804b003424b8024814b092415040899e9e1032041c9511e8e2672040c48d03a901ee2af82be80f345ac19d407382621d82037d3210941010e02181fe806b1ebc149402f8802105c0174005877a022406b806f083246d44aa8bad0c3618e438e80830b3a053c14a966d19e2314c432891902c20f0c07385b500e600d403c851d000a05d47c08f791eea00fc1ec8f7e80f316d41e180e5080212dc25784bd095a04241b0836b123a178c164838b04a603fc3b18f0d212240cc80b8ff720a2401c04b83b70b320202002c3c3064610648da81e3004603945d6966d053a116c31584010a3a05d4265852300f60cdc21f85e303620dac0028079011a3d6482390390fea1fcc267917f235a127c2ff85fd090e1e4c0cc407986d601e401981190eda1dc440891ad017202b203cc0a500f102e62ff85fd08a6199403ccf011e0e046c784400583620dac03c80050eda1dc440891ad015a17fc229838b014a281a056d0370ede411203dcaa5017101e60468f59208e40e43fc87f50fe6133c3bb917f235a001424f85ff0bfa121c03c8198806b10648da8bad2cda0a7431581e308322eb420080ad00f602e416480ff0dfa0b9c552803520ba12dc25685e304a60e7c7ef407b804606c419b837d06620e2c21f84d709860d5c2f1803f07760bf408b8035019a3f8c03d8f92822f1bf47768ef705063bca066c0cd02b207c4332890e819b1bf422982431f0a096c7ce40ad878603945d68037019a0d5c090821701720af40d883610232045c2f18771232a02342a891ad0f3617fc0bb8453015a1b82066c037059204748ca879b05ea1fb4196808c81730d5c09082b9072501ce1e18419236a078c0a781610c56100405c8157019a05cc84480731e3503368268f0b08a602dc06681b7098641220b9c157035601cc8a28173223106ae7ae8f4902e7096c4a5407382ae03948f88dd30592085c03941579ef63be47ec8fc11fae06ac7c640e783c6053c338826d0aea4172066cf7b20964134785836b2062413c0db8453076e166482484b72086401431e80b0817310648da8955064602e401180e500c60a740b0862b03620cdc21f85750ce20cc43a6838b0a46130c03980cd01ce0b742c781491df23f641218f9a81cf4134785836b200a114c12140cd972a0fec2df8149250e045c229904c80e73d8488d808d2116413c0d5914680df0ef406b8089053a186c010928f236a1b6c0668f2b18a621941f39631031a058422d862b00de0d5c09083c507860e4c15c82bb005210dc1b0406fa2ae0c8c20082c900e60de41b482e700dd01ce69a807301ce15fa037c06f01ff056424984871f7d01be8ab959d0bd2552c230845319ce46bc0378fa51cba3ddc3ad8e82819b0e2c2e840898c36008404481732cda03343e6841f1e5607ac00684ab01fe2a440ab83c105dd07ae2688c070aca0ef456680ff01b61f1a066c08902e6027c20f83d1064659b406b862b08020d741649157077a3cac06693cb027a1592066cd3502b201cc06680e781b639fc76c83711db5033611e839901ce0eaa044c6db2bd60a74044835b236a07a40f58e0d0c0a10cc2f1827906ba189406681e3013e035c8ab95c30592186c3158401078a167415a85730bba12dc913838b04a6169c14cd04922820e7c7ad408981120a741de80ff026d022630d80210802022436d95eb053a115c01680ff005e0032037c0db00de203c24842978c563b847408ce71d3904de09b802c81ff567c243853881af00f418c80ff0e661cc437f861b00420c6c06696290c36008407f86ff0e621ccc18c831b02560a5c051836324de10d42a3829901ae00b4264820f026e154c0ac845312b10c6e0958881005217ac07d950a86330a5c07f87330e02186c01084070c6e107c7958e912cda1594255800d06360bb4548429781fe1ccc179835d05e603fc39987310dfe186c010812b02f606041c9803d0bf217bc07e950a81ff00f430d86390042175414b81c70c3618e401085d5052e0a742008629080e1b6c8da85db03d203f407f831910ce12ac0178c068c53186c06b8638880f00e420346258baa181436d85fa81e30a34150400b80162d6a001c00301e1017e001805e80ef000c03b46238006283a30fc00310ed1436001850c8663002c198461d800620e2083c00b020d186600186248a7f000c29f461380062492201c0030805009e0018026838f002c0e3451d80161472094c0030251031600180c48c23000c497413f801604fa307c0031b7108560018214899b000c26640ff801603fa19fc00b067d0536001814c8c1b002c670451b8006146a305c0030ded181e001931c8c0b002c3bd460380061f5a101c003040517ee00586028bf3002c39f45ab801616aa128c00304a117de00586de8227000c08942238006088a178c00305e10e8600583a08beb002c3f3422b801608aa1dcc003077102d600180b48397000c0e545f18006194a2f7c00b0e85087e001821e8bdb000c6be40b3800602ca2f5c00b1a3917760058f9680b7000c02d45db801624f22ebc0031019173e00588e281ab000c06a45cb801618a22e1c00b110d16fe0018c588b7b000c501422d800608b22ddc00b1f4516e600188c28b5f002c4a445ad8016)) (q (ReplayFast.packedGroup 6 0x1e9c1ca82c900ca052c13981411e3a32940ee8c3c81770a1c73386cf193502c629182ff080200ac00b82f3053a056c04f915705ea0b9c14a838d06f20e2c19182c9084218ac0f5806d016e038c1ca84810fd21f843f1878710121ecc3ea885f03e607d40588983050e327461d80bb029621f495582db04ea04ea0facbc517b61ae4955923f26961c9418340b1884218ac3218d09289a08cc11c83b70bd25674230813f096e3aa405841f390122dec5ac8ba104de190c345944c83d7119417f802b053a056c04f82450279056e0158017069e0a541c6837907160a74191820902b601b405b83a70fca1f843f187cf0f661f5442f806d0c5611942aa8623001e333411a872913060a1c64e8c3b2aba14c435c92ab05560ab49b7415b802e0e2c14e820900560e341bc832309fe003c04d872b0fd21f8c3c3885f08ea121c19e80ef069208b4957845326dd04be23a848709da0c72015c12f053a1194015815b1d2100ae169812f053a00ac0adc0b5038904be17f8bad025d005e00b82fe810b16c4945401782b6005c042802b05a63a442324085802e02140e2c0630011056e5d68017025f0944042c29d016900ae31c8733016a119408a82951d2202bc016940f08a6036c0ad87c4802f0a540e2889702a6005c8ea820b03e60284480843a802f0a740e2889702a600ac191812f087210ecae58d470aea15bc2bd80170046028435d85030e1e07d417f81eb096a021412485470dda194433d830d083e003c27f84650b6e524c26a826d0ab216f2136c62b131a525c2248667027e25f4093424985fe107c13c84ca83d70a740e28897025e10e46a3843b01421c3c011802b1f0e389c34a92ff0de21aa428582cf0afa1192097c29d005607ac1bf85370d8a205cad9812f024107ae14e81c5112e00ac1c986d106da0ae418682cf05fe07ac96f824883d707ac005424988ca003cace85e91a6a114c115c46d0c05071614e835c80570a7414a8d8b0b9200ac12483090da208ac2ba85050ce20e4c1ae81c52a9108ae14a8d8b04920c24368829d05a610f400b801d01424a248c1822b10ca0e4a128c02d005e0032124c24f1b460932122cf2b083d013e01d808b009e11bc8da82fe817f023c03a80be844b0754070422184120ee430986072a661844a6382c280bf165c02f8c4c843f2d2c5a7415182a244fa0eacced00d209420d1c607034615820e0cd390381068e1a383b882ab123429c4151a22a3b5c1229048823f06dc36e811e829b10542048ec4828b05142d3413f88a60c4c8f44137878e0d82074c3531a120a1a062cedf081644fa053c4b319fe08ea028c2c90845002608a81d500a20022041c25308024d0a028cbad018a0144016813708a6130c0414051814e014406283bd08ae07bc5d68c5325fa02fc006803b07fe14040a68e2102a208641e3864b2686184c21786dd0562069c26481d6818b029c074805080fb07bc990807d080200ec5d68457085210ac21683bf0ea604fc03c928b0a9220a40629630827f0544150838904a503a60f78bad039616ac99084712b5a03a422b83bd078e10a43a981ed027e0544602888281d3167c289859104050146006808f0f9a014402780e905e249a40e540e98b1207bc01d8bad18a603a422784430b4d029e5af81ef014e05540f78bad09861164101859e82ab136401640a7801a2eb4230833311ca020c60b845d199e45dc10f4009801a075408a8bad001207bc0538155204243bc8718b5f0b1a103c2cc85c7109a46b48d7909e814f00ec0538163000a192a0b1c1630c0d03a60f7803b0b12113c60340a7839607bc990803b175a0a84053838704220e240ac83f308ae10a42168b4d07b605440c5805311021302053c00d011e1f342c483f300a2110c215833f180d00260068bad0bca111405381a3204e16140f7840f0842259c80f859901d2171c3fe8849084a1fbc004882a814f00345d681ef0442029c66742219e820fc479b40a7888a108405383ff147e0ef40169680814f0884112858d28922eb412484c5014d09265d681ff0fda0b4410f824b0ce908860068bad04423d042c6827c844318c4207828126e9087e5d6910b0e3207bc87541f185ba07fa0eac11503aa2eb40f8849d042f0ef41f98005001d07c6261800d0a9e44120eac03b175a0ffc1f4814c82c70ef4007411585d2130c26281ff1d823afc73c84b71d6e160c006406d80da0dcc0ea806c812b058c08a80950e9d07ae050870e83ab258400285a88383158c0e08be680ff04ac3a9807f02ee1eda0e0c3b108fe123c5f5800517d906e697c8d768357076c246847f091e2c5c58d8005163d05ce37f8172829f15bc0a7402b83b200aa0d0c08d1dd1047e16a811e8307087c0f64095806602520bbc183044105d60dc85ac82e71c2c3c6415785ce12e20a7c57b0bf5046e1c58bad22fa0d5a08cc40100ea167c200838b00ea0e441be87350236046415085d70bc2189c20d411b825610041c5807525f2150c926807f06ae0a841ff92ac82330e2c08bc12b0ba104260f68075871601d4095829d0ba101d603a81c10416142428c40ff8a8601d2073d1b50226181c1dc844d19ea184a03ac0750e0204ac1c5829d0ba2039c2eb83ff01fd01d61c5812b053a0d5c07382950ba2175c1c8820b00fe55241ff80ff0e220c34347807511cd03fe09084d70d7a) (q (ReplayFast.packedGroup 6 0x14200802d053a001c44b82a9001e0434191800309fe0d74095881b04a608240c987030136369405b402d800e005c34885d30ce2071a00bc017082e174c5d691570c6e18d4003827900060f1401680870b9a12dc30285f70bc6025c0a280ab016201840d9838b1159018631b800700061b3428f85af0a9a07840f180610d2e06942e440b18592241445c40ab8c560a647ea904905ba450a04bc0170c6a18dc04385cd0c0a178c00385d304f2164c25b85f7005a00142008bad22ae000c315829d23f2046c290825323b21c0c04b83650531021e0168017000a003c2e98593175a18d400382790b6e0c8c00184cb010e0a748fc811b09fe148410485470ca219eca49812f012f08ac00740878a46005c00280070646051414e849b09fd00b600b84170b26000c016852725f900b60038017082e13ea00bc003002d001e14e802d000e001400180b516bd001e0018007147e0bfa003c04f000600b400380178db6182a003c84316be04f412e829d1d9e10440914003800e005c14a850f0006005c002804f012e22ec0434097802e00140278003000e1a440c6829d005a021c749845304820ebc09140078006005c002804f000e3a440434007852a001a022d2fd2aed001e00b8005009e000c00380451e56138c2088115053a2cac0ae951717660634add81c104ca132416c8ee6808b005c0028087002e0014001804f000e0a7405782950246122408a80db0165001e00b8005000d00760028086800f000c027832b010d000e00b801d06460014027861b0c560a74043800319e245e443282950e3a011444b835d00ea08241d487e507261e9c1af8099027a17a4ace954b000e179c04b827b1a6a461c91d885308ed026630d8f2b061211c4023c1e32a15011600e801722f21c74002829d0006021c191804f05e6454c8ab87e50f4e011409e80791e560d3ca8b84a4808b0b2414a8005010e0a74191804f000e011403c8f2b069e545c76140458c565674aa58d3519ce48ea015c14d018a4472003c005010e186c4328c53009e001c6048317044e0e8494f86a30089007600e8017000a013c30d86db0741007614e801d06b9000e03684830005007600b8005052a143c30d82e7003a1574608898f19ee581a00ec5a50321005e00b802b06460a741c5815b14b60bfc04c8047003a16dc2ea85d3238e153433d84ff0cc6524c007401d803a026402380ab053a005c1c5815b0056027c1c684651d5a569405b85311939007614a80bd087a007494480b0817b0a5401585c90ada02c2050c0a10146131a04cc15b0056005c275855d1e564bfa023c0ab05fe100414e80170716056c52d802b013e0bcc17a8295071a0de419182c90842011c2db809908f202c409e80bb074608f41cc81fb070a0e940778141072a1c9430a80c107b902c617f802b053a056c04f82448133455c52d806d016e038c1ca84810fd21f843b487b303e6025405e814b00ca03740a082970e7232940db81e4812b0d4c04c822f028209ba023c15b0056005c14a838d06f20e2c14e83230162011c33d86fb012a01b405b80e3090215743f287e10f4e1ecc07b8233131e04e459182850d0208ba04ac0470842005c015829d07160de41c6815b0162296c04f82f3052a11e40648095031e1a040e140c983321a040cb40958df61be437a86f3064612043f087e30faa217c04a821307a60d541da86870d0a065495585330dc6227444d92ca812b1fa440487e10182025410082c50706065423140478842005c015829d07160de41c682f502b602c405582f305ce0a54191810f08f20324023820d058a0e0c0cd839b0c2a1c94a5b86b90c41011e19180c914b6049c1a88047072e06641cd8615018214cc35c8195028204048ef84530e3e414c8a78fdf04ee4362093c3230192296c04f839509021fa43f08809028e02563d980c1289a190c1db804b079a0252064c35903a603240ed839b0c2a1ae439286210901043e00b802b053a0e2c1bc838d02b602c405582f3013e455c52d8323059218ac03680b701c612043f287e90f4e1da40ee80bd00ca037414b873904e606dc6738e6081ef190c138806506a502c652d8323017602c4077c68102b102ee5da8b8907562df457f810f174502c60ac8a5b01dd02ae14e80170716056c52d802b06460f9405885b70a9a157433d86950156056405d80ef81de11e403695a3292503be11e839902760eaa05dcb8714f604ec5d540ab816218d431b83e505fe17540ad802b0aba14ac2f1854d0d2a0a542e4867b002e16dc291840105e60a7404f91570716296c17a82e7071a0de419182c90c5602ec09380ef01562adc17b8ae3021e2aba055c5b701560bac182813b063902ae03280ab09d20b1c7258e591c92105c31f858f065a394407b879481df29845a18b1b168a2cfc47b80ef11ea037a093ca5b08f2051c09381c90386076c09d818e828f084c1a8820d040e04ee2799492824f11e452d839b0c2a030409381970336011c1cb81990e3e05041ee4127818218541cd84790802108424087e90fc220243d9944d0c8612dc09381fd058a0e0c3959378824f012c1db8095024e13a43228e5308a63b4a093c16904b2049c2298f80812b086c0a4814704b202540c440bb94b601b405b80e309021fa43f087e30f0e1f5442f81f50176030409d81dd850a1494a49413b8fca) (ReplayFast.packedGroup 6 0x10b4b14401980060c3c1f180f30b66539c2158136801f0064007918280330a54007801f02ba0122007c01f11520a5400c829d000603fc104801f112e0c241918233281e33c4007871d0e620e4c04c950b0da20ee42b0860703c6039c67681d507f9003e6788019053a007ca07800301fe225c18483230e8245e431c854b00ae185c00783932a161b44a5381b301cd003e00c8cf1112e007c188800e8047079c3e1905a80330a7400f83ff003e0a54a0792a1031a01148fa8023003e05740278609049e00342bb81df088e045400684bf0992131400c80f5041e067447c80310d3a3852027c01f02ba47d40c692a10046054c0b984bf09920cac262820f033a205c04140459152007a011c01f004600340228f2b11523b0c091404587fe007a011c0551765007e00f8023008a3a44629829d009e4a34304800d031a3a645d9404f808a0a74011801f0582013c2554045803e008c0228593053a088c4838a90808b0114004862b1d26090400d871b027e3aba022c1910b4a1b6c00680451765008e5d6808f053a007c011860918a64a32011c0630012007e14e806104f250142db88970646000c027811b041201fc2cb80750e620dfc3df80870f82008c00f85d70c6a194422c86db09a611c46ac85cf0152024404e81ab188a312c6239339185d024615f82292aca0a6a043c73100c2000c44b95370e1249842544077872a188403b407f80c2044403ac897009e054c030811b0726265c033c335032101860308075211d018644b8061053a013a030c061112e000c0a9829d18a633c4190809500ce025c22c80910f7638841c980871be60aec30d842b00fe167204bc10d0006115c0368541010d025644b815318a6092c190406780c2225c0338323053a08240a98c5306420a8c04a954b0bd2567400184430c5611848d78853230e4e8c1af8d19072502562cb815916c20a945c1809b013a1f943d4805e80cf019c44b815300c2000c3158c530642092c04884c508ae01b430381130ac21714ace85e92a96040c230813e8123225c0a98c530642092c678829d00c2000c40b83931be60aec04383c900061164215861b08ce0fd409b40878ac2035c00b4067853a225c0a980610006019c22b8c53064238841258cf10006205c28383931be60aec06b861b0b3a053c03fc3cb06c1019e03080030c56138c60995eb08b216343038561098a130c2e285e92a9604fc081811280c3023c0be85d7017e140444b8c53052a0c8403080d501a21462030c29d030a000c0ab86d70e1e19341c983cf035d013e1ae949b09f1012614e84f8805b017c4b9811500d60332015c535000500760159514802f3ddc7f4852c801f0abc001400788ae57aa002c62b0bd25674aa58461027e3f4c72e400380ce0014027800700920bcc94780032c520bfa002c00500ce00740038049005a005c00182f3071647e4007854f19e201fca8c95a4801f001c0338049000a0d3c00b92d0800b019c0308005005a005c0f78c53001e4bf4115407f871a0122030c005001e0074003804900ce0d3c00b8061083e45ac09e4061800e012417a806080cf00b42d38007053a0d6c02492ff1e56136a024c29d000e0d7403384c90006012402782ff00db4a3cb144049800e0a540338595002e000c0248091112e054c27e85cb105e503c642841e8093001c03384c300fe0a542ca84c9053a0e4c0248a6f0cf236c42d08a4f251647e2033c067003b00742324067802e019c0368003027a28fc12282fe80db019c003829d005a000c08b806d000a58a418b928f097e3e1a036c0b7002e001c17f8465083e021c0368095012e14b48eb9010812f005c0038003007e025c7bb8757096e2d7204bc267039a096c8eb8e9480db021c016801705fe107c007846500061a7404a806d1f960b7481f4095802e0bfc20f8cf1000612fc26287d30f7611a2043cbfd040901b68ab802d0d3a005c003862b0206199c80891d72b4e567406d856a80cf001c0168017009e05f400281ef18a6139c007822b00c300b400b8003014e1a740468453088a3d4a016c02d0006210a016c007005a0a74191808700c217b4291807f000e0a7419180610bda148c00b8219045901860038323005a0a740368087000a003c00b849b0a46314c03084b100fe08643544061810e00141978007053a01b4191922f0cb601840168087000e0a74036832300cd021e14e84a500d9019e24d852300fd018605b8007053a01b400b83230936531c2528523000a1eec30f402d853a00b405b80e3002e001c191800300da0184033800509361194291806519e249ec2dc838f06b90186003835d0006001c04f8086805b001c016829d06ba0b24036835b013e025c200847b0362038c19180030c56018414a80ab043a0b9c1bc838d090219f43f4809500ca05644898ba901be02ea055c45b01560a1407491d10eb902ae032815916b21d748e887bc812f0a74033804f000e000c1ae808785920182016c295053a001c04f835d059200b2030c62b1db639547668e7f0bca1452016c003005a019c76d8e551d9a333c73f402d802e001420f8d3d1741005e00b84c5002e043400382790b6e000c2c98691080200142e984170bee12fc0078499005a04d409882530e06038c14e84ff06b6180497f8c9508fe08ba016c003002e1a442e98593097e126400382790bee)))) (q (q (ReplayFast.packedGroup 6 0x661de801880f7004400940779efe3e4412c8e6c80bf003c012805e80eb02ac14f405f80ae084402f806d00ea4dec8fa862c80eb014c0038075038a3a4203ac341064e2f0a036c38100ad017e02b838100bb054c108818b02a646ec1eb8d8300ba0ddc18f405d81fa021405c404d80560194026401986a6123c00c405381320e92017cabf14d22bcc43e8ab0804b164c02e80750aae020c02d8417175a006c017800700f60ddc03f8053004a12fc1f683bd00ed00be2c9805f00da01742ab808300b62eb41c0805709be0a3c0ba81e910ce12ac918802f180d020e02d8417075a01a203bc0770742051203fc5a5073a107203dc6db00d302fc02b404f852218b2016c5c10a890076016811505921b74847832506f200748ab804f03a2339c955401180d20274200807b00ae00d4041834709ea126c246848b00fe019c006852924da004203dc083011e01ec1d681c4811f01ec200805b075a0a44748940f0945020e200807880f702742008079068201ae1c0800680d30e1c03d405580d201ac02a407b880201ec041808f012e423c08a4097812e01ac03c40838802046400681c5037101ee01a80d9014d00d604183bd00f6122c01a40a78716001a04cc48f01310276245848d0059008e011902903e24432045c0b52131014e17d80f9000d002e0298039080e002c0454081800e59941a1405580aa020424280e281030ef4053400781020ef4003406f81a6003a021c0d300ad00de01b8031042d00de1de8217008600dc0e28401093a106403786e1040501be34f8631018e446a01bc1c5042e1a9420c86a12242010c01b84e103ce03040b5816701ca03b40758795227601048ba865700de42540fc953e80df01bc04e40c1838a085c3508419034e027405fd321012102d6a3883810169010e0ff803f00861a847eb40bda0ee0b5c7c840bb8b16047a05ac27f00ad02c615380ab891e004a03ec3bd00e5000e001807c8153000c078407b800601ea052c003014901be001806e8113000c04440138006004a053c0030a7d02860018402813b000c134409b800604a204cc0030185025e00184cc806b000c01a409580061012048c0030395021e00181828107000c2d440818006168a03fc003010101e600181ec80ef000c2974075800612ea039c0030a2501b600187fe80cf000c206406180060fca02fc0032469017600185d880b7000c2ef405780060a8202ac00307a9013e0018c3e809b000c545404980062bba022c00317bd00b600181ac8057000c0cf401f800630b200ec00316a100660018bd88023000c008400f8006183a006c0030b3d001e0018586800b0f7c2f98360800700141de8002800b003c003800d071e18dc0c8800506f615a2002c00700ce164c0068005000614f4aa48459030e10c42888721092a041a006c29d0032007c0038005001e0034091801d02a9007e0038005001e0a543e4933b003b2eb4add40198032001c5d6804e8033007400380190c6a18dca9b8005001e023c3908ae72aee04541c6802d0822164c39285450b021fc42b386db0d061ac40f484710bea01dc00f845f0cd1007600c80050019001e14e8cf118a6001c002800f00320024031802b003a56ec213800c80570014004806300060f240078457096e56ec006933b0b76139200ec005000e00640048003001e0e341c5822508b23cfc881842101b6104c2864019824612341304007800e0014007801d0e420714add4007808a001c1c5800e800f007414e804900320a740018007034500760af869509ce00140964019801e006404794e1000a175c14a83d705660ffc62987c08033001400c802b01c20a543e4829d02460074024c123000a03cc629928d02a900ae00c80490ac10066007802b009a0062027c00f026200140c6404d80920a740d1404980064bcc8bc402b83523cac14e801d024500665a6834706962924039804c800b003c0018019053a0d6c07f8379000a061401d80270056000c01d8019053a0d6c0c28473001e0bcc17a8c96800b003c1c68379000a22a40c886db0c6e15a400782f305ce006414e835b00064a3c1e483eb021612b43064005801e0bcc8ab82f5053a000c00c835b01fe08240b083230592012400283b90c0e184c04d87e50fd21f843e787870faa013c30e86110c321ae4955814300aa05c462883ee80ab000c221862b08c246bc42d8775023a00fc36e923c809f0c8c14e800300320d6c07f82090c0e0ee404d87e50f4e003c16484430c561714110841124763b946738e9e800b003c179915705ea000c00c829d06b6110c315807900da17a4ace954b000a005c22b858b048606dcad24049801e455c0018019053a0d6c07f83230592110c2b0806d0842115c21480e1052e012420984111ec6036c2bf40498006006414e835b01fe2e0c57c805f09e22e62022c38d001d007e22683b909e2187200cc00f05ce003c1a780192a2e0d34191801f009201141c580a08093000c51f84590772148c24d4045803e22a40018457043200640078f4d069e545c76192ff0c56054414a908f19da0bd417982150852132c02e805a803f000c1e483c7001e0d3400f85dd09de1c5c629401f80060f241e3800f069e0064a8b8f4d28da158469a82790c6e18d438b81d903d2137422b8431051e0bcc47340198006087c00c83c90db6314c19085dd03d2) (ReplayFast.packedGroup 6 0xd402287e50f96003c08682e505be196c151812502f6015c25f84c51f0e005c02c80a900f5003e0008323006a01143f287cb00ae001400191f9251e003c32d859505c20a8c04c8088801f001400182c9001e015c54d804c800b0eb4002801b0002027c02b803500c60c8c119828b02ee01143f287a7077a09ac0394005875a001400ec4410005001600180050592045a002c3ad0009006e00d8056800b015c002801b81a6024200bc05706ae04849138022800b0eb4002400f80ae09fc001800f292d0016054800500060b2454d8357062219441de8c4e800b0eb402b828b00060b241ae8357000a1d9c07d8057048e12fc01e8029014629c2002c3ad00060b241ab835d1536015c145827f23f2005c224800f0009005e2ca8098801f00040b7844924022632002c00122ae3a1c72e8e491cee02ec740400380560004003800300c60c8c17382f305ea01b41c5838104fe00d402287e50f4e09ac1398233008600040f780051e220234826901b1f02402c81b8da901d600cc1db804b06ce21aa002c001000a3c2c0078f12800b00040f7821b002e003c8028f7b206240543a68004802f000410d900d008200fc81c80eb00660edc0258236801f1a740b14003800e0b9c17982f500da09fc00180011c923a1c2bc8e851d0639dc72e87ad1ce9000e0018017001e48040009005201a3dbc9e18ffe802f000482b92012011003e000904d20360f847c04005809603ac1db8236800700047758f131e063c3c9e18f0a800300940158001000600bc03a84c90035000e0128001000e01b413f806f0055000601283ad00ae00ac13f8005000e0bcc001915705ea13841188795230e01dc119879b108e0c8c1c580350022003c0008267010e114c04740018006015411d86e101b60fbc8a2800122a1003e01583ad00ae09fc002800705e60bd4023855d05fa0c8c01a800f01c6001c1c680950006455c27082310f2a461c03b82330f3246b43cd88470f3a1d948ee838b008a1f843ea8053002e099c0478579012e0214318869d0039005e00b8055011601940384053800601e40b84047800a001c01583ad00ae09fc179800322ae0bd427082310f2a461c03b834f22d6107c0334005804a0012011c393255a265c023400580a60c9416480530056003c26483ad00ae00d419180170256011400883570fd21e1c1048005098a005c011826700fe073c22a823a800b04ac05b800d02f6060425f84c9007a04341d684c5024a0f0c03480cf03264ab40dd80a9014a091c04183f70b86032c32c800480a70094015809d1b26014a04ec2c900a616541d68057002e000c261928f23f21edc1ab8099875a054c95680a9014a0c441ba836880ef000c03b408ba13242bc4008f9c80f3000c8ab82c9002e0a24673863100f23da44008efc80f3005c318808b1e6101deaa5959d28e217a2029c0170006404413381cc801f0ef402982c9001e0e0402b827f00560094037c003015e01e403b811480a7003c0038053005600be001826504ce0452007c025001e0bcc17a800322ae0b2427082310f3a1d941c6838b005e00aa007c00f00de01641d68357234212fc25e809880df003c033d32100cd00be0088013001e0eb401a8323008a1fa43ef800305e6455c221806700de189c235809d0466115c0178054813b02c40378f4f0c4e11ac12a834f084217c4286927f00ca2b2204cc007002e000ca4b901104ce00aa04bc0031a92156c3188e9e811f005c00181a11dca39bc7588da91db5021e00b80031cb6391c7268da91ca9021611f8ea280ff005c22540538036009403f401b802e03e400d805280ff132403ac017056e387a017c6311cb21ce49d28ea08047005c001830318621154b2240178496005c0178007075a008c1c3829106ee41ac02e9300802f092c03f802f00ae0d5c186830b0612005c01e80fd098a033c40c93ab055206fa00bc07f005e0d5c1848025000601d400b802a80eb01fc01783570612001c01282dd00ea00aa041c39326be094a03fc02f000e009415180030046043401e80fd098a015c01a827f01b2002403f828d015a1c748a987e50f960b8c04380af041e099c88490a30e764fe203fc0031d1600aa011c025000607dc01181e703fe0b747a28571221501ee01e859d00cd01e6001826504c63a7c8f38ee4805f0b9c16480250702015c13f802f001200ac03bc003015e099c88491e7214500be1c0803507160e341bc82ed05ce0a8c001818d00560d141a3802e80eb000c03b82671cbd01a6067850280c30eb4021856080bf0e24148837700ba004428b405385963842001c0030055013606980668007014c035804d00a6018c02f83ad07fe018c004834102c601840018a3e80bf00941d6800904ca095c16c80bd0992069a02ac2712b9a0112029c1ef00d1013628d8025009a0b2403188bd00120fa4389826504ae46fc3ca9187016a4182026c3f90a3600940038063117a002416b8132808b0e9c40a80a0805701cc1de807880330a4400c4021883e05141f380908033014c0108019091e0112010c2070033017c010805500ea0064010805f090a0132010c05f0042004403a402180560094010402b805611f42478300804300ac2e0807b00fe16241f3803b0f9a113c388802080ff00643708ee480f700ac2e08a891db2015c28d83ad119100ae015807b090e)) (q (ReplayFast.packedGroup 4 0x47d48dd804e8003001c0258005009a00dc0e28053008601f41a08001006601240b2800c8003011c01f802902660b34010825f00010136002802b1d22001c026801880a701ac003404da362107a025c019000d011e164827f00b90116164805e80870b240404041859206d201fc2c9020900f6164906a80770b2427b403585923722019c2c9065100c61648e88805f0b2453b402984fe4dea011c27f0c5900060009018804300047f5401d8002409a00bc0012051003e13f824c801b051400e40078006001c02b81c503de4c8404d4007800e000c01a802b0672000408a90272052400478280930b0a04fa003c007001a0be40018001031a00ac0b680af077a130c0718451041d003600080030062056419595bb0041000e0088003070e001400980350e5a0c8c8a98001000a000c0078f550212018c19187e50f4e09ac119801680070eb4000800f00060b241ab8323006a001400980230412549c3f287a700ae018c00686e50dd20694030804304e61704303400d801e008c1bf800500ae3d540c285d700760ffc00688190a76009a011c00f00060b241ab80051eaa05f40c2839300ae00ec1ff847306da008a007c3ad001d007600084a68037123c059400f803a000c1648117001d005e0268056801f000c164835d0002001400182c90646) (q (ReplayFast.packedGroup 3 0x40088013000a016c03180070006002c0eb8955001a18ec0228019042200a4464859b0035002e00080050bae1404008801300b6018c003800302fe00e40bc8041001611bc0068377008a009c464848f0d3202ca006c0310011001601280110002004c0018007001a00c4002400d8006001c8fa80012376011400c821100463a42003c02500d6000c0008011002a004c002c01d0c62005a001c025000500060128007070e00040068053007600340028007038a014c00c804700fa0d0419381bd091e007a006c005001a3a4403e400d800a00040298007001a006401a8051001e1cdc34983c5007a365a006c0070422) (ReplayFast.packedGroup 0 0x600040028007002200bc009805b00560024016801c800b)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34515 : (runProg 6 (evenMask 217) (s34515,get4 s34515 0) p34515).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1_H4_R1_H2_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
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
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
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
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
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
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3923 := (m.poolC true [26] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4117 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4157 := (m.poolC true [13, 38] [16] 0 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4209 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4609 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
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
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 9] [30] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6009 := (m.poolC false [3, 43] [30] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 57] [30] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6473 := (m.poolC false [27, 43] [30] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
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
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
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
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [18, 24, 43] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [18, 27, 40] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [18, 40, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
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
  intro h40 h48 h84 h86 h88 h94 h98 h104 h106 h108 h112 h124
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u85 := (R u94 (R u88 (R u86 Z1104 86) 88) 94)
  have u82 := (R u94 (R u88 (R u86 Z1113 86) 88) 94)
  have u70 := (R u94 (R u88 (R u86 Z1116 86) 88) 94)
  have u118 := (R u94 (R u88 (R u86 Z1117 86) 88) 94)
  have u24 := (R u88 Z1182 88)
  have u30 := (R u94 Z1500 94)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s34515 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3666,(R (R Z7190 u82 82) u85 85),(R u1 Z3 1)⟩,⟨(R u15 Z764 15),Z4818,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1818,Z5554,Z1818,Z1818⟩,⟨(R Z2777 u22 22),Z6592,(R Z2777 u22 22),(R Z2777 u22 22)⟩⟩,⟨⟨Z180,Z3866,(R Z7383 u108 108),Z180⟩,⟨Z1141,(R Z4934 u84 84),Z1141,Z1141⟩,⟨(R u40 Z2040 40),Z5774,(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨(R u63 Z3024 63),(R Z6760 u82 82),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4194 u84 84),(R Z7681 u108 108),(R u65 Z446 65)⟩,⟨Z1357,(R Z5068 u84 84),Z1357,Z1357⟩,⟨Z2300,Z6018,Z2300,Z2300⟩,⟨(R u127 Z3249 127),(R (R Z6901 u70 70) u82 82),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z603,Z4590,Z603,Z603⟩,⟨(R u94 (R u86 Z1537 86) 94),(R (R Z5256 u84 84) u124 124),(R u94 (R u86 Z1537 86) 94),(R u94 (R u86 Z1537 86) 94)⟩,⟨(R u113 (R Z2540 u97 97) 113),(R Z6218 u82 82),(R u113 (R Z2540 u97 97) 113),(R u113 (R Z2540 u97 97) 113)⟩,⟨Z3437,(R (R Z7051 u82 82) u118 118),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3722,(R Z7230 u82 82),(R u65 Z26 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4851,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1871,(R Z5615 u124 124),Z1871,Z1871⟩,⟨(R u127 Z2847 127),Z6672,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u65 Z233 65),Z3903,(R (R Z7429 u85 85) u108 108),(R u65 Z233 65)⟩,⟨(R u88 (R Z1233 u84 84) 88),Z4981,(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨(R Z2107 u42 42),Z5804,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z3087,(R (R Z6791 u85 85) u118 118),Z3087,Z3087⟩⟩,⟨⟨(R Z485 u42 42),Z4314,Z7795,(R Z485 u42 42)⟩,⟨Z1393,(R Z5146 u124 124),Z1393,Z1393⟩,⟨Z2347,(R Z6056 u70 70),Z2347,Z2347⟩,⟨(R u63 Z3266 63),(R Z6931 u70 70),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4734 u84 84),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5277 u84 84),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2610 49),Z6270,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3498,Z7095,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3769,(R Z7271 u82 82),(R u1 Z89 1)⟩,⟨Z937,(R Z4874 u124 124),Z937,Z937⟩,⟨(R Z1923 u97 97),Z5708,(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨(R u49 Z2927 49),Z6708,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4042 u124 124),Z7602,(R u15 Z320 15)⟩,⟨Z1283,Z5011,Z1283,Z1283⟩,⟨(R u106 Z2172 106),(R Z5860 u124 124),(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u127 Z3151 127),Z6828,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z519 15),Z4390,(R (R Z7844 u108 108) u118 118),(R u15 Z519 15)⟩,⟨Z1409,Z5169,Z1409,Z1409⟩,⟨(R u106 Z2391 106),Z6108,(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨Z3323,(R Z6979 u70 70),Z3323,Z3323⟩⟩,⟨⟨(R u94 Z707 94),Z4758,(R u94 Z707 94),(R u94 Z707 94)⟩,⟨(R u98 Z1751 98),Z5418,(R u98 Z1751 98),(R u98 Z1751 98)⟩,⟨Z2665,(R (R Z6332 u85 85) u108 108),Z2665,Z2665⟩,⟨Z3557,(R Z7140 u108 108),Z3557,Z3557⟩⟩⟩,⟨⟨⟨Z139,Z3826,(R Z7304 u85 85),Z139⟩,⟨Z980,Z4913,Z980,Z980⟩,⟨(R u40 Z1984 40),(R Z5745 u124 124),(R u40 Z1984 40),(R u40 Z1984 40)⟩,⟨Z2972,(R Z6733 u85 85),Z2972,Z2972⟩⟩,⟨⟨(R u88 Z396 88),Z4118,(R Z7632 u118 118),(R u88 Z396 88)⟩,⟨(R Z1310 u30 30),(R Z5034 u124 124),(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨(R Z2236 u108 108),(R Z5970 u85 85),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R Z3200 u30 30),(R Z6879 u118 118),(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨Z565,Z4518,Z565,Z565⟩,⟨Z1464,(R Z5225 u84 84),Z1464,Z1464⟩,⟨(R u49 Z2515 49),(R Z6170 u82 82),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3375,(R (R Z7030 u70 70) u108 108),Z3375,Z3375⟩⟩,⟨⟨(R u79 Z747 79),(R Z4781 u84 84),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1787,Z5509,Z1787,Z1787⟩,⟨(R (R Z2699 u84 84) u124 124),Z6448,(R (R Z2699 u84 84) u124 124),(R (R Z2699 u84 84) u124 124)⟩,⟨Z3614,Z7169,Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3686,(R (R Z7199 u82 82) u85 85),(R u1 Z8 1)⟩,⟨(R u48 (R u15 Z768 15) 48),Z4825,(R u48 (R u15 Z768 15) 48),(R u48 (R u15 Z768 15) 48)⟩,⟨Z1826,Z5563,Z1826,Z1826⟩,⟨(R u63 Z2811 63),Z6608,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨Z189,Z3875,(R (R Z7390 u108 108) u118 118),Z189⟩,⟨(R Z1154 u24 24),Z4960,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u40 Z2046 40),Z5780,(R u40 Z2046 40),(R u40 Z2046 40)⟩,⟨(R u63 Z3036 63),(R Z6764 u85 85),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4209 u84 84),(R Z7685 u118 118),(R u65 Z452 65)⟩,⟨Z1369,Z5093,Z1369,Z1369⟩,⟨(R Z2319 u47 47),Z6025,(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨(R u127 Z3253 127),(R (R Z6911 u70 70) u82 82),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R Z613 u108 108),Z4609,(R Z613 u108 108),(R Z613 u108 108)⟩,⟨(R u94 (R u86 Z1541 86) 94),(R Z5262 u84 84),(R u94 (R u86 Z1541 86) 94),(R u94 (R u86 Z1541 86) 94)⟩,⟨(R u49 Z2545 49),(R (R Z6226 u82 82) u118 118),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3458,Z7056,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3737,(R (R Z7236 u82 82) u118 118),(R (R u65 Z34 65) u97 97)⟩,⟨(R Z885 u22 22),Z4858,(R Z885 u22 22),(R Z885 u22 22)⟩,⟨Z1899,(R Z5623 u124 124),Z1899,Z1899⟩,⟨Z2855,(R Z6680 u108 108),Z2855,Z2855⟩⟩,⟨⟨Z258,(R Z3967 u124 124),(R (R Z7479 u85 85) u108 108),Z258⟩,⟨Z1242,(R Z4989 u124 124),Z1242,Z1242⟩,⟨(R u106 Z2113 106),(R Z5809 u124 124),(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨Z3094,Z6812,Z3094,Z3094⟩⟩,⟨⟨(R u106 Z495 106),Z4330,(R Z7808 u108 108),(R u106 Z495 106)⟩,⟨Z1397,Z5151,Z1397,Z1397⟩,⟨(R u48 Z2352 48),(R (R Z6082 u70 70) u108 108),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R u63 (R u48 Z3270 48) 63),(R (R Z6943 u70 70) u85 85),(R u63 (R u48 Z3270 48) 63),(R u63 (R u48 Z3270 48) 63)⟩⟩,⟨⟨(R u79 Z658 79),Z4740,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z1629 u30 30),(R Z5284 u84 84),(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R u113 Z2624 113),Z6278,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3517,(R Z7102 u108 108),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3793,(R (R Z7283 u82 82) u108 108),(R u1 Z101 1)⟩,⟨Z961,Z4880,Z961,Z961⟩,⟨Z1932,Z5714,Z1932,Z1932⟩,⟨(R u113 Z2943 113),(R (R Z6714 u70 70) u82 82),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u79 Z335 79),Z4062,Z7611,(R u79 Z335 79)⟩,⟨Z1288,Z5016,Z1288,Z1288⟩,⟨(R u106 (R u98 Z2182 98) 106),(R Z5868 u124 124),(R u106 (R u98 Z2182 98) 106),(R u106 (R u98 Z2182 98) 106)⟩,⟨(R u127 Z3162 127),(R Z6854 u118 118),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z530 15),Z4430,(R (R Z7848 u108 108) u118 118),(R u15 Z530 15)⟩,⟨Z1413,(R Z5181 u124 124),Z1413,Z1413⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6136,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3327,(R (R Z7004 u70 70) u108 108),Z3327,Z3327⟩⟩,⟨⟨(R Z719 u70 70),Z4763,(R Z719 u70 70),(R Z719 u70 70)⟩,⟨(R u106 (R u98 Z1756 98) 106),Z5455,(R u106 (R u98 Z1756 98) 106),(R u106 (R u98 Z1756 98) 106)⟩,⟨Z2669,(R (R Z6344 u85 85) u118 118),Z2669,Z2669⟩,⟨Z3563,(R Z7147 u108 108),Z3563,Z3563⟩⟩⟩,⟨⟨⟨Z160,Z3832,Z7329,Z160⟩,⟨Z990,(R Z4919 u124 124),Z990,Z990⟩,⟨Z2019,(R Z5752 u124 124),Z2019,Z2019⟩,⟨Z2983,Z6740,Z2983,Z2983⟩⟩,⟨⟨(R u1 Z411 1),Z4138,(R Z7658 u118 118),(R u1 Z411 1)⟩,⟨Z1317,Z5046,Z1317,Z1317⟩,⟨Z2241,Z5982,Z2241,Z2241⟩,⟨(R u94 Z3216 94),(R Z6883 u118 118),(R u94 Z3216 94),(R u94 Z3216 94)⟩⟩,⟨⟨Z580,(R Z4546 u124 124),Z580,Z580⟩,⟨(R Z1470 u30 30),(R Z5236 u84 84),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u49 Z2522 49),(R Z6182 u82 82),(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨Z3397,(R Z7035 u70 70),Z3397,Z3397⟩⟩,⟨⟨(R u79 Z751 79),Z4802,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1797,Z5533,Z1797,Z1797⟩,⟨(R u49 Z2713 49),(R Z6474 u108 108),(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3618,(R (R Z7173 u82 82) u85 85),Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3697,(R Z7218 u82 82),(R u1 Z15 1)⟩,⟨(R u79 Z790 79),Z4830,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R u40 Z1836 40),Z5598,(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨(R u63 Z2821 63),Z6628,(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨(R Z193 u84 84),Z3879,Z7394,(R Z193 u84 84)⟩,⟨(R u88 (R u86 Z1210 86) 88),Z4968,(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨(R u40 Z2053 40),Z5787,(R u40 Z2053 40),(R u40 Z2053 40)⟩,⟨(R u127 Z3061 127),Z6776,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z462,(R Z4218 u84 84),Z7775,Z462⟩,⟨Z1376,Z5118,Z1376,Z1376⟩,⟨Z2338,(R Z6032 u70 70),Z2338,Z2338⟩,⟨(R u127 Z3257 127),(R (R (R Z6915 u70 70) u82 82) u118 118),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R Z617 u108 108),(R Z4642 u124 124),(R Z617 u108 108),(R Z617 u108 108)⟩,⟨(R u94 (R u86 Z1546 86) 94),(R Z5267 u84 84),(R u94 (R u86 Z1546 86) 94),(R u94 (R u86 Z1546 86) 94)⟩,⟨(R u113 Z2569 113),(R Z6234 u85 85),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3465,Z7065,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3758,(R (R Z7260 u82 82) u108 108),(R u1 Z38 1)⟩,⟨(R Z889 u22 22),Z4863,(R Z889 u22 22),(R Z889 u22 22)⟩,⟨Z1906,Z5654,Z1906,Z1906⟩,⟨(R u40 Z2871 40),(R Z6688 u108 108),(R u40 Z2871 40),(R u40 Z2871 40)⟩⟩,⟨⟨(R Z270 u22 22),Z3990,Z7569,(R Z270 u22 22)⟩,⟨Z1260,(R Z5000 u124 124),Z1260,Z1260⟩,⟨Z2121,(R Z5816 u124 124),Z2121,Z2121⟩,⟨Z3124,(R Z6816 u118 118),Z3124,Z3124⟩⟩,⟨⟨(R u106 Z501 106),Z4350,(R Z7813 u118 118),(R u106 Z501 106)⟩,⟨Z1401,Z5156,Z1401,Z1401⟩,⟨(R u48 Z2364 48),(R Z6092 u70 70),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨(R u127 Z3292 127),(R Z6968 u70 70),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z671,Z4745,Z671,Z671⟩,⟨(R u94 Z1645 94),(R Z5300 u84 84),(R u94 Z1645 94),(R u94 Z1645 94)⟩,⟨(R u113 Z2635 113),(R Z6288 u118 118),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3525,Z7109,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3800,(R Z7287 u82 82),(R u65 Z116 65)⟩,⟨(R Z966 u84 84),(R Z4892 u124 124),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u40 Z1939 40),Z5719,(R u40 Z1939 40),(R u40 Z1939 40)⟩,⟨(R u113 Z2953 113),(R Z6722 u70 70),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u79 Z344 79),Z4077,(R Z7623 u108 108),(R u79 Z344 79)⟩,⟨Z1296,Z5021,Z1296,Z1296⟩,⟨Z2193,(R Z5954 u70 70),Z2193,Z2193⟩,⟨(R u127 Z3166 127),Z6862,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z543 79),Z4458,(R Z7852 u118 118),(R u79 Z543 79)⟩,⟨Z1426,(R Z5190 u124 124),Z1426,Z1426⟩,⟨(R u48 (R u40 Z2468 40) 48),(R Z6152 u108 108),(R u48 (R u40 Z2468 40) 48),(R u48 (R u40 Z2468 40) 48)⟩,⟨Z3345,(R Z7013 u70 70),Z3345,Z3345⟩⟩,⟨⟨(R u15 Z732 15),(R Z4769 u84 84),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1765,Z5470,Z1765,Z1765⟩,⟨Z2673,Z6428,Z2673,Z2673⟩,⟨Z3578,(R Z7161 u118 118),Z3578,Z3578⟩⟩⟩,⟨⟨⟨Z164,Z3848,Z7337,Z164⟩,⟨(R Z995 u24 24),(R Z4924 u84 84),(R Z995 u24 24),(R Z995 u24 24)⟩,⟨(R Z2028 u104 104),Z5758,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R Z2991 u42 42),Z6747,(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨(R u1 Z421 1),Z4154,(R Z7665 u118 118),(R u1 Z421 1)⟩,⟨Z1324,Z5055,Z1324,Z1324⟩,⟨Z2251,Z6000,Z2251,Z2251⟩,⟨(R u63 Z3232 63),(R Z6889 u70 70),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z588,Z4558,Z588,Z588⟩,⟨(R u94 Z1483 94),(R Z5244 u84 84),(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨(R u113 Z2527 113),(R Z6198 u82 82),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3415,(R Z7040 u82 82),Z3415,Z3415⟩⟩,⟨⟨(R u79 Z755 79),Z4807,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1808,Z5543,Z1808,Z1808⟩,⟨(R u113 Z2743 113),Z6484,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3644,(R Z7180 u82 82),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3704,(R Z7224 u82 82),(R u65 Z21 65)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4840,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u98 Z1848 98),Z5608,(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨(R u127 Z2837 127),Z6662,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u1 Z201 1),Z3883,(R Z7420 u85 85),(R u1 Z201 1)⟩,⟨(R u88 Z1217 88),Z4974,(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨Z2099,Z5793,Z2099,Z2099⟩,⟨Z3074,(R Z6784 u85 85),Z3074,Z3074⟩⟩,⟨⟨(R Z481 u42 42),(R Z4234 u84 84),(R (R Z7789 u108 108) u118 118),(R Z481 u42 42)⟩,⟨Z1388,Z5139,Z1388,Z1388⟩,⟨Z2342,(R Z6040 u70 70),Z2342,Z2342⟩,⟨(R u127 Z3261 127),(R Z6926 u70 70),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z630 15),(R Z4722 u124 124),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5272 u84 84),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2597 49),Z6246,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3491,(R Z7070 u85 85),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3763,(R Z7264 u82 82),(R u65 Z63 65)⟩,⟨Z924,Z4868,Z924,Z924⟩,⟨(R Z1918 u97 97),Z5669,(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨(R (R Z2906 u104 104) u118 118),Z6700,(R (R Z2906 u104 104) u118 118),(R (R Z2906 u104 104) u118 118)⟩⟩,⟨⟨Z300,Z4010,(R Z7576 u118 118),Z300⟩,⟨Z1273,Z5006,Z1273,Z1273⟩,⟨(R u106 Z2168 106),(R Z5830 u124 124),(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨(R u63 Z3128 63),(R Z6824 u108 108),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z512,Z4370,(R (R Z7835 u108 108) u118 118),Z512⟩,⟨Z1405,Z5162,Z1405,Z1405⟩,⟨(R u106 Z2381 106),(R Z6100 u70 70),(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨Z3318,(R Z6974 u70 70),Z3318,Z3318⟩⟩,⟨⟨(R Z692 u30 30),(R Z4751 u84 84),(R Z692 u30 30),(R Z692 u30 30)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5306 u84 84),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2656,(R Z6304 u85 85),Z2656,Z2656⟩,⟨Z3540,(R Z7116 u118 118),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3814,(R Z7291 u82 82),(R u65 Z127 65)⟩,⟨Z973,(R Z4904 u84 84),Z973,Z973⟩,⟨(R (R (R Z1974 u70 70) u104 104) u118 118),Z5724,(R (R (R Z1974 u70 70) u104 104) u118 118),(R (R (R Z1974 u70 70) u104 104) u118 118)⟩,⟨Z2961,(R (R Z6729 u70 70) u118 118),Z2961,Z2961⟩⟩,⟨⟨(R u40 Z357 40),Z4098,(R Z7628 u118 118),(R u40 Z357 40)⟩,⟨Z1303,(R Z5027 u124 124),Z1303,Z1303⟩,⟨(R Z2214 u47 47),Z5960,(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨Z3183,(R Z6875 u108 108),Z3183,Z3183⟩⟩,⟨⟨(R u79 Z551 79),Z4490,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R Z1443 u124 124),(R Z5213 u84 84),(R Z1443 u124 124),(R Z1443 u124 124)⟩,⟨(R u49 Z2509 49),Z6160,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3357,(R (R Z7025 u70 70) u118 118),Z3357,Z3357⟩⟩,⟨⟨(R u79 Z743 79),(R Z4774 u84 84),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1783,Z5478,Z1783,Z1783⟩,⟨(R (R Z2695 u84 84) u124 124),Z6436,(R (R Z2695 u84 84) u124 124),(R (R Z2695 u84 84) u124 124)⟩,⟨Z3593,(R (R Z7165 u108 108) u118 118),Z3593,Z3593⟩⟩⟩,⟨⟨⟨Z172,Z3860,(R Z7341 u118 118),Z172⟩,⟨(R Z1046 u22 22),(R Z4928 u84 84),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u40 Z2034 40),Z5763,(R u40 Z2034 40),(R u40 Z2034 40)⟩,⟨(R Z3013 u124 124),(R Z6752 u82 82),(R Z3013 u124 124),(R Z3013 u124 124)⟩⟩,⟨⟨(R u65 Z434 65),Z4166,(R Z7676 u118 118),(R u65 Z434 65)⟩,⟨(R u94 Z1333 94),(R Z5063 u84 84),(R u94 Z1333 94),(R u94 Z1333 94)⟩,⟨(R u48 Z2261 48),(R Z6010 u108 108),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R u63 Z3241 63),(R (R Z6896 u70 70) u108 108),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z593,Z4578,Z593,Z593⟩,⟨(R u94 (R u86 Z1531 86) 94),(R Z5248 u84 84),(R u94 (R u86 Z1531 86) 94),(R u94 (R u86 Z1531 86) 94)⟩,⟨(R u113 Z2533 113),(R Z6210 u82 82),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3427,(R Z7047 u82 82),Z3427,Z3427⟩⟩,⟨⟨(R u15 Z760 15),Z4813,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1813 u97 97),(R Z5549 u124 124),(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨Z2767,Z6580,Z2767,Z2767⟩,⟨Z3651,(R Z7185 u82 82),Z3651,Z3651⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3668,(R (R Z7193 u82 82) u85 85),(R u1 Z4 1)⟩,⟨(R u48 (R u15 Z765 15) 48),Z4820,(R u48 (R u15 Z765 15) 48),(R u48 (R u15 Z765 15) 48)⟩,⟨(R u40 Z1823 40),Z5556,(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨(R Z2778 u22 22),(R Z6596 u118 118),(R Z2778 u22 22),(R Z2778 u22 22)⟩⟩,⟨⟨Z182,Z3868,Z7385,Z182⟩,⟨Z1142,(R (R Z4935 u84 84) u124 124),Z1142,Z1142⟩,⟨(R u48 (R u40 Z2041 40) 48),Z5776,(R u48 (R u40 Z2041 40) 48),(R u48 (R u40 Z2041 40) 48)⟩,⟨(R u63 Z3025 63),(R Z6761 u82 82),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4198 u84 84),Z7682,(R u65 Z447 65)⟩,⟨Z1363,(R Z5070 u84 84),Z1363,Z1363⟩,⟨Z2301,Z6020,Z2301,Z2301⟩,⟨(R u127 Z3250 127),(R (R Z6904 u70 70) u82 82),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z605,Z4591,Z605,Z605⟩,⟨(R u94 Z1538 94),(R Z5258 u84 84),(R u94 Z1538 94),(R u94 Z1538 94)⟩,⟨Z2541,(R Z6220 u82 82),Z2541,Z2541⟩,⟨Z3451,(R Z7052 u82 82),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3729,(R (R Z7233 u82 82) u108 108),(R u65 Z28 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4853,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1873,Z5616,Z1873,Z1873⟩,⟨(R u127 Z2849 127),(R Z6674 u108 108),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u65 Z238 65),Z3915,(R Z7431 u85 85),(R u65 Z238 65)⟩,⟨Z1235,Z4982,Z1235,Z1235⟩,⟨(R Z2108 u42 42),(R Z5805 u124 124),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨Z3088,(R Z6792 u85 85),Z3088,Z3088⟩⟩,⟨⟨Z488,Z4318,(R Z7796 u118 118),Z488⟩,⟨Z1394,Z5147,Z1394,Z1394⟩,⟨Z2348,(R Z6068 u70 70),Z2348,Z2348⟩,⟨(R u63 (R u48 Z3267 48) 63),(R (R Z6933 u70 70) u85 85),(R u63 (R u48 Z3267 48) 63),(R u63 (R u48 Z3267 48) 63)⟩⟩,⟨⟨(R u79 Z648 79),Z4736,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5279 u84 84),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2621 113),Z6272,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3500,Z7098,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3771,(R (R Z7278 u82 82) u108 108),(R u1 Z91 1)⟩,⟨Z940,Z4875,Z940,Z940⟩,⟨Z1924,Z5709,Z1924,Z1924⟩,⟨(R u49 Z2929 49),(R Z6710 u118 118),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u79 Z328 79),Z4046,Z7604,(R u79 Z328 79)⟩,⟨Z1285,Z5012,Z1285,Z1285⟩,⟨(R u106 (R u98 Z2179 98) 106),(R Z5862 u124 124),(R u106 (R u98 Z2179 98) 106),(R u106 (R u98 Z2179 98) 106)⟩,⟨(R u127 Z3152 127),(R Z6851 u108 108),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z524 15),Z4410,(R Z7845 u108 108),(R u15 Z524 15)⟩,⟨Z1410,(R Z5170 u124 124),Z1410,Z1410⟩,⟨(R u106 Z2392 106),(R Z6112 u85 85),(R u106 Z2392 106),(R u106 Z2392 106)⟩,⟨Z3324,(R (R Z6980 u70 70) u118 118),Z3324,Z3324⟩⟩,⟨⟨(R u94 Z709 94),Z4759,(R u94 Z709 94),(R u94 Z709 94)⟩,⟨(R u106 (R u98 Z1752 98) 106),(R Z5441 u124 124),(R u106 (R u98 Z1752 98) 106),(R u106 (R u98 Z1752 98) 106)⟩,⟨Z2666,(R Z6336 u85 85),Z2666,Z2666⟩,⟨Z3559,(R Z7143 u118 118),Z3559,Z3559⟩⟩⟩,⟨⟨⟨Z141,Z3828,(R Z7306 u85 85),Z141⟩,⟨Z984,Z4915,Z984,Z984⟩,⟨(R Z2003 u47 47),Z5746,(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨Z2976,Z6735,Z2976,Z2976⟩⟩,⟨⟨(R (R Z401 u70 70) u104 104),Z4119,Z7652,(R (R Z401 u70 70) u104 104)⟩,⟨(R Z1311 u30 30),Z5035,(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨(R Z2237 u108 108),(R Z5972 u85 85),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R Z3201 u30 30),Z6880,(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨Z567,Z4530,Z567,Z567⟩,⟨Z1465,(R Z5226 u84 84),Z1465,Z1465⟩,⟨(R u49 Z2516 49),(R Z6172 u82 82),(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨Z3376,(R Z7031 u70 70),Z3376,Z3376⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4782 u84 84) u124 124),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1788,Z5510,Z1788,Z1788⟩,⟨Z2700,Z6460,Z2700,Z2700⟩,⟨Z3615,(R Z7170 u118 118),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3690,(R (R (R Z7200 u82 82) u85 85) u118 118),(R u1 Z9 1)⟩,⟨(R u79 Z785 79),Z4827,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1827,Z5565,Z1827,Z1827⟩,⟨(R u63 Z2814 63),(R Z6612 u108 108),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R Z190 u84 84),Z3876,(R Z7391 u108 108),(R Z190 u84 84)⟩,⟨(R u88 Z1161 88),Z4963,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u48 (R u40 Z2047 40) 48),(R Z5781 u124 124),(R u48 (R u40 Z2047 40) 48),(R u48 (R u40 Z2047 40) 48)⟩,⟨(R u63 Z3037 63),Z6767,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z455,(R Z4210 u84 84),Z7686,Z455⟩,⟨Z1370,Z5105,Z1370,Z1370⟩,⟨Z2326,Z6026,Z2326,Z2326⟩,⟨(R u127 Z3254 127),(R (R (R Z6912 u70 70) u82 82) u108 108),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R Z614 u108 108),Z4610,(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R u94 (R u86 Z1543 86) 94),(R Z5263 u84 84),(R u94 (R u86 Z1543 86) 94),(R u94 (R u86 Z1543 86) 94)⟩,⟨(R u49 Z2546 49),(R (R Z6228 u82 82) u118 118),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3460,Z7062,Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z35,Z3739,(R Z7237 u82 82),Z35⟩,⟨(R Z886 u22 22),Z4859,(R Z886 u22 22),(R Z886 u22 22)⟩,⟨Z1900,Z5629,Z1900,Z1900⟩,⟨Z2859,(R (R Z6682 u108 108) u118 118),Z2859,Z2859⟩⟩,⟨⟨Z262,Z3974,(R (R Z7480 u85 85) u108 108),Z262⟩,⟨Z1247,Z4990,Z1247,Z1247⟩,⟨(R u106 Z2115 106),Z5810,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨Z3095,(R Z6813 u108 108),Z3095,Z3095⟩⟩,⟨⟨(R u106 Z498 106),Z4334,(R Z7809 u108 108),(R u106 Z498 106)⟩,⟨Z1398,Z5152,Z1398,Z1398⟩,⟨Z2358,(R (R Z6084 u70 70) u108 108),Z2358,Z2358⟩,⟨(R u63 Z3271 63),(R (R Z6945 u70 70) u85 85),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z659 79),Z4741,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R (R Z1630 u24 24) u30 30),(R Z5286 u84 84),(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨(R u113 Z2632 113),Z6280,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3521,Z7104,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3794,(R (R Z7284 u82 82) u108 108),(R u1 Z104 1)⟩,⟨Z963,(R Z4881 u124 124),Z963,Z963⟩,⟨Z1933,(R Z5715 u124 124),Z1933,Z1933⟩,⟨(R u113 Z2946 113),(R Z6715 u70 70),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u79 Z340 79),Z4066,(R Z7618 u108 108),(R u79 Z340 79)⟩,⟨Z1290,Z5018,Z1290,Z1290⟩,⟨(R (R u106 Z2185 106) u108 108),(R Z5872 u124 124),(R (R u106 Z2185 106) u108 108),(R (R u106 Z2185 106) u108 108)⟩,⟨(R u127 Z3163 127),Z6855,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z531 15),Z4434,(R Z7849 u118 118),(R u15 Z531 15)⟩,⟨Z1414,Z5184,Z1414,Z1414⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6140,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3331,(R (R Z7007 u70 70) u118 118),Z3331,Z3331⟩⟩,⟨⟨(R u15 Z726 15),Z4765,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u98 Z1757 98),(R Z5462 u124 124),(R u98 Z1757 98),(R u98 Z1757 98)⟩,⟨Z2670,Z6404,Z2670,Z2670⟩,⟨Z3566,Z7149,Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z161,Z3842,(R Z7330 u118 118),Z161⟩,⟨(R Z991 u24 24),Z4920,(R Z991 u24 24),(R Z991 u24 24)⟩,⟨(R Z2024 u104 104),Z5753,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R Z2986 u42 42),(R Z6743 u108 108),(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R u1 Z414 1),Z4142,Z7659,(R u1 Z414 1)⟩,⟨Z1318,(R Z5049 u124 124),Z1318,Z1318⟩,⟨(R u48 Z2247 48),Z5984,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R u94 Z3219 94),(R (R Z6884 u70 70) u82 82),(R u94 Z3219 94),(R u94 Z3219 94)⟩⟩,⟨⟨Z581,Z4550,Z581,Z581⟩,⟨(R Z1471 u30 30),(R Z5237 u84 84),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u49 Z2524 49),(R Z6184 u82 82),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3405,(R (R Z7036 u70 70) u118 118),Z3405,Z3405⟩⟩,⟨⟨(R u79 Z752 79),Z4803,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1798,Z5534,Z1798,Z1798⟩,⟨(R u49 Z2718 49),(R Z6476 u108 108),(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3619,(R Z7175 u82 82),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3699,(R Z7221 u82 82),(R u1 Z18 1)⟩,⟨(R u79 Z792 79),(R Z4836 u124 124),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u40 Z1837 40),Z5599,(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨(R u63 Z2824 63),(R Z6654 u108 108),(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨Z194,Z3880,(R Z7395 u118 118),Z194⟩,⟨(R u88 (R u86 Z1211 86) 88),Z4969,(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨Z2083,(R Z5788 u124 124),Z2083,Z2083⟩,⟨(R u127 Z3062 127),(R Z6777 u118 118),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z470,(R Z4219 u84 84),(R Z7785 u118 118),Z470⟩,⟨Z1381,Z5119,Z1381,Z1381⟩,⟨Z2339,(R (R Z6034 u70 70) u82 82),Z2339,Z2339⟩,⟨(R u127 Z3258 127),(R (R Z6916 u70 70) u82 82),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z618,Z4682,Z618,Z618⟩,⟨(R u94 Z1549 94),(R Z5268 u84 84),(R u94 Z1549 94),(R u94 Z1549 94)⟩,⟨(R u113 (R u98 Z2570 98) 113),(R Z6236 u85 85),(R u113 (R u98 Z2570 98) 113),(R u113 (R u98 Z2570 98) 113)⟩,⟨Z3467,(R Z7066 u118 118),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3759,(R Z7261 u82 82),(R u1 Z40 1)⟩,⟨Z917,Z4865,Z917,Z917⟩,⟨Z1911,(R Z5661 u124 124),Z1911,Z1911⟩,⟨(R Z2881 u24 24),Z6690,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R Z271 u22 22),Z3991,(R Z7573 u108 108),(R Z271 u22 22)⟩,⟨Z1262,Z5002,Z1262,Z1262⟩,⟨Z2125,Z5823,Z2125,Z2125⟩,⟨(R u63 Z3125 63),Z6817,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u106 Z503 106),Z4358,(R Z7815 u118 118),(R u106 Z503 106)⟩,⟨Z1402,Z5157,Z1402,Z1402⟩,⟨Z2368,(R (R Z6094 u70 70) u118 118),Z2368,Z2368⟩,⟨(R u127 Z3299 127),(R (R Z6969 u70 70) u118 118),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨Z676,Z4748,Z676,Z676⟩,⟨(R u94 (R u88 Z1647 88) 94),(R (R Z5301 u84 84) u124 124),(R u94 (R u88 Z1647 88) 94),(R u94 (R u88 Z1647 88) 94)⟩,⟨(R u113 Z2636 113),Z6290,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3536,(R Z7113 u108 108),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3810,(R (R Z7288 u82 82) u118 118),(R u65 Z117 65)⟩,⟨(R Z967 u84 84),Z4895,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u40 Z1940 40),Z5720,(R u40 Z1940 40),(R u40 Z1940 40)⟩,⟨(R u113 Z2955 113),(R Z6725 u70 70),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u79 Z346 79),Z4078,(R Z7624 u108 108),(R u79 Z346 79)⟩,⟨Z1297,Z5023,Z1297,Z1297⟩,⟨Z2204,(R Z5956 u70 70),Z2204,Z2204⟩,⟨Z3175,(R Z6872 u118 118),Z3175,Z3175⟩⟩,⟨⟨(R u79 Z544 79),(R Z4462 u124 124),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1432,Z5191,Z1432,Z1432⟩,⟨(R u48 (R u40 Z2469 40) 48),Z6154,(R u48 (R u40 Z2469 40) 48),(R u48 (R u40 Z2469 40) 48)⟩,⟨Z3351,(R Z7015 u70 70),Z3351,Z3351⟩⟩,⟨⟨(R u15 Z735 15),(R Z4771 u84 84),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1770,(R Z5471 u124 124),Z1770,Z1770⟩,⟨Z2679,(R Z6430 u108 108),Z2679,Z2679⟩,⟨Z3579,Z7162,Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z165,Z3849,(R Z7338 u108 108),Z165⟩,⟨(R Z996 u24 24),(R Z4925 u84 84),(R Z996 u24 24),(R Z996 u24 24)⟩,⟨Z2029,(R Z5759 u124 124),Z2029,Z2029⟩,⟨(R u106 Z2997 106),(R Z6748 u82 82),(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R u1 Z424 1),Z4155,Z7666,(R u1 Z424 1)⟩,⟨(R u94 Z1326 94),(R Z5056 u124 124),(R u94 Z1326 94),(R u94 Z1326 94)⟩,⟨Z2252,Z6006,Z2252,Z2252⟩,⟨(R u63 Z3233 63),(R Z6892 u70 70),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z589,Z4566,Z589,Z589⟩,⟨Z1492,(R (R Z5245 u84 84) u124 124),Z1492,Z1492⟩,⟨(R u113 Z2529 113),(R Z6200 u82 82),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3417,(R Z7041 u82 82),Z3417,Z3417⟩⟩,⟨⟨(R u79 Z757 79),Z4810,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1809,Z5545,Z1809,Z1809⟩,⟨(R (R Z2750 u85 85) u118 118),(R Z6488 u118 118),(R (R Z2750 u85 85) u118 118),(R (R Z2750 u85 85) u118 118)⟩,⟨Z3645,(R Z7182 u82 82),Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3706,(R (R Z7225 u82 82) u118 118),(R u65 Z22 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4841,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1854,Z5609,Z1854,Z1854⟩,⟨(R u127 Z2840 127),Z6664,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u1 Z206 1),Z3884,(R Z7422 u85 85),(R u1 Z206 1)⟩,⟨(R u88 (R u86 Z1222 86) 88),(R Z4977 u124 124),(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨Z2102,(R Z5794 u124 124),Z2102,Z2102⟩,⟨Z3079,(R (R Z6788 u85 85) u108 108),Z3079,Z3079⟩⟩,⟨⟨(R Z482 u42 42),(R Z4242 u84 84),(R Z7790 u108 108),(R Z482 u42 42)⟩,⟨Z1389,Z5140,Z1389,Z1389⟩,⟨Z2343,(R Z6050 u70 70),Z2343,Z2343⟩,⟨(R u127 Z3263 127),(R (R Z6927 u70 70) u108 108),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4726,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5274 u84 84),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2598 49),Z6248,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3493,(R (R Z7077 u85 85) u108 108),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z3764,(R Z7266 u82 82),(R u98 (R u65 Z65 65) 98)⟩,⟨Z925,Z4870,Z925,Z925⟩,⟨(R Z1919 u97 97),Z5672,(R Z1919 u97 97),(R Z1919 u97 97)⟩,⟨Z2912,(R Z6702 u118 118),Z2912,Z2912⟩⟩,⟨⟨(R u15 Z308 15),Z4018,Z7577,(R u15 Z308 15)⟩,⟨Z1274,Z5007,Z1274,Z1274⟩,⟨(R u106 Z2169 106),(R Z5835 u124 124),(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u63 Z3137 63),Z6825,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u15 Z513 15),Z4378,Z7841,(R u15 Z513 15)⟩,⟨Z1406,(R Z5163 u124 124),Z1406,Z1406⟩,⟨Z2382,(R Z6102 u82 82),Z2382,Z2382⟩,⟨Z3320,(R Z6976 u70 70),Z3320,Z3320⟩⟩,⟨⟨(R Z694 u30 30),Z4753,(R Z694 u30 30),(R Z694 u30 30)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5310 u84 84) u124 124),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2660,(R Z6316 u85 85),Z2660,Z2660⟩,⟨Z3542,Z7117,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3816,(R (R Z7292 u82 82) u118 118),(R u65 Z128 65)⟩,⟨Z974,Z4910,Z974,Z974⟩,⟨Z1977,Z5729,Z1977,Z1977⟩,⟨Z2965,(R Z6730 u70 70),Z2965,Z2965⟩⟩,⟨⟨(R u40 Z366 40),Z4110,Z7629,(R u40 Z366 40)⟩,⟨Z1304,Z5028,Z1304,Z1304⟩,⟨Z2229,(R Z5962 u82 82),Z2229,Z2229⟩,⟨Z3188,(R (R Z6876 u108 108) u118 118),Z3188,Z3188⟩⟩,⟨⟨(R u79 Z555 79),(R Z4506 u124 124),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R (R Z1445 u84 84) u124 124),(R (R Z5220 u84 84) u124 124),(R (R Z1445 u84 84) u124 124),(R (R Z1445 u84 84) u124 124)⟩,⟨(R u49 Z2510 49),(R Z6162 u118 118),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3359,(R (R Z7027 u70 70) u108 108),Z3359,Z3359⟩⟩,⟨⟨(R u79 Z744 79),(R Z4775 u84 84),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1784,Z5480,Z1784,Z1784⟩,⟨(R Z2696 u84 84),Z6438,(R Z2696 u84 84),(R Z2696 u84 84)⟩,⟨Z3595,(R Z7166 u108 108),Z3595,Z3595⟩⟩⟩,⟨⟨⟨Z174,Z3861,Z7342,Z174⟩,⟨(R Z1048 u22 22),(R Z4929 u84 84),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u48 (R u40 Z2035 40) 48),Z5765,(R u48 (R u40 Z2035 40) 48),(R u48 (R u40 Z2035 40) 48)⟩,⟨Z3018,(R Z6755 u82 82),Z3018,Z3018⟩⟩,⟨⟨(R u65 Z437 65),Z4178,(R Z7678 u108 108),(R u65 Z437 65)⟩,⟨(R Z1338 u82 82),(R Z5064 u84 84),(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨Z2262,(R Z6012 u108 108),Z2262,Z2262⟩,⟨(R u63 Z3243 63),(R Z6897 u70 70),(R u63 Z3243 63),(R u63 Z3243 63)⟩⟩,⟨⟨Z594,Z4579,Z594,Z594⟩,⟨(R u94 Z1532 94),(R Z5249 u84 84),(R u94 Z1532 94),(R u94 Z1532 94)⟩,⟨(R u113 Z2534 113),(R Z6212 u82 82),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3432,(R (R Z7048 u82 82) u108 108),Z3432,Z3432⟩⟩,⟨⟨(R u15 Z761 15),Z4815,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z1814 u97 97),Z5550,(R Z1814 u97 97),(R Z1814 u97 97)⟩,⟨Z2774,(R Z6584 u108 108),Z2774,Z2774⟩,⟨Z3661,(R (R Z7186 u82 82) u118 118),Z3661,Z3661⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3670,(R (R (R Z7197 u82 82) u85 85) u108 108),(R u1 Z5 1)⟩,⟨(R u15 Z766 15),Z4823,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u40 Z1824 40),(R Z5557 u124 124),(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨(R Z2779 u22 22),Z6598,(R Z2779 u22 22),(R Z2779 u22 22)⟩⟩,⟨⟨Z185,Z3873,(R Z7388 u108 108),Z185⟩,⟨Z1145,(R Z4936 u84 84),Z1145,Z1145⟩,⟨(R u48 (R u40 Z2044 40) 48),(R Z5777 u124 124),(R u48 (R u40 Z2044 40) 48),(R u48 (R u40 Z2044 40) 48)⟩,⟨(R u63 Z3030 63),(R (R Z6762 u82 82) u118 118),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4202 u84 84),(R Z7683 u118 118),(R u65 Z449 65)⟩,⟨Z1364,(R (R Z5071 u84 84) u124 124),Z1364,Z1364⟩,⟨Z2302,(R Z6022 u118 118),Z2302,Z2302⟩,⟨(R u127 Z3251 127),(R (R Z6905 u70 70) u82 82),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z608,Z4598,Z608,Z608⟩,⟨(R u94 Z1539 94),(R Z5259 u84 84),(R u94 Z1539 94),(R u94 Z1539 94)⟩,⟨(R u49 Z2542 49),(R Z6222 u82 82),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3452,(R Z7053 u85 85),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3733,(R Z7234 u82 82),(R u65 Z29 65)⟩,⟨Z878,Z4856,Z878,Z878⟩,⟨Z1894,Z5617,Z1894,Z1894⟩,⟨(R u127 Z2850 127),(R Z6676 u108 108),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R (R Z244 u70 70) u85 85),Z3923,(R (R Z7432 u85 85) u118 118),(R (R Z244 u70 70) u85 85)⟩,⟨Z1236,Z4985,Z1236,Z1236⟩,⟨(R u106 Z2110 106),Z5806,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨Z3091,Z6806,Z3091,Z3091⟩⟩,⟨⟨(R u106 Z489 106),Z4322,(R Z7806 u118 118),(R u106 Z489 106)⟩,⟨Z1395,Z5148,Z1395,Z1395⟩,⟨(R u48 Z2350 48),(R Z6078 u70 70),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨(R u63 Z3268 63),(R (R Z6934 u70 70) u85 85),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z656 79),Z4737,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1606,(R Z5282 u84 84),Z1606,Z1606⟩,⟨(R u113 Z2622 113),(R Z6274 u108 108),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3505,Z7099,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3773,(R (R Z7281 u82 82) u118 118),(R u1 Z92 1)⟩,⟨Z941,Z4877,Z941,Z941⟩,⟨(R u40 Z1927 40),Z5711,(R u40 Z1927 40),(R u40 Z1927 40)⟩,⟨(R u49 Z2932 49),(R Z6712 u118 118),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u79 Z331 79),Z4050,Z7606,(R u79 Z331 79)⟩,⟨Z1286,Z5013,Z1286,Z1286⟩,⟨(R u106 (R u98 Z2180 98) 106),(R Z5866 u124 124),(R u106 (R u98 Z2180 98) 106),(R u106 (R u98 Z2180 98) 106)⟩,⟨(R u127 Z3153 127),Z6852,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z525 15),Z4422,(R (R Z7846 u108 108) u118 118),(R u15 Z525 15)⟩,⟨Z1411,Z5171,Z1411,Z1411⟩,⟨(R u106 Z2393 106),Z6120,(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨Z3325,(R Z6981 u70 70),Z3325,Z3325⟩⟩,⟨⟨(R u94 Z713 94),Z4760,(R u94 Z713 94),(R u94 Z713 94)⟩,⟨(R u106 (R u98 Z1753 98) 106),Z5445,(R u106 (R u98 Z1753 98) 106),(R u106 (R u98 Z1753 98) 106)⟩,⟨Z2667,(R Z6338 u85 85),Z2667,Z2667⟩,⟨Z3560,Z7144,Z3560,Z3560⟩⟩⟩,⟨⟨⟨Z158,Z3829,Z7320,Z158⟩,⟨Z985,Z4916,Z985,Z985⟩,⟨Z2015,(R Z5750 u124 124),Z2015,Z2015⟩,⟨Z2978,Z6736,Z2978,Z2978⟩⟩,⟨⟨Z406,(R Z4122 u84 84),(R Z7655 u108 108),Z406⟩,⟨(R Z1314 u30 30),Z5044,(R Z1314 u30 30),(R Z1314 u30 30)⟩,⟨(R Z2238 u108 108),Z5978,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u94 Z3210 94),(R Z6881 u118 118),(R u94 Z3210 94),(R u94 Z3210 94)⟩⟩,⟨⟨Z569,Z4534,Z569,Z569⟩,⟨(R Z1468 u30 30),(R Z5229 u84 84),(R Z1468 u30 30),(R Z1468 u30 30)⟩,⟨(R u49 Z2517 49),(R (R Z6174 u82 82) u85 85),(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨Z3378,(R (R Z7032 u70 70) u118 118),Z3378,Z3378⟩⟩,⟨⟨(R u79 Z749 79),(R Z4783 u84 84),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1789,Z5511,Z1789,Z1789⟩,⟨(R u49 Z2706 49),Z6472,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3616,Z7171,Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3691,(R (R Z7201 u82 82) u85 85),(R u1 Z11 1)⟩,⟨(R u79 Z786 79),Z4828,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1828,Z5580,Z1828,Z1828⟩,⟨(R u63 Z2815 63),Z6616,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R Z191 u84 84),Z3877,Z7392,(R Z191 u84 84)⟩,⟨(R u88 Z1162 88),(R Z4964 u124 124),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u48 (R u40 Z2048 40) 48),Z5782,(R u48 (R u40 Z2048 40) 48),(R u48 (R u40 Z2048 40) 48)⟩,⟨(R u127 Z3056 127),(R Z6774 u108 108),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z459,(R Z4211 u84 84),(R Z7687 u118 118),Z459⟩,⟨Z1371,Z5106,Z1371,Z1371⟩,⟨Z2329,Z6028,Z2329,Z2329⟩,⟨(R u127 Z3255 127),(R (R Z6913 u70 70) u82 82),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R Z615 u108 108),(R Z4614 u124 124),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u94 (R u86 Z1544 86) 94),(R Z5265 u84 84),(R u94 (R u86 Z1544 86) 94),(R u94 (R u86 Z1544 86) 94)⟩,⟨(R u49 Z2548 49),(R Z6230 u82 82),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3462,(R Z7063 u108 108),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3741,(R Z7257 u82 82),(R u1 Z36 1)⟩,⟨(R Z887 u22 22),Z4860,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z1901,(R Z5650 u124 124),Z1901,Z1901⟩,⟨Z2860,(R (R Z6684 u108 108) u118 118),Z2860,Z2860⟩⟩,⟨⟨(R Z268 u22 22),Z3978,(R (R (R Z7481 u85 85) u108 108) u118 118),(R Z268 u22 22)⟩,⟨Z1248,Z4991,Z1248,Z1248⟩,⟨(R u106 Z2116 106),(R Z5814 u124 124),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨Z3096,Z6814,Z3096,Z3096⟩⟩,⟨⟨Z499,Z4338,(R (R Z7810 u108 108) u118 118),Z499⟩,⟨Z1399,Z5154,Z1399,Z1399⟩,⟨(R u48 Z2362 48),(R Z6088 u70 70),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨(R u63 Z3273 63),(R Z6962 u70 70),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z660 79),Z4742,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u94 (R u88 Z1643 88) 94),(R Z5289 u84 84),(R u94 (R u88 Z1643 88) 94),(R u94 (R u88 Z1643 88) 94)⟩,⟨(R u113 Z2633 113),Z6284,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3522,(R Z7105 u118 118),Z3522,Z3522⟩⟩⟩,⟨⟨⟨Z113,Z3795,(R (R (R Z7285 u82 82) u108 108) u118 118),Z113⟩,⟨(R Z964 u84 84),Z4882,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1934,Z5716,Z1934,Z1934⟩,⟨(R u113 Z2947 113),(R Z6718 u70 70),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u79 Z341 79),Z4070,(R Z7621 u118 118),(R u79 Z341 79)⟩,⟨Z1291,(R Z5019 u124 124),Z1291,Z1291⟩,⟨Z2189,(R Z5934 u108 108),Z2189,Z2189⟩,⟨(R u127 Z3164 127),(R Z6858 u108 108),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z536,Z4438,Z7850,Z536⟩,⟨Z1421,(R Z5185 u124 124),Z1421,Z1421⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6148,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3341,(R (R Z7011 u70 70) u108 108),Z3341,Z3341⟩⟩,⟨⟨(R u15 Z727 15),(R Z4766 u124 124),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u106 (R u98 Z1758 98) 106),Z5465,(R u106 (R u98 Z1758 98) 106),(R u106 (R u98 Z1758 98) 106)⟩,⟨Z2671,Z6416,Z2671,Z2671⟩,⟨Z3572,(R Z7150 u118 118),Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z162,Z3845,Z7331,Z162⟩,⟨(R Z992 u24 24),(R Z4922 u84 84),(R Z992 u24 24),(R Z992 u24 24)⟩,⟨(R Z2025 u104 104),Z5755,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R Z2989 u42 42),Z6745,(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R u1 Z415 1),Z4146,(R Z7662 u108 108),(R u1 Z415 1)⟩,⟨(R u94 Z1320 94),Z5050,(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨(R u48 Z2248 48),Z5996,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R u94 Z3222 94),(R Z6885 u70 70),(R u94 Z3222 94),(R u94 Z3222 94)⟩⟩,⟨⟨Z585,Z4553,Z585,Z585⟩,⟨(R u94 Z1479 94),(R Z5238 u84 84),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R u113 Z2525 113),(R Z6186 u82 82),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3412,(R Z7037 u82 82),Z3412,Z3412⟩⟩,⟨⟨(R u79 Z753 79),Z4804,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1799,Z5539,Z1799,Z1799⟩,⟨(R u49 Z2719 49),Z6480,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3620,(R Z7176 u82 82),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3701,(R (R Z7222 u82 82) u108 108),(R u65 Z19 65)⟩,⟨(R Z810 u112 112),Z4838,(R Z810 u112 112),(R Z810 u112 112)⟩,⟨Z1838,(R Z5606 u124 124),Z1838,Z1838⟩,⟨(R u63 Z2826 63),(R Z6656 u108 108),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u1 Z199 1),Z3881,Z7396,(R u1 Z199 1)⟩,⟨(R u88 (R u86 Z1212 86) 88),Z4970,(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨Z2095,Z5790,Z2095,Z2095⟩,⟨(R u127 Z3063 127),Z6778,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z471,(R Z4222 u84 84),(R Z7787 u108 108),Z471⟩,⟨Z1382,(R Z5125 u124 124),Z1382,Z1382⟩,⟨Z2340,(R (R Z6036 u70 70) u82 82),Z2340,Z2340⟩,⟨(R u127 Z3259 127),(R Z6919 u70 70),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4686 u124 124),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5269 u84 84),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 (R u98 Z2575 98) 113),Z6242,(R u113 (R u98 Z2575 98) 113),(R u113 (R u98 Z2575 98) 113)⟩,⟨Z3488,Z7067,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3760,(R Z7262 u82 82),(R u1 Z41 1)⟩,⟨Z922,(R Z4866 u124 124),Z922,Z922⟩,⟨Z1912,Z5664,Z1912,Z1912⟩,⟨(R u88 Z2892 88),Z6692,(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R Z272 u22 22),Z3998,Z7574,(R Z272 u22 22)⟩,⟨Z1264,Z5003,Z1264,Z1264⟩,⟨(R Z2135 u97 97),Z5825,(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨(R u63 Z3126 63),Z6820,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u106 Z504 106),(R Z4362 u124 124),(R Z7817 u118 118),(R u106 Z504 106)⟩,⟨Z1403,Z5159,Z1403,Z1403⟩,⟨(R u106 Z2379 106),(R (R Z6096 u70 70) u118 118),(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨(R (R Z3316 u112 112) u124 124),(R Z6970 u70 70),(R (R Z3316 u112 112) u124 124),(R (R Z3316 u112 112) u124 124)⟩⟩,⟨⟨Z682,(R Z4749 u124 124),Z682,Z682⟩,⟨(R u88 Z1649 88),(R Z5302 u84 84),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨Z2645,Z6292,Z2645,Z2645⟩,⟨Z3538,Z7114,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3811,(R Z7289 u82 82),(R u65 Z118 65)⟩,⟨Z969,Z4897,Z969,Z969⟩,⟨Z1944,Z5722,Z1944,Z1944⟩,⟨(R u113 Z2956 113),(R (R Z6726 u70 70) u108 108),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z349,Z4079,(R Z7626 u108 108),Z349⟩,⟨Z1298,Z5024,Z1298,Z1298⟩,⟨Z2209,Z5957,Z2209,Z2209⟩,⟨Z3177,Z6873,Z3177,Z3177⟩⟩,⟨⟨(R u79 Z545 79),Z4466,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R Z1441 u84 84),(R Z5192 u124 124),(R Z1441 u84 84),(R Z1441 u84 84)⟩,⟨(R u48 (R u40 Z2471 40) 48),Z6156,(R u48 (R u40 Z2471 40) 48),(R u48 (R u40 Z2471 40) 48)⟩,⟨Z3352,(R (R Z7022 u70 70) u108 108),Z3352,Z3352⟩⟩,⟨⟨(R (R u15 Z741 15) u47 47),(R Z4772 u84 84),(R (R u15 Z741 15) u47 47),(R (R u15 Z741 15) u47 47)⟩,⟨Z1771,Z5472,Z1771,Z1771⟩,⟨Z2685,(R Z6432 u108 108),Z2685,Z2685⟩,⟨Z3589,(R Z7163 u108 108),Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z166,Z3854,Z7339,Z166⟩,⟨Z1037,(R Z4926 u84 84),Z1037,Z1037⟩,⟨(R u48 (R u40 Z2032 40) 48),Z5760,(R u48 (R u40 Z2032 40) 48),(R u48 (R u40 Z2032 40) 48)⟩,⟨(R u106 Z3008 106),(R (R Z6749 u82 82) u85 85),(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R u1 Z426 1),Z4157,(R Z7673 u108 108),(R u1 Z426 1)⟩,⟨(R u94 Z1327 94),(R Z5060 u84 84),(R u94 Z1327 94),(R u94 Z1327 94)⟩,⟨(R u48 Z2259 48),Z6008,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R u63 Z3237 63),(R Z6893 u70 70),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z590,Z4570,Z590,Z590⟩,⟨(R Z1499 u85 85),(R Z5246 u84 84),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u113 Z2530 113),(R Z6202 u82 82),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3418,(R Z7044 u82 82),Z3418,Z3418⟩⟩,⟨⟨Z758,(R Z4811 u124 124),Z758,Z758⟩,⟨Z1810,Z5546,Z1810,Z1810⟩,⟨Z2755,Z6492,Z2755,Z2755⟩,⟨Z3647,(R (R Z7183 u82 82) u108 108),Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3716,(R Z7226 u82 82),(R u65 Z24 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4849,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u98 Z1860 98),Z5611,(R u98 Z1860 98),(R u98 Z1860 98)⟩,⟨(R u127 Z2841 127),(R Z6666 u118 118),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u1 Z211 1),Z3885,(R Z7425 u85 85),(R u1 Z211 1)⟩,⟨(R u88 (R u86 Z1223 86) 88),Z4978,(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨(R Z2104 u42 42),Z5795,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨Z3085,(R Z6789 u85 85),Z3085,Z3085⟩⟩,⟨⟨(R Z483 u42 42),(R (R Z4246 u84 84) u124 124),Z7791,(R Z483 u42 42)⟩,⟨Z1390,Z5143,Z1390,Z1390⟩,⟨Z2344,(R Z6052 u70 70),Z2344,Z2344⟩,⟨Z3264,(R Z6928 u70 70),Z3264,Z3264⟩⟩,⟨⟨(R u79 Z645 79),(R Z4730 u124 124),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5275 u84 84) u124 124),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2608 49),Z6260,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3495,(R Z7079 u85 85),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z3765,(R (R Z7267 u82 82) u108 108),(R u98 (R u65 Z70 65) 98)⟩,⟨Z926,Z4871,Z926,Z926⟩,⟨(R Z1920 u97 97),Z5674,(R Z1920 u97 97),(R Z1920 u97 97)⟩,⟨(R u49 Z2920 49),(R Z6704 u118 118),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u15 Z309 15),Z4026,Z7597,(R u15 Z309 15)⟩,⟨Z1277,Z5009,Z1277,Z1277⟩,⟨(R u106 (R u98 Z2170 98) 106),Z5836,(R u106 (R u98 Z2170 98) 106),(R u106 (R u98 Z2170 98) 106)⟩,⟨(R u63 Z3139 63),Z6826,(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R u15 Z517 15),Z4382,(R Z7842 u118 118),(R u15 Z517 15)⟩,⟨Z1407,Z5164,Z1407,Z1407⟩,⟨Z2383,(R Z6104 u82 82),Z2383,Z2383⟩,⟨Z3321,(R (R Z6977 u70 70) u108 108),Z3321,Z3321⟩⟩,⟨⟨(R Z695 u30 30),Z4756,(R Z695 u30 30),(R Z695 u30 30)⟩,⟨(R u106 (R u98 Z1749 98) 106),(R Z5311 u84 84),(R u106 (R u98 Z1749 98) 106),(R u106 (R u98 Z1749 98) 106)⟩,⟨Z2662,(R Z6328 u85 85),Z2662,Z2662⟩,⟨Z3543,Z7137,Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3817,(R Z7294 u85 85),(R u65 Z129 65)⟩,⟨Z978,Z4911,Z978,Z978⟩,⟨(R u40 Z1978 40),(R Z5730 u124 124),(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨Z2966,(R Z6731 u82 82),Z2966,Z2966⟩⟩,⟨⟨(R Z374 u24 24),(R Z4114 u124 124),(R Z7630 u118 118),(R Z374 u24 24)⟩,⟨Z1308,Z5030,Z1308,Z1308⟩,⟨Z2230,(R Z5964 u82 82),Z2230,Z2230⟩,⟨Z3194,(R Z6877 u108 108),Z3194,Z3194⟩⟩,⟨⟨(R u79 Z556 79),Z4510,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R (R Z1446 u84 84) u124 124),(R Z5222 u84 84),(R (R Z1446 u84 84) u124 124),(R (R Z1446 u84 84) u124 124)⟩,⟨(R u49 Z2511 49),(R Z6164 u118 118),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3372,(R (R Z7028 u70 70) u108 108),Z3372,Z3372⟩⟩,⟨⟨(R u79 Z745 79),(R Z4776 u84 84),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1785,(R Z5497 u124 124),Z1785,Z1785⟩,⟨(R (R Z2697 u84 84) u124 124),Z6440,(R (R Z2697 u84 84) u124 124),(R (R Z2697 u84 84) u124 124)⟩,⟨Z3596,Z7167,Z3596,Z3596⟩⟩⟩,⟨⟨⟨Z176,Z3863,Z7367,Z176⟩,⟨Z1049,(R Z4931 u84 84),Z1049,Z1049⟩,⟨(R u48 (R u40 Z2038 40) 48),(R Z5766 u124 124),(R u48 (R u40 Z2038 40) 48),(R u48 (R u40 Z2038 40) 48)⟩,⟨(R u63 Z3019 63),(R Z6756 u82 82),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4182 u124 124),(R Z7679 u108 108),(R u65 Z440 65)⟩,⟨Z1341,(R Z5065 u84 84),Z1341,Z1341⟩,⟨(R Z2266 u42 42),Z6014,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R u63 (R Z3247 u47 47) 63),(R Z6898 u70 70),(R u63 (R Z3247 u47 47) 63),(R u63 (R Z3247 u47 47) 63)⟩⟩,⟨⟨Z599,(R Z4582 u124 124),Z599,Z599⟩,⟨(R u94 (R u86 Z1534 86) 94),(R Z5252 u84 84),(R u94 (R u86 Z1534 86) 94),(R u94 (R u86 Z1534 86) 94)⟩,⟨(R u113 Z2536 113),(R (R Z6214 u82 82) u108 108),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3433,(R Z7049 u82 82),Z3433,Z3433⟩⟩,⟨⟨(R u48 (R u15 Z762 15) 48),Z4816,(R u48 (R u15 Z762 15) 48),(R u48 (R u15 Z762 15) 48)⟩,⟨(R Z1815 u97 97),Z5551,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R Z2775 u22 22),Z6588,(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3663,(R Z7187 u82 82),Z3663,Z3663⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3680,(R (R Z7198 u82 82) u85 85),(R u1 Z7 1)⟩,⟨(R u48 (R u15 Z767 15) 48),(R Z4824 u124 124),(R u48 (R u15 Z767 15) 48),(R u48 (R u15 Z767 15) 48)⟩,⟨(R u40 Z1825 40),Z5558,(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨Z2806,Z6600,Z2806,Z2806⟩⟩,⟨⟨(R Z188 u84 84),Z3874,(R Z7389 u108 108),(R Z188 u84 84)⟩,⟨(R Z1153 u24 24),Z4955,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u48 (R u40 Z2045 40) 48),Z5778,(R u48 (R u40 Z2045 40) 48),(R u48 (R u40 Z2045 40) 48)⟩,⟨(R u63 Z3035 63),(R Z6763 u82 82),(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4206 u84 84),Z7684,(R u65 Z450 65)⟩,⟨Z1366,(R Z5072 u84 84),Z1366,Z1366⟩,⟨(R Z2318 u47 47),(R Z6024 u118 118),(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨(R u127 Z3252 127),(R (R Z6908 u70 70) u82 82),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z612,Z4602,Z612,Z612⟩,⟨(R u94 (R u86 Z1540 86) 94),(R Z5260 u84 84),(R u94 (R u86 Z1540 86) 94),(R u94 (R u86 Z1540 86) 94)⟩,⟨(R u49 Z2543 49),(R Z6224 u82 82),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3456,Z7055,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3735,(R Z7235 u82 82),(R u65 Z31 65)⟩,⟨Z879,(R Z4857 u124 124),Z879,Z879⟩,⟨Z1896,Z5622,Z1896,Z1896⟩,⟨(R u127 Z2852 127),(R Z6678 u108 108),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z249,Z3931,(R (R Z7463 u85 85) u108 108),Z249⟩,⟨Z1241,Z4986,Z1241,Z1241⟩,⟨(R u106 Z2112 106),Z5808,(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨Z3093,Z6809,Z3093,Z3093⟩⟩,⟨⟨(R u106 Z492 106),Z4326,Z7807,(R u106 Z492 106)⟩,⟨Z1396,Z5149,Z1396,Z1396⟩,⟨(R u48 Z2351 48),(R Z6080 u70 70),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R u63 Z3269 63),(R (R (R Z6941 u70 70) u85 85) u108 108),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z657 79),Z4739,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R (R Z1627 u24 24) u30 30),(R (R Z5283 u84 84) u124 124),(R (R Z1627 u24 24) u30 30),(R (R Z1627 u24 24) u30 30)⟩,⟨(R u113 Z2623 113),(R Z6276 u108 108),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3510,Z7101,Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3774,(R Z7282 u82 82),(R u1 Z100 1)⟩,⟨Z960,Z4878,Z960,Z960⟩,⟨(R u40 Z1928 40),Z5712,(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨(R u113 Z2940 113),(R Z6713 u70 70),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u79 Z334 79),(R Z4054 u84 84),(R Z7607 u108 108),(R u79 Z334 79)⟩,⟨Z1287,Z5015,Z1287,Z1287⟩,⟨(R u106 Z2181 106),Z5867,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u127 Z3154 127),Z6853,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z529 15),Z4426,(R Z7847 u108 108),(R u15 Z529 15)⟩,⟨Z1412,Z5178,Z1412,Z1412⟩,⟨(R Z2398 u112 112),Z6124,(R Z2398 u112 112),(R Z2398 u112 112)⟩,⟨Z3326,(R Z7003 u70 70),Z3326,Z3326⟩⟩,⟨⟨(R u94 Z716 94),Z4762,(R u94 Z716 94),(R u94 Z716 94)⟩,⟨(R u106 (R u98 Z1755 98) 106),Z5454,(R u106 (R u98 Z1755 98) 106),(R u106 (R u98 Z1755 98) 106)⟩,⟨Z2668,(R Z6340 u85 85),Z2668,Z2668⟩,⟨Z3561,Z7146,Z3561,Z3561⟩⟩⟩,⟨⟨⟨Z159,Z3830,(R Z7327 u108 108),Z159⟩,⟨Z986,Z4918,Z986,Z986⟩,⟨Z2016,Z5751,Z2016,Z2016⟩,⟨Z2980,Z6739,Z2980,Z2980⟩⟩,⟨⟨(R u1 Z408 1),Z4130,Z7657,(R u1 Z408 1)⟩,⟨(R u94 Z1315 94),(R Z5045 u124 124),(R u94 Z1315 94),(R u94 Z1315 94)⟩,⟨(R Z2240 u108 108),Z5980,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u94 Z3213 94),Z6882,(R u94 Z3213 94),(R u94 Z3213 94)⟩⟩,⟨⟨Z579,Z4542,Z579,Z579⟩,⟨(R Z1469 u30 30),(R Z5232 u84 84),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u49 Z2518 49),(R (R Z6176 u82 82) u85 85),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3380,(R (R Z7034 u70 70) u118 118),Z3380,Z3380⟩⟩,⟨⟨(R u79 Z750 79),Z4801,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1796,Z5532,Z1796,Z1796⟩,⟨(R u49 Z2707 49),(R Z6473 u108 108),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3617,(R Z7172 u118 118),Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3696,(R Z7215 u82 82),(R u1 Z12 1)⟩,⟨(R u79 Z789 79),Z4829,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R u40 Z1835 40),(R Z5584 u124 124),(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨(R u63 Z2820 63),Z6620,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R Z192 u84 84),Z3878,(R Z7393 u118 118),(R Z192 u84 84)⟩,⟨(R Z1181 u85 85),Z4966,(R Z1181 u85 85),(R Z1181 u85 85)⟩,⟨(R u48 (R u40 Z2050 40) 48),(R Z5786 u124 124),(R u48 (R u40 Z2050 40) 48),(R u48 (R u40 Z2050 40) 48)⟩,⟨(R u127 Z3057 127),Z6775,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z460,(R Z4214 u84 84),(R Z7774 u118 118),Z460⟩,⟨Z1375,Z5116,Z1375,Z1375⟩,⟨Z2330,(R Z6030 u70 70),Z2330,Z2330⟩,⟨(R u127 Z3256 127),(R (R Z6914 u70 70) u82 82),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R Z616 u108 108),Z4638,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u94 Z1545 94),(R (R Z5266 u84 84) u124 124),(R u94 Z1545 94),(R u94 Z1545 94)⟩,⟨(R u49 Z2550 49),(R Z6232 u82 82),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3463,Z7064,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3756,(R Z7259 u82 82),(R u1 Z37 1)⟩,⟨Z888,Z4862,Z888,Z888⟩,⟨Z1905,Z5653,Z1905,Z1905⟩,⟨(R u40 Z2865 40),(R Z6686 u108 108),(R u40 Z2865 40),(R u40 Z2865 40)⟩⟩,⟨⟨Z269,(R Z3982 u84 84),(R Z7487 u85 85),Z269⟩,⟨Z1259,Z4994,Z1259,Z1259⟩,⟨(R u106 Z2119 106),Z5815,(R u106 Z2119 106),(R u106 Z2119 106)⟩,⟨Z3097,Z6815,Z3097,Z3097⟩⟩,⟨⟨(R u106 Z500 106),Z4346,(R Z7811 u108 108),(R u106 Z500 106)⟩,⟨Z1400,(R Z5155 u124 124),Z1400,Z1400⟩,⟨(R u48 Z2363 48),(R Z6090 u70 70),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨(R u63 (R u48 Z3274 48) 63),(R (R Z6966 u70 70) u108 108),(R u63 (R u48 Z3274 48) 63),(R u63 (R u48 Z3274 48) 63)⟩⟩,⟨⟨Z669,Z4743,Z669,Z669⟩,⟨(R u94 Z1644 94),(R (R Z5290 u84 84) u124 124),(R u94 Z1644 94),(R u94 Z1644 94)⟩,⟨(R u113 Z2634 113),(R Z6286 u118 118),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3524,Z7106,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3799,(R (R Z7286 u82 82) u108 108),(R u65 Z115 65)⟩,⟨(R Z965 u84 84),Z4891,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R u40 Z1938 40),Z5717,(R u40 Z1938 40),(R u40 Z1938 40)⟩,⟨(R u113 Z2952 113),(R Z6719 u70 70),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u79 Z343 79),Z4074,Z7622,(R u79 Z343 79)⟩,⟨Z1292,Z5020,Z1292,Z1292⟩,⟨Z2191,Z5938,Z2191,Z2191⟩,⟨(R u127 Z3165 127),Z6860,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z539 79),Z4446,(R Z7851 u118 118),(R u79 Z539 79)⟩,⟨Z1423,Z5186,Z1423,Z1423⟩,⟨(R u48 (R u40 Z2465 40) 48),(R Z6150 u108 108),(R u48 (R u40 Z2465 40) 48),(R u48 (R u40 Z2465 40) 48)⟩,⟨Z3342,(R Z7012 u70 70),Z3342,Z3342⟩⟩,⟨⟨(R u15 Z731 15),Z4767,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u98 (R Z1761 u97 97) 98),Z5467,(R u98 (R Z1761 u97 97) 98),(R u98 (R Z1761 u97 97) 98)⟩,⟨Z2672,Z6420,Z2672,Z2672⟩,⟨Z3575,Z7151,Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z163,Z3847,Z7334,Z163⟩,⟨(R Z993 u24 24),(R Z4923 u84 84),(R Z993 u24 24),(R Z993 u24 24)⟩,⟨(R Z2027 u104 104),Z5756,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R Z2990 u42 42),(R Z6746 u118 118),(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R u1 Z420 1),Z4153,Z7664,(R u1 Z420 1)⟩,⟨(R u94 Z1321 94),(R Z5054 u124 124),(R u94 Z1321 94),(R u94 Z1321 94)⟩,⟨(R u48 Z2249 48),Z5998,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R Z3224 u118 118),(R (R Z6886 u70 70) u85 85),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨Z586,Z4554,Z586,Z586⟩,⟨(R u94 Z1480 94),(R Z5241 u84 84),(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨(R u113 Z2526 113),(R Z6188 u82 82),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3413,(R (R Z7038 u82 82) u85 85),Z3413,Z3413⟩⟩,⟨⟨(R u79 Z754 79),Z4805,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1800,Z5542,Z1800,Z1800⟩,⟨(R u113 Z2738 113),Z6482,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3642,(R Z7179 u82 82),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3703,(R Z7223 u82 82),(R u65 Z20 65)⟩,⟨Z811,Z4839,Z811,Z811⟩,⟨(R u98 Z1847 98),Z5607,(R u98 Z1847 98),(R u98 Z1847 98)⟩,⟨(R u127 Z2834 127),Z6660,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u1 Z200 1),Z3882,(R Z7397 u118 118),(R u1 Z200 1)⟩,⟨(R u88 Z1216 88),Z4973,(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨Z2096,Z5791,Z2096,Z2096⟩,⟨(R Z3068 u124 124),(R Z6781 u85 85),(R Z3068 u124 124),(R Z3068 u124 124)⟩⟩,⟨⟨Z480,(R Z4230 u84 84),(R Z7788 u108 108),Z480⟩,⟨Z1383,Z5138,Z1383,Z1383⟩,⟨Z2341,(R Z6038 u70 70),Z2341,Z2341⟩,⟨(R u127 Z3260 127),(R Z6920 u70 70),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z622 15),Z4690,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5271 u84 84),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2594,Z6244,Z2594,Z2594⟩,⟨Z3489,(R Z7069 u85 85),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3762,(R (R Z7263 u82 82) u118 118),(R u1 Z43 1)⟩,⟨Z923,Z4867,Z923,Z923⟩,⟨Z1913,Z5666,Z1913,Z1913⟩,⟨(R u88 Z2903 88),(R Z6696 u118 118),(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R Z273 u22 22),Z4006,Z7575,(R Z273 u22 22)⟩,⟨Z1265,Z5004,Z1265,Z1265⟩,⟨(R u106 (R u98 Z2167 98) 106),(R Z5826 u124 124),(R u106 (R u98 Z2167 98) 106),(R u106 (R u98 Z2167 98) 106)⟩,⟨(R u63 Z3127 63),Z6823,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z506,Z4366,(R Z7834 u108 108),Z506⟩,⟨Z1404,Z5160,Z1404,Z1404⟩,⟨(R u106 Z2380 106),(R Z6098 u70 70),(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨Z3317,(R Z6973 u70 70),Z3317,Z3317⟩⟩,⟨⟨Z689,Z4750,Z689,Z689⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5304 u84 84),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2647,(R Z6302 u85 85),Z2647,Z2647⟩,⟨Z3539,Z7115,Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3813,(R (R Z7290 u82 82) u118 118),(R u65 Z126 65)⟩,⟨Z972,(R Z4901 u124 124),Z972,Z972⟩,⟨(R u98 Z1955 98),(R Z5723 u124 124),(R u98 Z1955 98),(R u98 Z1955 98)⟩,⟨(R u113 Z2958 113),(R Z6728 u70 70),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z353,Z4086,Z7627,Z353⟩,⟨Z1302,Z5026,Z1302,Z1302⟩,⟨(R Z2212 u47 47),Z5958,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3182,(R Z6874 u108 108),Z3182,Z3182⟩⟩,⟨⟨(R u79 Z550 79),Z4470,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R (R Z1442 u84 84) u124 124),(R Z5211 u84 84),(R (R Z1442 u84 84) u124 124),(R (R Z1442 u84 84) u124 124)⟩,⟨(R u48 (R Z2477 u47 47) 48),Z6158,(R u48 (R Z2477 u47 47) 48),(R u48 (R Z2477 u47 47) 48)⟩,⟨Z3355,(R Z7024 u70 70),Z3355,Z3355⟩⟩,⟨⟨(R u79 Z742 79),(R Z4773 u84 84),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1782,Z5473,Z1782,Z1782⟩,⟨(R Z2694 u124 124),Z6434,(R Z2694 u124 124),(R Z2694 u124 124)⟩,⟨Z3591,(R Z7164 u108 108),Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z167,Z3858,Z7340,Z167⟩,⟨Z1038,(R Z4927 u84 84),Z1038,Z1038⟩,⟨(R u40 Z2033 40),Z5762,(R u40 Z2033 40),(R u40 Z2033 40)⟩,⟨(R u106 Z3010 106),(R Z6751 u82 82),(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨Z429,Z4159,Z7675,Z429⟩,⟨Z1330,(R Z5062 u84 84),Z1330,Z1330⟩,⟨(R u48 Z2260 48),(R Z6009 u108 108),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R u63 Z3238 63),(R Z6895 u70 70),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z591,Z4577,Z591,Z591⟩,⟨(R u94 (R u86 Z1528 86) 94),(R Z5247 u84 84),(R u94 (R u86 Z1528 86) 94),(R u94 (R u86 Z1528 86) 94)⟩,⟨(R u113 Z2531 113),(R Z6204 u82 82),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3420,(R Z7045 u82 82),Z3420,Z3420⟩⟩,⟨⟨(R u15 Z759 15),Z4812,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z1812 u97 97),Z5548,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨Z2764,Z6572,Z2764,Z2764⟩,⟨Z3649,(R Z7184 u82 82),Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3719,(R Z7229 u82 82),(R u65 Z25 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4850,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R (R Z1869 u104 104) u108 108),Z5614,(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨(R u127 Z2846 127),(R Z6668 u118 118),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u1 Z213 1),Z3886,(R Z7426 u85 85),(R u1 Z213 1)⟩,⟨(R u88 (R u86 Z1224 86) 88),Z4980,(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨(R Z2105 u42 42),Z5802,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨Z3086,(R Z6790 u85 85),Z3086,Z3086⟩⟩,⟨⟨(R Z484 u42 42),(R Z4250 u84 84),(R Z7794 u118 118),(R Z484 u42 42)⟩,⟨Z1392,Z5145,Z1392,Z1392⟩,⟨Z2345,(R Z6054 u70 70),Z2345,Z2345⟩,⟨(R u63 Z3265 63),(R Z6929 u70 70),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z646 79),Z4733,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5276 u84 84),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2609 49),Z6264,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3496,(R Z7081 u85 85),Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z88,Z3767,(R Z7269 u82 82),Z88⟩,⟨Z936,Z4873,Z936,Z936⟩,⟨(R Z1922 u97 97),(R Z5705 u124 124),(R Z1922 u97 97),(R Z1922 u97 97)⟩,⟨(R u49 Z2921 49),Z6706,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u15 Z317 15),Z4038,(R Z7600 u108 108),(R u15 Z317 15)⟩,⟨Z1282,(R Z5010 u124 124),Z1282,Z1282⟩,⟨(R u106 (R u98 Z2171 98) 106),(R Z5855 u124 124),(R u106 (R u98 Z2171 98) 106),(R u106 (R u98 Z2171 98) 106)⟩,⟨(R u63 Z3140 63),(R Z6827 u118 118),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z518 15),Z4387,(R Z7843 u108 108),(R u15 Z518 15)⟩,⟨Z1408,Z5166,Z1408,Z1408⟩,⟨Z2384,Z6106,Z2384,Z2384⟩,⟨Z3322,(R Z6978 u70 70),Z3322,Z3322⟩⟩,⟨⟨(R u94 Z703 94),Z4757,(R u94 Z703 94),(R u94 Z703 94)⟩,⟨(R u98 Z1750 98),(R (R Z5312 u84 84) u124 124),(R u98 Z1750 98),(R u98 Z1750 98)⟩,⟨Z2664,(R (R Z6330 u85 85) u108 108),Z2664,Z2664⟩,⟨Z3553,Z7139,Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3823,(R Z7295 u85 85),(R u65 Z130 65)⟩,⟨Z979,Z4912,Z979,Z979⟩,⟨(R u40 Z1980 40),(R Z5741 u124 124),(R u40 Z1980 40),(R u40 Z1980 40)⟩,⟨Z2969,Z6732,Z2969,Z2969⟩⟩,⟨⟨(R u88 Z385 88),Z4117,Z7631,(R u88 Z385 88)⟩,⟨(R Z1309 u30 30),Z5033,(R Z1309 u30 30),(R Z1309 u30 30)⟩,⟨Z2235,Z5968,Z2235,Z2235⟩,⟨(R Z3199 u30 30),Z6878,(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨(R u79 Z557 79),Z4514,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1447,(R Z5224 u84 84),Z1447,Z1447⟩,⟨(R u49 Z2514 49),Z6168,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3373,(R (R (R Z7029 u70 70) u108 108) u118 118),Z3373,Z3373⟩⟩,⟨⟨(R u79 Z746 79),(R Z4778 u84 84),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1786,(R Z5506 u124 124),Z1786,Z1786⟩,⟨(R (R Z2698 u84 84) u124 124),(R Z6444 u118 118),(R (R Z2698 u84 84) u124 124),(R (R Z2698 u84 84) u124 124)⟩,⟨Z3613,(R Z7168 u118 118),Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z178,Z3864,(R Z7375 u118 118),Z178⟩,⟨Z1129,(R Z4932 u84 84),Z1129,Z1129⟩,⟨(R u48 (R u40 Z2039 40) 48),Z5767,(R u48 (R u40 Z2039 40) 48),(R u48 (R u40 Z2039 40) 48)⟩,⟨(R u63 Z3023 63),(R (R Z6759 u82 82) u108 108),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u65 Z441 65),Z4186,(R (R Z7680 u108 108) u118 118),(R u65 Z441 65)⟩,⟨Z1343,(R Z5067 u84 84),Z1343,Z1343⟩,⟨Z2295,Z6016,Z2295,Z2295⟩,⟨(R u127 Z3248 127),(R Z6900 u70 70),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z602,Z4586,Z602,Z602⟩,⟨(R u94 (R u86 Z1535 86) 94),(R Z5255 u84 84),(R u94 (R u86 Z1535 86) 94),(R u94 (R u86 Z1535 86) 94)⟩,⟨(R u113 Z2538 113),(R (R Z6216 u82 82) u108 108),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3434,(R Z7050 u82 82),Z3434,Z3434⟩⟩,⟨⟨(R u15 Z763 15),Z4817,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z1817 u97 97),Z5553,(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨(R Z2776 u22 22),Z6590,(R Z2776 u22 22),(R Z2776 u22 22)⟩,⟨Z3665,(R (R Z7189 u82 82) u85 85),Z3665,Z3665⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34515 ok34515)
