import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H3_R1_H4_R1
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
private def s36638 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391821) (lf 1098981670956531750) (lf 57349)) (node (lf 270365) (lf 7379481339386699038744) (lf 270365) (lf 270365)) (node (lf 43435877294091) (lf 7896071253637961613364) (lf 43435877294091) (lf 43435877294091)) (node (lf 16175194349) (lf 1062954528037240892) (lf 16175194349) (lf 16175194349))) (node (node (lf 13624369291) (lf 3375485) (lf 1098981670956531768) (lf 13624369291)) (node (lf 16174817425) (lf 9298140881439586730008) (lf 16174817425) (lf 16174817425)) (node (lf 113263389507728) (lf 1135043458022473786) (lf 113263389507728) (lf 113263389507728)) (node (lf 17181909236) (lf 1098959680723648520) (lf 17181909236) (lf 17181909236))) (node (node (lf 10134659219) (lf 136352529596474) (lf 111057654480970) (lf 10134659219)) (node (lf 35737953542169) (lf 9298077833243826683932) (lf 35737953542169) (lf 35737953542169)) (node (lf 68725718605901) (lf 105012755791880) (lf 68725718605901) (lf 68725718605901)) (node (lf 8658067569) (lf 8707529812508821061644) (lf 8658067569) (lf 8658067569))) (node (node (lf 1269787) (lf 6715425569931664982032) (lf 1269787) (lf 1269787)) (node (lf 1564847) (lf 136353266909228) (lf 1564847) (lf 1564847)) (node (lf 7315742763) (lf 1098959680724000788) (lf 7315742763) (lf 7315742763)) (node (lf 3522847) (lf 81370840088596) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1204359) (lf 3359067) (lf 882798990016839722) (lf 1204359)) (node (lf 417827) (lf 1116991673835356184) (lf 417827) (lf 417827)) (node (lf 8634058123378647646346) (lf 8043708256622689763380) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16577880243) (lf 122608834805830) (lf 16577880243) (lf 16577880243))) (node (node (lf 112710479093899) (lf 83567380365336) (lf 1062964968028782648) (lf 112710479093899)) (node (lf 100617462112403) (lf 6641611578635998052380) (lf 100617462112403) (lf 100617462112403)) (node (lf 14698569875) (lf 1117010368217661504) (lf 14698569875) (lf 14698569875)) (node (lf 68727732084845) (lf 882803388063301640) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 10182836929063844724740) (lf 963883583041880142) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 9224227824150620029098) (lf 918829986595848236) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 942187) (lf 12818645000) (lf 942187) (lf 942187)) (node (lf 3219847) (lf 7231925394598193938444) (lf 3219847) (lf 3219847))) (node (node (lf 1286173) (lf 7379562399781945344016) (lf 1286173) (lf 1286173)) (node (lf 1630403) (lf 9297969756748374245422) (lf 1630403) (lf 1630403)) (node (lf 68727060930661) (lf 14966030374) (lf 68727060930661) (lf 68727060930661)) (node (lf 3506477) (lf 81370034929684) (lf 3506477) (lf 3506477)))) (node (node (node (lf 1220741) (lf 3342691) (lf 1062942977796309034) (lf 1220741)) (node (lf 129205167055019) (lf 1116994972370288664) (lf 129205167055019) (lf 129205167055019)) (node (lf 13758980293) (lf 7600923349557583544374) (lf 13758980293) (lf 13758980293)) (node (lf 16980549875) (lf 12818645084) (lf 16980549875) (lf 16980549875))) (node (node (lf 9731956875) (lf 878307490923020316) (lf 909830485801779260) (lf 9731956875)) (node (lf 64324987412501) (lf 8043591149838238384156) (lf 64324987412501) (lf 64324987412501)) (node (lf 7986667591) (lf 8855401035659521736776) (lf 7986667591) (lf 7986667591)) (node (lf 141304224719085) (lf 909830483788398600) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 12147925125) (lf 6715299469142098378768) (lf 12147925125) (lf 12147925125)) (node (lf 35738221977629) (lf 864791188308672556) (lf 35738221977629) (lf 35738221977629)) (node (lf 7315726437) (lf 1004411577950584844) (lf 7315726437) (lf 7315726437)) (node (lf 3260681) (lf 9002857861673805905932) (lf 3260681) (lf 3260681))) (node (node (lf 103914654638221) (lf 1117024658647810064) (lf 103914654638221) (lf 103914654638221)) (node (lf 98531217821735768226848834) (lf 8043681231726390607918) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 139104127590605) (lf 122607492333618) (lf 139104127590605) (lf 139104127590605)) (node (lf 3326265) (lf 891794097059708948) (lf 3326265) (lf 3326265)))) (node (node (node (lf 79791760533807327459983364) (lf 3457393) (lf 909824987438334002) (lf 79791760533807327459983364)) (node (lf 1351139265865949196) (lf 9298059816646293913624) (lf 1351139265865949196) (lf 1351139265865949196)) (node (lf 13893198023) (lf 7527136375461634375738) (lf 13893198023) (lf 13893198023)) (node (lf 13798700558169410289718) (lf 882782497342062600) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 1224996691971768328) (lf 136352529498158) (lf 909834883848290372) (lf 1224996691971768328)) (node (lf 1098981675319574676) (lf 7600923335263932383260) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 51133398278219) (lf 9298140910026889052236) (lf 51133398278219) (lf 51133398278219)) (node (lf 2105595) (lf 1098993765584617480) (lf 2105595) (lf 2105595))) (node (node (lf 14429905047) (lf 7526974222785304559632) (lf 14429905047) (lf 14429905047)) (node (lf 139101174472885) (lf 963875879145439276) (lf 139101174472885) (lf 139101174472885)) (node (lf 7047274535) (lf 1004400583371014164) (lf 7047274535) (lf 7047274535)) (node (lf 3178773) (lf 9002920912068589207564) (lf 3178773) (lf 3178773))) (node (node (lf 1319063) (lf 783709901133545496) (lf 1319063) (lf 1319063)) (node (lf 8486466157489704943750) (lf 7527091336166825705524) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16175194319) (lf 122609103093816) (lf 16175194319) (lf 16175194319)) (node (lf 3195205) (lf 1062947375842476070) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 548869) (lf 3457359) (lf 1062957271447273510) (lf 548869)) (node (lf 4362346513) (lf 8855220865286147522584) (lf 4362346513) (lf 4362346513)) (node (lf 99740291233317385788735498) (lf 9298023803242437673012) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2105585) (lf 909834889686761540) (lf 2105585) (lf 2105585))) (node (node (lf 15944059559947) (lf 3506557) (lf 107759119401016) (lf 15944059559947)) (node (lf 30240126951443) (lf 810733698323677212) (lf 30240126951443) (lf 30240126951443)) (node (lf 131955087179920) (lf 8855337980866691924032) (lf 131955087179920) (lf 131955087179920)) (node (lf 8255332411) (lf 6174326792) (lf 8255332411) (lf 8255332411))) (node (node (lf 12013723795) (lf 927848738507571264) (lf 115455700992082) (lf 12013723795)) (node (lf 1405158271937314840) (lf 8855401011470265925660) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 8389369885) (lf 12818104328) (lf 8389369885) (lf 8389369885)) (node (lf 8657969217) (lf 846753699786440716) (lf 8657969217) (lf 8657969217))) (node (node (lf 3959644179) (lf 7527082309176361648144) (lf 3959644179) (lf 3959644179)) (node (lf 11806492703664705601592) (lf 1080983764853276716) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 15906726091) (lf 122606955348006) (lf 15906726091) (lf 15906726091)) (node (lf 3260711) (lf 7231889370199221420052) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1597587) (lf 3375457) (lf 1062942977796014122) (lf 1597587)) (node (lf 10846928735012479320070) (lf 7527091320773662916632) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 59928551710789) (lf 8855401024664405458996) (lf 59928551710789) (lf 59928551710789)) (node (lf 9224480056519836713138) (lf 122609103241290) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 702640716170477700) (lf 878304192119652376) (lf 129749620686904) (lf 702640716170477700)) (node (lf 102816619585683) (lf 7895990175650529263644) (lf 102816619585683) (lf 102816619585683)) (node (lf 16443400341) (lf 9298140903429819285568) (lf 16443400341) (lf 16443400341)) (node (lf 68727329366109) (lf 1098976173398310920) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 10268876947) (lf 136353804738646) (lf 10268876947) (lf 10268876947)) (node (lf 1548349) (lf 1135002771930857516) (lf 1548349) (lf 1548349)) (node (lf 1892581) (lf 134153237331976) (lf 1892581) (lf 1892581)) (node (lf 3285391) (lf 846753699786588172) (lf 3285391) (lf 3285391))) (node (node (lf 51131384569877) (lf 9298023783451228373008) (lf 51131384569877) (lf 51131384569877)) (node (lf 11953940561512800755778) (lf 7084387489496965791790) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 62129722466349) (lf 134153237332006) (lf 62129722466349) (lf 62129722466349)) (node (lf 3506479) (lf 7231970434992514236436) (lf 3506479) (lf 3506479)))) (node (node (node (lf 1543577607) (lf 3260777) (lf 97862709346354) (lf 1543577607)) (node (lf 128655344124075) (lf 7600923333064909127704) (lf 128655344124075) (lf 128655344124075)) (node (lf 112713566560397) (lf 9298023804341949300790) (lf 112713566560397) (lf 112713566560397)) (node (lf 16980582645) (lf 129755190755432) (lf 16980582645) (lf 16980582645))) (node (node (lf 13892706443) (lf 95660598984739) (lf 8707809062073997606972) (lf 13892706443)) (node (lf 11363464596172608782356) (lf 7084369465202851627036) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 118211661586583) (lf 1117012567777820744) (lf 118211661586583) (lf 118211661586583)) (node (lf 1153060609606975724) (lf 1062952873400696840) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 1677910023) (lf 7526956208386795044880) (lf 1677910023) (lf 1677910023)) (node (lf 68723839311901) (lf 136351656099884) (lf 68723839311901) (lf 68723839311901)) (node (lf 7315693637) (lf 105012756447244) (lf 7315693637) (lf 7315693637)) (node (lf 3195149) (lf 882782498953134092) (lf 3195149) (lf 3195149))) (node (node (lf 846764701413228692) (lf 6641530511643681980440) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 118211393167559) (lf 7600977388355065577518) (lf 118211393167559) (lf 118211393167559)) (node (lf 1135039063399416012) (lf 122607492628530) (lf 1135039063399416012) (lf 1135039063399416012)) (node (lf 3473723) (lf 9002920916466635718676) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1138699) (lf 3424627) (lf 9002956961756329164850) (lf 1138699)) (node (lf 11142328850567594819598) (lf 8855355973274968883224) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 8781650092016033906830) (lf 9298023806540972556346) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16712130743) (lf 76971988058120) (lf 16712130743) (lf 16712130743))) (node (node (lf 10805715085) (lf 136351521865763) (lf 107759119597636) (lf 10805715085)) (node (lf 65424767508519) (lf 9298023790048298139676) (lf 65424767508519) (lf 65424767508519)) (node (lf 12765696388745191374874) (lf 1117010369157185614) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 2105535) (lf 129749620686856) (lf 2105535) (lf 2105535))) (node (node (lf 1677910025) (lf 783705503087034384) (lf 1677910025) (lf 1677910025)) (node (lf 1135012671898730676) (lf 918844280247222316) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 16040911047) (lf 1004406080929234964) (lf 16040911047) (lf 16040911047)) (node (lf 3293461) (lf 76972794019852) (lf 3293461) (lf 3293461))) (node (node (lf 1269911) (lf 864774695634173976) (lf 1269911) (lf 1269911)) (node (lf 40136939708425) (lf 9297978767246163886132) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040911023) (lf 14966128696) (lf 16040911023) (lf 16040911023)) (node (lf 3342661) (lf 111055640920102) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 155659) (lf 3195219) (lf 134148203970598) (lf 155659)) (node (lf 10805813393) (lf 6862999526919656341528) (lf 10805813393) (lf 10805813393)) (node (lf 129207314784459) (lf 8855337974269622157364) (lf 129207314784459) (lf 129207314784459)) (node (lf 7986896947) (lf 122608700588100) (lf 7986896947) (lf 7986896947))) (node (node (lf 42333143965709) (lf 3506559) (lf 108858631045176) (lf 42333143965709)) (node (lf 63225878470707) (lf 900805692213264412) (lf 63225878470707) (lf 63225878470707)) (node (lf 12470512453668972421186) (lf 7896125303430559924288) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 16980599003) (lf 93462246801416) (lf 16980599003) (lf 16980599003))) (node (node (lf 14161436819) (lf 136352529645632) (lf 129749620686940) (lf 14161436819)) (node (lf 94902964506261946789871642) (lf 1117024659453116444) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1827023) (lf 122607492284424) (lf 1827023) (lf 1827023)) (node (lf 17249050817) (lf 76972793577484) (lf 17249050817) (lf 17249050817))) (node (node (lf 12550643867) (lf 8855247882485865283600) (lf 12550643867) (lf 12550643867)) (node (lf 12953559201) (lf 1135039055815114796) (lf 12953559201) (lf 12953559201)) (node (lf 16846250187) (lf 14965735462) (lf 16846250187) (lf 16846250187)) (node (lf 3195179) (lf 801722103706828820) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1409359877) (lf 3490145) (lf 846770195413827626) (lf 1409359877)) (node (lf 32438747504683) (lf 1116992773347000344) (lf 32438747504683) (lf 32438747504683)) (node (lf 59928551710733) (lf 1117012566435643444) (lf 59928551710733) (lf 59928551710733)) (node (lf 13724936101522781798452) (lf 1099000918181838922) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 918820095354028164) (lf 927848735823216664) (lf 882808887232200764) (lf 918820095354028164)) (node (lf 1089971177462849682) (lf 9297942725255005323292) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 16376283284) (lf 7896125307828606435400) (lf 16376283284) (lf 16376283284)) (node (lf 114852675792889672658419804) (lf 111055640920072) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 99516339658901) (lf 136355549569136) (lf 99516339658901) (lf 99516339658901)) (node (lf 68723839311931) (lf 900818886352863276) (lf 68723839311931) (lf 68723839311931)) (node (lf 1925351) (lf 122604942049292) (lf 1925351) (lf 1925351)) (node (lf 3350935) (lf 76971988418572) (lf 3350935) (lf 3350935))) (node (node (lf 85837127663781805736280084) (lf 9298059812248247402512) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 11953940561512599404548) (lf 8043618181331607306286) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 110016382146554406048989228) (lf 1004410480452206634) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3277107) (lf 846758099980615700) (lf 3277107) (lf 3277107)))) (node (node (node (lf 13355835527) (lf 3195245) (lf 846774592655032370) (lf 13355835527)) (node (lf 33538124898317) (lf 1116998270905221144) (lf 33538124898317) (lf 33538124898317)) (node (lf 15906480269) (lf 8855355989767643299894) (lf 15906480269) (lf 15906480269)) (node (lf 16980549861) (lf 1099008064269221996) (lf 16980549861) (lf 16980549861))) (node (node (lf 7600842263877932630150) (lf 100060054863916) (lf 1062952873401057340) (lf 7600842263877932630150)) (node (lf 103915996995733) (lf 7084387479601361141788) (lf 103915996995733) (lf 103915996995733)) (node (lf 1108007568553951382) (lf 1135043458961997896) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1139548161054703804) (lf 107758314094600) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 10268893331) (lf 8855121781696298680336) (lf 10268893331) (lf 10268893331)) (node (lf 68723570745373) (lf 918836583665713196) (lf 68723570745373) (lf 68723570745373)) (node (lf 1941733) (lf 1062954524816015372) (lf 1941733) (lf 1941733)) (node (lf 3326221) (lf 7453376395475658784780) (lf 3326221) (lf 3326221))) (node (node (lf 270363) (lf 7379400274593406222360) (lf 270363) (lf 270363)) (node (lf 118210990497927) (lf 1117005968963125294) (lf 118210990497927) (lf 118210990497927)) (node (lf 7584211051) (lf 1062972119552196658) (lf 7584211051) (lf 7584211051)) (node (lf 3375425) (lf 1098959680724336660) (lf 3375425) (lf 3375425)))) (node (node (node (lf 5033385995) (lf 3277173) (lf 1098976173398753330) (lf 5033385995)) (node (lf 1581231) (lf 1117005967486730264) (lf 1581231) (lf 1581231)) (node (lf 16174932169) (lf 9298059835337991585850) (lf 16174932169) (lf 16174932169)) (node (lf 16577781943) (lf 765693303332175880) (lf 16577781943) (lf 16577781943))) (node (node (lf 1204243) (lf 1135006070465912884) (lf 1098986069003403332) (lf 1204243)) (node (lf 93696104730989123407855638) (lf 8855337961075482624028) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1126021967331868874) (lf 1117012568717344854) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 2056383) (lf 6567707499954620760076) (lf 2056383) (lf 2056383))) (node (node (lf 3825410069) (lf 963849490866208784) (lf 3825410069) (lf 3825410069)) (node (lf 1135012671898681500) (lf 1080973869248479276) (lf 1135012671898681500) (lf 1135012671898681500)) (node (lf 13282160193960349040712) (lf 1004413777510744084) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3440925) (lf 1098955282677825548) (lf 3440925) (lf 3440925))) (node (node (lf 1237135) (lf 963853888912719896) (lf 1237135) (lf 1237135)) (node (lf 7047028805) (lf 7600896326860307644468) (lf 7047028805) (lf 7047028805)) (node (lf 62129856946281) (lf 882810542942093372) (lf 62129856946281) (lf 62129856946281)) (node (lf 3293511) (lf 129749620293670) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1138821) (lf 3359063) (lf 801734195918815274) (lf 1138821)) (node (lf 12953329809) (lf 7600869289869380583448) (lf 12953329809) (lf 12953329809)) (node (lf 129207314768011) (lf 8043699249423435006004) (lf 129207314768011) (lf 129207314768011)) (node (lf 16846332147) (lf 1062972120760156228) (lf 16846332147) (lf 16846332147))) (node (node (lf 81000833945388945089052676) (lf 1135014318145765392) (lf 111057654333496) (lf 81000833945388945089052676)) (node (lf 92487031319406406334308386) (lf 981870486713892892) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 14698602707) (lf 9298077853035035983936) (lf 14698602707) (lf 14698602707)) (node (lf 16846250203) (lf 93465468026888) (lf 16846250203) (lf 16846250203))) (node (node (lf 15944596496389) (lf 1135017070347386952) (lf 15944596496389) (lf 15944596496389)) (node (lf 103916399648923) (lf 819750793317302316) (lf 103916399648923) (lf 103916399648923)) (node (lf 876645) (lf 122608700391432) (lf 876645) (lf 876645)) (node (lf 1157563659344281792) (lf 7231889365801174908940) (lf 1157563659344281792) (lf 1157563659344281792))) (node (node (lf 12550627467) (lf 7896026197850478526480) (lf 12550627467) (lf 12550627467)) (node (lf 581699) (lf 7600869301964008489006) (lf 581699) (lf 581699)) (node (lf 1941613) (lf 107764957872166) (lf 1941613) (lf 1941613)) (node (lf 3326251) (lf 882786895388934164) (lf 3326251) (lf 3326251)))) (node (node (node (lf 4630683653) (lf 3195235) (lf 8707746001783609655338) (lf 4630683653)) (node (lf 90068884478223274941366282) (lf 7527109335172172431384) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 59929625468941) (lf 1135043457619820596) (lf 59929625468941) (lf 59929625468941)) (node (lf 1675407238955302964) (lf 1062964973599031378) (lf 1675407238955302964) (lf 1675407238955302964))) (node (node (lf 1140973575) (lf 1080947480969109528) (lf 891816086486958140) (lf 1140973575)) (node (lf 31339638579221) (lf 7379508363183486566428) (lf 31339638579221) (lf 31339638579221)) (node (lf 1761367) (lf 8855365006862502707272) (lf 1761367) (lf 1761367)) (node (lf 114852675792886373586534460) (lf 129749620293640) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 12147957909) (lf 5756068777307456864272) (lf 12147957909) (lf 12147957909)) (node (lf 33539064438813) (lf 1080962874132037676) (lf 33539064438813) (lf 33539064438813)) (node (lf 1925315) (lf 122604942196748) (lf 1925315) (lf 1925315)) (node (lf 3383707) (lf 7231970430594467725324) (lf 3383707) (lf 3383707))) (node (node (lf 103914386186389) (lf 1117010364996435984) (lf 103914386186389) (lf 103914386186389)) (node (lf 13758931077) (lf 7527136368864564609070) (lf 13758931077) (lf 13758931077)) (node (lf 139104396091627) (lf 122606955855914) (lf 139104396091627) (lf 139104396091627)) (node (lf 3178809) (lf 7453367392674450538516) (lf 3178809) (lf 3178809)))) (node (node (node (lf 13745036271621) (lf 3342701) (lf 882803390479368242) (lf 13745036271621)) (node (lf 1351112876580225036) (lf 7896107267041817853976) (lf 1351112876580225036) (lf 1351112876580225036)) (node (lf 1504262753983479878) (lf 9298122883533751631926) (lf 1504262753983479878) (lf 1504262753983479878)) (node (lf 2023543) (lf 765688905285599240) (lf 2023543) (lf 2023543))) (node (node (lf 10035172900632860393480) (lf 16643547180) (lf 891820485338775620) (lf 10035172900632860393480)) (node (lf 134702322573461) (lf 1116994972638724124) (lf 134702322573461) (lf 134702322573461)) (node (lf 712729) (lf 1117010369022967884) (lf 712729) (lf 712729)) (node (lf 1007735) (lf 108858631045128) (lf 1007735) (lf 1007735))) (node (node (lf 12282159251) (lf 6420169578360718196752) (lf 12282159251) (lf 12282159251)) (node (lf 103916399665309) (lf 1135009369000722476) (lf 103916399665309) (lf 103916399665309)) (node (lf 1892455) (lf 105013292875796) (lf 1892455) (lf 1892455)) (node (lf 3490065) (lf 7748542315054057996300) (lf 3490065) (lf 3490065))) (node (node (lf 188431) (lf 8043483061248158040088) (lf 188431) (lf 188431)) (node (lf 8486466157489772093634) (lf 1117012566032990254) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 7449927727) (lf 105015977410616) (lf 7449927727) (lf 7449927727)) (node (lf 3506497) (lf 882798990016725030) (lf 3506497) (lf 3506497)))) (node (node (node (lf 11476770955) (lf 3277175) (lf 945859281344233528) (lf 11476770955)) (node (lf 16174669969) (lf 1117010365533306904) (lf 16174669969) (lf 16174669969)) (node (lf 13758963857) (lf 8855419042361449857082) (lf 13758963857) (lf 13758963857)) (node (lf 140754200477940) (lf 882786895388639240) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 5570207763) (lf 136352529563702) (lf 108858631225414) (lf 5570207763)) (node (lf 135252682399894) (lf 7896125283639350624284) (lf 135252682399894) (lf 135252682399894)) (node (lf 9224371956382669815962) (lf 1135043460169957466) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1958111) (lf 7305577262904345001996) (lf 1958111) (lf 1958111))) (node (node (lf 87971199107220) (lf 6862972500923845558288) (lf 87971199107220) (lf 87971199107220)) (node (lf 516143) (lf 981896874993221676) (lf 516143) (lf 516143)) (node (lf 1621357445551800392) (lf 105013293416468) (lf 1621357445551800392) (lf 1621357445551800392)) (node (lf 3359007) (lf 846758097832951828) (lf 3359007) (lf 3359007))) (node (node (lf 1318945) (lf 1134990677302935576) (lf 1318945) (lf 1318945)) (node (lf 13490512069) (lf 9297996781644673400884) (lf 13490512069) (lf 13490512069)) (node (lf 1657395039200723052) (lf 105015977672764) (lf 1657395039200723052) (lf 1657395039200723052)) (node (lf 3244363) (lf 945859281344233510) (lf 3244363) (lf 3244363)))))) (node (node (node (node (node (lf 90117) (lf 3490125) (lf 909834881834975270) (lf 90117)) (node (lf 2214797329) (lf 7527055291976643887128) (lf 2214797329) (lf 2214797329)) (node (lf 58829979639883) (lf 8043645206227906461748) (lf 58829979639883) (lf 58829979639883)) (node (lf 1974511) (lf 1062972120223285308) (lf 1974511) (lf 1974511))) (node (node (lf 13624500363) (lf 3391869) (lf 891820483057057848) (lf 13624500363)) (node (lf 131954281660560) (lf 1117024659184680984) (lf 131954281660560) (lf 131954281660560)) (node (lf 1080977173958426768) (lf 7527172407557188288576) (lf 1080977173958426768) (lf 1080977173958426768)) (node (lf 2056315) (lf 3758407688) (lf 2056315) (lf 2056315))) (node (node (lf 10403094675) (lf 1135014320964337722) (lf 1062960569982353482) (lf 10403094675)) (node (lf 11511056563710617616408) (lf 1117005967755165724) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 68725718605853) (lf 122604941836296) (lf 68725718605853) (lf 68725718605853)) (node (lf 1056893) (lf 9002677717688710758412) (lf 1056893) (lf 1056893))) (node (node (lf 1946378259) (lf 6862999522521609830416) (lf 1946378259) (lf 1946378259)) (node (lf 1581121) (lf 1080981565829988396) (lf 1581121) (lf 1581121)) (node (lf 7181262891) (lf 1098983322371915796) (lf 7181262891) (lf 7181262891)) (node (lf 3162407) (lf 1062930883167961108) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1597575) (lf 3391835) (lf 909820588183715882) (lf 1597575)) (node (lf 1482885) (lf 9297969744653746339864) (lf 1482885) (lf 1482885)) (node (lf 8634058124478159274122) (lf 8855364995867386429492) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16846315731) (lf 122608834904134) (lf 16846315731) (lf 16846315731))) (node (node (lf 86321394720901) (lf 107212584615960) (lf 6980075576) (lf 86321394720901)) (node (lf 133602945179827) (lf 6862972507520915324956) (lf 133602945179827) (lf 133602945179827)) (node (lf 8929206034056095482002) (lf 9298122889031309770816) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 68727732019293) (lf 97862709297160) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 10182836931262867980292) (lf 136353267867726) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 9224227824150620029082) (lf 963865983540641836) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 942147) (lf 14966128648) (lf 942147) (lf 942147)) (node (lf 3227907) (lf 801717706465624076) (lf 3227907) (lf 3227907))) (node (node (lf 51129505521677) (lf 7527136352371890192400) (lf 51129505521677) (lf 51129505521677)) (node (lf 1663171) (lf 6863008546213539004462) (lf 1663171) (lf 1663171)) (node (lf 62129722662957) (lf 12818645030) (lf 62129722662957) (lf 62129722662957)) (node (lf 3359023) (lf 81370840236052) (lf 3359023) (lf 3359023)))) (node (node (node (lf 13221666949) (lf 3178857) (lf 1062942977796407338) (lf 13221666949)) (node (lf 129204361715851) (lf 9297996766251510611992) (lf 129204361715851) (lf 129204361715851)) (node (lf 15906480331) (lf 8043645207327418089526) (lf 15906480331) (lf 15906480331)) (node (lf 139104664576181) (lf 14966128732) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 9731956871) (lf 900827138327379996) (lf 8707773033276978577468) (lf 9731956871)) (node (lf 64325524332597) (lf 8855247889082935050268) (lf 64325524332597) (lf 64325524332597)) (node (lf 7986667543) (lf 1117010368754532424) (lf 7986667543) (lf 7986667543)) (node (lf 141304224719037) (lf 945859281344233480) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 6641530511650192507012) (lf 6862873421732043227152) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 68723839311925) (lf 900819985864507436) (lf 68723839311925) (lf 68723839311925)) (node (lf 7852597349) (lf 1004413776973873164) (lf 7852597349) (lf 7852597349)) (node (lf 3293449) (lf 7305793435686459179020) (lf 3293449) (lf 3293449))) (node (node (lf 103914386137229) (lf 1135043455203901456) (lf 103914386137229) (lf 103914386137229)) (node (lf 98530627489893313900199942) (lf 8855337970971087274030) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 9298240007368016167116) (lf 882810542271004722) (lf 9298240007368016167116) (lf 9298240007368016167116)) (node (lf 3359035) (lf 8707754996888236507156) (lf 3359035) (lf 3359035)))) (node (node (node (lf 9740205138888510980100) (lf 3482023) (lf 909824988243640370) (lf 9740205138888510980100)) (node (lf 1433647) (lf 7600977376260437671960) (lf 1433647) (lf 1433647)) (node (lf 13893197967) (lf 7600923351756606799930) (lf 13893197967) (lf 13893197967)) (node (lf 16712130803) (lf 891789696731021320) (lf 16712130803) (lf 16712130803))) (node (node (lf 9731956877) (lf 878307492533633076) (lf 8707773037675025088580) (lf 9731956877)) (node (lf 1499191) (lf 8043645193033766928412) (lf 1499191) (lf 1499191)) (node (lf 67626206978123) (lf 1117024662674341964) (lf 67626206978123) (lf 67626206978123)) (node (lf 2105591) (lf 6980075528) (lf 2105591) (lf 2105591))) (node (node (lf 7896026202252887867526) (lf 8043483056850111528976) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 139101174472861) (lf 1080969471201902636) (lf 139101174472861) (lf 139101174472861)) (node (lf 7449927719) (lf 81368088772628) (lf 7449927719) (lf 7449927719)) (node (lf 3195157) (lf 945832893736435724) (lf 3195157) (lf 3195157))) (node (node (lf 1319055) (lf 810731499300421656) (lf 1319055) (lf 1319055)) (node (lf 1646665) (lf 7896026217641687826484) (lf 1646665) (lf 1646665)) (node (lf 16040943823) (lf 122609640030264) (lf 16040943823) (lf 16040943823)) (node (lf 3227973) (lf 1098976173398310950) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 90119) (lf 3490127) (lf 1098986069003108390) (lf 90119)) (node (lf 270353) (lf 1116988375300423704) (lf 270353) (lf 270353)) (node (lf 120410416455883) (lf 7527172400960118521908) (lf 120410416455883) (lf 120410416455883)) (node (lf 1990771) (lf 1004413780731969604) (lf 1990771) (lf 1990771))) (node (node (lf 24740152582155) (lf 3539325) (lf 1062957271447273528) (lf 24740152582155)) (node (lf 63225610018867) (lf 819740897712635932) (lf 63225610018867) (lf 63225610018867)) (node (lf 1728595) (lf 1117002671636152384) (lf 1728595) (lf 1728595)) (node (lf 8255135803) (lf 6979633160) (lf 8255135803) (lf 8255135803))) (node (node (lf 14161207443) (lf 963877535526600768) (lf 1062964968028864594) (lf 14161207443)) (node (lf 1531963) (lf 1117010365801742364) (lf 1531963) (lf 1531963)) (node (lf 68725718491165) (lf 14965587976) (lf 68725718491165) (lf 68725718491165)) (node (lf 1056833) (lf 882782497342275596) (lf 1056833) (lf 1056833))) (node (node (lf 6107389979) (lf 7600869285471334072336) (lf 6107389979) (lf 6107389979)) (node (lf 96718788228421268288241696) (lf 136354072313900) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 15906726059) (lf 105015306240038) (lf 15906726059) (lf 15906726059)) (node (lf 3309863) (lf 9002776801278559600660) (lf 3309863) (lf 3309863)))) (node (node (node (lf 873778601320824964) (lf 3408225) (lf 1098971775351849002) (lf 873778601320824964)) (node (lf 10847144907794593103878) (lf 7600878297068635340824) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 42336231399437) (lf 1117010367412355124) (lf 42336231399437) (lf 42336231399437)) (node (lf 2007157) (lf 122609103339594) (lf 2007157) (lf 2007157))) (node (node (lf 7526974222789667537028) (lf 878307490654584856) (lf 1099008059235991608) (lf 7526974222789667537028)) (node (lf 133603213631667) (lf 8043564128240474112028) (lf 133603213631667) (lf 133603213631667)) (node (lf 16443285653) (lf 1117024661869035584) (lf 16443285653) (lf 16443285653)) (node (lf 68727329366077) (lf 103358120001544) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 99516339626131) (lf 1135024766928781398) (lf 99516339626131) (lf 99516339626131)) (node (lf 35738222026805) (lf 819754091852234796) (lf 35738222026805) (lf 35738222026805)) (node (lf 1925349) (lf 860268902083624972) (lf 1925349) (lf 1925349)) (node (lf 3293443) (lf 882782497342423052) (lf 3293443) (lf 3293443))) (node (node (lf 51131384569869) (lf 7527172381168909221904) (lf 51131384569869) (lf 51131384569869)) (node (lf 11953832472922519257092) (lf 7379535394676855488558) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 68726792429613) (lf 134155384815654) (lf 68726792429613) (lf 68726792429613)) (node (lf 3522863) (lf 7305757411287486660628) (lf 3522863) (lf 3522863)))) (node (node (node (lf 2617319431) (lf 3309929) (lf 97863514652722) (lf 2617319431)) (node (lf 128654538793098) (lf 7896071238244798824472) (lf 128654538793098) (lf 128654538793098)) (node (lf 130305886871693) (lf 8855337975369133785142) (lf 130305886871693) (lf 130305886871693)) (node (lf 139104933028021) (lf 129757338239080) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 11745222791) (lf 95662008287276) (lf 103361073086524) (lf 11745222791)) (node (lf 11363716799950764785684) (lf 7527091322972686172188) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 135804116066455) (lf 9298140907827865796680) (lf 135804116066455) (lf 135804116066455)) (node (lf 9445872513900345131196) (lf 1098981670956531720) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 3691192343) (lf 7600743184681767469072) (lf 3691192343) (lf 3691192343)) (node (lf 33538661785629) (lf 1135007169977434156) (lf 33538661785629) (lf 33538661785629)) (node (lf 7852564549) (lf 122604942491660) (lf 7852564549) (lf 7852564549)) (node (lf 3244301) (lf 882782499758440460) (lf 3244301) (lf 3244301))) (node (node (lf 846764701413228684) (lf 6715317487938654404632) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 127007486189767) (lf 7896125293534955274286) (lf 127007486189767) (lf 127007486189767)) (node (lf 1135037413930598604) (lf 105015306682418) (lf 1135037413930598604) (lf 1135037413930598604)) (node (lf 3506491) (lf 81370840530964) (lf 3506491) (lf 3506491)))) (node (node (node (lf 2885787659) (lf 3178869) (lf 97863514947634) (lf 2885787659)) (node (lf 11745452175) (lf 1117004867975086104) (lf 11745452175) (lf 11745452175)) (node (lf 13893214409) (lf 8043681238323460374586) (lf 13893214409) (lf 13893214409)) (node (lf 16577880279) (lf 76972793364488) (lf 16577880279) (lf 16577880279))) (node (node (lf 10805715085) (lf 136351521988660) (lf 1062957271447470148) (lf 10805715085)) (node (lf 30239992635415) (lf 7527172387765978988572) (lf 30239992635415) (lf 30239992635415)) (node (lf 12765696388745191309338) (lf 8855419053356566134862) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 2056439) (lf 134148204068872) (lf 2056439) (lf 2056439))) (node (node (lf 18143619751945) (lf 810727101253910544) (lf 18143619751945) (lf 18143619751945)) (node (lf 9298023808194401697948) (lf 927851479636181036) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 16577781959) (lf 882810540257738772) (lf 16577781959) (lf 16577781959)) (node (lf 3326229) (lf 1062926485121892364) (lf 3326229) (lf 3326229))) (node (node (lf 1269903) (lf 900803493190008856) (lf 1269903) (lf 1269903)) (node (lf 7047028807) (lf 7084387492795500675124) (lf 7047028807) (lf 7047028807)) (node (lf 16040714415) (lf 129755190755384) (lf 16040714415) (lf 16040714415)) (node (lf 3162439) (lf 115454224302118) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 286739) (lf 3227987) (lf 129749620686886) (lf 286739)) (node (lf 12953329821) (lf 7084360455804573614104) (lf 12953329821) (lf 12953329821)) (node (lf 120410282221707) (lf 1117002670830846004) (lf 120410282221707) (lf 120410282221707)) (node (lf 7718199347) (lf 107764958167108) (lf 7718199347) (lf 7718199347))) (node (node (lf 42334217707533) (lf 3539327) (lf 1062958370958917688) (lf 42334217707533)) (node (lf 63225610002451) (lf 918820090991181852) (lf 63225610002451) (lf 63225610002451)) (node (lf 12470404365078690807826) (lf 8043699256020504772672) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 16980598971) (lf 846770192460890120) (lf 16980598971) (lf 16980598971))) (node (node (lf 7748434236364146507923) (lf 1135014321366990912) (lf 134148204068956) (lf 7748434236364146507923)) (node (lf 94905178124558541550665754) (lf 9298239962830412316700) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 761889) (lf 12818251784) (lf 761889) (lf 761889)) (node (lf 17249018097) (lf 1062926485121449996) (lf 17249018097) (lf 17249018097))) (node (node (lf 14698127515) (lf 1116991673298485264) (lf 14698127515) (lf 14698127515)) (node (lf 17248559293) (lf 138555109113900) (lf 17248559293) (lf 17248559293)) (node (lf 16846250155) (lf 103358321360934) (lf 16846250155) (lf 16846250155)) (node (lf 3244331) (lf 801722104512135188) (lf 3244331) (lf 3244331)))) (node (node (node (lf 4630585349) (lf 3514795) (lf 7305793452179133595690) (lf 4630585349)) (node (lf 25841543503883) (lf 9297978751853001097240) (lf 25841543503883) (lf 25841543503883)) (node (lf 59929625468997) (lf 9298140896832749518900) (lf 59929625468997) (lf 59929625468997)) (node (lf 1675407238955417652) (lf 122609640112210) (lf 1675407238955417652) (lf 1675407238955417652))) (node (node (lf 918820095555379332) (lf 963853888912646168) (lf 882808888037507132) (lf 918820095555379332)) (node (lf 1089973376486105234) (lf 6715425576528734748700) (lf 1089973376486105234) (lf 1089973376486105234)) (node (lf 134154513055892) (lf 8855355999663247949896) (lf 134154513055892) (lf 134154513055892)) (node (lf 114852675792889672658419772) (lf 115454224302088) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 10537345173) (lf 1135039060579942512) (lf 10537345173) (lf 10537345173)) (node (lf 33539064504365) (lf 918833285130780716) (lf 33539064504365) (lf 33539064504365)) (node (lf 1990887) (lf 860285394758287372) (lf 1990887) (lf 1990887)) (node (lf 3449251) (lf 76972793724940) (lf 3449251) (lf 3449251))) (node (node (lf 85837127663781805736280076) (lf 1117004867438215184) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 13758963909) (lf 8855274920576303972398) (lf 13758963909) (lf 13758963909)) (node (lf 110016824881924623630434348) (lf 945860936517435434) (lf 110016824881924623630434348) (lf 110016824881924623630434348)) (node (lf 3424565) (lf 846758100785922068) (lf 3424565) (lf 3424565)))) (node (node (node (lf 13355901063) (lf 3244397) (lf 846774593460338738) (lf 13355901063)) (node (lf 59927477723179) (lf 9298023787849274884120) (lf 59927477723179) (lf 59927477723179)) (node (lf 130305886822541) (lf 1117004869988352054) (lf 130305886822541) (lf 130305886822541)) (node (lf 139104664461493) (lf 1099008066416705644) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1187857) (lf 107215269134380) (lf 1098981670956892220) (lf 1187857)) (node (lf 134702859460787) (lf 7379535384781250838556) (lf 134702859460787) (lf 134702859460787)) (node (lf 1108007568553853078) (lf 1117005970976391244) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 1153060609204256956) (lf 107759119400968) (lf 1153060609204256956) (lf 1153060609204256956))) (node (node (lf 10268893319) (lf 1116976280135467024) (lf 10268893319) (lf 10268893319)) (node (lf 106115557187765) (lf 927843783054671916) (lf 106115557187765) (lf 106115557187765)) (node (lf 16443547845) (lf 1062972117002059788) (lf 16443547845) (lf 16443547845)) (node (lf 3375377) (lf 891789698207891468) (lf 3375377) (lf 3375377))) (node (node (lf 270351) (lf 7526974227183351070744) (lf 270351) (lf 270351)) (node (lf 127008023109831) (lf 8855401021365870575662) (lf 127008023109831) (lf 127008023109831)) (node (lf 7584211047) (lf 1098976173398417458) (lf 7584211047) (lf 7584211047)) (node (lf 3408193) (lf 9003074038853966594068) (lf 3408193) (lf 3408193)))) (node (node (node (lf 5033517067) (lf 3309941) (lf 9003074055346641010738) (lf 5033517067)) (node (lf 1433745) (lf 9298086838244058185752) (lf 1433745) (lf 1433745)) (node (lf 13893181585) (lf 1117004870256787514) (lf 13893181585) (lf 13893181585)) (node (lf 16577650871) (lf 801722100888010760) (lf 16577650871) (lf 16577650871))) (node (node (lf 1543675923) (lf 1135014320561684532) (lf 9003074065242245660740) (lf 1543675923)) (node (lf 104465887019158) (lf 1117002669220233244) (lf 104465887019158) (lf 104465887019158)) (node (lf 999919527894007962) (lf 1117024663345430614) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 2023663) (lf 666609714423037964) (lf 2023663) (lf 2023663))) (node (node (lf 3825410057) (lf 1080943082922672144) (lf 3825410057) (lf 3825410057)) (node (lf 532543) (lf 136352864206892) (lf 532543) (lf 532543)) (node (lf 1621357445551800420) (lf 945860935041040404) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3473693) (lf 9003074034455920082956) (lf 3473693) (lf 3473693))) (node (node (lf 1564823) (lf 981868287690637336) (lf 1564823) (lf 1564823)) (node (lf 4899512329) (lf 8043618184630142189620) (lf 4899512329) (lf 4899512329)) (node (lf 70926084186217) (lf 1004413780195098684) (lf 70926084186217) (lf 70926084186217)) (node (lf 3342663) (lf 134148203675686) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1204357) (lf 3408215) (lf 801734198334734378) (lf 1204357)) (node (lf 864779649611399312) (lf 7896017195049270280216) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 8634058124478226456770) (lf 8855355988668131672116) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 16443662547) (lf 1098986074036666436) (lf 16443662547) (lf 16443662547))) (node (node (lf 81000834017446539126980612) (lf 702645107102547992) (lf 1062960569982206008) (lf 81000834017446539126980612)) (node (lf 92487031301390908245950482) (lf 1080949679992438812) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 16309215443) (lf 1117005970171084864) (lf 16309215443) (lf 16309215443)) (node (lf 16846250171) (lf 1062942977795899400) (lf 16846250171) (lf 16846250171))) (node (node (lf 29139004497941) (lf 981896882039767116) (lf 29139004497941) (lf 29139004497941)) (node (lf 103916399583387) (lf 837765192095219756) (lf 103916399583387) (lf 103916399583387)) (node (lf 942181) (lf 122609103093768) (lf 942181) (lf 942181)) (node (lf 3162371) (lf 765688909446594572) (lf 3162371) (lf 3162371))) (node (node (lf 14698111115) (lf 1116992772810129424) (lf 14698111115) (lf 14698111115)) (node (lf 614467) (lf 8043591159733843034158) (lf 614467) (lf 614467)) (node (lf 68727060930667) (lf 122608700391462) (lf 68727060930667) (lf 68727060930667)) (node (lf 3375405) (lf 891794094777892884) (lf 3375405) (lf 3375405)))) (node (node (node (lf 10000375941) (lf 3228003) (lf 9002893906963499352106) (lf 10000375941)) (node (lf 90068884532266470469812234) (lf 7600896311467144855576) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 12249124496039062568972) (lf 1116994974383554614) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 139104933028083) (lf 1062972121699680338) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 3154255887) (lf 1080947480969371672) (lf 891816087292264508) (lf 3154255887)) (node (lf 64325255864371) (lf 7527082315773431414812) (lf 64325255864371) (lf 64325255864371)) (node (lf 5839151175) (lf 1117005970707955784) (lf 5839151175) (lf 5839151175)) (node (lf 139105067245805) (lf 134148203675656) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 99516339626117) (lf 684626311150501904) (lf 99516339626117) (lf 99516339626117)) (node (lf 68723570860077) (lf 136351521865772) (lf 68723570860077) (lf 68723570860077)) (node (lf 1990851) (lf 860290892316508172) (lf 1990851) (lf 1990851)) (node (lf 3178761) (lf 846753701934104588) (lf 3178761) (lf 3178761))) (node (node (lf 103914386186381) (lf 8855419019271705673744) (lf 103914386186381) (lf 103914386186381)) (node (lf 8412634141899923931268) (lf 1116998272381616174) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 139104127639757) (lf 1062954526829281322) (lf 139104127639757) (lf 139104127639757)) (node (lf 3211577) (lf 882786897804951572) (lf 3211577) (lf 3211577)))) (node (node (node (lf 40133315338245) (lf 3285391) (lf 8707746006181656166450) (lf 40133315338245)) (node (lf 1351139265865949226) (lf 8043681219631762702360) (lf 1351139265865949226) (lf 1351139265865949226)) (node (lf 1504245711217672206) (lf 1117024661197946934) (lf 1504245711217672206) (lf 1504245711217672206)) (node (lf 7986896951) (lf 801717702841434120) (lf 7986896951) (lf 7986896951))) (node (node (lf 1224988445433233416) (lf 16644595756) (lf 8707755023276515573828) (lf 1224988445433233416)) (node (lf 12685058197) (lf 9297996768450533867548) (lf 12685058197) (lf 12685058197)) (node (lf 598041) (lf 9298122895628379537484) (lf 598041) (lf 598041)) (node (lf 1007727) (lf 1062958370958917640) (lf 1007727) (lf 1007727))) (node (node (lf 14429642899) (lf 6641530507245635469328) (lf 14429642899) (lf 14429642899)) (node (lf 139100906021045) (lf 900825483422728236) (lf 139100906021045) (lf 139100906021045)) (node (lf 7449944167) (lf 122605478920212) (lf 7449944167) (lf 7449944167)) (node (lf 3522833) (lf 909804096717406220) (lf 3522833) (lf 3522833))) (node (node (lf 516111) (lf 8855139800492854706200) (lf 516111) (lf 516111)) (node (lf 7896134315035445444742) (lf 1117024660661076014) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7449731119) (lf 122608163455032) (lf 7449731119) (lf 7449731119)) (node (lf 3522881) (lf 97860293378086) (lf 3522881) (lf 3522881)))) (node (node (node (lf 13624254603) (lf 3449251) (lf 103360267518008) (lf 13624254603)) (node (lf 1581201) (lf 9298122867041077215256) (lf 1581201) (lf 1581201)) (node (lf 16174915729) (lf 1117012566838296634) (lf 16174915729) (lf 16174915729)) (node (lf 140754200477940) (lf 81370034634760) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 3422773267) (lf 1135014320695902262) (lf 1062958370959097926) (lf 3422773267)) (node (lf 35737953558581) (lf 8043699236229295472668) (lf 35737953558581) (lf 35737953558581)) (node (lf 6241869901) (lf 1135043461646352496) (lf 6241869901) (lf 6241869901)) (node (lf 1958079) (lf 7453151215494289850380) (lf 1958079) (lf 1958079))) (node (node (lf 10268885140) (lf 7379481334988652527632) (lf 10268885140) (lf 10268885140)) (node (lf 1581247) (lf 1080976068271767596) (lf 1581247) (lf 1581247)) (node (lf 1621357445551784008) (lf 122605479460884) (lf 1621357445551784008) (lf 1621357445551784008)) (node (lf 3408159) (lf 882786895388786708) (lf 3408159) (lf 3408159))) (node (node (lf 2214830105) (lf 6715398552731947221016) (lf 2214830105) (lf 2214830105)) (node (lf 13490503876) (lf 7379562419573154644020) (lf 13490503876) (lf 13490503876)) (node (lf 1657395039200723048) (lf 122608163717180) (lf 1657395039200723048) (lf 1657395039200723048)) (node (lf 3260747) (lf 103360267517990) (lf 3260747) (lf 3260747)))))) (node (node (node (node (node (lf 155653) (lf 3359055) (lf 107758314094630) (lf 155653)) (node (lf 4362346521) (lf 7600842268271616311320) (lf 4362346521) (lf 4362346521)) (node (lf 99740291179273090748661770) (lf 8855301945472603127860) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 17248952557) (lf 1099000917242314812) (lf 17248952557) (lf 17248952557))) (node (node (lf 7453250302387237781643) (lf 3416479) (lf 909834881834975288) (lf 7453250302387237781643)) (node (lf 1466419) (lf 9298239960631389061144) (lf 1466419) (lf 1466419)) (node (lf 131955221430416) (lf 7896107289032050409536) (lf 131955221430416) (lf 131955221430416)) (node (lf 8389615707) (lf 103358119854088) (lf 8389615707) (lf 8389615707))) (node (node (lf 12013707411) (lf 900827140743299136) (lf 1062960569982451786) (lf 12013707411)) (node (lf 1405154423445291032) (lf 9298086840443081441308) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 8389369933) (lf 105013292728328) (lf 8389369933) (lf 8389369933)) (node (lf 8658067521) (lf 801717702841647116) (lf 8658067521) (lf 8658067521))) (node (node (lf 3959660571) (lf 7084360451406527102992) (lf 3959660571) (lf 3959660571)) (node (lf 70922862567481) (lf 136353803845676) (lf 70922862567481) (lf 70922862567481)) (node (lf 16040960235) (lf 1099000914557960212) (lf 16040960235) (lf 16040960235)) (node (lf 3211559) (lf 1098959680723795988) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1204363) (lf 3490139) (lf 93464662835242) (lf 1204363)) (node (lf 1876149) (lf 6863008534118911098904) (lf 1876149) (lf 1876149)) (node (lf 1679437) (lf 1117005969365778484) (lf 1679437) (lf 1679437)) (node (lf 16846315699) (lf 1062972120894373958) (lf 16846315699) (lf 16846315699))) (node (node (lf 112710479126669) (lf 878297595049787416) (lf 129749620588600) (lf 112710479126669)) (node (lf 102816485367955) (lf 7084333436405832597532) (lf 102816485367955) (lf 102816485367955)) (node (lf 16443400389) (lf 8855419045659984740416) (lf 16443400389) (lf 16443400389)) (node (lf 70926889558125) (lf 97863514603528) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 10182836931263069331460) (lf 1135020368882270286) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 9224227824150619963546) (lf 981880382318559276) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 942115) (lf 129755190755336) (lf 942115) (lf 942115)) (node (lf 3252619) (lf 8707664920497642422284) (lf 3252619) (lf 3252619))) (node (node (lf 33537050976269) (lf 8855301925681393827856) (lf 33537050976269) (lf 33537050976269)) (node (lf 1728707) (lf 7084369475098456277038) (lf 1728707) (lf 1728707)) (node (lf 68727060930637) (lf 129755190755366) (lf 68727060930637) (lf 68727060930637)) (node (lf 3408175) (lf 1062930883168108564) (lf 3408175) (lf 3408175)))) (node (node (node (lf 1613957) (lf 3211625) (lf 846774590507515954) (lf 1613957)) (node (lf 129205167022219) (lf 7379562404179991855128) (lf 129205167022219) (lf 129205167022219)) (node (lf 13758980237) (lf 8855301946572114755638) (lf 13758980237) (lf 13758980237)) (node (lf 16443662517) (lf 129757338239068) (lf 16443662517) (lf 16443662517))) (node (node (lf 13892722831) (lf 963877533110681628) (lf 945859282015502396) (lf 13892722831)) (node (lf 64325255864341) (lf 1116991674103791644) (lf 64325255864341) (lf 64325255864341)) (node (lf 12618104419007622332438) (lf 9298122893429356281928) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 141304224653501) (lf 103360267517960) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 1237015) (lf 7084234350616960499728) (lf 1237015) (lf 1237015)) (node (lf 35738221912093) (lf 918834384642424876) (lf 35738221912093) (lf 35738221912093)) (node (lf 7047258181) (lf 945860934504169484) (lf 7047258181) (lf 7047258181)) (node (lf 3326217) (lf 7453367388276404027404) (lf 3326217) (lf 3326217))) (node (node (lf 6936696433977169445004) (lf 702645107706527768) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 98531217785703672605851654) (lf 1117002670428192814) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1135039063399416036) (lf 1004410480989077554) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3391803) (lf 909808495569223700) (lf 3391803) (lf 3391803)))) (node (node (node (lf 9740205143286557491204) (lf 3506545) (lf 9002920932959310135346) (lf 9740205143286557491204)) (node (lf 25841409253391) (lf 7896125281440327368728) (lf 25841409253391) (lf 25841409253391)) (node (lf 16040714439) (lf 8855301948771138011194) (lf 16040714439) (lf 16040714439)) (node (lf 16712130791) (lf 909804095508938760) (lf 16712130791) (lf 16712130791))) (node (node (lf 9731956877) (lf 963877534721294388) (lf 9002920942854914785348) (lf 9731956877)) (node (lf 31339772796967) (lf 8855301932278463594524) (lf 31339772796967) (lf 31339772796967)) (node (lf 51133398212635) (lf 9298239989218691383372) (lf 51133398212635) (lf 51133398212635)) (node (lf 2105583) (lf 129749620588552) (lf 2105583) (lf 2105583))) (node (node (lf 1253401) (lf 1116978479158755344) (lf 1253401) (lf 1253401)) (node (lf 139100905971869) (lf 136352327270444) (lf 139100905971869) (lf 139100905971869)) (node (lf 7986798631) (lf 105013293023252) (lf 7986798631) (lf 7986798631)) (node (lf 3227925) (lf 945832894541742092) (lf 3227925) (lf 3227925))) (node (node (lf 1564833) (lf 819738698689380376) (lf 1564833) (lf 1564833)) (node (lf 4899528773) (lf 8855256909476329340980) (lf 4899528773) (lf 4899528773)) (node (lf 16040943791) (lf 14966030392) (lf 16040943791) (lf 16040943791)) (node (lf 3260741) (lf 103358120001574) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 155655) (lf 3539279) (lf 6980075558) (lf 155655)) (node (lf 532513) (lf 9297942723055982067736) (lf 532513) (lf 532513)) (node (lf 129206509478091) (lf 7600959377255090946100) (lf 129206509478091) (lf 129206509478091)) (node (lf 7852679251) (lf 945863686705791044) (lf 7852679251) (lf 7852679251))) (node (node (lf 15944059559941) (lf 3359103) (lf 1098986069003108408) (lf 15944059559941)) (node (lf 32439150206995) (lf 837755296490553372) (lf 32439150206995) (lf 32439150206995)) (node (lf 63228026216531) (lf 9298059838636526469184) (lf 63228026216531) (lf 63228026216531)) (node (lf 16980599027) (lf 129749620146184) (lf 16980599027) (lf 16980599027))) (node (node (lf 12013756563) (lf 981891934036115520) (lf 1062964968028962898) (lf 12013756563)) (node (lf 33539064487979) (lf 1117012564825030684) (lf 33539064487979) (lf 33539064487979)) (node (lf 1827035) (lf 105014769303560) (lf 1827035) (lf 1827035)) (node (lf 17249050873) (lf 909804095509151756) (lf 17249050873) (lf 17249050873))) (node (node (lf 10537361555) (lf 7896017190651223769104) (lf 10537361555) (lf 10537361555)) (node (lf 11806492703664705601568) (lf 1135026961187029036) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 16040943819) (lf 122607492284454) (lf 16040943819) (lf 16040943819)) (node (lf 3326247) (lf 801722101290909716) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1089541) (lf 3440993) (lf 7231970447087142141994) (lf 1089541)) (node (lf 10847144912192639614982) (lf 7896026202248525037592) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 59929625469003) (lf 9298122882434240004148) (lf 59929625469003) (lf 59929625469003)) (node (lf 68727329415221) (lf 1062960575552520266) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 918813498284261508) (lf 918817891967852568) (lf 7305793462074738245692) (lf 918813498284261508)) (node (lf 837769598330101906) (lf 8855220867485170778140) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 16376283332) (lf 9298239982621621616704) (lf 16376283332) (lf 16376283332)) (node (lf 68727329235005) (lf 107756703383560) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 10537312403) (lf 136354073174106) (lf 10537312403) (lf 10537312403)) (node (lf 35738222026797) (lf 837768490630152236) (lf 35738222026797) (lf 35738222026797)) (node (lf 1990885) (lf 1004384090159480844) (lf 1990885) (lf 1990885)) (node (lf 3318163) (lf 909804095509299212) (lf 3318163) (lf 3318163))) (node (node (lf 85835946946058649289785356) (lf 8855337954478412857360) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 97926681079912863791333380) (lf 7527109347266800336942) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 68726792233005) (lf 105014769418282) (lf 68726792233005) (lf 68726792233005)) (node (lf 3162419) (lf 7453331363877431509012) (lf 3162419) (lf 3162419)))) (node (node (node (lf 4764803079) (lf 3342697) (lf 1062947375842525234) (lf 4764803079)) (node (lf 128655344099466) (lf 8043645190834743672856) (lf 128655344099466) (lf 128655344099466)) (node (lf 15906480325) (lf 1117002670965063734) (lf 15906480325) (lf 15906480325)) (node (lf 16712114405) (lf 134153237332072) (lf 16712114405) (lf 16712114405))) (node (node (lf 13892706439) (lf 98959536521251) (lf 1062952873400959036) (lf 13892706439)) (node (lf 11363716799950966136852) (lf 1116992773615435804) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 1108007568553951430) (lf 1117024662405906504) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 1153060609606975676) (lf 891820483057057800) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 3691175955) (lf 7895891089861657165840) (lf 3691175955) (lf 3691175955)) (node (lf 68723570810925) (lf 864793387331960876) (lf 68723570810925) (lf 68723570810925)) (node (lf 16443613413) (lf 105012756545548) (lf 16443613413) (lf 16443613413)) (node (lf 3260685) (lf 8707745985290935238668) (lf 3260685) (lf 3260685))) (node (node (lf 846763051944411276) (lf 6862891440528599253016) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 113812943986823) (lf 1117004869451481134) (lf 113812943986823) (lf 113812943986823)) (node (lf 1135039063399366860) (lf 122607492726834) (lf 1135039063399366860) (lf 1135039063399366860)) (node (lf 3522875) (lf 1098959680724238356) (lf 3522875) (lf 3522875)))) (node (node (node (lf 5033271307) (lf 3195253) (lf 1098976173398655026) (lf 5033271307)) (node (lf 16040452267) (lf 9298077831044803428376) (lf 16040452267) (lf 16040452267)) (node (lf 16174932173) (lf 8855337977568157040698) (lf 16174932173) (lf 16174932173)) (node (lf 16577880247) (lf 1062926485121237000) (lf 16577880247) (lf 16577880247))) (node (node (lf 1187981) (lf 136352529547316) (lf 1098986069003305028) (lf 1187981)) (node (lf 65424633258023) (lf 7600959364060951412764) (lf 65424633258023) (lf 65424633258023)) (node (lf 120410684874907) (lf 1117024662808559694) (lf 120410684874907) (lf 120410684874907)) (node (lf 2056431) (lf 1099008059235991560) (lf 2056431) (lf 2056431))) (node (node (lf 31337759285257) (lf 864770297587662864) (lf 31337759285257) (lf 31337759285257)) (node (lf 1135012671898730652) (lf 963880277192015916) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 135255904018630) (lf 1004410478975811604) (lf 135255904018630) (lf 135255904018630)) (node (lf 3375389) (lf 1098955282677727244) (lf 3375389) (lf 3375389))) (node (node (lf 1564827) (lf 918817891967926296) (lf 1564827) (lf 1564827)) (node (lf 4899528713) (lf 7379535397975390371892) (lf 4899528713) (lf 4899528713)) (node (lf 8855513644349823500462) (lf 134153237332024) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3211591) (lf 6174474278) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3277139) (lf 134148204068902) (lf 77978150488493595035746308)) (node (lf 10805780625) (lf 7379508360984463310872) (lf 10805780625) (lf 10805780625)) (node (lf 129207314800843) (lf 9298059832039456702516) (lf 129207314800843) (lf 129207314800843)) (node (lf 111830139851395719213236274) (lf 122608700686404) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 42334217805837) (lf 878307490117713936) (lf 1098987168514752568) (lf 42334217805837)) (node (lf 63225878437907) (lf 927827290380140572) (lf 63225878437907) (lf 63225878437907)) (node (lf 12470512451469747699730) (lf 8855355995265201438784) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 16846315739) (lf 882798990016725000) (lf 16846315739) (lf 16846315739))) (node (node (lf 1220629) (lf 1080973869248479267) (lf 1099008059235991656) (lf 1220629)) (node (lf 94905178124558541550600218) (lf 1135043456009207836) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 193522637176864) (lf 105015977410568) (lf 193522637176864) (lf 193522637176864)) (node (lf 17249018049) (lf 1098955282677284876) (lf 17249018049) (lf 17249018049))) (node (node (lf 12550627475) (lf 9297969740255699828752) (lf 12550627475) (lf 12550627475)) (node (lf 1153027620231151776) (lf 7084360467899201519662) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 15772246187) (lf 105015977410598) (lf 15772246187) (lf 15772246187)) (node (lf 3260715) (lf 9002812830075578630164) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1409392645) (lf 3539297) (lf 7453367404769078444074) (lf 1409392645)) (node (lf 58827026571307) (lf 7084387477402337886232) (lf 58827026571307) (lf 58827026571307)) (node (lf 51132458639373) (lf 1117024661063729204) (lf 51132458639373) (lf 51132458639373)) (node (lf 1675403390463279156) (lf 115461539561554) (lf 1675403390463279156) (lf 1675403390463279156))) (node (node (lf 1171471) (lf 963877532842246168) (lf 8707746011679214305340) (lf 1171471)) (node (lf 1089973376620322962) (lf 6862999529118679597084) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 134154513055892) (lf 1117004871196311624) (lf 134154513055892) (lf 134154513055892)) (node (lf 114852675792889672658288700) (lf 6174474248) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 99516071190661) (lf 138555109113923) (lf 99516071190661) (lf 99516071190661)) (node (lf 33539064504349) (lf 963869282075574316) (lf 33539064504349) (lf 33539064504349)) (node (lf 1892547) (lf 1004400582834143244) (lf 1892547) (lf 1892547)) (node (lf 3482023) (lf 1062926485121597452) (lf 3482023) (lf 3482023))) (node (node (lf 85837127663781805736230924) (lf 9298077826646756917264) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 15369576645) (lf 1116994973846683694) (lf 15369576645) (lf 15369576645)) (node (lf 110016824868412175078228012) (lf 122606955757610) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (node (lf 3424567) (lf 8707709960891962720276) (lf 3424567) (lf 3424567)))) (node (node (node (lf 108861718642823) (lf 3260781) (lf 9002857882564526833714) (lf 108861718642823)) (node (lf 59926403964941) (lf 7527172385566955733016) (lf 59926403964941) (lf 59926403964941)) (node (lf 1062962225558880396) (lf 1117005969499996214) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16980549813) (lf 666609712007053320) (lf 16980549813) (lf 16980549813))) (node (node (lf 9346855575561) (lf 117660831105068) (lf 9003074060844199149628) (lf 9346855575561)) (node (lf 12148170901) (lf 7600896313666168111132) (lf 12148170901) (lf 12148170901)) (node (lf 9076798001593970114710) (lf 9298086866831360507980) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1056891) (lf 1062957271447273480) (lf 1056891) (lf 1056891))) (node (node (lf 12282175639) (lf 9297843639466133225488) (lf 12282175639) (lf 12282175639)) (node (lf 106115557187741) (lf 1080966172666970156) (lf 106115557187741) (lf 106115557187741)) (node (lf 2007269) (lf 1098983321835044876) (lf 2007269) (lf 2007269)) (node (lf 3408145) (lf 891789699013197836) (lf 3408145) (lf 3408145))) (node (node (lf 516129) (lf 7600761203478323494936) (lf 516129) (lf 516129)) (node (lf 118211393151111) (lf 1117010367009701934) (lf 118211393151111) (lf 118211393151111)) (node (lf 7584211023) (lf 1098983324385181746) (lf 7584211023) (lf 7584211023)) (node (lf 3440961) (lf 93462246801446) (lf 3440961) (lf 3440961)))) (node (node (node (lf 9597722763) (lf 3342709) (lf 882808885621522488) (lf 9597722763)) (node (lf 1974447) (lf 8043744270026546003992) (lf 1974447) (lf 1974447)) (node (lf 16174932113) (lf 9298077849736501100602) (lf 16174932113) (lf 16174932113)) (node (lf 9150697582724241866934) (lf 81367618715656) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1812111379) (lf 837769590745808950) (lf 909835983359918150) (lf 1812111379)) (node (lf 135252682399922) (lf 9298059818845317169180) (lf 135252682399922) (lf 135252682399922)) (node (lf 1126021967331868826) (lf 1135043459901522006) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 2023647) (lf 6936642381429482881036) (lf 2023647) (lf 2023647))) (node (node (lf 87971199107220) (lf 136349105881104) (lf 87971199107220) (lf 87971199107220)) (node (lf 516155) (lf 1135017065582231596) (lf 516155) (lf 516155)) (node (lf 13282160193960349040712) (lf 1004418175557320724) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3490077) (lf 801722100888158228) (lf 3490077) (lf 3490077))) (node (node (lf 1826967) (lf 1080947480969183256) (lf 1826967) (lf 1826967)) (node (lf 57729259970569) (lf 8855274923874838855732) (lf 57729259970569) (lf 57729259970569)) (node (lf 13577380161132323242088) (lf 945860937725395004) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3162443) (lf 882808885621522470) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 1597573) (lf 3424599) (lf 9002812842170206535722) (lf 1597573)) (node (lf 319523) (lf 8043591147639215128600) (lf 319523) (lf 319523)) (node (lf 8043708269824413548682) (lf 1117004869854134324) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16443662515) (lf 1099000917779185732) (lf 16443662515) (lf 16443662515))) (node (node (lf 81000834017453136196747268) (lf 702645109250031640) (lf 1098989367538040888) (lf 81000834017453136196747268)) (node (lf 92487031319405306755432466) (lf 136349911187484) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 14430134419) (lf 9298086860234290741312) (lf 14430134419) (lf 14430134419)) (node (lf 16846119099) (lf 97860293378056) (lf 16846119099) (lf 16846119099))) (node (node (lf 10182728842672787832836) (lf 1135019264605519907) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 138001394393259) (lf 864786790262095916) (lf 138001394393259) (lf 138001394393259)) (node (lf 876647) (lf 122609640030216) (lf 876647) (lf 876647)) (node (lf 3187075) (lf 801717703244398604) (lf 3187075) (lf 3187075))) (node (node (lf 14698373275) (lf 7379535378184181071888) (lf 14698373275) (lf 14698373275)) (node (lf 680003) (lf 8855247898978539700270) (lf 680003) (lf 680003)) (node (lf 62129722712141) (lf 122608834625574) (lf 62129722712141) (lf 62129722712141)) (node (lf 3391789) (lf 909808493555810324) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1155205) (lf 3260771) (lf 891806191687614506) (lf 1155205)) (node (lf 90068884532267569981440010) (lf 8043618169236979400728) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 12249124504285601153036) (lf 7379562420672666271798) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 16712114419) (lf 1098993770618060882) (lf 16712114419) (lf 16712114419))) (node (node (lf 5301739535) (lf 136352529317912) (lf 8707755018878469062716) (lf 5301739535)) (node (lf 33538661834773) (lf 7600869292068403839004) (lf 33538661834773) (lf 33538661834773)) (node (lf 7986667603) (lf 9298086864632337252424) (lf 7986667603) (lf 7986667603)) (node (lf 139105067245757) (lf 882808885621522440) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 10537312389) (lf 6420151563962208682000) (lf 10537312389) (lf 10537312389)) (node (lf 68723570860061) (lf 1135006070465789996) (lf 68723570860061) (lf 68723570860061)) (node (lf 1089999768121016514) (lf 882810539720867852) (lf 1089999768121016514) (lf 1089999768121016514)) (node (lf 3211529) (lf 846753702739410956) (lf 3211529) (lf 3211529))) (node (node (lf 88521223348365) (lf 1117012564019724304) (lf 88521223348365) (lf 88521223348365)) (node (lf 1630279) (lf 9298023799943902789678) (lf 1630279) (lf 1630279)) (node (lf 139104396091621) (lf 1062972119015325738) (lf 139104396091621) (lf 139104396091621)) (node (lf 3277113) (lf 8707745989688981749780) (lf 3277113) (lf 3277113)))) (node (node (node (lf 40133852274697) (lf 3375473) (lf 9002893911361545863218) (lf 40133852274697)) (node (lf 1351139264859291660) (lf 8855337958876459368472) (lf 1351139264859291660) (lf 1351139264859291660)) (node (lf 1504262753983479822) (lf 1135043457754038326) (lf 1504262753983479822) (lf 1504262753983479822)) (node (lf 7986798647) (lf 76969572139016) (lf 7986798647) (lf 7986798647))) (node (node (lf 1224996691971784716) (lf 878307492130979886) (lf 7748542345840383574084) (lf 1224996691971784716)) (node (lf 16443220149) (lf 7379562406379015110684) (lf 16443220149) (lf 16443220149)) (node (lf 189121771929624) (lf 8855419052257054507084) (lf 189121771929624) (lf 189121771929624)) (node (lf 974959) (lf 111057654333448) (lf 974959) (lf 974959))) (node (node (lf 12282159239) (lf 7084252365015470014480) (lf 12282159239) (lf 12282159239)) (node (lf 139100906021021) (lf 918839882200645676) (lf 139100906021021) (lf 139100906021021)) (node (lf 7986815079) (lf 860280997248581652) (lf 7986815079) (lf 7986815079)) (node (lf 3391763) (lf 909804097522712588) (lf 3391763) (lf 3391763))) (node (node (lf 10551816850932691550222) (lf 1116978479695626264) (lf 10551816850932691550222) (lf 10551816850932691550222)) (node (lf 8486430125394151096454) (lf 1135043457217167406) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16175194347) (lf 107764957872184) (lf 16175194347) (lf 16175194347)) (node (lf 3547567) (lf 882803388063301670) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11476787339) (lf 3187075) (lf 103361072824376) (lf 11476787339)) (node (lf 1974465) (lf 8855419023669752184856) (lf 1974465) (lf 1974465)) (node (lf 16174882961) (lf 9298140900131284402234) (lf 16174882961) (lf 16174882961)) (node (lf 16712122612) (lf 81370839941128) (lf 16712122612) (lf 16712122612))) (node (node (lf 5570453523) (lf 878307492936286266) (lf 945866979402203210) (lf 5570453523)) (node (lf 31339772813337) (lf 8855355975473992138780) (lf 31339772813337) (lf 31339772813337)) (node (lf 8389369947) (lf 122605479125012) (lf 8389369947) (lf 8389369947)) (node (lf 9445859000902036996286) (lf 666609716838957068) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 10738671766) (lf 7895990169053459496976) (lf 10738671766) (lf 10738671766)) (node (lf 1564859) (lf 136353132675116) (lf 1564859) (lf 1564859)) (node (lf 1925227) (lf 1062954525352886292) (lf 1925227) (lf 1925227)) (node (lf 3473695) (lf 891794094777745428) (lf 3473695) (lf 3473695))) (node (node (lf 2214830097) (lf 6862972505321892069400) (lf 2214830097) (lf 2214830097)) (node (lf 1663051) (lf 7527136372163099492404) (lf 1663051) (lf 1663051)) (node (lf 1657395039200706664) (lf 105015977771068) (lf 1657395039200706664) (lf 1657395039200706664)) (node (lf 3293515) (lf 103361072824358) (lf 3293515) (lf 3293515)))))) (node (node (node (node (node (lf 286725) (lf 3408207) (lf 107759119400998) (lf 286725)) (node (lf 270361) (lf 8043564126041450856472) (lf 270361) (lf 270361)) (node (lf 99740291233316286277107722) (lf 1116998272784269364) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 1974509) (lf 1004411581708681284) (lf 1974509) (lf 1974509))) (node (node (lf 1155085) (lf 3473789) (lf 107758314094648) (lf 1155085)) (node (lf 32439284441139) (lf 1135043455740772376) (lf 32439284441139) (lf 32439284441139)) (node (lf 131955221397648) (lf 8043681241621995257920) (lf 131955221397648) (lf 131955221397648)) (node (lf 8389615675) (lf 111055640772616) (lf 8389615675) (lf 8389615675))) (node (node (lf 14161191059) (lf 918841539252813888) (lf 1098989367538286666) (lf 14161191059)) (node (lf 1405158271937331224) (lf 8043744272225569259548) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 6241755165) (lf 122605478772744) (lf 6241755165) (lf 6241755165)) (node (lf 1056881) (lf 76969572352012) (lf 1056881) (lf 1056881))) (node (node (lf 6107144219) (lf 7379508356586416799760) (lf 6107144219) (lf 6107144219)) (node (lf 11806208975238779568160) (lf 1135024762163740716) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 16846266603) (lf 105014769303590) (lf 16846266603) (lf 16846266603)) (node (lf 3227943) (lf 765693304271880212) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1597579) (lf 3318163) (lf 93465468141610) (lf 1597579)) (node (lf 15302295684) (lf 7379517368183718068248) (lf 15302295684) (lf 15302295684)) (node (lf 51132458688581) (lf 9298086853637220974644) (lf 51132458688581) (lf 51132458688581)) (node (lf 16309182643) (lf 1004418179181199434) (lf 16309182643) (lf 16309182643))) (node (node (lf 112710479093893) (lf 878300893584719896) (lf 134148203970616) (lf 112710479093893)) (node (lf 133603213615283) (lf 7379481341585722294300) (lf 133603213615283) (lf 133603213615283)) (node (lf 14161584277) (lf 1117012567240949824) (lf 14161584277) (lf 14161584277)) (node (lf 70926889492573) (lf 1062947375842476040) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 99516071190675) (lf 981902379597906006) (lf 99516071190675) (lf 99516071190675)) (node (lf 9224227823600260169882) (lf 136351119163436) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 106994141370981130044981282) (lf 129757338238984) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3260675) (lf 9002812825677532119052) (lf 3260675) (lf 3260675))) (node (node (lf 51129237020685) (lf 1116998270368350224) (lf 51129237020685) (lf 51129237020685)) (node (lf 1613893) (lf 1116992774823395374) (lf 1613893) (lf 1613893)) (node (lf 68727060930605) (lf 129757338239014) (lf 68727060930605) (lf 68727060930605)) (node (lf 3457327) (lf 1098959680723943444) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1105927) (lf 3228009) (lf 882803388063350834) (lf 1105927)) (node (lf 102266259726474) (lf 7527136356769936703512) (lf 102266259726474) (lf 102266259726474)) (node (lf 130305886871749) (lf 1116998272918487094) (lf 130305886871749) (lf 130305886871749)) (node (lf 139104933028069) (lf 134155384815708) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 11745222795) (lf 136352529350684) (lf 945859282820808764) (lf 11745222795)) (node (lf 64325524299797) (lf 9297969746852769595420) (lf 64325524299797) (lf 64325524299797)) (node (lf 135804116164807) (lf 8855419050058031251528) (lf 135804116164807) (lf 135804116164807)) (node (lf 139104664527037) (lf 103361072824328) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 1677910035) (lf 7379382255796850196496) (lf 1677910035) (lf 1677910035)) (node (lf 68723839311917) (lf 1080963973643681836) (lf 68723839311917) (lf 68723839311917)) (node (lf 7852630117) (lf 1004418175020449804) (lf 7852630117) (lf 7852630117)) (node (lf 3178765) (lf 7748515293456293724172) (lf 3178765) (lf 3178765))) (node (node (lf 720662262378037388) (lf 6420169582758764707864) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 98531217821732469624815622) (lf 9298059828740921819182) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1080994218402152652) (lf 1004418177570586674) (lf 1080994218402152652) (lf 1080994218402152652)) (node (lf 3440955) (lf 8707773011286746021908) (lf 3440955) (lf 3440955)))) (node (node (node (lf 9740205143287027277828) (lf 3539313) (lf 945853784457363506) (lf 9740205143287027277828)) (node (lf 11142328850567594852366) (lf 8043699234030272217112) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 13893165199) (lf 1116998273186922554) (lf 13893165199) (lf 13893165199)) (node (lf 16712130775) (lf 945832893064773640) (lf 16712130775) (lf 16712130775))) (node (node (lf 1187983) (lf 981891933230809140) (lf 8707809066472044118084) (lf 1187983)) (node (lf 31339772698647) (lf 1116998271173656604) (lf 31339772698647) (lf 31339772698647)) (node (lf 12765696388745191374922) (lf 1135043459230433356) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 2105567) (lf 134148203970568) (lf 2105567) (lf 2105567))) (node (node (lf 13745439023113) (lf 9297861653864642740240) (lf 13745439023113) (lf 13745439023113)) (node (lf 864795044787683484) (lf 1135012667535654956) (lf 864795044787683484) (lf 864795044787683484)) (node (lf 6912794663) (lf 860290892853379092) (lf 6912794663) (lf 6912794663)) (node (lf 3277077) (lf 8707809035685718540300) (lf 3277077) (lf 3277077))) (node (node (lf 1826977) (lf 837753097467297816) (lf 1826977) (lf 1826977)) (node (lf 57729259987013) (lf 1116992775226048564) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040911055) (lf 12818645048) (lf 16040911055) (lf 16040911055)) (node (lf 3293509) (lf 107756703383590) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 286727) (lf 3162451) (lf 129749620588582) (lf 286727)) (node (lf 10805813401) (lf 6715425574329711493144) (lf 10805813401) (lf 10805813401)) (node (lf 113813212455051) (lf 8043681235024925491252) (lf 113813212455051) (lf 113813212455051)) (node (lf 7852679219) (lf 1004418178778546244) (lf 7852679219) (lf 7852679219))) (node (node (lf 24740957921293) (lf 3383707) (lf 108857825738808) (lf 24740957921293)) (node (lf 63225878454323) (lf 864776894657429532) (lf 63225878454323) (lf 63225878454323)) (node (lf 63228026183699) (lf 7600977398250670227520) (lf 63228026183699) (lf 63228026183699)) (node (lf 16980599019) (lf 134148203528200) (lf 16980599019) (lf 16980599019))) (node (node (lf 14161240211) (lf 1080971125838446656) (lf 9003074072938827055186) (lf 14161240211)) (node (lf 67623924949035) (lf 9298140883638609985564) (lf 67623924949035) (lf 67623924949035)) (node (lf 1827031) (lf 105015306240008) (lf 1827031) (lf 1827031)) (node (lf 17249050865) (lf 76971988271116) (lf 17249050865) (lf 17249050865))) (node (node (lf 10537361547) (lf 8043591143241168617488) (lf 10537361547) (lf 10537361547)) (node (lf 11806492703664705568800) (lf 136355548889132) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16040943787) (lf 12818251814) (lf 16040943787) (lf 16040943787)) (node (lf 3162411) (lf 7231925398996240449556) (lf 3162411) (lf 3162411)))) (node (node (node (lf 872488965) (lf 3473761) (lf 846770194608521258) (lf 872488965)) (node (lf 1400875) (lf 8855256894083166552088) (lf 1400875) (lf 1400875)) (node (lf 51132458688525) (lf 8855419039062914973748) (lf 51132458688525) (lf 51132458688525)) (node (lf 1675407238955417700) (lf 1062972121162809418) (lf 1675407238955417700) (lf 1675407238955417700))) (node (node (lf 918820095555379338) (lf 918817891968114712) (lf 7453367414664683094076) (lf 918820095555379338)) (node (lf 1089973376620331187) (lf 1116988375568859164) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 14094467220) (lf 1135043458425126976) (lf 14094467220) (lf 14094467220)) (node (lf 68726792364093) (lf 108856349229064) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 12147925139) (lf 1135026965952036954) (lf 12147925139) (lf 12147925139)) (node (lf 35738222026781) (lf 864790088797028396) (lf 35738222026781) (lf 35738222026781)) (node (lf 1876163) (lf 105012756004876) (lf 1876163) (lf 1876163)) (node (lf 3326211) (lf 945832893065134092) (lf 3326211) (lf 3326211))) (node (node (lf 85837127537679366701088780) (lf 1117002668414926864) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 11953940559313576148996) (lf 7896044228741662457902) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 110016824881924623630630988) (lf 882810541734133802) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (node (lf 3195187) (lf 7748479269057321205780) (lf 3195187) (lf 3195187)))) (node (node (node (lf 4765048839) (lf 3178861) (lf 1098976173398360114) (lf 4765048839)) (node (lf 1053944579064422538) (lf 8855301930079440338968) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 13758931085) (lf 9298059833138968330294) (lf 13758931085) (lf 13758931085)) (node (lf 16712114357) (lf 134155384815720) (lf 16712114357) (lf 16712114357))) (node (node (lf 13892968591) (lf 98960543219756) (lf 1098981670956793916) (lf 13892968591)) (node (lf 12685058227) (lf 9297978754052024352796) (lf 12685058227) (lf 12685058227)) (node (lf 999917328870719638) (lf 9298239987019668127816) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 1153060609606910140) (lf 909834881834975240) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 5838921751) (lf 8043465042451602014224) (lf 5838921751) (lf 5838921751)) (node (lf 68723570810909) (lf 900822184887795756) (lf 68723570810909) (lf 68723570810909)) (node (lf 15906676933) (lf 122604942589964) (lf 15906676933) (lf 15906676933)) (node (lf 3293453) (lf 9002893890470824935436) (lf 3293453) (lf 3293453))) (node (node (lf 846764701413179532) (lf 7084252369413516525592) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 127008023060679) (lf 8043708253324154880046) (lf 127008023060679) (lf 127008023060679)) (node (lf 1957999) (lf 1062954527366152242) (lf 1957999) (lf 1957999)) (node (lf 3350935) (lf 1062930883168501780) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2885902347) (lf 3228021) (lf 1062947375842918450) (lf 2885902347)) (node (lf 1071961176664260750) (lf 8855364980474223640600) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 13893214353) (lf 1117002671233499194) (lf 13893214353) (lf 13893214353)) (node (lf 16577781975) (lf 1098955282677071880) (lf 16577781975) (lf 16577781975))) (node (node (lf 1319057) (lf 1135006070465789987) (lf 1062957271447568452) (lf 1319057)) (node (lf 65424633258007) (lf 8043681221830785957916) (lf 65424633258007) (lf 65424633258007)) (node (lf 138003407790235) (lf 1135043459364651086) (lf 138003407790235) (lf 138003407790235)) (node (lf 2056415) (lf 666609713215078412) (lf 2056415) (lf 2056415))) (node (node (lf 1677893641) (lf 900799095143497744) (lf 1677893641) (lf 1677893641)) (node (lf 1135011022429913244) (lf 981894675969933356) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 62129454227529) (lf 1004411578487455764) (lf 62129454227529) (lf 62129454227529)) (node (lf 3391773) (lf 1062926485121990668) (lf 3391773) (lf 3391773))) (node (node (lf 1826971) (lf 927825091356885016) (lf 1826971) (lf 1826971)) (node (lf 57729259986953) (lf 7527109350565335220276) (lf 57729259986953) (lf 57729259986953)) (node (lf 1974385) (lf 134155384815672) (lf 1974385) (lf 1974385)) (node (lf 3260743) (lf 6979780646) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 1106053) (lf 3342675) (lf 1099008059235991590) (lf 1106053)) (node (lf 12953329817) (lf 7527082313574408159256) (lf 12953329817) (lf 12953329817)) (node (lf 120410416439435) (lf 7896125296833490157620) (lf 120410416439435) (lf 120410416439435)) (node (lf 16577896691) (lf 1062957277017636932) (lf 16577896691) (lf 16577896691))) (node (node (lf 80999653353768227677749252) (lf 136352529252368) (lf 111056849027128) (lf 80999653353768227677749252)) (node (lf 92484965266054652776169490) (lf 963856087935975452) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 12470512453668770955282) (lf 1117004870659440704) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 16846315707) (lf 891806189405683720) (lf 16846315707) (lf 16846315707))) (node (node (lf 15944596496403) (lf 1080973869248479299) (lf 15944596496403) (lf 15944596496403)) (node (lf 103916399648939) (lf 810743593928343596) (lf 103916399648939) (lf 103916399648939)) (node (lf 843877) (lf 107764957872136) (lf 843877) (lf 843877)) (node (lf 17248952513) (lf 765688906225369100) (lf 17248952513) (lf 17248952513))) (node (node (lf 14698111123) (lf 7084369458605781860368) (lf 14698111123) (lf 14698111123)) (node (lf 565315) (lf 7527082325669036064814) (lf 565315) (lf 565315)) (node (lf 9224444023324234301610) (lf 122608163455014) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3309867) (lf 846758097833099284) (lf 3309867) (lf 3309867)))) (node (node (node (lf 4630618117) (lf 3162467) (lf 882798992432857130) (lf 4630618117)) (node (lf 58827831894059) (lf 7379535382582227583000) (lf 58827831894059) (lf 58827831894059)) (node (lf 59928551661581) (lf 9298239976024551850036) (lf 59928551661581) (lf 59928551661581)) (node (lf 13724936101522781798452) (lf 122609640210514) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 1140973579) (lf 981891931351760920) (lf 9002893916859104002108) (lf 1140973579)) (node (lf 1482805) (lf 7084360458003596869660) (lf 1482805) (lf 1482805)) (node (lf 16376168596) (lf 9298077857433082495048) (lf 16376168596) (lf 16376168596)) (node (lf 114852675792889672121417788) (lf 6979780616) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 10268876933) (lf 138555109695612) (lf 10268876933) (lf 10268876933)) (node (lf 68723570860085) (lf 981883680853491756) (lf 68723570860085) (lf 68723570860085)) (node (lf 1990891) (lf 105012756152332) (lf 1990891) (lf 1990891)) (node (lf 3514795) (lf 1098955282677432332) (lf 3514795) (lf 3514795))) (node (node (lf 86322065875085) (lf 1117005966949859344) (lf 86322065875085) (lf 86322065875085)) (node (lf 13490495621) (lf 9297996778346138517550) (lf 13490495621) (lf 13490495621)) (node (lf 110016824881924623227781164) (lf 105014769811498) (lf 110016824881924623227781164) (lf 110016824881924623227781164)) (node (lf 3506487) (lf 9002857866071852417044) (lf 3506487) (lf 3506487)))) (node (node (node (lf 40133315338247) (lf 3309933) (lf 882803389674061874) (lf 40133315338247)) (node (lf 59927477723149) (lf 7600959361861928157208) (lf 59927477723149) (lf 59927477723149)) (node (lf 1695823) (lf 9298086854736732602422) (lf 1695823) (lf 1695823)) (node (lf 9298276040563618513076) (lf 76968364179464) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 18143082815497) (lf 16643358755) (lf 7453376426261984362564) (lf 18143082815497)) (node (lf 16443154611) (lf 8855274910680699322396) (lf 16443154611) (lf 16443154611)) (node (lf 712777) (lf 8043744298613848326220) (lf 712777) (lf 712777)) (node (lf 1056879) (lf 1098986069003108360) (lf 1056879) (lf 1056879))) (node (node (lf 14429659287) (lf 702640709660016656) (lf 14429659287) (lf 14429659287)) (node (lf 139101174472891) (lf 136351924568108) (lf 139101174472891) (lf 139101174472891)) (node (lf 1876165) (lf 1099000914021089292) (lf 1876165) (lf 1876165)) (node (lf 3457297) (lf 8707754992490189996044) (lf 3457297) (lf 3457297))) (node (node (lf 221199) (lf 7895909108658213191704) (lf 221199) (lf 221199)) (node (lf 127007486173319) (lf 9298122879135705120814) (lf 127007486173319) (lf 127007486173319)) (node (lf 7584210991) (lf 1099000916571226162) (lf 7584210991) (lf 7584210991)) (node (lf 3473729) (lf 846770192460890150) (lf 3473729) (lf 3473729)))) (node (node (node (lf 10403029131) (lf 3252619) (lf 909830483788398648) (lf 10403029131)) (node (lf 12953444497) (lf 8855401009271242670104) (lf 12953444497) (lf 12953444497)) (node (lf 16174915785) (lf 9298086856935755857978) (lf 16174915785) (lf 16174915785)) (node (lf 140754200477940) (lf 846758097832804360) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 3422724115) (lf 963877534855512118) (lf 8707773038774536716358) (lf 3422724115)) (node (lf 1107989974220161174) (lf 7600977378459460927516) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1126021967331803290) (lf 1117024663613866074) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 2023615) (lf 7231790286609372577804) (lf 2023615) (lf 2023615))) (node (node (lf 87971199107220) (lf 6641611572038928285712) (lf 87971199107220) (lf 87971199107220)) (node (lf 516151) (lf 963882476215304236) (lf 516151) (lf 516151)) (node (lf 1621353597059760200) (lf 122605479362580) (lf 1621353597059760200) (lf 1621353597059760200)) (node (lf 3522845) (lf 81367618863124) (lf 3522845) (lf 3522845))) (node (node (lf 8191210140627507527822) (lf 136349642752024) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 7047028745) (lf 1116994974249336884) (lf 7047028745) (lf 7047028745)) (node (lf 1657386792662171752) (lf 1004418178241675324) (lf 1657386792662171752) (lf 1657386792662171752)) (node (lf 3195211) (lf 891816085010481190) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 1138823) (lf 3211609) (lf 846770192461004842) (lf 1138823)) (node (lf 352291) (lf 8855247886883911794712) (lf 352291) (lf 352291)) (node (lf 8634004080183119200394) (lf 9298077846437966217268) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16577880275) (lf 1004413780866187334) (lf 16577880275) (lf 16577880275))) (node (node (lf 86321394720907) (lf 83565836787736) (lf 115454895603768) (lf 86321394720907)) (node (lf 102816619602099) (lf 1134992876326191132) (lf 102816619602099) (lf 102816619602099)) (node (lf 16309248211) (lf 8855401031261475225664) (lf 16309248211) (lf 16309248211)) (node (lf 2072701) (lf 846774590507466760) (lf 2072701) (lf 2072701))) (node (node (lf 10182836931263069331474) (lf 1135019269370642508) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 7010609527555859234970) (lf 900815587817930796) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 942183) (lf 14966030344) (lf 942183) (lf 942183)) (node (lf 3195139) (lf 6936777489418304241676) (lf 3195139) (lf 3195139))) (node (node (lf 8043618171440365453450) (lf 1116994971833417744) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1614019) (lf 1116991675311751214) (lf 1614019) (lf 1614019)) (node (lf 62129722712109) (lf 122609640030246) (lf 62129722712109) (lf 62129722712109)) (node (lf 3457325) (lf 945837291111645204) (lf 3457325) (lf 3457325)))) (node (node (node (lf 13221601413) (lf 3309923) (lf 909820589391822890) (lf 13221601413)) (node (lf 102816082649227) (lf 8855274908481676066840) (lf 102816082649227) (lf 102816082649227)) (node (lf 12249124504285601103884) (lf 7527136373262611120182) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 136905641320629) (lf 1099000918718709842) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 5301985295) (lf 1135014318682636312) (lf 909830484996472892) (lf 5301985295)) (node (lf 64325524299827) (lf 7896017197248293535772) (lf 64325524299827) (lf 64325524299827)) (node (lf 5839151127) (lf 8043744296414825070664) (lf 5839151127) (lf 5839151127)) (node (lf 139105067180221) (lf 891816085010481160) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 12147990677) (lf 6641512492847125954576) (lf 12147990677) (lf 12147990677)) (node (lf 35738221977645) (lf 837769590141796396) (lf 35738221977645) (lf 35738221977645)) (node (lf 1876069) (lf 1004410478438940684) (lf 1876069) (lf 1876069)) (node (lf 3227913) (lf 8707709956493916209164) (lf 3227913) (lf 3227913))) (node (node (lf 103914654638229) (lf 9298140877041540218896) (lf 103914654638229) (lf 103914654638229)) (node (lf 56630687883271) (lf 7896107279136445759534) (lf 56630687883271) (lf 56630687883271)) (node (lf 139104396091597) (lf 105015306289202) (lf 139104396091597) (lf 139104396091597)) (node (lf 3309881) (lf 9002893894868871446548) (lf 3309881) (lf 3309881)))) (node (node (node (lf 9739988966106397196292) (lf 3408241) (lf 891810588928819250) (lf 9739988966106397196292)) (node (lf 11068532865973856059404) (lf 1117002668951797784) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 1504262753983447054) (lf 7379562422871689527354) (lf 1504262753983447054) (lf 1504262753983447054)) (node (lf 7986667575) (lf 846753699786227720) (lf 7986667575) (lf 7986667575))) (node (node (lf 1224996691971784712) (lf 963877534318641198) (lf 909834883042984004) (lf 1224996691971784712)) (node (lf 16443154581) (lf 7527136358968959959068) (lf 16443154581) (lf 16443154581)) (node (lf 1794139) (lf 1117012568046256204) (lf 1794139) (lf 1794139)) (node (lf 14093889000144529899582) (lf 1062960569982205960) (lf 14093889000144529899582) (lf 14093889000144529899582))) (node (node (lf 14429642887) (lf 7379400270195359711248) (lf 14429642887) (lf 14429642887)) (node (lf 106115557138589) (lf 927847081589604396) (lf 106115557138589) (lf 106115557138589)) (node (lf 7047274567) (lf 1004396185324437524) (lf 7047274567) (lf 7047274567)) (node (lf 3522835) (lf 8707773006888699510796) (lf 3522835) (lf 3522835))) (node (node (lf 1319067) (lf 9297861658262689251352) (lf 1319067) (lf 1319067)) (node (lf 8486466154191170060422) (lf 7379517383576880857140) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16175194343) (lf 122608700391480) (lf 16175194343) (lf 16175194343)) (node (lf 3178821) (lf 97862709297190) (lf 3178821) (lf 3178821)))) (node (node (node (lf 11476885643) (lf 3219847) (lf 1062952873400696888) (lf 11476885643)) (node (lf 1974417) (lf 1117012564556595224) (lf 1974417) (lf 1974417)) (node (lf 131955221430472) (lf 1117024661466382394) (lf 131955221430472) (lf 131955221430472)) (node (lf 17181909238) (lf 1062930883167813640) (lf 17181909238) (lf 17181909238))) (node (node (lf 82814444134824463330082835) (lf 963877535123947578) (lf 8707809069770579001418) (lf 82814444134824463330082835)) (node (lf 35737953558553) (lf 1117004868243521564) (lf 35737953558553) (lf 35737953558553)) (node (lf 6241869853) (lf 14966030399) (lf 6241869853) (lf 6241869853)) (node (lf 2105473) (lf 666609717644263436) (lf 2105473) (lf 2105473))) (node (node (lf 10738671764) (lf 1116988374763552784) (lf 10738671764) (lf 10738671764)) (node (lf 1564855) (lf 1135019264605519916) (lf 1564855) (lf 1564855)) (node (lf 7315742795) (lf 1062972117538930708) (lf 7315742795) (lf 7315742795)) (node (lf 3490079) (lf 81370034782228) (lf 3490079) (lf 3490079))) (node (node (lf 4362346525) (lf 7084333434206809341976) (lf 4362346525) (lf 4362346525)) (node (lf 50033081294923) (lf 7600923348458071916596) (lf 50033081294923) (lf 50033081294923)) (node (lf 16175194349) (lf 122608163815484) (lf 16175194349) (lf 16175194349)) (node (lf 3342667) (lf 1062952873400696870) (lf 3342667) (lf 3342667)))))))
set_option maxRecDepth 524288 in
private def p36638 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x45ae0178031001200041fc8ef91dde159c39683c4a2cf1fac8a3c87d10853d062cc82db027227144e985a90b5a276c4ef870f0da53c86019802f1e173c8478547358e6a3d023ddc87d0f1d1cb63f885770e5a212a0edd14703b6068405d805b017a034c3dd916722c145a600380030b0208e28b3c1a1005a113c059516582ae07da8b0c033006200b405980a900f201ec7bd8425005a458411382df05b63f64801900b1fea11442c185430ffa40228b0c55122c240223e0c7310f81458681a9160a2c73f643fec009000e000c12982390f1e1e5c38e872d109e1ff42da84050d5643928b0c55522c2402a81ac5810afe40d28b0c53f084a00240019003080a40148a9c7f50d521c7440ac84310d64542394c72910291eee0ed91470f76454a8afc009000245762af83c48f7700b42ab8227056e016401780311dde3c1c16f82d505b63c547828f090a86183c31a8007000a1eea8adc57722b31c844225153806600bc78551518aee147c31747bb90d621b438e87210f5a1eec14e832f0611451e0ed80d31e82068401680b3089e00cc8034f41805e3c423d8c7290f611fb61fc8f5486071c843f641db8176016c02c80bd01a6076c0d091470ac20004003822b0f0a1c843fb8033060600b405980a900f201ec22784250012000c81a8451080a15fc81c43038ac20024000800704561e2c39687f1078a1e1439087f70f5e1e0c38e88430f7200b47908557044e155c1cf802f006200b4004800306063be41fc83bb084a11042268efb1e0215fc2024303856e158416a82df05b6453c7a08f371e4e001c00282e506060cbc14b514f8a8615da790c001000e158411587830e3a210c019802f006200b4795914f044e0adc2b18f20a29f14fc2bb5147806600b439a80b3015201e422790368e6b00bc0198031005a001c002800122a6451c15b8eff05be3ccc7b8872585ca183c114829b0f0a21fc3d741db8176016c00380030002076c392856104561e0c3c2871d0e42210c3c887350471453620291550f2d1cce3fa887d109d1c9639981db034202ec05e80d30e493c8677b82d51e411dc638085fa8e4b00cc0178031005a454c05980a900f61dc42c187248ee3001c00182390f2e1cb43fe8770a29321fc3c2473383b6068405d80d3000e000c000873304561e143908791047216040198739017601640698033005e00b48a48227056e158a39cc5570aa243ba399c0070006000428e82390f221c843c2822905ca4532145c44f0775076e05d805b000e000414587330ac208ac3c187850e3a1c8442187911072076c39ac5190aed076e05d81db03ae074c01780310012001c001823d067206b43b687730e721cd43e1879f0626098434485410a4d1cce14580bb000e00048a8822b0f0a1c843c88839034202ec0698033005e00c401680070006453c19c823d0b06454c05987330151454e8ac9146a29f068405d80d303b6075c0e98033005e00c40168009000e000c0d6876d0ee61ce439a87c30f3e09842c0823d06261a24293853f229e089a8a8c28b034202ec05e80d3000e000c28e85590ace454419c823d0f2e1cb43fe8033005e00c401691530ee2456679182d51dfd1dc6016800900061dc405951518ace156414581a101a600cc0178031005a45448a9515790e610148aac72d0ff9454e8a38227016602a4296852f0aae007c0128e1321b23eec82c814322560ac4339815705f145460698033005e00c4016914fa29e02cc22790b305b63eea8a7cf231e7a0b4477f514d806600bc0169148851702ec02d81d703a600bc018800700020a2c8a6856104561e0c3c2871d0e42210c8a7830d035a1dcc39a879f04c215042bb514d834202ec02c80d3006600bc016914ca29f1ebc3c88007000a000c14e8521047945362b191499e6602cc22790888ee3109405484050e6701ec392c44f21c1158e003800105ca0c142b182288d4b21f43c145638f0621f43dc430f8b5e214c392886f0c6d0c1e2ab90e0851f21dc3c9428b8176075c0e9802f0062001c0018001069606b43b987350f3e09842c0828b04521e143908791047a0c3c14780010176001c11487850e4220e415b802d0012452400080bb000e08a43c1871d10d61ee4017834b0062075c0e981ad0ee61cd43cf82610ee21ccc3d9876d0e72223402c81db0a2e158c2b286df0d4a0b343858306a29715842bb51498a4e14fc113428b805e0d2c01881d703a606b43b987350f3e09842c087710e661ecc3b68739111a02ec003800300020bb4172828b050e0b3411e85470f1e1e4438e872110d61e1411585630d4b18bc0ed86a50d421b7a8a3c2270aae3d2a8a2c0e1228720bc8a0c8630ead44fe10880a3038d17360ad815f005517262e6852b0b9144f60ae8159005544ee0a98151005544e6348819309e944de05d80dea26b076c0eb8687062a1adc899c7c3111e2202898c373071944be2eb87070176082c28a8829105e1ce439a88210eae218427580dd086217e2896ca31188e0bf45284a3185f60c04518512b87be11ac1f05129820a449e30e82b0a24b07840f481caa10b4214843842b212d421621784352109448e53584d919b14486890909b086e4212890c4310856422a88fc5430c5d44760f181eb0395446e88d8f3f086a433288dc43708663cea88cc17314d5445e37486e103220c8a1d5c3970755) (ReplayFast.packedGroup 6 0x46762a386ab0b69466e30780f702420a6c0bf8760a3330e84288850f07c1465e0b9816f1f3146560b7812082ff21f43d6417b82f607840bf51938222128a178c37705e1464639e87e0a2af0dcc8ab518f80660eb28c6c3a100a2033c1f0518b80f610728c4c50f0b9a00ac0c681f6a30f223c3d151858a2a06bc8c1c82b230322143b7517f842e45f60ab817c8d1b3d8440240b38d1e1a3429e40af815e0064059517b80f6107a8bcc59108361a5429e517783ae03728bac6910d9d45c60c384eaa2d701ec21051698d2a127c27a51638b12171a8b0c20d22ae457e28a87d9106320cc4185157841a0e3a8a3c03b001200aa876c15521cb085c0be50b78d16062c189505b86fa1a6c81dc5dd0df940d6286837d0d3a1bf2805c6490d99073e3138111056107360e681df039d400e29390030b69402616080f7024521162b3804f078d1cf643f873c8e4b03b405647218fc21c8442287248d031a4c37e467d8d021b8c33e50078e1e1b22802c6a9087216d21d4c3970751400e427887d106d3f7635486369f830e5c1d845b38d5616ca7ddc20f02f13e2605481b7037a07da7bdc3ad0b6a3d3e3f1885390ee214a790c6ab0c6d1e3e790878e8e3b08ec3c7871d0fbe0ec27a0c67302c20bda3fac7f51e4321f43ef4f0d8a9600e41d84f0b8c4a1a741594ef981f2048a6ccc67302c213423b3c85b0ecd200e0ee8823110a1dea3d0c03f07751e0e34884f48e6b01e405445b787461cd22d9c5b70a3216ca39cc57f085a16d239ac5950106107a392c51f0aed158e7cb82dd1f4d076e16e82cf1f29016e34d8320800f001c0028f8880b3050c012800901d202a2004c103020207da000c0b501a602f402c805b0176076c00487350062158c227802d016602b403c802d0aae089c016839f027e0eec1fc80010c0e17241b286550f0500067c180011f85158e01980310f421c942b184511f79158e019802d0e72089c15b82d508a2158a39cc0330e711e86392802d006602b403c80b300621e846b58fbd0aa2181c11385c90b8e0d942c2826f05061c4410983948f4300b405680790166070c3d047fd8f5a21f443547a1805a1ce411382b705be0b543c18563a116416c2b190088f07181c2e485c70b0e161436686e90e2209bc14147398a7e15447a790088e6f451c3c1472580661ce40198031005a3eec3928f408e6b3c2c39a8737089a00b42ab8227005e00c478082df1e2645c47b947379e160e7c016855707760fe401780310e6e3be40008eee8e6f00b47858557044e00cc017813f027227144e389d313aa0e042f5851108d20ff421d88030e6e1e8412e822f04dd00260ed80bb00b6016405e80d3016a0024786478d873e0fe423083bb0a56107a3c2c5110bd611a2369c1b7037a028479046d18da21b84369472d80a600aa114c2d922510026018822900121e34227802d0aae0e7c1dd85411f820fe47be855f0e5a457a004c0330062002400187fd1b3210942228fb90afe10143fb87210f0a45ac7bd4f898c1e0a6a6ccc033006200b4056807900f63e247dc90351b323dea7ecc15502e936662a08009000615848b587830f0a1c7439088430f221fdc2ba91690b5210123fec033005a366411382b705aa0b6c16f800900061ff42129007084a150400480031f823fd47ee86ab088a183c8ab90028ffb150401680ad00f201ec81a8fc11fb23fd480287fc9e4317340fb4d998aaa15040198009000636647908425200f1114872857f080a1fdc390878522d6402a790c02d016602b40e1807900f643b485b903520763c848724d99805a00cc8038fc122c206dc0e181bd0142458c288846b0a5e36647fa8fe703ee0b0c89d82251429458e2978d9b1b323fd47f381f7058644ec1128a18a00f00b42a080b3015a070c03c807b1f82401481a855522c63fd2802d005085a400a7e0c5411e9f15848b5828b8f061c744218576845300c401682291e9e0e7c2ab828b04521e347a7c03300623eec019802d1e833d0411382df21e13d062aa90f0845300c40168229073e155c7a0828b85163e041fc80011f813d06114878d889e3d02398c7310f193d060168f408003002400380010ace08ac1e287f18f16209c3f84229806600c40168fbb04521c9611382d5211200b411382b7000e001400090590e4a401a114c03100663eec7a784250012000c296844521120c1c2bf84050fee1c843c29007000e000411482e305ca41648a9c10505aa0ac27a7c033005a02cc05681c300f201ec87090350a8e18ac87490b3206e3c8621687fc9e1b076c05d805b017a3c847868f4e9ec3223c42e4f0d8aae10940178031005a00240018735044e3c347b082df08823bec8a98eee9ec31094004800308823c547b09153a2d615fc202878510fe1fda786c541084a00bc018800900063c342208efb1dfa15fc8a984049e1b0adc16a82db22e21504212800900063c2478284410d56183c78691578c6215fc8ab517390fa1fd28b8c56122d61e0c38e8843229d3d3e02d80591e1700cc0178f0b0e693c8602c8f211e9e00b42ab802f0062089c15b8f411e060b5c7778ef30ac63bc27a0c557044e12ac7a04f4f806600bc018802d1dee3d3c8b7c2df22db15541134f2180b6016479047eb8e3a1faa8b5c007000215841154f218a8e18ac01687351e420e7c2ab8227077645ac7a0c13f1e81)) (q (ReplayFast.packedGroup 6 0x3dee1cb8f7aa00b150c8a84fdd89f644ba176c21d05d9224e1f791e6912308848cd488f8402461240ac543102922360189194910b1c048d048838a8e3f7243fc547200921f61b9916090f710c48de4879886e46ea43bc033239121c6347903a8acb0de42b243b1872e0ec2434c397231d218e1cc915c90c30e8c8bc483380724022413c70d2015076e16d81da8f1b11043c6429784420a5a1c7c373071d099e1bc82668477087c11d423d843e08f211cc21f047110261cd840887830e641e043c787320f1a116c21d045908ae10e822a84d30de413444058736101214ec22105390a66110829887170dcc1c5438986e60e221c3c373070d20961d0912a875b0e5c1d647dd80720eaa24ac39d09290f0e1cc83c2878b0e641e24491873a1242249c39d09251d7e3ee875e81ff1f7407f47db8fba1f6a3e6c7dd0f991eae3ee87aa8eb71f743ad41dd906607723bac8330ee9202e419880a8f9f20cc412475990661d6200ac7cf00291d463e787508e8b1f3c3a2472b904e1caa3a7c8270e9d216e43188609013218c40447a790c61e9a3cfc8630f3d185643d86148f6721ec3d9481d90f62072397c8850e5d21064428882904722144114801910a20023e2c8850f891e76442879c9077223c41d475d911e1d72410c88f104120664478818900b223c40247c3911e1f0a330c85b0cc120fe42d88708f7b216c3de47f990ee1fe23a5c8770e95207e43f881e8f0321f43c0471b90fa1c6a407c87d101d1b7e44986de907b224436f483b911a1b7a330c8790cc1185643486148a4f20f429348399076149a41bc8390a4d1e0641b85268eff2104293477d907e149a0eec77f03b91de63be81dc8ebf1e040ee475d8ef2077207fc75f01fd1cbe3ae80fe802b1cbc00a472b8e560052393c72700291c8e39180148e3f1c7c00a471b8e3600523b7c2010a2a20ac442876f030a06c444186870d6a20a444787c305820c4a919c46108450c461ba831086270dd4189431586ea0c52203c39b080d125e1ce8496a433143490c520b86fa482a3c1c50d0f0547a61bd91e8a36b143c8da51eb86fa47aa8f0c0a523c148c6105919ea45f1c2c8ab518b8746462a8c9c627232545ae1d1916a9e1b0e5c78650b786ea42da8bdc3a322f521161cc88448f430e7c3d051698a1a45a202dc37d00b509be1c0826e88d3144423443bb873e0eea278c50d09e1108e1d18422883b0e8c20e441b8746106a17ac37f05e90be61bf82f8864f0df4193432186fa0c8218fc37d063d128e1d284a287bf0e841ef44d58a1e1352269c50f09a5134628784d085e70dfc17942f786fe0bda1f0c3a107c10f761d083dc87b30e841ec43db87420f6a20fc3a3083d10861d18420899b143c26644cf8a1e133a1cac37b072913e628684f889eb143427a44f38a1a13ca27bc50d09ed36662878d989e830dfc7a0522d826605da915cf071fe209547ea477b8ef60772914c039075d489e8d483ae8f5b1eb443e886b0c691ed643d87b4a44b18d41d792238fce21ca910cfff1fae0954784521f84d601f4125521d8ed221ca90dc5b90b7a14f290cc19b0f05485e06580c700550ebe1cb83aea42b0dfc334815505ed484e34886cca42306140d8520f840220d40d887778fba1dda906c21502e9482e3498320835f023c8bb81aea413177c2ee853ca40f0dfc0aa82f2a407480c902d205035206ac72a52059cf6069473452039cee397c0d38ec4a4031b8c37586c8a3ff0e5c01c812123520eba8fed1ed15ce2b641968a9ca3f72944520832d13ed47e61fd846107c147de1d185950a7947b68f68b65065e2d5a8fac03b0e690c8e1be83228f331f3c3cc51f383ce07d40ba51f19f76083c0f481c8a3df0ad4015823f03320c9214dc221053547b619c834518cd47ae3498322a0771c3c81d51e98e220e528f3c55f009a15dc8f2c06523c7212c3a1c8270e853d861bd821706c20e523d1cf610f45159605d826885db159430882ed0a4e08b43988840a3c308441ae91dc864b0df419251df86fa1a4c19251dd8322072a8edc595010609328ecc55505ae089a8ebc5450aed47562f485e50a79474e10f806b047547461fd846507c126ae4d58aeb011e2da238ec2550e39473e89583faa39b2e2c586808f1379472e4ee8953011e27da7afc17302de3bca7a2cf451ebe3d242148f6a9ebf3d147af84271e9947261fa8545075d453612a806b086245327afc42d1e8b3d7c7ad84331e89471e748816f1f0d2f9e89691c717ce0bfc60351c7a25a28828e2c0410285470e37591c18dc219fa66eccdd09fa33928dfc7010d6946d60ab84d0a29b0e6c2c1914d236946f6217842b21d546ee01b83b0a373077c0f48176a36f0df430c861d064146d610f8073047546ce30d84ae876315241d8471d886e15242c08397043e01ac01b871c8fcf209c3f351b183be07a40be51af8aaa195a3b4c8270ed146b601e8226a35715343638656a3531fa43b5c7cf0ed5469e21984351cd91e4e38886ce8eaf082c38385d706f202ec1858829105e223c43187790f4622343ab8861234a09a406e80df0bf217ec1178561009601ac01785810a8208ec3cb8793104e21dc395883b0f0e0054293822d029a196c0ee86df03021a0c19251a58bae0de405d8266a347220c442885e871b1c0c1b9820d068e0e328d0c5d70b4e17e28cfc7070a29) (q (ReplayFast.packedGroup 6 0x17e297cc041044d4bde1a392ed22bd4bd601b809ca5e747741968bf6a5e31a6c19252ed8bfa449497684fd03be083c6188a2109b230ac977c49909ea1bac26852ed8bfa13f48cdd19b03954bae13a8b9ea5d302ec2eb9184a5030d2494052b5a47a03728e4c993158a472460e81fd0a0e4ad461a827d180e4b9e971915ea56b141c04881fd246220ac4179181228245dc95a92e3180d4ad60fe80910a0e48c4417914101ba02ec95a45d9867a1762972c0bb01b947268e48ac4a5c314243818514a393264c0fe92e1180e1c2c8e4827516762e7c0478345253947264c992e1180e4af461c91c925c70d1459d52bd86924a8a93ec22f234947264c98c350e1607f48af926709fe1f643eb8c311016216c348927d257a304c043846b23914b860fe85fd04fa09c461a8b3b173e1c1c04780bb0bae4acc8c28bf70b32169c61c87938d261e4a96fc18525bb1a1c18a524f8b1609222fec5fd04fe493a8b2c50f22c94b6e38291310d6e4b6642087d2a5af1a4493f52d58412024c94d524fa49e264a95bc2310629493e194820b25aa301c8af870b0bfa493c95b8c1d0a0a30e49308b3b1826024c23891c9a3924a6a95bd2d5180e1c2c10583290bfa11dc2368c13184a4adc05e808725354b5613e85fca5a7175c968c273173d4b3e3ce8260a58b02742bb91590e9117f661a924f06521c1c2fe836306ba301c59d820d24ce457c3eb885b258a30742d484fb0bf230c42e785d50bae1a440c984f7184a2e7c966d1db2597033c13752c9826605ea962d24f258a029495b847918254b1661a924f0bfa0d8c603820d0652499c3ec875911da264c1418381258a021c05381bb0142070406e80b5017a309428881f70b9a44ec61592c789b22882962d24f0bfa0d8c603832916760d745fb92b718264b0e4c98c350e0e083493387d90fae216c3e887c3101611ac95e8c251862175405e868b031617e494d825506294b0634892bf832649da95bd24f09b62884926c133237249ca2fecc39186a0ca49268c1d0a0a17f46039225841a457a2fec5a50a0a1c1c927832906aa2cec5fb8687250a489435b81d1132622043e185fd0629493661c8c35249e0ca495b827b180e083492652b7987230d492783291326082c95b8c07249b457c27e926718621f5c0c9885b24994af64c98c350e0e4af460983b308d630942ea80bd08ba17e41fe859908a94af626d927d09ae28843758c2b257712648da52b7a49e0ca41aa8b3b17ee490c95ac271173d4aa6053813d038d4896383922524614a4e2eb9296a49f2b141948201249e30d413e827f04ea2cec6038993173e023c385929ca49f1c1c562820125520ca49278c1d256a264c139827b06ce2e7c60386930bae49ac8af87d909fe202c6189293033a309427b80bf07fa117295acac50e0e4aa49278c1d04020ca495b84ff18621a4495d8c071676023c95a52bba5522b14138835716762e7c5fb92b9811e4aca95bcac50652197459d52978e124a5a95ac36725364a4c8e452b3817608c406e91a52563461c3a952af83e205d2956c68b07fe13aa955c0bf08bd49f61f184d724fa121a954cac518722cec1b8827b04e209f44c98b9f186a07f404780bb0bae1c04953c5a723094a96284865ca54707fc284915ea4ab1a7427c465d8402023c9189255105e075c8a080dc8bb31a1c0c283750a121c0c100882910561f0c8c08841062a0c4c0d881b30d6e1ad4805806b0b02183c07b80910b62213c3dd817f0f0208e414d865d0bb220ea928c5d524a14a8605e845f07de17ea94fc52d05614a7605d929ba262498c06e5299839e0c9a94bd26b252b491c2fc529388164a460ce84f68eef1ddc445528f83161a2c18a5239836648e406e528d8c821b22945c18b09d54a260aa82f8a50f102c27952858e0614142d69283a44a1452940c705226149fe0c984f6a4fb30ac205849909e149ee0c3850324f31a142755277881613da93ac6c7096d49561009254a4e7083c09981c6a49b30e43808b3b06d2169c34e85f909ee17549265271881e0212932c70124ca48c2921c687110a175c118885d230e1f0c9218266a26b1a1c35b91351102461c133526f881649a60ce869d09ed17f611892688bef17f436b85f6a4db080428a526b83fe499a927c3290402141c28a915f1056301c8c0924ea4d309dc5cf5265905620bc420885b24c9499e3849130a4cb1adc36d85f8a4c71d643ec5261841a457c26b84fb185630c492fc50f093244e292ed13104c21e7c3eb525b8e1644c292cc5c124af19443645255a462460c0d952538e361d84090515f8e16457a928c0bd08b9493e1ab8b3b17ee02540c281b2a49b102c612524b8366460c28a52498d2213da923c7db10cd491638d87dea487075c18a52418a2a48fe4188864a2f345e406f523d900a1d4a91dc1b301c248e68a08772a46f1a14274523583e205f2912c6b723f3210441551e7a462450c06f515fa2be44c28e4c0bd184946f68af838aa37720c428a51a18fce1df28cdc193186145161058093228a14528cac72b0ef945de8bb81b2a31f4514918518581ba17e48bcc75b10cd45862a59224a2bb028401551518792134a897c0bd01bd1f363e68834a25708bc18a503b8222189c159500b8d6a151c35b475786fa1d5a369c50f0da5016601d8058835f07f40d74f8980763e22804c3a323f1) (ReplayFast.packedGroup 6 0x1e6c3cf91870fae099c0e9926698570d74615535b841a496a9acc18b26af1f0c18a528b8d164a2a9aac19123d54d4e17d899aa6a308248d28709230e1f441c7534fa632067456283248f4b1a2c3d252e7830a1a2c27f831525ce06ca9a6c1fd0e02024413b46d390761b4a8bbc1fd0eb21dd48bb534981224d229a5c0bd269307f4970d2e1268f450c06e42818e0e082c1405345825204dc01547798ef203729a1c49909a14cce999819705594d062a68656a67f012c1165333839e4ccc157533d8b26093299dc20125c14ce634286b6a66f4b9c0d853358a12141457f4f0b85663c2c31384f4a667189427a533182b20bca8bcc0bb22f22212404c809105d06360c6812d038d4cbe14390b6a65b0a1c189532b820a0ab2994c16109a54c9e05e80bb17a144d61189134a5071c0c9415325a3f2145298dd31b09321bac27a5323874a0e8c279532189b233c23d2c231234a1e9418a531f832207228aec1e902a6054493992a922b94c7632f82f0a637126427984d10826173298cc4132627066c27b530b82fa05ec09b913aa39317543a98759100a21948e453038042050a979c70103fa169c0479184a5db1d7c40652eb8eee06ca973c7750f951e963e287a4a4cb169c9325195809615848ca52e3807602a23b7c5090edd4b760ab9150a5a70a1417b52d1a2b220da963c4991b314a460c48312a4ef1d443f452618476012c61cc72b0f2d30963fc8722983b15dc609d1590fc1301e1be930297ef0d142fe4b9f8ad60f7a59dc69124ed12fe3e781870d0a077425f84e8958b092c12385952521264e2a8822691d7208c41545fda26206cc246c7750fb111ee05e80dc8503175405e918484ef16949744219891a086413c8281180e08342fe8b3b091a086423d8c1d258e2b144c9834718720cb45fb819123be08bc387870b08ea30945cf85db017e09dc04f824b04ce16e43d488eb2375264e246821908fa304c23d8c1d22be49849854277891a084410c847b183a09dc4c952c78a0e0d148af4993891a084410c8475184a11ec60e80bf13254b0e0519188a2eb05240a3829b0f621c9a61ac185258d08662468219041a09ec60347a38f4617e210cd175183a30d4383848d04322b1410880ed04ee1454417885b167616a496985f8a33706340c7802a84ef17f48cd42198432301c28392e684331c1c24685fd04324b0c56280ed04ee2e7c59d85d70b5217e443288310a2a466e27d919aa5871c1c2838515105e216c13b8b9f1676175c2d485f8a2eb4b0c1069175180d4b1e19e92dca58712342378c25258602fc96852c3891a11bc6128479182630d42fe92c3258e08440529175180e496c9798b3aa58f30d42468479182611bc61292c3158a45d460392e324b54b0e2ea87070fb21f5c405885b2393117c1f585faa2eb09ec2464c318326072a3bcd1410ef1264e2fe91dd03962fdc0c0819318624c1c95686d79046201a369c85d0bf112368e48993091a18243038b3b0da6307404988eb25d6082c2fe80bb01ba1d4c8a09187105e145436b870304ce30e4117823117ee30ae0c891de91d717f428284fb187245d461846d3891a1b4c97548e9841e48b2369c993091a11b4612847718262cec8e480bd041617f426d8a21041e04cc0e681c9010e064406e8bf70ea608c48c392fe891b264c8e485fd186a2cec97686d3183a121424485110bd6033c961848d0a0a13ec61c8c31032644e4348849909ee30ac03d80ad0076072410792c6891b0f8c22b85a901261c1c10588eb11d248c48a2882d105620bc40e88012282216c21e843f01ba17e42fb83fd006615140ec80b70dba17442e98469077a0f2461584c5075e1f7c8b98781091a1022961d2ed019e17ac2888c1d167630d48e485fd2586141427d81cd187230c40c991390d22129c27b92cf88c20fea961c5a91326024c8e485fd246220ac400843d07fa11a41e48c2b09b22884894c20f026623b68dc81c48da74bb459d8c350e0e264c10591c9259e30e41388c072586021c36981e1041e288426d8c1308d6309405e80dd22821f5c91784d917ce30ac33982f88da717f422886d1089e11148e480a1014e021c4c9820b11da1b4c0f58193031a06440db802b17ee0cb494d8641095e02f42518c2507aa1e12369c993041647241c08087014e02842fe84510da223b40e486d325360cb45fb91eb0d2644a4367913d0dc60be2369c0a711da02d405e86d3184a30ac23584d718254b0e61a92ed16764b3c61c82711326082c8e492c303be083c51093130fb2202c26d8c1308d60ecc61293178baa02f422f83bd07f54c4e60385fd11da496c917832d17ee477c1209312a58717f48e481cd25da2cec1388c0723ba2fdc19681332586288426d8c12a5ef063409681c8a59f264c10591c90b4e09c4603838d068e4bdc3e98087259d4c563fa83aea6271a4c0c891eb224a47741078be705f20aac37186710d9e170429e52ed967630d44c991c90bfa2e7c141821325da47a461c52fb8bae02ec40688050eb61eac42e92faa5db1c1c10593112462169c976808725d14c462eb80bb105220bc8c3914110b64bee8d292fb01b93f760c5868b1fb94c3e37186eb0d9d4c363a88858a427484c25481c8a617141461c53098cd61bf2983c3ff260b176c22e53038d2e0c8c980c6210df94bfe2ed8266a5fb084c8ee52fb84aa)))) (q (q (ReplayFast.packedGroup 6 0x19e4436860d1a8a37d46d186ab1b66094c5c9486d872e18d4435887310da1e043f391591e1a16742b94d55856e385c99594372806360c6f68e3d1c9a34a40b694389aa3385c6a88d551b52394270bc37d06fe50d26a8d32b286e361c1be86e90dee0dec3158e1727b635f46a88e39007203e43068deb058a50ec1678e010cf247b2a1dc37d06fe0abc29691aca7b74cac6d493daa6570df41bf82d526554f6ea1d82cf27b550ee0f281ed1a760714315837d0dd21bdc1bd93e0a8730fd48ff51eda3da18d490e81229c2f18ac0f9837d0dd2079437b837b1a7a385c2a893d726c20b3c6b58df11bba19e468b817502da47eaa1bd4370a86152c709543786fa0dfca0185451c9a50d630e82d7055d500e142940305ae386aa19c01b004a02b2a18c01f015950be21280aea85b006c01280aa9c7b03c471e542b809605b402f4f218c1a3c82a14c01b004a03b405552578896495aa13c0ed284150962c0887ea8471384203542187020dec141541f80c6478c2ba541da83a00cc0178d3ca83b345c01b8d00a8371e5c3a793ce9c7b03e41be837f1b0e0ad430e8e3ca83301ac0368daf28023822a0bc033075e46440314d6581ee3592a0ac7df075d504e3f0915923ad50463a28064a81f14a429885c6a81b16248bd540b8c1e4ef2a04c6e90dee193c33c5407809a0192a02c5370cad500e1be837f1c364f746e1409b80d6026aa00c37d0702093e2ca8083049d4ffe30793fda5a215da9fdc5810f014fe62c18404a7e729ac9f98c52a7ef12e489153f58a62107a9f9c2ff192d4fc607b82c127df4fbc90e888ca7df150c16093baa7db1ca43f753eb89f629fa9f4c5430aee212441f85050c5d26e64dc84d912a54f9e2a18892a7cb02fc0ee53e382de297a9efc6f103da129427a52578b1245aa6d4c38106f6181c0768282891b12340d84da582e601926cac4610b6d363e0398583080d362e19e8b4c9b0f0df41bf8d598222189c15a4d2f88a60eea684cd2f1b46361c6c7925706fa1ba41bf86f706f634246ac82df05aa0b6c33c8d8b1b2a47f41868c3b0262319c17f91fa9a1334bc6d18d871b1e495c0f9837d03ca0dec08a8da51b520b5c16e8d8b1b2a0c34684817502da279c1a391fb0c96290a6d4c1151a5e368c6c38d8f03e60df437481e50dee0e0433c8d0902ea05b450589f7046229026d2c1151a5e368c6c38d8f03e60df40f2838106f634240ba816d146a27fc11889e89b470df41c093c29a5f363c92b81f30dd2079437b837b1b4a0b6c16e8d591a5e19e4684817502da2942697cda31a5e495c6d282db1ab200d416e8da9059e362c6c782b70a864f226d2cd2f24ae0df40f281ed06f636546d293df05be35640e281a5151a2a3c19891fd0c962a7a9efcd9506fa1ba40f281ed0dee0dec9ef81c527c319e48fe53df9a5e36946c792570dd21bdc33c837d06f647f49ef813113ed369612b82511b494f7e1bf837b27ab2d9417f8b489b4b36946c393d186fa0e0492753c98c1e03dc9e487ad05354f2617f8121243a18d29e2c5572359495e9e88d5924ae36549ef81f306fa07941bd8d0902ea363c0b68a1314220cb44f15257a7a24f541be81e503da0dec9e293c90de21ba492b91aca7bf0df41bf93dea7ab35641be837f27b636549ea93df858e0af46d48d8b27bb187415753d5a7ae34bc6ac93db1b2a06940f281ed038a0dec9ea8ab6a7b74f5c9ecc37d03ca07b41bd93c8a7ab4f5c1be81e503da36549ea81c5156a0cb454453d78aa246b29eac37d065e0d1459653d1a79a0dfc1be932b1b16010437886e907020dec113852b0aa209246d28d8727a24f4e3648368a7a316646d486f106fa1ba46ca86cb057e1aac1868bf8a79f01ac04e53cd808245b29e5c3f3075d4f260e38366a78f2adc55a8331158d4f161be837b06d14f0e03c8246a7830fbc2af804d078d4efe30980fd09292f7e50e84fd144528565ef8a1505fe2fea9dec83f0c694eee3078634a773175c2fc53b786ea1a1c41d53b58e124a6e104929aa7672ae460a833d17d94c063129300a7631a1c35b53af8c8219448ea5305817e4c129d6c15702ed4eae99286b0a75308440e553a7809600cc032919107551cb60fb810b0e594e960ce869d09e94e8e38686490cf54e8606080c300554e7e931838ea73b06143438312a7371c0c27e851488f7082c23d52df86a208c496f47c78f6a1f1a9ccc4510b911ae68fc86b8a72f136467a5395a27a00ac15082f6a72717542fc514780f2451a9c2ceb902de3e92973c20125cd4e069c09384a723136c4ee538fa71a2e3427f8a9ea71b13f42848a98a703136c9c0538b8b4e1ae226ac16109a94e2627e89dea70f1a14941538599864e0e26c8a5ea703135c53c50df9e8a21ec86f84372205042e087810b03ed4dfe2d485a517254df6282850709f62c3a9bdc9f90b4a27d29bcc5a915094dde24c84cca6eb4dd4282850913a54dd6536850713bd4dce09f81c498f31a1c3428c78871708141a1870506020e2a9b8c37d032207da9b7c19106494db60c9841109ed4dae54384fd14fd0636954818d00554da638385a70d0a13f435b5367842647a29b2c18f24e30324938531d829e4c729b1c231251d4d8616a92f8a4b70834118832d0d16062c92d83150f8b1f143e9535f80f24d7260ecc1d07594d762c5824a8f37175c196823104be) (ReplayFast.packedGroup 6 0x1f9441f850f0a1a38dc1d291931b9a183c72184fd0c5d388e15b92f890670b0441985090c6d287600186e70a1e1bd428686772641000ea578e2b1c4615fc8f98e150852390c50e8e3709c2000ca428e4f0c1a125c0088005080e1fd41d85485943a38dc72194af1c5613848f98e151c46000c6d98dcd294a35eca428228800710a42bf88130e521fe43f2840700060ec2a42c1f50dea0be250ece431c4652bc71591f31c2a10a4287850d074a464c6e68a1d1af600e407b83b10fd21dac08e8121034e0adc1608d4f2932393a50ec50f0a1a530450e51f3a3e638dca618e4f1c461664a578e2b0dde1b9c37a850d0cee390c36484e10d5233e28f9ca1d03ea079c25381769bff070c6ff4e23943a07d40f38e2323e652f470a51f3a9420e9c8f98d4f1c9652bc715850f0a1a52146bd8039095e0e948c98dcd1c8603dc21387dd0fd21dac09082b727ad52168f98d4f1c96531c50e4e239c8628740fa81e702ee392ca628e150a9e47cc6a794c90f4252142538e3709760fe471154c5a3e6353c72594af1c5628741d38427298953268f98d4f1c9628742128453298b5314a63c13927ad531670a8e4f0a1e14346bd84b500723c341d291930fd237343b580f7058204828f9d1f32986385401b94af1c56390c217850f0a1a531471b83a5232612a46e68d7b01ee069c08e87670fca52841d554c5a986385401b94af1c56390c21781f50dea1384a6294a107561f7c4078db31b9a0be411454c5891612baa61ca1d03ea079ca5ec4ab02ed47ce8f98e42a97310ac7e051f39c962874287850d23e652e4a5e8e372983041c09c84a3297f14b497c54bd891612b2a5dc533056152e6a578e2b085e129c71b84e10dce1bd433b850d089a337aa5bc2b7296b155c0228226a84b0954a1254b38a1e1434288841d0836009429b84a29df33be43f454af8a1a1444a578d4f296311148c554afa95a2874a528d7b294e392c72194af1b721bbc37381e703de143409c8133296237fc19286af035631f4563832b072a2ba2a58c133027209542c094811c9e21fc42787bb286e0c2c1b754afa94a35eca5386ef0dce522aa56c50d0a22020c2ca8422a957187415954a984a251946ff54a788865182a52c11523e747cc50e54a3803e02a2a50c3f31a45527e2888a70a93b01142ab83f90775488e9118fc0a937143428889d313b20ffc4ea54998aaa46b2a4bc31706d15256287850d28d1524e287850d0a220f641ed8531003e108aa48c31706cd522ea4086c8a90710d47e053cd8caa1b329b5c1211443487431b4a1d9c861bbc37386f50a1a287433c936b0d9a28841b28a7f09fe2772510ca1d0dce4dac37a86791c9e37a451082c5290635ea9b5ce430dce1bd450e86790a1a4daa50ece430a1a4f3450e948b291b19549c4d38909fe1424540548ba79a287472181e703de522c09f81c8a9170d94286864f26d52876721850d143a13f4511864914414f36721948b29220adc2aa948d056e4f32a48c2b70a1a4e242aa91ad1a9e069c97c8d7aa917390ca4582b70aaa46b46a793cd1af6069c32489dca91f51ac6e6548b856e1bbc37381e703de522c0e593d70d9d522e1b1835d056e37a40fa86f50c9219443208be7291a0bdc09682b2a90b143c286948514ea390c27e8a7b2916192453c548d83ce07bc8d681c6a9171b9c28786f50cf229e2a44c0bf25fd521e287850d19ae13f466d45bf890216fc243548583ea079c0be54838dde1b9c31594670d915206020916ea8ff04c497c5473a8e61452a3ed1a90239207e40f87e0a8f71434288918b28c2353c21b8e4aa8f3392c21c8e42a8ef1d2c39f54758e0e48c4a39d23f0bf551c60698486a8bb4b6435a54599a9e516c2a2945d10961f9ca2c83a8a8df041c251546d907e212269ac50f0a1a03c407c80f71a8e34d431384a2a8d704148e25469874a464aa33c55125f151962a8946385b64be2a2cc42528c251646a554618a1a1444a2fc589083551762a28d310ac215dca2dc3f51a05516621384351a85515e34e819d064951561a4833d1469514e1ad91eaa7134e244ec54518e2619fa340c70f0d01513e6098574a89b0fc48eb544b8c0e1722a11c06d085e508aa24c521092d511e4078760a88b1a4427854438b16171aa20c589083d50fe31785a50ae150f62ca8420a8771584025822a9e4301b42bf8f20878b157c1f7804d078950e62bf8404a86f160412a91d2a86b1a4c36554038ac24cfa9edc55f07de15da8f6d1490e3d3c8621884049df31dac0904e3d886e0eb226ac67309a938e6295852908c20f7400f841e9c6b1d743e845fd83fe17f26fac0ed015d37b61728dea9b6703f430984969b074f9441e4d73885215fc2da4d6782de019214ec011053935761988b2e98fb31f427f8ada90ab20fc42a4d5586922d626a8c7310fd1352628f829a9a8b1c6c3b04d3b8de21ba4366486d86fa0dfc4368d2b855a0abc00d852d044d21b66aa82cf056e354470b932b286e361c684821d10da34f47068df11b460e743068f211b5e21ac2c087810ac2384a436c2b71a1208741cb886d1ae634ac6b3860d1b461aac6ae86370b0221ac3c085611af121b637485990de21b2c15b86f710da38d469d8da30cf236dc6fe82530d562e4a69dc0391a763c8443987691df206a46a4486d8dd2166437886cb056e342410e86f70ac2)) (q (ReplayFast.packedGroup 6 0x1a9c35183750f761d4436f823901361eac2b251a18b02087c2a0850d0a2214cc29b861b0846007c8cc8e2b229e15842af8d9ca29f15046e84e2b9c1e100c703839d106e0fac8ad4dd1872e160410f91a110f1371e2c08255086e00dc2a08f7b075a1fa43a88509279d36f604386e70dea12ac33b8dbd1c8e10e4723850f03de330c220912324e6375a6dec6f509561b9c33b86ef0d9252b46de8db508721aa42208ce69b7b1bbc37384ab0d92129ca5680031b7a155c97c4dbd8b02095410f8541010e1bbc0f381ef056e0b6c16a9373064a36f41ce860d0c6a21ac437878110a621fc6b94dbd8a1a37dc7198dc70d560c3463e4da7800635fc6d385450a864e0c70c4da780060a246bf914f1c7652b46de8e2b1b4e143428891cd083615f429591f31c3200dca0a839d043e1e0430993611ba147ce2868511083a007c20d8531233238940018e2b1b4e1bbc37384ab1ca61b24722860d09764fa4a4351cda39a00bc69351cd884a000c1448d7f1c5647cc1d68e19270638ac8e68849107e155c8a78e3b0082183411382b70c694e0e2558e52a5db183431a51f38fc2456471591cd9b4e15da8a7ce2b1b4e129ca598e19084a151401b8c1c9b4f15846d34e4f804a050a715c3e329260fac7124e278b021eec3c094370c2618341858dc505b238726ffcc13075d36ce1fa88689b2f0fd4a094d1d8b160932683c5830f01123e38d848f0f0114661fa8d068513021c0f381ef0a320a246bb8d71038e347425b4d5b8ac2356a68ec42f00061b9c37a8677198633c466c83b31bad33c61fb8d0699b313fc5794cc38a1e14346788cdf09ae0ecc66442898a3236cc1448cd9085e000c37386f50cee129c2878d9709c2347466183b3224604cc6ebc4ff15fd34761fb8d1c9b2f143c2868cdf19e20ecc26b8cc299b3336437386f50ced336600184a71c4e336466183f71a35330e287850d1992330c9c184ff02662bca66cc50f0a1a0fe470f84bb19e20ecc27d8cd89a9f4bb422e44038ac2366a0d1c1a301ae353c04c42898a32100c705800300da0e6c68c802f1b360fdc70e85430a1e143410e8561009615dc42188490d4a1c6c41f9403095a0e948c98e371b8a182c144863488071bd428c86e70cee36cc00184031607151428f85611b5600dca4187e5107e18bc35486ad1b4e51946cb4403886a00dc2a28397010e143c0f7850d1bfe38c41f894830fbe45cc71584ad074a464c6eb82210f02100c6788cc919be136453f847924e64732201c50f0a22100c67484ff09b22c0c099949e9c6f143c286946e9c57143c28685210c16508ca378e3e9bff00dc2a294830fca20fc6ff84ac9c2b04141594dff8a8a143c28681070946182c2968e230c6936ce28c8e290006391c6d98dff1c2210ac2a18fc10fc245640018e111c2a35cc8a74e1587ea347a6ffc0031c8e150c37386f50cee37fc1fb8d1e9bff35cc6ff8da11a3e012c2bb884b0e8613640324dff8a1e14342888cf1198633a41d983ff19b136ce0178d1e9ae715846d04b8d9b42012c68f48138b16171228cc0870006079c0f794811aee35c40e3842f00da35cc6bf851910262e342528d6d0a8a00dca4187df0fd21d4404e81ab1c2a35a25c6cd77010e079c0f781c71aea13842868a9903564e346b486c71719204e32782dd1ad206ac54e4519a90235dc6b8808703ce07bc0e38d731afe0e6c0018e2b0fbe38dc16e8d77010e079c0f781c71ae635fc001839b1c6e1b1c2a6842f0dce1bd41b78dff1aea14646b0861d0cfe46aa28cc4e11b66204c3fc94230a32089c0168045290635b271bc54d1ad209446af8e37044e011468388771ad938ae2a68d771ae210bc7158d6904a2357c71b8227005a01146838d5b1ada0fd4725c5611c87151460e4e378b16153437781ef05ae195419185c504ea0922715c08703ce07bc0e38d711aee0b7470ac6c7101e45cc217836f1bfe35d427094231b66160c6b083171abd37fe363854d0dde143c0f7850d074a464c252861b064e35b42c58545006e3f041f8853d0b8a1f842ac85ef1af745642b84d73885e000c287850d0a8235ec6ba84a50c3635b425180371f82006c3f188531ae635a46dcc5551bd135ee2bf839b00061384a1187fb22e61ca43ef884f1b6621e46b08d6d0aa635ec6af8db904ae35a40228de985ba089a6dcc5410e721a7c3578d69062e0b4c1b74d7b8c3a000c2a086e70dea095439c869f0d5e35a4169867f0cad0b6630e810505b20aca6b9c6af04ae35ca691d3cf24ee0ec250ec50d0a2252c21e0c7eb101e1254249851f07fe0f02001c00329022872001c0031af605bc6914d4fa8ee018a50eca1d1c2a36e4212947b1c56109c7214a1d8a2236e4212850d1bd2353c8c58e2b143a348a6f4cde91c5610bc7214de9884a5184a3c4dcd81da12026dccdcd1c5636e470a800302ca1b9c28786f50cee11048914dcd9a4636e470a8a1d9c86000c50e816f09c235ec2538e369b7336e401c8d7b006e353c727854b0dce1bd4a50867707521f9441f8de91b9a0b0c6ff8e4a9b9b18d410c860f05aa37326dcd1f31b72045424583a7096936e66bd8e4f23e6183450e854b1f821f9441f87e90ea218bc6dc8e429c970adc00181650576523a6dcc50d0a22138428186a91c56392ca569461089616242118db91a9e01a4a54809ca3e72874727854b1f82) (q (ReplayFast.packedGroup 6 0x463e2a593caa2df19cc994516d8a2a202422f514f8932064c27a511f80a60f6a857c1e903c2071a71fc05103ed38de2b0822a9c634c0415948b5916a14f2715ce2b086610a485f4e2ba16210b48574e278baa02f43ec87d70eb2202c42d92a101bd178e2f1853c9c3b02ec9a3923097ef08043858bf690fb1c2c43e4e078b4e1c042fc4e05817a175422f4e0380f209326fbc6e50dda1b226f9c70d0ced3796349829f06b60c8c0f482f29bc713ec9184de184260e526e8c64f0cf936f60c38dbc9b8f08040d84dbd840206ca6d8c60f053536ae1f3922899af143c286850709fe335a583c50f0a1a2be427d8b069b4f05bc6cfc3b313a1367627e8a6c9b37186c2514d918afe16ba6c6c61d0cad36262a6858b1ad936162a691ab0d8e14dc2e24d778032089a6bac4e12892508a6b9c2b7293135be012801b0151357e01c85189a170ecc05648339066150c6d585451b3614fc28c81151a1607d40f381771b4205bc0228115044e079c0f7850d1ae520ce6858519106605bc02285570062357c3b191591add35ce16e865503924e226b7cd0b07ee05e42bb4d5f9ade0484698c2b7044d20ce68585190062366c1cb83f510ee1fa43b588330aaa36840b78d309067366c1cb8d0b10ee1f9441f87e90a3236846d5876b1b360454287850d096a0e948c98d5f10663632698cd6f23fe047415b81a7235a34c26b8c35d0d9935be07c80f71ade367c3138d8c9adf143c28680f101f2128c6cf4d6d8d8e17126afc50f0a1a18343078d5e82f305e415b855f0ac215646b68d8d1b3a466400b8519058245b46d54d6d82f20adc2af85610ab236446b68dab0c3a07d437a8d9d05f2466401082b09adb05e416285189ad319241b84d618e7a1d8a201c8530b5d05e628c85611b221bd4373867f03ea143c0f3850d022a05c40bc88bd080603e407b8d5f9b3e464c6c6440383ea079c08a81790ac236440b886f50dce19fc2878a7909ae297c2868a7f0a2e47fc20183b327ee13ec6b94d5b822a1462697c6a50e7534b602585770e6e08aa683c079049533c66618cf099fb1d143f94cf1a8b234fa661c4510a22181c60e4c7d8a9e00fc697427984f202b260ec0ed0909247631a946d0ae51a9e105918e8b97087c2a093fa8a331bbc37385190b96522c2e5851901361a9c48e8d4b1aa61aa4a408d56923b07d437a82f900821b9c0f3916f18fa14b460e804105b6247263ec0410dce079c8b792f905b630761ca8c1d1ca6391c3578e04983b31f435486ad1aa630747014c7d9a9639143558dfb183b0b6c0e183708d4f172c020851901361b9c37a916f0cf21a9c6f281f50dea0be46d08c5d05ca3724581c10505aa4a7c9b046a78dea010400181f50d4e0b6c97c853f0a5a155c17c891d1aa634fc6988d030866516c49ac561282621a248ec6ef03de070c1b8836f04f64b8c39a80250e3b0ac419346a78dce1bd4020916f0cf21c74353891d126a2c0c63e8df7183a38fa63ec4e118fa28746f94c7d983a28747184c1d858604fc10c4b039bc628742708de0926b38dc09f94be923b143467c46a78a1a1a9a38ec1e703de14340e586a799f213fc58a45cb8a32026c00186ef0dce143c28685111a5a356c6bf8d770a82172c6c286c90d521a9c8c58d71073615fc216891d123e33842708d75232635843078527107e447a353cd770a3235fc2e58d850d521bbc37386c9013634b467e81f50a1e1bd428685110d4e13fc38e80a50cf233bc67a89c3126e02f41058a1d089e35c425a84e523261de417b814f18b91c7637386f50cf22c52353c6e70dea143433c8cf88c1703b439a45cb8a3235fc04d8d2d007a35dc37786e703ce07bc286949923b20b746b08323039235a436786af18fa0c346af8079048e09cc39a45198136079c0f7871d1a5a4f5c228851905ba07246fa451981361c742868d2d24ae35c41cd845127ae00f46bb80031ab6154437386f51b0a150c28c82cf1ac219e4110860f0c160d942e486a70b95182e2a1839b1ab602c499a8079223e357c683886a8a33026c38e8d851a5a11449eb803d1aee1bbc0f381ef039235a405880791abe0c9430585191ac11c7638e82df27ae51642558d3e8e3b1c742289459089a34fa38ec6e728ca1bbc366944a8d4f17bc2be92d10ae51a8e09f80ae8c171bbc37381e703de1bd416781c91ad20c941ca93e08a331bbc37381e703de143419486ad061a07243668c7c851309fc2e4409b8512529c04d8da7010e000c37786e703ce07bc37a85191b0a19dc6bb81c70d9210e435484b71986339c67883b319b1146604d8da7051252b46af80031aee182c6ba84a51ada14646e3460b9b4e026c6bb8439010e079c0f781c70aaa0a2424584af008a143c286844107760fe46b784bb19ae13fc57c409b9b4e026c14445718b3615c204dcdbd000652b404d8db1006e36d421c85410ab615846c445238d5218ba04dcdbd0006150410f809b0a46147c3058e370d46383c71388430aee0f8c1f594931c0d1a8e28f8541006e10dc2adc3f11839026e6de80030a821bbc37386f501361b2433b855b1ba22c0c6b9455b8b02095410f85410806384470e84390d5224d4801409b8b02087c2a091a11c6e026c70784031c560e74713949310860f8c2bb409b8b0209540358541006e10dc8a7855b0aba15846b983f1075a3dec38e87df0fd2) (ReplayFast.packedGroup 6 0x566e0c384ff1b8d5646384838ea47f48fc2fb55238b0a1bb4372827b04e609fcac880ef01da568c23784790886548cacd95a72b3e088c12495a49eab0fa47aa55a7a9ba2942ac8d59106ca569c0529584ab4f09fcac883650b0a171c3299514ab2309fc139827b0b0a166437686e501de03b4ad1846f08f2110ca91959b2b3e092411195912b4b437c0ba82db05be1b32ac8c5cf0de656443eb870b10b617e4aca55a384fe1614ad0c2250b8d567e37686e506b61b3416b9526ab3b05bc7cb559b8dca1bcc3258678ab3327dc26d8b72ab2f0d141978b54aa4f482ca9391eaab23557cac8959729ca47f49ad5597986a4d6c1a293d5a7aa27daacad4b91505564e38485f8ab230e1c1c7870916220d145c7558f87420e7c1fd558d822212caac5c685030e140c2744c35959a0bfc4ee47cda6761f3461a558994820bfc61d5587ab0e0cc41a48ad8ab0f2c541978c80aa1f2a1c17f8c5c9b1b15346c6524ba9ee543a871c5050a29437e0f481f1010a44ea7a2c20b249521ee7a290df10f610e421a90e2a4970244283924a801f003c1e3404f809e08b2ac2c13f0399560e19a833715d1560683a907f085241da571c4fd15c5036606c8514aaff08644d3830112a54d4e4d393530431538e14f94e3064555f64d3895305fe266aabdc70322d90f561ea8054aaf313645ea557782ca26e2abac107095955ce81d82d9095d55c619b8ad2a51b1bb4372928caadf0cd4633556da1523ccc21b9088aad752ac81d84b29f7b10ac7de55698b4a4a0aab3c4ff194d55960618054a9cf539c6555563893a1342ab0c5a5192d557e1068201040e273a607cc1509fa303aaaed55d07e20fdc75e555da1660fcc763555ba2de4e02aacc0250565555e2b483d8aaab007c00b913d00a9554e4e7834f14a5554657484ff195153e6a8094f886570cac1a0834315b547468e8856907f5553e26b8b0aaa9b08040da55238a6a548aaa5c61d235d552603b807503ed034600b801901a1163e2c7824aaa8f0a1c98e554580fe07da679ccf309ae3332a95d13b2a5600aaaa1c2cf064d550600b8226aa7f12bc25b861b0cad54f61d2839f095954ee00c824a9833141427e8c18aa730e949d2892ea5334e945629298aa6f163c12455358c8637daa99c5a70b52307aa98c03d0e692d0617e8b40aa5f202c3ec552d827205eaa95c12702e917b629985370bd954a61808218951b2a34544832f16592a361a0832b1519549e0cc824aaa4b07a43c155238a7217b2a90c3b3096d547e1e484ccaa3b00ec0a1551b8b0a1712a8cc0a50399545e32a8df6aa2b1bb437286cca66f4a0419e8185266d544e2c285c68bc7179c2f142a7854e0c8aa88ca9b06922e42a87d5010a79543617f8b4aaa170d3c5475509a75e37daa83c6ed0de6126c3228628aa0b0a8c17a463f8dca1bcc31f8678aa07126c26884cd02be0f725a1cb5b05fe2d0aa80c3a507421332a7fc3a50c4e14f2a7ec6e50de619fa451c8a30a79236e46d853ca9f71a2c0c584e8970b135c5c254f98b9a134aa7bc49b236953d624d84cca55b03440fb47778402257236bd2ad0dae4c1a0d8c685030e1ad43bb81b0a9e70c5c12454f181222a42a77c0250042034235cc50926760d3c35c520fa41e1452a76c04d278233f403154eb8dca1bcc33c54e986ae0d8415954e785fe316aa72c29f28a6538e0f482f6a9c31cf438f51bd8e1646f2a6fc00902c5537626d8c8aa9b70c0417f8b2aa9b3448479a8f2b08523cb2a6bc6af0d56429a350c6a11075450e0b082f8a0873dbc73683ef1ead40e61ae86ce9d37410c74d83f5207103668a180d8a9ab44147b7842b21dd0c660868318a9a73f0c1f78fce9db7534c76d83e51da9534e1f983ed21b55346a5e84f6a3af12649d241b58a124cec8c181b48edf1c0c3b74c13a3ae304c1d454cf9506136467954cd9912312c17f8a5ca997266c10c82fd12a5532610c8c5b05fa2a0aa63d0a91d720fd484554c58b4e3262a61c5a70b5232daa60c4d9198146460ce832680cf464403354bf8ac250ec39bc7370ae952f60ce819306dd0c6618c82b2a973136c66654b1893212b2a51c017294552be5a482fb16c952a64fb84d917091e5e3a18796a94f10a4434548580765212a52c31b0499528659e85a51665527e7b88eff05823c8aa49c1050561523e0048142a917478c03154858386050c01280a8a907042c251547b8066018ca3cd19110d117d6417885b0be951de3f38db2a8df51bc1a1832b16b151be5a6833716cd51b603c80aca8b72dfc5a8833116b935166a28122a8b30c949b781990161513e01983f5009650eca26cd2f00c551263079160a7f7513c1d653e99aa250ea9f2c0f71b61156e2a2855aa7930b149e44f7b8a923dea31ac5430c69148e2a38522a7c300e4a5c539d89fa4e1a9c5c70127154d3e34e934ea2bb07848ae52438676490a94ec20925391dbe19b876e91230b044484e1d841638726dec4ff1b7935b62a68d6c9b5715146d5468186fa1a029c6c56128994e0e1bc93e4a60f02fc98352ad83164ab2994c20925c94b461a892a4a2bf082c8af423984aa08e2950c15d05f14a7e1a2926aa5030cf49ce51f386be4d9a8e6c1ff250121e61cb887890ef0e5c43b51ab8e160e227b0c7111ec144e62869138a3430da48c9c37103220c9a6d9c5451b6508e603585810471))))) (q (q (q (ReplayFast.packedGroup 6 0x506447a828d0e560e6c4688e09046250046d7428d9a12384c2b08b8d1b8637741728d17009608b435288430f1220fc4fd86e906fe1bdc146829501ee35aca408e1b0cf2150c5a48631248615ca47acd3d283250746848e130ac22e346e18ddd05ca345c025822d0f1608741be86e906fe1bdc47a872b01ee35aca40867918752e365d18ddc93f73424378837d0dd20dfc1c0837b1bba2e345d18dc305ca2e9458c832d1be227eca3282db29024f4a4fdcd171bba07cc0f2837f070235ac0ba816d13f52e8e684837d06fe35644368e1726563834a0c8e1b1ad60e7407c8035058a345c10e804b02da494a5c6cddd1a1207cc1be81e506fe0e041bd8ba317520b9417f8dc313fa4cac0ba4a1d806a069404e471f8ac215d2309c64b1be50f6e2c085b485371584172857710861a940bf822d001a0a6a038c3db1c2201c4b298d1e80e30f6c70885190072000c2a283af00e21f7c6d0842507b6384428685110c2601a420e8e29085610a4b27407180e2347a309c3db1c22146401c964b072e08745c6871a80e30f6c70880030a8a146401c83ad0fbe592c1cb965700e238a4a568a1d1b6a352c0b5c21f00d61c6a038d65707b6384400185450a3200e41d687df0d4a592c0bc839719fe0e2410e93a704561c6ca3d816702d602ec03680710ef10f6e0018d1f1af6113c6a58519006a592c2268e450a8205e42208e290afe01b41cd850f0a1a1444b2b949b1c4220cc1fc821d07b20f6c38f80150a6600848a4877f0946500cb268e3305c6391c3098dc905ae0ac2a4dcd7b089e352c28c8035089a391428c854102de224a6fdc3b3270135ee2ab804503ea079c0f783bb07f2347c71080030a32356c018817702de59746a581c71af63914b2c8e29293606946fd965b044d35ee68f85192c96595c00185410aae01141dd851902de00c400183e30a2235ec24280d300c21d043b3965e9af705bc0188557008a0eec1f185ef1af6597ea5b81209af705e46bd8762acbb155c02283bb0a32347c0b781e71ab600c400183f91c4207bc0768227015e0724b2dd3e705ba391ab2cc50d0a22111ca2f565780963682b2ac4bb2781594e1fa8002aca303b4971564f9a96330c722564b81f203dcb25564d8c1e1834b25cdc9292a38cab02c7050b4e581409256498c1a125ab23c0bb0ef1591633384cc8c7b193431e853cac870e042f486fc89f3066c27c488b91161acab20c2d7064558be34a962f09ed4bae97586b4882b1a5429e841509ed58fe0ce869d064558f610b83949117222c3ed9130ac77199c8a8562f87461534b1744f9832e00aa20cc49929ea4ddc26786eb0cde07a42e6853d083213e2b1cc41109e149560ce92548d2b1a5434c853cac6f4fb41e15635859e089ab19c03d015158c62c3858909e158be2c4853cac5b180437e562b84fe02ba31ac2c50c6958a638995fe8b67095c2d956278896062603d80ac80df1eec037823b03121c6ab12c54f089a0eeab11c613053558861fb857a880f15fc203561f805e018a6cbc5611b2d46f610691bcac3b0dfc33486fca87b020ca1e561b86ca1b42819d033206e0fbc74a54f1812653c2b0cc66f09a5585e1d2849d242d4cf618e933c8c47188c30f86fcac2b186430b86fcac2707f41a8808f036558463498326ac1f0824b06c3472261582e096813d242d5826095813b242d581e33286630a79581636d86b2ac07199c9d156018e2a57eaaffc6670ced57f63349288abf70d7c6f055f98dd64e8a20bc41708d157de38686c8abeb08440e355f38c7637caaf8c66709a557be16e94989a4710dc69155ed8276029c0e655eb87b2555caf4c56b0df9579e89c869109521b22af2c1cb031e108aaf1c2092b61366e25b8d9b095d014602883daabc308248984e2784121c247139130a73f4e7c06e55dfabba2cc45ad834316e95776aee8bfb068e3052aeec33f069a3232aedc5d52b61576609981c8abaf14a429885c49abb2cb46ae8b3ca8bb0d0c382945d071557562c8841aaba7161c2e255d18c921b42ae7c3612b9157367a0903b1b31572e1b086d0ab9319543685295a9124c143d4c80b0f510e264198002824b1c2494a8388823f0494002811e88bb075c22e55c78e0e1c0c65653cb80624f2aa15c031285556b62ff95ac8f931a4c3e4554b85ae552aa35c2d528d554163369504a28719a48a154f58cd653d2955c5db2555463e019918ea9ef19aca7b55c58ce6450a9b6c69926d94d561ae9354891f0e74247472d87421cb20d1c02f03454c6e991931aa2eb052c8ba51cfab1e473a8e8d58f23a1570e09c84b6ab83331c27f8af0ab7f211484955bd899212b26ebcdd719bd56ee1e4916e89db07a427a419f810213b40cf40b180f6112c05855b989b2327a648ca4709b23242920c707248217e2ac9d5932b2117d638385f50a2956de2bf8581204556d69128b5aab6721f45ad55b1ab26499aad7ce5d07ea3caa731ce6307ce39aaad6c44d2b59564e9239592a7f301cc9fc544195362d8a90cd219288156b62a79512a89300cca2453cd86c24f32ad5c03322c156a63068636880b1fd420254738e0e51ca94bc345252d569689d817c80cf21a40198066ab4748944f4480990124c12acbc13923712b5e111802a8f930d6c19247a78f921e9ca444a9bab2e2a6c1968ad6ab3f1954364552384625222a8bd5232a2d) (ReplayFast.packedGroup 6 0x14142fa890f0e0612fc460850b29e22374a6f890d269a20a4415880510824c1c35b8909065211d423885e1112a241405a81eb03c6447410581c9010e04cc06c805d11554d3628287030a2a58f4105890508fa22529a3c0bb226b082c4fdd3470a29238e19d91348beb17bc25f88c10d3e537c48684fd0bea238c4fd80ed2cb1238e34f84bf118214bc29c839f074602942e284549007175c92045f5a9e223742eb89231129142e1d183a50d0e53da25fc4bf1221130ea7888dd0bae176c487846d121112fe28588e329e223741bc870304021424b25890b0bea24340c386852c7a12fc482846b1212176c41e84bd0986200c27448e3a9e2237405d80bf112a11bc48445f5873e0e8c1d292550bea193c25645f591fa1dbc471450b8d3e142c30389fa8a174d3428585f508ea243a285c2010e06241c28594f111ba0e8c1d289090a2a20a44158805230221049839305121a495447e81b30862560a9a6c9070342009c1cf801d074659722fac201120e142ca7888dd073e0e842eb934d0b4a22542fa8473120a43ec1f390eaacbb02ac43d54f184e653c2b2dc4791a7959661cf83a308aa21ec48356578baa4902491c20b2481248626c89232c962482b29c707030e046ca1a564f8b4e4ec2b1bc1df07293d8e29d852f073e0e94257963709593d6e109836323d13d4e014839f003a0e9425784ad0c9e050a49bc09107420e8c1d285071e8a3d6c7b18f530e060ffc25d8937125e24ac33393768bb34cec3b785d8ac9b009c00e80acac97199ca80563d874a136c26b89111156419c48554f184ea53c2b1bc13f0cad588ea6f890ca9e353c4ac78486ab730e841d2959382ae133aac1c33d2761558e324953caa8b0e8c1d29444a9e317aca7854f791fa1a1492a890ca9e30e841d180cf08d1539e0f481e1039117861d083a30bc211a2a55c2312955537e0c99322a95711ec95894888f0b033c3c24783a95640ec0868782a95b084c1af81c8a9371694920543f93c6136c59840d188ce0342a1ac20109fe483aa0ed46905c138b621b842b1c59506e28482012505149622085248b0b16142c386fca833176c8b652adaa924ab2a0bc34512cd504e3708628a81b19a49d154058a565012a03d5b9149d4fee24e84ae97cb2f949fd82ff05fa3012a00c6672ac535ae38a8d6aa7f7287c17d8a4ea7eb1c44a1a4c45abde12da5f2cbe5145e0c0462253d38ad6199c1f053c7a90219f2225c44b28194dfe1d083cf29ee14f298ec5450ac24fea913c16107c10a76186829d0475419e0ab90618cce134282fc20109fe145282bc5a90a0e49027c8c82103ae13a214dc60f05760a6a71cd227023d36d61fa94131b653696a0d943699fb42ac6da8f36902f1a6c19347c7866e0a1c99787c726391fce0258da4878f10dc1e3843920ad1fc6a78896e8fdf120413f847e8f1b0f143f8943a8ae3020c2ca824a89bf33f4a0343c7887241ac3f984df08723e441f585410956129c8369067002712ec2af83990c1a1e34009800d078e1fbc3f58303107e210c41b85710c5d1fce2188439084a4dfc830905f0a4b38e423083bb002e00649fa83dc89bf109421c843109be0064292937f27a60eea3c6c60d0abe151c25d84951022203c8ac886b287d149626f8019087210943c6906d0aa612941dd8ea30a4a419a3c6c4391d4610e4a0b44df806a10c421c84df0a6250643f984a520c241b40b7878d2802417a3c6c3f9283a1e323f9c7f30872419a3f9d41909be14ac29884310872109429283bb002e018482f83dd08c24182030c16f01f20e7401a804d07da0182292c16f01f20e7401a83e307f2417c02680618976205c292851f078e1fcc3b58745002a04740448060902f05bc07c8035009a12ec24a93c7102d507600b846107b9506621c8ea289bf10e47518425087210c426f906120ce107c252906d08c2417ca0bc16f006a50069f3906a89bf10c421c842501f24184210841f09be115c2308ea320be01341f684bb2c6e124a9e9d0611c72417a9e3c76b0e8a04740488060a6ff0fe482f532b801a0472984c2ff2b2506ce0c2833d03654ae638a963ca4ef1c441b186cea36746cc32b432ba78e0cacac18ad08e731abc39c5253850e41128f6c5a913ed391e28793089c8b476ca5a84549c6714149414e29a6020ad2710c197094213ca70dc42b0755384e26583e083a7539c54140e18a9a37a206dc0db03a60382708c37702961d7a706c1e9064523ae05e93b489d7145447584ea854f1a5c1534e09812a16b41304df1809637762a283f5282d37261a692649b8748fc9184db584aa40aa6d7c7151bc13686123807d2a8935ee325867c9ad719a433f4d4b83fa4ae269ec9070055347ea948a6a9a2f03f4b114cff948e30fc17e8bfc9877537c0fb4ba5a4ee02625a8cba516fe0cc45a84ba5868e0cb463a4ba38a9215142a59114971b4dfc5c785ad19f527ee29c852f0b8523d633482f691a30a841794299808a155c1dd4297a3da08aa146cd09171a370c7098d171bba158402582e5045a1e243d8828d11a20a5c14c80f70c1e35aca408e1a91a323446ee8b8d1b860adc15d94991c350a364688da31b5e34247098561171a370c6ee82e51a2e012c11687890f620a341868df12bde386c15d8db091a334247098561171a370c6ee82e51a2e012c116878b13f608741bf8d3d283a)) (q (ReplayFast.packedGroup 6 0x47ba861c01d231102ce00e80b2a0cf007489e503d803a44ea2e6c01d0b9900ae00e802a8a7b007429e42f18a0217542d287010d0a0bc444486b09ecf0cdc9974f638a4221fa7acd42510aa148a7a9c50928e93d4623c85c697ef13fc5fb4f4f806e0eaa7a3c66728a123f60f688fc84ef1c0413b48df8676237a70dc0371c3538ae34886c89267198c4994e138ad6384a468c15911a1383633195f29b8f1c2cae3452587f214926c1c01d242d30c6100920e8363140c0d84937844245d2499c5332a0524c61f794ec8f4b062c3d2492f89f64902496d12505e524ae04985a92309228e38388a2925313fc8b847a38bae1c1c3d191a4846f0c4c11b8314924f083caec492585ea0bcc371892183c20e5248fc213186108de11b82ec9237085c8f4491988a25612488c6490cf9243e1d98454921b1954b0d4907ac220d9a482c7052c1d240e09f81c692030824ac848ff83e209ba47dc2092bb523e609f952091ef1754479c20d2b61239e283922491cb0b9479248e18e02169c35948df8e02593a46ec5e504dd236e0c883690399235637586e306a658dc19148c786aa515a462c4ab094e443a461c323063e164c68348bf943e169c51148b5807222d245ec6650ad922de01c80f9116b51f41d748b18a1221f2454c49920cd1ade28486b6914f229c75e83ef2165229e1f483e71d8d22962a583ae9147082c974489988d2121a3d6c2bb0f59225e1fa903c8f6f0d6410880a523b91b5638a839503c21ae633482f88caf0d546f045db80661b5229dc357050514e68428f308a6b1bac366452f9c56430c85a842721991356a70806488bb0814ac843a5a2ce4f6a1d1c21707430d5c8f4439f8e2e57ea178c80b0f9e0ffc22e9278828b0d6498f4029867a4842013c31f0642077c37083948047176c6c1401d80520e7c00e83a5004656e425684af114a0e941cf8023095e592c09f8f63004656e4b2583a1074a135429d802905624d540138f5b17cd009e1d083a50046133ca8095b90de60e8c0f8846911621bac27881450cb2592c26a88bd11f224b410c8901040e062c14382f10f6e4e0ca7888e08047229c451853b0a5e14e41cf8535074a009c46384ad095e045409c82190cae551449680230696236a011c4ff030e566c48291811056008c13e827b126248c444b41b5a9d247a2013c8a909ae229c013958f1185009e45180270652243c95c80230682558c45188dd11e5009e45484d7073e0e940da9563095a12bc31581150d7224640da83a5073e12b431584af022a1ae427f81871b8e460441595630402229c013801d233e24cc23e889908ee11c4055891f126e249235cc4ff04021c0c0d841b5914e228ca9e86b9036a1c2c381802325721924a9c836e836b1ae432481b48d73237445141b58c5622a426b88a3073e0e942578115036a22d4284958f123106d610088a9073e0e8c49788e7036a1ae4043859908aa243448d48b5822a18ac1d183a524aa4c8c27882d903021a0c90a8dc70eda1dd43e188890d6a23cc481932d11f522a645388a3073e0e8c1d288c5095a12bc31581150272239410089290c9224ac2848703069e06c4493925511fe0b6499b9215050e23da453c8a3073e0e9409984ae914b0b7c0a147c785fa1f1a451c39f074a12b431588b509b224847a986490c9e537c45f88a7116e13f438188a3004608341a19325120d228e342862b0a7614bc29c8535042653c448888a506520d5435a88a31c1a22a245ac3a5073e12b431589291ea6192432794df1256239449384fd0e061a1445a94f10046237c109891106520d5435a88d511fe3836440823126b1248626c88bc916324844584d3d8692489240fc81f075523761cf83a511b9243e19483492572008a486c39f07420e944878d3d121a10c47a78f46921f0e841d28e0d121e10ac7b384bb1ead3d3e25d8f42921b0e7c1d083a3074a243269ec437085234f2706c39f07420e9487384bb21b534f61d083a3074a3d4425d8f5892270d0c91249118e2a0e52487c3a107460e9487f84bb21ed237632788dc921b437425d90d6891b1234af0490b81223872484c6690cf5241e34287050d6922de26c88b6916b14ec29785390a6a22d4493892b0d0a5172482c70b286917f604785fc91fb07bc37e47ad8a96183c3d68d168f5f19a417a404f85ca345c3d79149009d237609c84b291a7064418f48c1802a1ffc20448ab853e0bd417986eb1c1922566cb8db290d319a4a2848238a92529a403c54904aa16c47a788688dab51e403245678dd61b8433d404f8ace013a2fac2dd0bc352040e6450b8dd61b2a011d63d0045036627d86d68047142c0148023004e007448284732cb6036448985e12a8a24322f0c90901b2244ca7888dd09f60ffc98386d7100e201447e8823105217844608c2b045e4a522f0d1710daa417a285d4f10506008c00e8029004e142c69e84772c7a2412285c50b0c0e5962285c4252c99130e05d84bf8416037206cc0d9097e230427e962281b303642cc870329e22374b2c808709864d1c44a44c381b212fc46080a5120e16b446940d98e0612fc460850b29e223741bc80d90986537c48684fd0bc22444b25890b0bea1ac444488310f9e14540e884bd09d117d625f88c11222592c485839f074a18ac25a813309b222aa2f0c703073e0e9441d88810d6218ac25640d9920e) (q (ReplayFast.packedGroup 6 0x1ff431a450f854e14f2286c60d0b9511f62a293e087131e3c1d742bd87d634fa0fac017260507be4a082fb128901c66cb88768007000c03841e784aa348a001cd5b03ce14640b880028027300c27e8c0880071464287850d03de12dc6cd801b01e215546f486f503ea0be40098425000607bc6ef8d030fd21dac01c8ddb0352048c15b82bd1a2237020f7c0130766079c0b2847c83cf07bc00981f503ce0e246ad8d1902ea0ecc23ec6e70a1e1bd46a943899abe000c2a28013084a3f043f09159271a0e220f7c5190dce1bd40f7867f1aad07be08a81ef19ae5254001801307c60ecc23e8ddf1b82151407b88b523fe069c0d482c11a72376caf78dee88fb004c1d983e3022a07bc66b94950062000c212847d0e821d143b387e919e203dc15c812088fb00c423e80649aaf04540f381f502ea143c9c04cd783ce07d40ba8013084a1b9c28786f519ae355c70741ef83ce07d408a8175091612c40f784e11aea004c22084ae9aeb004c21286e70a1e1bd466b8e0b1aaf0ecc6a9c67f270107be0fa81e7022a05d40f7850d1aa6071c9c4864914fd354e2aa81e703de143401e95ef039252341134d47a2e6203c6ba4d438c1e152c78693bd0fc935061728d168fbb00e477c87dc9a7f12ec42293ed277d34d66708a6099b333646644c138a8a304a693c0391c71211625d88449a372cdc27e8b3c8023101c008964892c7259c27e89629a23155430e82b10036089a681c54500723f02678cd111b663712670c4d909b6331242cc76b10b1335e00188950711330e2ea870724a21a342fc4b078092135237cc0bd0baa4a9a200cd1f192d004e20080130a1e14348918b070df120ce09f94ac88fb012c419440188fa100260ecc9309fa326223ec1f503ce48b2200c40108f92c1e37a93a28803004c0d0840109fe1bd428693a319bd1be6a4384d90a233674533447d8802004c37a93a315fd1006009850d078b0f1458084fd15f50f1627f850919c105e660c8c1e813714dc29685c68027004c04d842f08fa33c423e8013013610bc0bc83c50a2211fc1fc8cc31a810f1623e8013013610bc1e28cc31a050f1623e8013013610bc001817907121464018821d07de01341cd8511090a034c031873b0fd60f14200871b198634d223ec47d0027143428894610026106a04dc47d03ea079c0f7850d1a36330c6a1809b034e04540b78177038e13ec4ec447d82f2144460e8b0682f3143428885ef08fa106c37c80030c0e2c1c71780ed19ae150424083e307f2387c68d804d000605e42ba884b0e8618f428c46f98df21444286847d0836181c6e68b068df3181c21685110a1a11f420d84271c320fe47128d27160e1be437a856d000614642ab91ad006205bc29e864527ce394a23ec60708f91bbe00b943088fb1be437780130b2e2c1c23e8cd71c5e109c70c4cd7886610b4705447d807e14ac3d0847d28d92c1e5838d53085e38ba583c439085a350a009c52b0a62143428894b32316107469f8019003e0eec8cc83e3160e335c21c8d411aae351c2a380130005335e6a9809b022a12c2583cd3f03ce07bc25581c719ae35fc71d8d531c4a12ec0d38b0699af07bc0f381c7087235046a384bb19ad34fea2a8e19087234faa2ac433086a354a66bccd7160d50563249200a79b141443e52ff817a4bfa9d7c4fb233d2486a2a89cd0662273a35bc70106a2169c35b48d591aa538c17b86e112414e86302962ca72b16ec2e091d4a7070b74b204ce98a0a46f239aca7109b233a20e0c1c10e690eae01c842707550a7630785470d56160431b886b0f7605fc14e535f874a4f0223ac47502b6133a9acc3f1075240163f287e1107e4564802534d833a1a74a2b83230ae2073c92a534788da0a0a9a2c2670db64ada962c7d710b61c042eb92bd27724b142fd4e338b5a082c71952e1811e4b8299cc50524494cde38085a527711d1e3a393cea64b57fc370914ea4c7498c9724d8f817619aa06fc20b01761c1c2eb880d100a4bec3d5875b105221748d2826901be037428a93b90bf6012c01784390b0215041fb85b5109e215c3dd86a50e861d3ca1b940300ca4f3c0c28e109217141c485473387b61ccc6c753238932133a962c5a10b4e175c105857901761f643e88759230e037c06e91a504d200bc1fb806b0ac24b1296fd1812c251e9e11887a725bd38fe0298e3ea4db1c1c936531f8a0a467a985c08f25354ba6860842d21954b0e38893cca52b466c0e35257a4ae10842c886ce91db083c476521384261c441b18193242644e293cc4e92437123ca0a5217819a00aa90ac3452449249e0c98926a3cf1264a9293428cd7082c8f3427980f24d7c13c944288eb13348b7866b0561112603d803f089202b42a7858908ea171a908c6910d95415e38085a5267115ee10090568af31414a4d45178af6145c2bc4d6785b652d231ec0311acd15a62b495e8803b007431e520f803a58ba20ac01d08291a5600e86948833007420c44f9803a13e2904c01d2c1547be00e92c2a33700748cd51d5803a581a8c4c01d2c11461600e95a4a1bf007486f4ad7803a2b5a8bac01d2aa945c600e952a8bc700742f15167803a54228aec01d275d451e00e93a0a27b00749ca513b803a4d120c6c01d0319443e00e9146a1ff00748ea50f7803a4572873c01d2615437600e921aa1b7007490450d7803a) (ReplayFast.packedGroup 6 0x1acc96c838a9c6338c457a84ff1995592e27c84f2ac9307a40429066974b00dc5d28f4eac87555455b8347158d35fe19c8ab68b7b0cb41a28ab48b7316f42dc860523aa1bd435d8d7eac830dfc833802b03ee043417b563d85624682b1cc66f0ad958dea7a962f8a7a529e33794a6ac5b0df40fb56238c9257dab0ec05302ae0f8239bc5610e6e500ab0ad5b70b5d584e12a9030ac2347fc0c88c5eac1f3c5c1298f28ac170adc1b356098766448ab03c3d1005532c626c8cb0ab3b164c1244adbab3a2b6c568833b15d157ce74982551cbd3c6e8458f2b04aa408278cc2472862356a72cc25704a63c6c78c8e589e37095c1298f1aabd757ac12b8251205157ae83f8255203d0f9e73183e704aa3b6aaf4c2cf064d576e74882551d710c8616a82db06420c9caea55d9a0fe3ca421b9074ab8f3d049c055b9996e2bac2849225190556be0ab8674865756741954adb865a0d1c56d55a59242277a630cb5118c20cec64c559d868a0d4419c8c68ab1f01548cd553baa76089a62fd563191a0cec62f5563868e0cb46385545aa8a297aaaac33f06960d3457455498cce058aaa2cc8b05fe31328b8c22322e1496e92d8a7eaa8705c40b98e70a90f131c2574fbda90e3ef2a52c36d2a860dc203fc07f294954f62cb853caa7310342cb552b80f611a2a92c2fb1599530e2d3939c8ffb0df437e87fd298554063759500a7c34f846ad4ae38a122b8aa8bc6c70a9a54262c285c4a3df027c8f75503886610d479a431d8b260c72a80c5970cd946466ac84b4864f1a748c84195859e0c9c0cc819515ad50162a694050b89517669193408bbb1774a2e5431803e50c218ec31d049153de1238249003214ac11351af9a4646baa78c08f1585242638a8908a9db000c1ef54e3abaa21ea7aac16f1d713d0e33686fc9cc73d0c73183f51ea953863868d10a85350a4a8e4f439e863d2c1f78e6088eb073c23a4113822600aaa6fc58729871a5c29e4e479c8e19bc29e4abb8a122aeaa59cc1514c20bf46274981930a24fc17f8980a95b294c26c8ca2a94f0f3c2b64d2f9a5e0192a4dc03d28d918a61038944821718a4085849b02c552562128484a91f01b45d2548d82e605c473f54879ebe05c472a4fc79e6a3cb42168f309f7b3d7c72e4efb9f7a3f1a77bcef71e0210a477d53798b5a4de2a41c56907b919b6338866d0a7951f634a947989f213da685c03f1a1551862f485e528bb0074a7554558b221bf2a1ac3b30b9150c60128162a7c30c6c0fb537d8d7e1b1437e4f1987ea3c627a6cf4d1cda0fd47b7518f9e7a463c79c50ad86a2294a093c1e303e2049c0ba503382e64df274bd5172a35132e02984ca98cb3aac1f99074974f2b9419c8c6494432e9c17f8a0a912f288409143e983224f821f3d03307ce225c74b43e787ce0fa474c444b889641fa4afc0950126257a75fc08f15b9229e4538ebf2159507ead78f328537150c14d54178ada02ca9f6d1df05660bca9f2c3250d36143a9f0c0791186091a03bc07701514f2e742816f1ef14efe633833b195d4e862a88812a5d74f1c0bd495da5d625729bec1711ced36aeace8eaa889736ac86844498892112a9b8d0252042109c81153038482143e112850ea60307ac0f181c8a3ff4c048ff8adca6030d1c1a28af4a5d70d1ca0b48b582de4f2c45a87e9001a1d1431e495d92ba0d444d452af95e20d1464452ad807e113ca364ebfa1760fd475f518f87ea397a5cfd18f173e1f82953c6c11a45494e2348484a45b153c22685c6a00b40148c7522992be0d444d851ff86a232323d0c44f0f4146b60258561283d466669c80aca327041401540e981d2038c0fb518b830e1a14975510f842206440e350d581661b226b4c64f1ad14326a578218a17b0214015505b8d2a13c2448c1711121315664d82ff18a93e2615b82b097c7300450d82ff17c53be600e86f49a07340c158490386d2240c1b64e5382720b82448c2e5112138fe34a84f69c7703e40d380351a8e1d8409147f9a07649a4a3440118a8e15fc1cd84e10c1a20e429387f90e52004271cc41309e52e165c28b729c63142427e8aee9c5f06640ca802a8cc719ec33182b0973f456428b44cb89962e7a404c809267538a60f192ae9c4b0dfc0aa81f69c3f464c1904135842233c2093c127026a360a46ac2fd24a50a7e14f835311a9386624c96389c1f0c5c81d4e0b9b0609ba6f4c2bb1a8136ae7da90bd1d9237a43a287e91c1636ac85a4e0b9bd21cec3f5803102da59549f390c9094a43526f4c04d07de37a26f7c543229537a60b6803100c9377e0bf87b89bb7152c9144dcd85824f926e2c1b703ed370603f81f696d337045b88b690b4a2dd26e0d4c3196616b46674da183ee466c6ba4d9d8cce19fa001c0031c7d15a600185689aff000c9d04d758006523a6afc0032559161600185849877000c61d4d5b800636826abc0031c51354e00196429a7f000c7184d3980065522311c0030c45348e00196149a33000caf54d1180065872340c0030d01340e00193008e5b000c3964cf180064dc266bc003221d042e001810a980f000c6034c8580063e22438c00310e11ff6001905a8013000c00440598006016237ec0030df907de00181f68f1f000c31194828deb475433d46e7800638fc1ee43c5a6fa0f1231ac1872869172e64284d91489146630782e527ca)))) (q (q (ReplayFast.packedGroup 6 0x3654b5491af2d3212cab35c087015e526401e8d0323365bdc461966a8313062401e95d8adf35634b7c95812df7526425b56f9a3ca0864b5fc34d067e3262a43d6bf04463d1c23b827d04fe521c5be96f713d24f344fc56f7ad7a4e14b678429086e3ef405780ad00f606847ce88b51d61521ea4396f585ba12daa43c603294e089413f86450a7a088c1fd860908ee11c4ac6827d04ea521cb7a81892b02526c056807b0b2e1a54b7b96db01b15bde9c28253238d5606a6c8d952bd50626ac081892bb15bd663091e4a90f521c3fe51e59d5641d47f28dab274d15d68f28574973f420483e9075173e3aaaa16d42d2a395bce32086510a795636ac6908907ee3ab2ac6c3f107e63ada681c86d2b1a340a055cd3901555bc6845908708723caaad2d6cf2d9a0ebc3f091590aea1584b788f068c8b191424d84b292432484ad28a53065e290ab54c28d1a6e36b46f588071a25561eac396a8ad3312642639698ade310dc7f855ab91d627ba31cc6392b553b361fb8eccad6f03b4b5b561dac3a0fea38bc2170e2e0e52265c4cb08d15bbe13f846d015d368e0f281f302f9321601d80791b4640f464256ed87260c7437e56eb87a201523fac7f527f15ba616894908487090c13752cd8bd64b343c243d9ab8a0f6488f856b05f15b9ea21951304dd24d62a28934a8ef50eca27878b012651dab72c2f51c260bcab71c5eb25955b8633383deadbf0bd426582f2997732ec66889af26962bcab6ec44501595b6e1a3832d14855b660b98171270a3ef412b8e769ce305cc0b893851ce2094c73b56d78aa2510ab6ac6fd0ad219d2b5cd6b907f55b4e1fd9380939b273492189c6903f19b417a44dd903e1372b68c46f01de1b9ab67c5450a9242a2b66c033007239d2b65ca690b4e29b2b64cfa51f0e0954779560f8b4e2a1aad5cf371cba3caca248f1c8c7356ac12b8638abd757acb078f34ad8f11446fa56c588d61cd2a62d4c519295b0e22880aead831c7415a56bf8caa12daad5d07521023aaca2490448c733ae4845863921554e16a4693848c7356ac307904c8c6718e428d8632ad7b465c7564d619ac2047aa08d3930d1a38123eec7dd0fd20034a0856bb867e4a6aa14c1c3285101660718058ad7311cc1f052b59c0a02f495a458f84da163a91fd23f233d5ade23580aeab671f5c42d95b2ad6b0d1c91252d9a45e4b64b024a1b89ae136c50d55b38b4e17da5b7cb6f16ea13f4ad956b39d6a1aa475c410d821a0c92b58c7171bc15abe38e82b2ad5b4e940e7963ead535aa4633833d195d542e29b950a998b32dc641834915d5321e64684fd190d32fe66284fd197d5aae87f826ea82f37dca0b46d799362eec65386d718cd5aa6ac38ae6ad4f1b0435d8f42a61307a498455018c9e12daa20c64f11f14cc61bf871d26612e9e37995008e3b042438e4a9b95362e9ca2056a5a9421722b51d4a701655a8637b86e90cfd5a7e9bb969d8dd6453a848c6f70dd219e27dcc1932be914e684285392122109c7964efb883e536277bcef71df610c421b8fb8ad3715342c286bb0b89263649f84d9131930a650f84d918515a662c6841aac5b449c30e9455821a0424b1682ae8bdb17b4691458d8b1a51525e5c4d91795416e82d8b6cad2f415cb4ac351068a3022ac6c1052b1942468428f2aa107420c84483e52121420e1f583f121055a4e2838af4ad231b6c96d46f58e1a1bd2b2dd65b16b55a3e38686cc9e870dfc7a15673859e0bca82dc3b30bbd127e24f905aaaab1c34b39550b8a5a1712a50c54d0d8216142e3540199ce325c1a48afea6172a2459e833d16594c260f081c4916b0fcc45a500587ea40125cfc3f1173d146616285189a870b046a142bf868a4c2a14ec2bf053948d60f19234988b070c6224807886e201a102c20526112a36a9994a08b7b16f45465057aaaa542a2dec33f0b793a5e13f8e968a03140482b4e0986a238220f3c03703cd386634c8e189c73066c71c415b82b65002709c0531c25556616783170a5a14acaac824c91830e6c460448d83fa123214bc21d052d008e1bc8022900f160440353098bae4c22b02c3472c0901be10f806ead1b1c1c2fc45fd868a17f26d2c2551b495a2eb348b64ad13515ca3456879932142456f5685a0ce0bdab41ca4502362b72526c66d05f103665268a3513fe0364524568199160bec6264a27942a0bec1808a268e3b04340fb4199804a066438e567f9d5a10dc75c50978862425aab7d56f043159f62e684d0acf7136c65a5679a1b654f276fc207148d399676f8e65085239b276fc43708563b7ab3bc5050a0e2ba29d5c703275532c6658967589ae136c5324cb199622952b33c9f72a522d92723ce470df9598659e9667165d3576a378d5cacb359844f4550bacb2542c5b3566b93d25984b355673a3aa1bd435d86fc883b020420e5671813e028c015566f96ce14145ae565dacba27a209ac371026a0da2b36d16f16d947be0af91eeacd7598c8de5669953a0d245c94d55865e3552b33c3491511599637686ceacc727e428289ecacc327e419889e6827704ac09d802aacbf1c145c9565d93f20d244e2565b96ea0d24548565986860d0454f4b6d96da135c26d89f096db27ac26c8b6cac9f45f45c2564d9c4a0c649034907920e0dc20ddc1bb01d12dde88783688bbf27b426c8b768bbb177c2ee438b8e0a) (q (ReplayFast.packedGroup 6 0x54360ae9672926b3ce47848f3d126a397a0f7c1ef1301538e47f86b89e973d2c73583f11cc13d2e1f983f71e95535e0478afe98bf317c5ad8b4f06622dd24afd1ff2cb51fc64af87f09e4b44940e5911d2b1d30f632a90068b7316e4324909086570cac6ae4a278cca5b8250aca15144e291417e8c3c9d7f3dcc789829b1e49268675f89a0a907505433c545b93f254345b34a8b938a0bfc5454b4596ba0bfc5a25451a9ae42ac35690a4a85b323453082ff189d222e382888aa83b0d1c4ef4b43968627aa1f4d3c307d254c29b8c07711862b6a9acca91067a2d3a8b5c4450b1a45aa1eac15f07a94b5621b8ed0a4c701d4a9543d5819a0f52908d67f1cb94796230887aa31f023c61acc3515cd3d368c78e591e99477e16a84b6a08f0b04823512185ea0bcc33681f10b12592288dc1f12c9140c61a88345195d40b60f19209038d3beeb788e719ce210d421b90a49ce33cd42198f309a070b6c8038cdf8d260d9a664d5e906e106561b6819506e12e7e5cf81cc92db2a3c048896c98c33ce48168255216910768ef945708393116a2b94e306492e7ea4086d0945b446c79c90b5087242c2403c80700e257cc12a802f20623f5c8168d9707611ff6375856d0ff9286e17c81e905f207840e5486198c2516a403d0d1216a3b2449a8ffe8c8b04b40db8003005506268e589dd150e06244a94639867232022e5c35106762b62164c64f2931036630380d883134d2c53840d984fe09d413e818901b20b2433e945110d2199c20d864f0641106e2e584db09ae292a190ca271436136c26b82fb14590b269c095a72b3257145f3957d2a8a1c2c26d8a0b01760afc9c8813f096e195416e8a87068e557206cc3fb08e20b2413f827504fa062423883fb077a11dc16684230836036421182cd077a0b6c09f82d5015e0c84b72957d186a024c1a2807086430c84ae2957d012629440b98e571cb60b946234423a95257149ea40d984fa062423b82cd07f60ef4238827504fe036420dcbe72afe57141908219067e4c9c38592d481b35bd406c822304fa062423b82cd0c1209d413f84231372024c20d96d900e20d1c54386552422507425940719e723cf478480711cbd106e166949b015e02b4738818f00f612dc32a82d71186106a211c27f01b2083413e818908ee0b3430183fb294e57141e886452afa024c2118639068a073461a46398e163ce4912843324b9108e111822504fe526c05780ad1ce2466c03d93e52cf202cc20dd6db0a5d036613e818908ee0b341fd83bd08e209d413f83212dea0362190c9b901261cd423d8753100a4aac5dd40d984fa062423b82cd0c0611c41fd8275294e0f4432280d92db2294206cc223044a09fca4d80af015a39c48cd807b27ca59e434a80d8859b4fccae29122831309f413a827f2b1a0624166841b0cfa5144a40866716da172c65884230641106e16681892b1a09f413a827f2b4e566465a820d0642106c10c833f070e1f643ac89af178a024c9944423ab1a09fc2f796bd270a5bdc21b803d10c1106e11186392ded0c8610689471402024c931922e859b0624ac6827d04ea1094166867d2d4251448e194fd0e2621a469194810aaa199c5b6864f0c92526411395dd0036479422a85712c790b3621281892b1a09f413a827f0bde4e04ad39599041a11b430486030642086419f83870faa1f643d9883108360454a4092f9059a52c45cf853f290a108c6689259063a3c6c9ac90a91d6e3ccc403902688474e6c664441b897210948f296f90d3e12bc25b84990d7a36e4a4c8017003211542b884231e365aa42be96cf0752520c3ef87e30fd6214c2d795bf1fe10c86ac6841b29020b6c09f86d10641106eb7a842523ca106cac295c923fd106eae484b72ac6584416b88c2864347fc5cf418987f611c40c482c9864251420c4c3fb08e211dc30482c9083609fca548189008218e411385290a560f8400f80ad1df5062616494a907f611c423b8609083609fc4dc80932b1a17bc0c48861188a02ba430d56d2b4a3caa0c4c2c904fe09f41fd847108ee182420d94a92dfa088cb7b96f503125604a4d80af015a063c25b865505ae0c7c340d6db14a60cec51a441ba24619fc190c67d27a637442aa95408593180c304847708e20fec13e8275294e3d1cae283d10d02520413f82c906424be429588611c56106ca6c94850da1218697c852b2902337c0c488611aba4d3420d94d92242526ca1681b71a060c7a66fd48506d253641be96990959218602094812b020624a4d942d036e06f4056807b095a4dc426482531bd6357a190d481044a0b6c09f8189015e53646ca886106421b2cac342c9a9020454ac6827f0bde2df431c92f9043214fc2958c97041a0cfc1c387d5173e1ecca4282cd0592183c66f869f1c56106c364831d1e360ea49ac87e32152214cb0a548794c64aac5014cdf867e0da41be84ad098e126437e831d1e360ea43f2883f10fa148c317939d19bd18e6a40958d056e0b6c09f82d5015e18e2340c603294e0fecac682750bde521cb3596fb095e131c34094f72d5221c4b7984b6adfb11dcb7d83fb2b1a09f42f796fd16fa55b4ad296f0adfb56048f28219067e325ab35d4871e8e180c304827d2cd65be61b4837d235e12dab35d48707f60f44ae28f470c06182423b84712b1a09f413a827f0bde5be45be966b29b2) (ReplayFast.packedGroup 6 0x4cd42838b14a1731bf42b68694857b414486290b921960af47fd5303a37a2ff284fd1d50cfd0186030909e988b31147d4503f80d601b481f4011885a004237cc7010df1492e603924a883b16dc20e52fd83264ea214ec25305391896312946ea4af02849b244cd8cde1332923c35525f9179e2f392468e0b1c14b064243818e090a36cc35727e9042e0f8810a846f1b6411b5239ac9e566248ec5431239483e0fe9238a317140c8c55087a6064f92812c07b24ad3b9e2a6920e871758249c042ad86860e2a150c251204906260c483b3025d0626097846b054215441fd961507c61664a90956305aa0adc0c48ee729620ab423390a7210e3ad4a2490489dcf0ef4aba418985421544b0a9563025e548416a83fb077a11ac1f185992aea52c4156818908ce05cc7738e891dc60a6c7515575a99e26e4383965e854358542a8812f2ada086cb24822307f60ef4221846b05060e042a885992aea12b46c18e0b0542162c818962f0f1e533c4dc86ff2cbf504439a562f893658bab24d5632c2b04bc47c9614a06349a434893191a39119e2338b1509fa2c3247fd03118690a8e151866d05f243fc47f4a2194422eea85ec1e903e242f2ab6d5152a35547614f81ab03523bca815cf372102094481542a185420a0a9f6d19b03952b461a585bd06662b428a8c8ff05f1393e59e8509151133e600c8e4e98d3163c37e4625867e0ccc1a68c68825b04f4096802a896735bca8e44678a1213fc67c410d8562043415742ad86f616eca8a87112ad90a862a893a12a3609ba14fcf9720f6069c7944141820a524c31282ac825f1724b2084b323d207840ef82712c9202bca0782a10e224fb40a0812f0b921c441bd809b08ce454414f924eacb71e1414155278b16549c9275649854204fc2595647a86602bc61582b4854315442e385890b92544c150964123d2078c92942a18966088ca0785c90aa202cca2182e1013659041bd8f5b0e2247a405781df2c8e0a842335151ac8e1bac348848522a2561a259d4670965591e1fd848508ca0f24b6a44b38b925904388837b281e026c25953ed8a9e469a259c551044e52d42e39443003616149f686750966131c1fd53eda3d2077c0f093ecac831544a2184852dc60a0a6bfc5bd17d635fc5975639811e2ccab0ec09312b558569eb9467039957ce27d8a80980f1b8c60355e984162612aeac66d0a7a178c1e5856c8eef082c3bb55bf8a0e13ec58654dfa9be0c92233c46707f556e6b0e817ca1bf437c0be471d8e3a0ab2266c3cf099946368c6826eab6b063c0425253a4a61222ad2c54327b556461fc916ea6e30fe49b88484a4a70fe4929558f89b629aaac3c4ad2aea128aac0c76b023d386e8ba96408c8b06f432247f58fea386aabcd579141555d6aba84b69ac3358403255718db64902ab6d17b1c8d558e25b84ad020e4712a6bd6772d0d35466a89402a8ab07ac0f181c4979317545e453b3a7665154ab88af4a8ab0d3c19a8c70a80308a40e784aea6e3485c234536f950e14244ee52e190fa1b5a90bc0c9242d4a76372856c8a6b1b8c29a5219a432517a923c3d32c7104962eb8124a3ff301c26851e5a0ca10ac79350bd810a1732233c485079a119c23090bca34f02cc36646258c4a4dba8ccc1a51ed145ee37696a29e9b3b1485883f52195331666295909cc7064c2794e5988862262681c1cd23ba38520cfc10f033d337e1bc9646998b491c2fb4c459dea10ac7d64c078dd61bcc37b8e4696935154158496d998a56e22c8c59122f524d60de9198901327dc17e8b48900f469c76a84391cc10f9e19c835118e103663a1806480e301c497580d880e301c406c81332ac501c6303807104fa03641f3817a8aeb4c3c9444481809615842ba43e7a902337a038c60700e2201c60380d904fe0f9c13e8b7d090254b41b8896d2cd25572240c3e31cc6479424043e780e2201c60380d904fe09f413a8809126a454c8dc8c45294a21ec1f38d0308c25752622c57110f524d67a5955d01262572404cc0704fe24d47a54071900e09fc13e880904ea01c43f8965b163e25bc5ad965f253901c606c92e116fa301c06c827f236211c443d8571188a01c4a968d5c80e32df4038896d26722e4a404c27d1012301c06c827f25c239640498e9b812a259272cd52d00e22686b4b9642901309f406c92e104fe301c403827d101224d6a6b89b29013500449a4807900e09f440480d92d164dc2404cc0708aa201c13e80d904ea15c49b883291cb23d341288e9a900f301c22a83fd08da11dc21280d9134209f413a8e310ae2340c40491ff100d340e1b6869d1a054dc6970955c9343301c06c827f04fa2684b2d95b4934347fc4d0893525c3454c0bd4d3f84164b824d0d2251341340e8a991b92949202658f8b6b152220245ba4c078c0e558c13e9481180e337e68186d099770b6c66f4c07aac6036413f803b00ee09f48a980af0c06182413a847723ea5bbc6b78da32ada301c903928905aa1bac1928d3e980f520460395c32191301e8a98087180e32ea8a9c2db06e1301e01d80772aba2b6c9b88c0722a555b613f80af08ee5bbc043958d1975558e0bd80d8aa5700e40198e76a07b083c69c4fbba07a3eea6e0d681043101f603e8dc0a83b029c050903c9a7304cc87b8174935734e497147f18fe226aa856d0ad283a273a856c3452159))) (q (ReplayFast.packedGroup 6 0x3cc07a809703fe38d493540698c0e01a42a88813052e076c1b2860192ae069c836429785c241542a88813209e01a42c5808720da14d40d5895728fe44947ad8a4d0c264f52034c58b2a7a415403f855100d24d7468e827528a6204a034cea91fc6012c83885612a7a41540ed858b00fe00bc2a88dd500d20094041906507361804131827504da0a5c40980f90d8a1afc92490688c03020c83280252a7a41540ed858b00fe154415b8dd5249e0c74a2985c50c0a180483684f71c7641a6a629068aa7b162c2a8832920e254f43038fd8aa7b3f8c754826304ea51dcad094a1889a4172693c16f07e6349a1edc06b051e1d2c4299437013a0cf41ed50f18c0e4e625acc5990d5e1b445ac4ed7a1e23bac1f88ed6a1e30fcc1fb90f0a7d71a1c19e941aa79f08645dd830114154e3e059953ca64313ec99093eaa67b53e4a3796068a171b8c28550398d2640e2999d5570f094bceb558282a3f3072c0c7812ca3df47bc89246fb8de61beca8a94a12c2934467ad828299d34f3c98683da899707c42654a9d8baa175c5e84a9995322c546a58c809533175c92192f315b12a5e1a0833f12ad2a4e07682832866382a547c1cf274a4cca286c39d0a192a2e368933d2bed2a260608488938b3444aa44957951627140bd8a8b138a46c409c8a890182255c54e867d238618ac32484a909ea2a7c54c938f23f22a3c82b915e95230ffc9284a8b953a2a2cb3984d91ad619f454b8a8f0c9e4b1ca24938f24492a2e54e84db152259cc0b28ce9151e2a2c43e964f152533a654e87151b3a136454b4a93951e59cc54f8a9319d23744a24564f89b24e3c54b84991c320ecc266964eace7136454e9603152d225e30780f7112d47e6342870301824ae44ab832904161ad48fc939aacd711e49c0566589b627e261dc00927ca30eab30c2f50c3a14f2634d33d18d108ee2c0823a9dbf083476f4be185fe0c045f0564d843630eab0ac6e52cc9050e01d80c1014a050ab09c3fd24a153163118e470945492e303942087cb0fcc1f24ed987a6492a1f2c3e51db14de6a6285ad26f156fe8ed8454ab73584c86855679ffe51dc85a4059818201623d4d2ab0f5252229edc06323c64f6aa09c6e3282554462c9824aa9bf1c1c5c7548b8bae56c2a26c4530da1505eaeb881329bd35fe1e88d7ea80f559c657835115cd058e0298162a6f316a465651bd840e0834509510d96ee0dc2867d309219e356a879c5d50b4e23ca867d30919e1318e5c68ce70b4e338a570c0c104fe4de4060827f2d952b56a888b62842b08546318ad5065a2b82631c339068a318a828d2492bae38fa6bfc5cd2ac92d3619b8b5695a3030413f94068b7b16f45688b4d1afd362e6c58b669def46f45ae4ea191fa05bc77b4e998d924804a0b4e95a89a500a116c5610459399672d83c71d4d187e263856b0c3e19d2730d48b0aed36ee12882571b7538962b483de91fb399473047ad80963aaa210c2e50f590206040842111f932ee8848f650872443262dcc5b1c492d7e83d90511ff6433c14d90ca96a7395c72d829b1cdd107e040841e952b15442e344ef8d9232ec368442189de108210acb5f152a0cbc5a940c181da030409982152c29188690392890dc61884b26839497472e8c74a90f10a8e43ba74ac5410a8643ca14ece9507e20fcc74c8ee91dd60a747524e959d420fdc74a8ed6a893415ca2455518d26209a906cc5b152238961a08b5a98b70cfc1a58adc95772aec282955095772aec60f40c385f6316a060c0ed1c4a07c406080c322764832712ce2526b305ec09c94669fb3549c4094e2582f652040bd8139042a56fc712847302f64be429495b89c4b09ec0bd813926b20854adf8fd923623894139867d0da20caca7b955d1b8257ac5b95449a89259829acc17b027209cc10a91b11c4a3f649a6935906461a5c10a917d2b7e561a9acd4930a5a4d821f3d35907ce2bd419d8ad2a6b34d645ba5669a1461ab483e5059882611527ecd52d236256fc10a827b04e64164a3283710d8e3f6425a81cf120e45969ae85511aed416613d836706fa0dc413991b12b7e085413f817b026e04a497c9481228e14a42968e2522ca0ac4483857120b211ccadc505988aa53b482c4b4d969a0cd45475415a82a4e8ab27c01d0959555e13796e32aad4abe9578b70ac9309cc2b8564381ce07dab17c6eb0dc25a6a568cad11afd5856857817cac1b428c7d181a71e6558261da83b702f604e411355bf82f655d609c94b4aacf59a41a38345162955462838ac6849b4e948ed824d0d3213c2aa0c5c9281e469aa90c5d70af5416623f8df708d140de1b883670d2657da767c56709ed375eab38ae68d4356fc6eb45f18be21a82314c20d0c5118e636883670d261b222e5c5cb0c722c52571cae32aa1337e1018cde9d433b3c8594e959daa3a8475e829d1d293b3e8789059206e0a748774e619daa3b3c2188e60a8df009424e967c88eb45bc23a5449ad2a590a585c4d9161532a627e8cf6983b30742828ca88c53082c31452db868e4b6a9fac5512a8124d6057803b12694f960dc8142a79b2cbc59993cd167931d61a6833318e94ea60478b14a66b136461650c5a66a431467349b58a12141c4da496192c214144b353658ff212ba94ec6e32539044e8cd81129bf30f146fc4ca9983a13ec654417982f2306427d8c32a18b) (q (ReplayFast.packedGroup 6 0x70e03d96dc828322547fc4075a90219f4351807103865b0c3519481095a05040e182db05aa394c9718075007601dca98831f294602bc47186d1053a121c49a8271043626ac1fd8e1309920bd4b26429d88d60f9c14e955d19a10f9e14e955d18de21849f58af2853b0a741f3493582820b540e182db2902121c1f196c30da200ec03b9531063e021c49a8b5f15362f745c98cfb1532270a54dc6d1153614245578b1112ca2a6605d8a98953714244ab49358da2172c5c0897512ae4d2c5c9441788ce2d7a0e1c13f028105760ae82f282c71a04b2c414182824be42958d072a6206f40e181b71c0601e429694b52902238c01d81631b0600ac0fb84ad0c8a45d40af84a3292658fa0b1d21f001105069eb803b028235bc97180af2946471403a807b290252d497c852d02ca10942948163097245fca58841709de1b4490086e106ce4a240cc44178cfa0dc4a24955d08ce42c4762803309b9058ea5a9587239e2094a3c86ed00e2105c2434141a902050449a867d014252d401d8a9b20ce173408081632da52a6e05081bd038606dca5a88e3007607dc97b8645242e0fec0388486926b050405081bd007646120a0c133290200ec056807b11c624d49eb81c30cfa52d4a4084ad0da24be42968a9d02c213240a0821915362df463a88a707f632d254dc52f15360d345a64a9b95362e4a54ec6d12952448c10c95870a5e0d34a2b8a9b86663202288c5110a0a57ca4e2c3f30a92176a479d12326424b82471d42704fe01c4351c44f0d4652d2190c3210835147ea28908120f61aa483f451b87ee147c28d857685170a2ca0146898d120a5494848d38072048c8d48fc090c3334466685a716e5215e08f921d27751f163e2932e8c4b189442b8c09167a0cb45fc48578d3e357419d834717d505060c88141063d198e11f8282883f08a4331410382064f9220ec857083a107a42bc53504fe11e4a07855126c2088c43080b30962215ca3c92692542356242bc53528d2215c0f484d307f2477a20fcd3b04fe11e404d80ed01821b5c0ef81eb2d5e2d246819269083e51a4ac89562883f12c4060946a883b11e42c48473083e517c90c841d09423c2a430c27f0b123d423d6c7ad1fc91b5e42b849d1a761f74076827f08f2154404d95410b8e510c388858925e24924ac383b707f209fc04d9587296a561407780e703ee446cb6086d70d4247f415e4857893a34ec29a80ed04fe11cc8f384790aa2517ca218857076e42f4a37914709a60214b034857895a0fec26488568daf52d425382e0893b09fc23c80ed01ce1544a2185c70b12021436b946524ea12c41db94b5093a35fc56b46d784fe11e42a885c70b1249242398273013609ec48883290b320304ac383b7044e0d941ad94cf22461a8454e88f30dad215e07796428fbb159c41342159536595c10a4605a9fa5552132c58904c918062eb85a711c516c629e90ff0485120e37986eb0dc6005c00d89c4889350c403e4447804a006411f8e0a884f06944ab432f89764d7a14bc1a9023d09962a784470b8d07fe2268607007e31f422494332b5a4dc207ac3f30fe5025e3348df280b3070c02c948480d33aa403494b520ba025c79393d720e607fc219906c812f41c47548069296a41747f18895086a41b2034c0971e4e01a483980f520aa095c83686d10d5e06acac28a9e81eb076c83690711d523f8c025904f02da025c79381a7006a0adc1fb8d6081b351fc4ab409781da025c132829705c20d7c1418f95209e0cbc754803102da3f8c02582632dc641c407a943b09061e2c1f180d8865f3aa47f1949b01ea41c214bc13f04c903d621280f484cb3aa4057842520e23f8c07ac44f112a417204bc0970163113c0384097812e3e5415b80af0342413c7548fe300e200c40b6804b05320f8c6b04097807a01a483982db20aa025c05680af293601ecb58961b20da234c832842d10c1025e09f827d00d241cc16d905523ea40741298957007a01dc18f806920e60b6c82a8253084a025ca26906d0d5e2d641978b66812f01a4839905504a616042f7905d0a9241c42d888570fce36cc7544069812e0b840348f27016203d482e84530d4503d675480691e4e02c401e962720ca03d40ffcfe3112a41c207ac42720d902c603480ed1e4d025e75480691e4e025c82e8453016217241b296c6816301a4793809720ba31f41f1845303b6413c0b68031056e09fc05781a11ac2012c7f1409783b6413c0b680691e4e41b401e82b701624e6413f9627012d02c60ed904f02da01a4793906d007a0adc1b280b1012f419404b83f520e1025e21380310fba0eaa034c2b700d2407404b825120aa076c07a905d20da3aa4827816d034e10d408f87670fca36cc83840f59d52413c0b680451fc603d43a0876720da04ae0d3811e81eb012c0b6803504c9025e0438551209e181c11180971d5241c47f1802f009607fc82e80f503b605b4095828304c650ec3c5874304cb01941f1962482570d7c30040f58aa2181c04b822300d24154170906d2ada06ac4ab812b1c160a0c7ad80f483ff2254212916323c903d67f190711d52181c2e48425112a528204bc60700d240748278dd304f609cc7548fe3012e0b8407a813f12ad03d682a81ab20d9025e025802f0182034c035821f0652076c0b6942b114227d44f489e10e761cfc132871b0e96) (ReplayFast.packedGroup 6 0xaec9dd4d779dca0fdc8884d61890a0ecc2434d5d834e3b92683c04b1a0e0fdc31e4d5980960fdcb0f8d07a3c637ba50ec0f700d110c62188a1c911b376c3f4876b1119340e1cd80732329223607b888c943b095c2bf806d233a4c3450e4cd784a60c34039823a990b0fd498e4c7d81ee4fba63ad0cb22261aac88841a998ea06a40d38f3c98eb46648654c0ba17a134cb0c86eb2cf1215642a863280ab015456b4beb8aa22d662c486070886171a5a6c3ef009a4f6a570c72f1f592a663f385a91b65295e025803307ea46b42d4947a946f51548674a01879e0fea47ac22f28ad1e9e4f58a0114ae29844e887a7146d1fb6a9b8a98899709444ab44938ae2356cace953709961bf2248d5990cce2db21ffc09f036e419c0744101a38a51ac08088f48787175c13442cba5a60b2a1e0c55f07d615da002c00508720c1c29290f8800b109414c87ed07861664735800509563bfc01883c0800b3d9421282991cd63da41f18f71000a05cc79940058c1a12ec02683ff00ca001424a88110606211478843ff8e76203c27d84908787166425384a51dfe3da47b886a90a8e39ac018816f0786129c77f84a51ee20ffc1628f3287ff12942538eff1cd605bc33e817b04322a1c16795c887873dc477f8f23293e18ba1e0c4a51ed232ec07c84bb1cd605bc27d85070926511c08e4307860e10c4214842d21d23da42ab8ee3078257bc9e2911328c60adc16785472a5a19f47e5906b006205bc31785ad13ed0f06183842d085243a4212829907f243e4771859925d20f0c7e583c12212129488986d10d560ffa317c0f70c1e4daa1ffcee31f9605bc33e817b150d0f06026842505320f8c07c84bb07821cec31e43c3885a10a487484251dc60a641fc90f9009a0f8c25584a7222644242a386ab0c1a12ec1e1886b0c5d0f0e3f5880f07860ffc2484ac581da01d254fc2db23890c1e1838f5d08724402183c30721c210cc8804a9d8c061222183c425153a3f1488084ab220e1aa425390fd074e0a6403a830707f23b7487a84bb153e05cc84c4a9f8182109401f85990a0e2b845a48a9e953b10942cc8115153a440414c83f91dba05bc56291070d522d240bd8511150e064c7674b49ac3652d2570c511083229ea562c16f21ea440408a84a52bde398c87e94e723e212ec26784fb14e92a7e13f80c113b616a44ab4a9d81da50ba54dc42515c2030413f937a8ef71b1c3bd40f5806603d241cc0cf2665188610b86208f27006ca37449f8a66127a32dc0c1190916764718cd689cf544456241a3834607fe07681fe89971bcc265439d86ae1e4a121c5e5048501fe13f807e851f378c4149187234a13ec70e882f10b61c1c9dc8fdd286e0a3c2ce85d70bf615042b2821d0ac21e448a480bb0cd6500c1bc8831107a196c4029307229a2084273839d107102a601d80a9037a238c6e24777841a557c0608776821707cc08546458076191254cc37b2dd92a4e23c96d0893f14b424f4a55a15a59724d5c54d2d4d24d613f807f00b6482c2e2486183264afc205846d0dd61b8437686f11cc6388424c87f7198211a4430820f09b22972430d2a90e5a02840e384a90cee33323fbc1e32552485a3c3c3d922dd163e0eb8f44833f067c22a429f811e497203fc551102601fc1399527249e5b5c8f0858f01821134a3584b680ff162c03f829f04e6493ca79945327410a7e1399164834b547414f8f31034a3e823bdd3d1254e187413695268b1f163c2a6881327a24a9c2c596a71b1209cc7ec824b05ae0094158458f8a9a163c74b8d768e9f08c419c92e68c031c0430047338b8202cc72347318c9a19f20edc54d0b8905368e194fd0b2d027639881db1f7e02747e985491d023e140a68fd08e63076c7df80331d011cbe01e86a381da070a04ec1db013a068c781409d9fa202740ed8fbf1d0236cc6cb8f84813b15440ed8fbf013a109421585c70b123f22270c45109110c268b4841483b7076c740422b89c210b439941db9fa208ac78186a31fa63e9c2a7802f013a011413282271f920adc7c2806d0e5e0fdc0b987f30e761d0439f86a50f7a1d2ca01943b06120b94131838303b60a0c7db80d304a20d147c58099084a510a397cfa702f619f40b989f68d473e9c7e8822b1e0615040178f850a070fdc8a591e30fe509e60b98892845708ac01f8557044e3e9c076844f2a5a07fc33e8fd302e647b488c422b813a3e9c0bd867d02e62a0a04ec0711d0209e4781802f04563e2c3038fd30bde09d42b88fc9296a3f447c28fa70a82027412b8fb703b60a4e17294030d4a210cb10427984563e2c13f92ac845708ac7818e81005e181c7e98fd10a823e140a6c3f71f4e05343a287f28457181c7e98fd10a823a0413f85ef007e113c0e18fc9296a54b414c8f851f4e0adc1f1867d0e3e21340b991190f8227dc184842d04a648920d1c03d21e25b1c228855104f201c4a898f5b152505361158f84813b3e142b0857f00da10c40a6933f0f161e1c3a7915510a6027420386a30b6905361fb8f850fee3f34218806d07ee3e1402585611b02068c0a6822b909a452a0a6c43100da101c272857f28463c841cd821d0e621d4400a822b013a053405f85030ef6400c149872e8fef15848ad87f68d47140c7e644c98a0a5a4a1f3cc0b0602295218fc1eb03c6071a14ec1cd12ad0146b7180512aad)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x13826e9c19106aa0722480c9012a5e38126e7c13323e1372e104939e87cb372c1f883e49b97372c1f683eb1da5372e76690d89b8b07f48c54dbfab6624126ddc48b2b1536de107917c9b5b08bc12c4da98b4e49026d1c1a512ad368632a94b498fb42ac7d2904d1d7231f485445199cae39bc72a8e6b1cb6146472e4d979e3a3bcc7998c7d1e6d362e9ea8d87a31e55f26c0c3f71edd35f67f58f071eee3fa471d8fec9abb39fc6ae8e6c9af317a41374d75a2a20a0a6b2c11b0519018e0318d808e67018c39943ff80c60ffa249c0630925112603184488c0b018c302405980c6016203ec06300f930ee0318c3a98d3018c6344d5f80c647ba51bc063146d356e0318e248e3b018c38e4d5780c63c626aac0632171191603186449a9b018c8b54d4380c65b5269dc0632d5d2a4e0318a929a6f018ca844d3380c658ba2c6c0630b1917b603185ec9a53018ca8b4d2580c65a92691c06326f934860318e469a33018c9f041bb80c606ea68ac06329d9344e031945c9a1f018c8d740e980c603a2686c0631b411e3e031878e8dcf018c373400380c6000a2b4c0630ad134260318d749a0b018c6af458580c61612681c0631ab534060318d568c47018c3114c6f80c6348a62ac0631a311cb6031872c988b018c861400980c6002237ec0630df907de03181f697ef061c5fb44eda6861264276487180c6401c43896f297c31424100933b230606ca5a7cb7315e631bc66689af1a962f1259fc2b900d12b869d38f06944b28945b84adb969e023c5694a599c0656fa512c08f15e1283e56d89571aaa362a4d5c16d05190326064812c924309c4501490384e22e5a471c6430ca614f2469ca1705f628a2436cbe119fd208e33393428dd3006c15496848807563c65a437d81ee0ae446941c3807e070a1bdc6a919cd0a3673b828d1f6a3ecc2a0837b1f520df414c8f9707f205ec0b98fab11264d7c01784bb1dea3ebc39784a51f5a3ec433e842d27ed0dfe354840286fb0dec7d4844f1dea39dc7d9802f051a3ed47cb85410a063de21bdce7706fa3ecc1468fb506fe3bd421b837a86ff0a347da837f1f66365c7bc437f90462b821bec3f51f650a3673b828d03463bd2146cfb3051a3ea42a8808716b231141bdc8951ef10a360178fb3296a01147cb8607089a58942e483f90caa05cc7d593e70139076e4d581da85170c045ad41f3a41a2cc45fd8345157107b6237934683cb158414540ab80c600fc22780aa80c7018c0228557044e0dfc43686e9051a07940f9817d06fa07b41bd89032b0a37644af84db124121b614680630de3155c3d0437f851a018c2ab87a106fa07940f6837b06fe240c374c28d00c6011437886e92c4a567a1bfc28d03ca07cc0be837f28120dec9ea954506fa56144368adb0caa34ea436cdfd07ee345237bc06d0afe465236bc3f71a0d153e307854e8b07183c8ca454f8b06340a24ed39115e5105e1f684bb14b104ae0b6812a87033154538428d9b461bdc03183f903e6134cb508dfb00c6105cb50886d0652368c37b83f903e6134c1be838106f60a3431489b9224655e404992e50eaa45043ce87d704b208c49ad8c66851b018c684849d082e155c0228227059e36e4a3196a110da368c37b83f903e6134c13f80ed2246533c14685a91c9237ac6be85191ca112760318045082e36e40f6844d0c0e492c24e85c8882f018c0f684170a9e113430385c92496011411384f58caa1b5a20bc0630766018c37b86e90cfe155c02283e306fa07940f6837b044e21b420b948103924f7c32a8adb1bf1105e0318557008a089c37886e90d96105c1708d870961105e03186f106fa07b41bd82d5094e04fc27a8adb082d21b66d186f700c60fe40f984d329510a3669983c71b9d018e1468d21051a018c1bf837b00e2344ca1080c1144a34144368be727b257bc848486d9a120b741678d290a32343a146c063051a3424038942101a6238c6f894210182034c6848de710da28946bc942b141e1d146e587e91c2e3c347264a2586fe0dec16d948121222f9a507cd0905ca0dfc0b682b91a86283c16e8e4c91c701c4a10828d11c603b46a648e381a62cfa436c4351c81093e9c683f11bfd07165f380c126a5018e0e2828d27a201c4a1080d30182093c0318d151a1a09446d48d0080c70a340e280712842034c060824f27a20e5c684821d0066012c5128de71b5a37641fa944f04a208cc031886d1a6e1cec6df88e31aca1c6a512c28d038a4f44038942101a60304684804b049e37746fe8db704a221b46a688e31a120df41bf8dfd144a36da127d3d11a120df41bf837b049e2cfc6fe8db71bce4f5484894811c2e28966bc8dcb02da0b941868a24967f37c4684424f9a120df41bf837b1a2a344c68693d52122385c68782e5061a2cfa0e2c1e503da0dfc1bd8dd500e2508406980c1049e349468a8d1327aa36ec8488087290207142138d049b7734940768d009a4b034c6848561051a1514019804b07ea3982127c28d1a12093c4368dbb1a4a3714019804b07ea3a526ddc5451a120df41c08a571a0234549e182531a19093e2a28d09049e095c52b8d14849f0df41c08e011ba636ec1278e2c9bab39246fe81e503da0dfc1bd80711bce508406080ed1a9a095c9ea9091290207142138d789ba7342444a8d249b8b34246f68dce9b0307ac0c9878e9aff) (ReplayFast.packedGroup 6 0x274a01fc7251f3a00fc1fc8f9b1cea3e8c2278553094a3e7c27894451cc613ccb2a869903be07a41d280ab1f4a09fc2e1403f807e274e0ff8fa4807f3e8c1fc8f9b0abe39d41f1839b089e00fc2a0857f01da51b47c3821f074a59549e08f9f097251a42528f8d27fe02721d2cfa30a820fe47cd83a51ce91c9603d844f007e1c92486c6c10df9218e16e8d84902b3e8c6f78f768fd7084c6e943c18a8614942208f9b07d639d40268fa10d520f0440a88470fd6214c431942508ae16dc7c3487ba5920dc23eec5b9277d1bee38596ba8ce3562463345b9868e0cb4640459d85f6279218cc5b91bf90ace48880e280c70acc1b2821101c6192438695ff0ace53acb1194b528ca4f5c25a80632be90ace07181bb8c921f720accbff14920bf462040e9a96a01c2071c0e913a605641b295ed01c64a8489e80a12b0905664e980e902b24784ae6966a82b3274c074815906ba038c9508671143505667ad957f0c52599c074842513a6573410c93810716384c716870b226205643ec82751016533c98b96c482b33d6c4e995cd270203a423b828281d3274c7ad81590c5203a4194835d06ca1004abf9667012606ec13a93cf25ca45043eb935b2b9a384a0ddc15903763d6cb2041bb81d20ca47ad815906ca274c1ae840103760a0c90082f905ea07840f88d3b0a6e4a348a891db1c06494c43d41bb9eb60a0cae28e35036e0bd417986f303e209bc8ed92d715bd03a60ac89d31eb603a414186fb0376038e98780e30a6906ee95081ba81d3181c368930f01d20bd20ddc2f922a207840f891250b3a539a0acc2b3121a0c6415989d31eb610040dd832902b2274c7ad8f4104220bd417986e303d203b40e395e715bf384c990922483772b2c98792a082b30d7408892012542466c56f81bb02b259c256fc211038e385429694628633274c00b80a3027a44fc56590af06ca0bcc18c85370a5a2932159c27f13a638d404d807f18562b7c1b28aeb0036028c09e82b31f723d0425184b095d7274c71a8adf06ca264a56fc53525422b2e10892f72ce247e40e649d39eb62f9c4dfc3652b92068cac2462786ca3d6cae486552b0a04fc1709301096e12c4313855701da114ca4d92f2936b0d9430395c892c70614118934492c3023c5be445d92c22b7c4da89d312c62bf44df8acb05fe11743ec883109b62bac103870715fe136457c86670e624e8c28a83c509da1264266869492c32bfc38a8960937f26d44e9820712c62bf457f84d909b62be4575916f1b324b1cadd940d077a122c57d8af716020f1434285d5273655ec7c88828936b4bac57f496395fe1c4c4b0cd9d15f2136497589d290e31ba41a386db2b611ba62d392da8dcf381c1a691a3271518c63708393064514862a386a90ae62124423883f10a616bc2908d310c61050e4f7808f13a903ae1de878481cb050c07580e500111b265988c150b4e3042338c0a7014219c2361c2c90cf9188e25686232b0d1af6598828b851627aa338c6e90055198e058962a8c2f51241b8955c8bc317841f983f11dd1178687783f71da914ee18390d088ff0d64ac243ffa1ba1b22184cd970a310b660b88f54856b258c28484ff137d0aa64da8960837b466c68241118ca2044416986c71bd65004ab9831706ae0aa40de8dff0ce60ad20dec2a905a637acab983570ca218740de42b58de619c45d38071050609bc0659008855337ac16994010222187418c82b50ce20aa215ac2d31bd60444a0095c51bfe4a848e842a987f603bc07384730006489c0fb41118d8e1af4b1182d3022237aca0041118ca237ac15a8dff0d8e0b4c30e9573062e2e9c15486c30d7a19c408883191e864d840388d9b0612104423f42b58ca20ad46f582d30c3a436c87f853b2ae50ad608880c1270104461698d990c3a0444a7486c30d7a45bc2b486731bfe1b1c18c865122ba21c42f186e701de0a0a0f6d6e303d90abe3799288837b457470b41b781d218741b2835d0566006c6dc40e98ca203a43879039036e57249ee41b781d21c3c81c82d929ce4c3c17c40e9a61e4d9c07481cd04520b6409e8c2b2542198c8c940e981d2113c0748283014e02849878445036e09ac15781bd0452191470d42af81d20a0c22281b72c2a187415782410a7a195415a84870f0a0f4c9b242b5a94e4d92157d4e7261e1874ae482f9055d06de14196150c3a30ac16c93011af24e3a074d30f0c3a03a4615946d003600eca7395c905f20ac2074d30f0c3a0b64a7380e928da006c17c82b481d35854987861d1eb635d4b2340e38d8e178430386170d8e192472081bd036e00ec71e80e301d202941ff8d5f281e19d271ece410076181c2a68451090a50cc90b8e3c9c8303b430384510a9a510c36393010c2e1b046f092f29c6b1b1c71a85e09c7b3d6cb7382829c6b19549eb4e2d86660cfc6334e25acb6121270bd0db0505384e5288e0189b232826ffc6c30d7a1bf2329c6430ca6178a6b8c6931ae137f638694829bf7386460347a187f21e826fcc54d0d8216ec2b4853c9be7182437e4df188e217226f6c09312ad37ae16e94b49bcf110414c45ff8bfe544a452c5510c0e510a390c54b114a1c848b04ddd889a0a62270c60709c1376601b8d029bab15241d74d038a9238f23f6c2490fda340c298853702aa56ba309d3950c252a365468b39183616b461b44e181da)) (q (ReplayFast.packedGroup 6 0x8d41dd8cfd1b72006c915804b0a1a3c7407b877f287608cc38d87df0ded1dfe1fa80330a921e2c35287e70def210c1d685a90e3d153e1fa854928061cdc54c878a8a1b449c17181e48777022c0b583f5046a3c5c79a8ddb0fbe0eec78e850d24550eee160888c846b57ac15b82dd059e33f44468f1c82d73ccc045d5eb046a33f46f582dd1b72520478d801b005a00fc91596cf2bb6022c81382552151022e1cb804b07ea0eec352940305c6449c045825502d603dc82643bb8e76153a045c3f5009608741cb90292032295c68180f70116491211ad5eb0c5608d478d94b50aae011403982b7059e0b6c91583bb007e0f8c63e82551d22341c8134235846a1dfc75c90a90dee5b2458182e310ee48aa37bc77f074e531c8548ddb0fc2456437b477f84aa3a4481384371b661f848ac83f50def37bc915458396060b8ca01922a846b152c01b8397046a10dc12a8e912032088430790271b661f7c9158561190a167c3c04235a09a183c814821f1d72152c01b83a7072e42a4a63922b28ee012c2b082350efe1e043a2854f8fbe587c04983ac8a1b1a942b094030a1a0b8c0e78f2e80e757aca5a8deb08820b3c16d922b19fa00fc10e854f1e6a39747998f2d1e2e3c74adb854700620e6c03980f70b05153e10e80350a9e09548138e912032408c07b860f07361bda2a7c21d1d7242a4814904d2136150c07b854e95f73cd43548f3095f309cc58e4af7ad3a4aea575cb7511622d6a34ac695229d2b7e3438287066e0c4a50ec0b50e39286e0c2932c853b04540d3829c917b10e422e4743ab0a52d238bd4fd117918c60bf86a505ca36c4006822c881f1bcc30f8468808705ec02180c100e9010e894804282fb01040bd40438e86085c1ca8717042e05f40a9827102f643b48bf91b10dca0304021911f07be14c403a8041160646143188489049249c2021d23502f603041f28043090e12248c2840f08d11d0ea9687428f73334457992d119991d0e95c80c104e21c5c5a790e50e861ee244ccb8502724eb23dfc5d7017644dc95882668f73085c1ca86e50dc21c5c06081e903e20c942b888988e8745fc10b83950dc21b8c94490e503d2054419194bb1a291bde01785410ded001e0b982e5060a1ee43df817f0e86001c3f948779aa221da4e9c2cf1c1d25862e086c10d8e110c4b086410bc611a40f1839492c3110cb2d490d8d762432498c1cd2406117243fc0911bd9214670a8447232520de1a288e6902b1174b0e8956900741d4128902089271c441ab84928f57069c01f47398c0e08520dcc1b9037e07da36fc44107f518f60ab92ee8c4f1c3471545c789ae29ea27acb77039910765418ccd00ba2702126c1711d3904ee09d81c68107020c126943c8497098c12542659a661b046378df881c711cc23c85c904ca107413980e2883b4e8c6bd93f527a5038e10a84790b9203b42a885c70b1209eca0780c109ea14e407185690c4e5ae400b815d13260b5c167841c8c4f030413d853901c657142b4ca2127aa30d4a9081d289eb085423984790b92154413284f5018209ec2e3858900fe15a40e6911d2b6a448c1e8812c8ad303045be859908ba3b7c6718c97068a4a4c5e495b089eb519493a426587f608562a8859904ca56b41fc844d245a5b5c2e48587296a01146bd952d0caa4b0c313955f0ad2034c23980ed09ea077c0f481eb04e65594a3c8e2f0c7a107417084a70d42085415e463daabe19546bd859928ca1b1416784b122421e3c25c86a10b86288440181d28b8700fc8478eb521463cc401a89308ad352d49168587089a172496183f904ca38922b1c56907f5154ea03968a885f00d40188e5e880f2e9c17a43f1832220ca1f4c03107830b940b680f702421d84352817f1a924cfa1d2c1eb20590bb65438a0b2486290214bc36f297a1a7498c9298809b3aec853803f0062013414c8ddd0de2110479b909d034e01b41cd8297296a3fcc15b82cf043a012c50e8d44852f00fc8538f37034e1b4428f81cd02f607fe0b789de80ef03b403b404d807e05bc1fc9095009a429c1f180310c7a1d043b394b5056e048414b80f721020b3c034403f9f4639d401f8ef303fe3e647d08f77044f10d444a41ff807e3bcc7d08557008a07fc303844d16b239d47d18f9d0b92089c6e886271eee10bc32a845d013a25846ac41ff808a155c01f8ef31f42358c7d284391f46150473a81ff04aa095c1138f970ac60b3c7bb86a91f1a08742b0804b0c1e0e947ce839b00da15fc3be88370f020bb48aa9149109e3c842038e370b5e522427185d70be61eac36f43a5807e3bcc7d281ff04ae01142ab82270ac60f047d141ff807e3bcc7d28fa3074a37ac04e81ff07823e720ffcfa51f4600fc7798e75074a37ac04e8fa10afe07fc43f83f910a23e6c8ac95a4874b00fc05541ff82f619f4acc40ab834a0a7201fcfa1007e3e641d281a31f4a10cc1f1872f1f3a3e8c2bf80ab2d9a37547bd87e122b220540ff809c874b13841d240ab8d521abc055809c874b3e8c7d0803f1f323e94219854907e20ea43f18853096e07fc39795ef1f3a1ce47cb41ff9f4a00fc7cc8fa1086615241d480ed0fbe1a9401e95ef23b23e5c7bb82531cea50ec7c3826307d102aeaf78f96807f1bc43928f9d1f463e841fc8e7502f63e6c01f867d01564f0425c81ff1f4a10b41c540ab874a) (q (ReplayFast.packedGroup 6 0x212c4248769107e047c9dd824c899f03a4058807104fe00f405686030aae1e8493182752a5a182403d946d0d86198c1cf80750dee133c377c7fd28b1133e056926300f61bbca198d0105c21294a73964b099e23ca37bcba72b8a22ac6aa88f28d6728849ea86712afa52ac1c04695866a286a318c2bb0c610a76043829c81c709fc071466582be5baa2c9c6650cfd16360f0859281031634040402580320092313c6490c4d06de71a81b68c8f11ac6f8463785b60b7404e462d8bda14f2085c1e1021517de6b4903689df520427745f18b761cca2eec25519d10f6e12983da8b6f17cc2f8459383e2357a2c1c1a118b515f6398909e88ff1ee44d744198a1211721ffd6391311025604a881486f721fc74d8974812b21fc04a896a8663318c5be4327ad2256c218acd3f2676075c96f882a859b023c928825fa47a11ea0e1c69125850316282956881471c0c871409f859a29b42be8a47013e11749ba8d3c813f0b34536857d148e106404f857d244a291a04fc09f045e15f45238373038629a41668a6d0e02144405184570baa16dc93f8e6324d21a0c24c8a3914ca0cc49ad87d90fa2202c3e1883b062a13040eb845e81470b3453681c314d20dec2be8a47059a29b420c81c314c6028c4a482cd14da144404f857d148e29a438088ad115e4d6caf187d30fae1b6c2e985d11082216c35985f70c56150c5358567264a49fcb3a80c5010e476c23f8a170c5a4ff2062c57d148e4d6c3e9879d013e08bc12f89ec814715f452382cd14da0ffc9ad87d31082144476f81c314d21c04ad886db0d6618ac535932508e632c204fc57d1dbe291c0e18a69013e028c19380c52b62175c1398a02864f070c4a480a3013e15f45238a69059a29b4062935b11f64b1453196e3140503161668a6d0afa291c19483432b0a285a051c1c314d20b341bd8a6c813f070c53482cd14da0dec2be8edf148e070c534809f14c617541ff95b0813f021c2be8edf148e0b3453681c314d25b8c50188a312920844051809f018a27b41a3879b0e0a28e43e98cf11082419c9b48a6728ae0c9c1ac8a8e8afb24844f682cd14da070c534827b12924b4422e85a70bae1e8c9218923045e28e446385108a930d4410085090b4e36a436d941a87ff0b3420c8a6c878b199c8f343b58e1a57fa166c91114d50b2e1a5865c838709f40e182cd1ba221a41cb41c38a920b2c8918a47245e1f448c387d910161d6413f89490c0e11c4531847b010e09d450181c3290e4c1411783bd07fa0feca7a83b7076a302a165c71305964e8c70686492bf219941ff42cb948e48bc3ec8831078a29942be93750a2219f42ee8713148e48bc3ea87b50f66193432786c30c5627b416586eb23aa49fc2ca80e0859729b45238a17068640d451c83692a8e44940e68a29022a0b2a2bec7d91062291c385827f1292082428a43c58a92291c385827f12920824b14857d078a14522bec6672c521c4cafc8e0d0c8e436c37e43c58a22193424c84cd078915262018f47196110661a389ec878b144434a9374870f05bc01f437b8b4e27b20e1c94914064bfc531408b838652d413e854f16fa325c0458329068a561422e408b853252742ab86030afa153c2a4827d296a2df48919637038645bc9f9808b0b2608bc0228419192e3b7c1c387d30f3a096c43e8c3d078a04fc2fa837b0099070e2be827d0a9e0b3413f81c3008a0a64a4e8603296a02bc4da946d010e155c13e857d1dbe09d42a785492246325ca7a9637294e59e434d8b51070e1f643ac89b326522f322bed6090531153e6e894b48a931ce414c4025804a01e4705450d82f65664ad3849d01c255f43859327057d0fcea948a86849b05bc126424f8a8a093a1ddc75724610ea665595291505030e65580c304310e5e67f886d11a50bae2068488854327741808ae6846714a4298881e844f0c045b342218c1a12ec24a42158e1a4e5437e410da30e1f0c4b140e18116181c5f580fb044234cca40810d1ada218c07082dd0d8e14dc00d94d11b365714333963d072634a2086c221290200fc04586071a6603ec10a8beb210a0eec15081a51006089c80f821f00d61eb411980f901ee41e4822861b05ae0434163d5c50ff108ce1cb80350e461c9c38d874b0ece1f7c04c811d00ba3d3a113c3bb0752094411390268443022c30380fb042a08cc4018215011608cc1dd802f2056181c07d8beb210a1544163803f25f24d8415b82eb0752088430783f285430a8483d43f38a960e5c7e087df0fca20fc31b869f0b8a15f43c085612cd10b1e119821507760b1c1d443bb9d22094475542c7846640ac08a81a50a960eec80f82c71a4d0eee119808b0c0e03ec10a8beb210a094444a907c87533f541288fe485d73a74824904b044e3f6a11ad047211908ce04585510c0e03eca3184b6842b022c0b58f2b042a3cdc2a5855116b214e425b82330fca20fc9b08f1d046a0adca3342359e563cdc2a593ba84673caca0f83a8842b05ac795854d16b214e472e94811f7a0fcc570416b8c0e03ee10a8ddc811757ac04580fb1e5652d46f582b7059e0b6c18440fb811639740b5808b1e6a15241cb8f170b02087c01983f5046a5b24a408cfd245615840258a570a9e1dfc2c1943b1e3a08cc30782eb0f02465439d80fb19be019211ac16b07ea00cc0458f350a920e5c78b821f2bd6) (ReplayFast.packedGroup 6 0x1c7c421817f049a39bc011822c849b47642528e5b1a82399a116c39f1cbd013e1f18225044604840958541009e06ac39b80d902da0bfc04e828d0d5632ba06cc541090200c404e828d0d5603620d5cf151e123bbc355816d01b3154c4768a86809f0f8c11191d90262013c7848eef02da073406c41319e0a3bc40b68031090104ae7808f1302da00c4025806509021cec2a186a51ee608b48ec88e482430b7c9b08ebf0a82047c0118f0905363c7a011c6ab00462e4c65785b905fe22ac62e411f9e2a01a4027c2e50e6d008e355855302622a1a003c07b1cd63c440038743009e008a06cd52d14a9013e03d8f3d05be19f42a940238e863cf47358eff02da0932003c2b705b60b3c77f83e91e45001605880ad01d20adc13a807104fa01ec06c8279005e0014809800705b60b3c7e783c120dd001e809802f044601ec868800705321d0c090846d0882283c88a911124d2441445587770d5a06ac5878ae3159e2c1455884e509c60e1417382e90045001e80982b707c605cc3f9952d0e8229543b381a1027e047c7e74005856e088c03d800723b2048425284770116001465d83c70872013c8064121a90236e403d827f05321d0c327842502f6362cae2838a800f01ec13c802f056e17bc15482bd059e0c742a381211f023e4c3078007053210942208fcb1f8a1aa42bf830e800f0f8c0034121859e0adc2f7812102560f1c23b808a825705b401784770a8e0adc045952d279218bc2d689e882430a6409087610eca1da40bf885310e604ac3078dcd11060b94806412b884a151c220906b20c61aa46c8412182da00bc090812b01ee41aa18ed01500d20f0404e42bd80f60c7415e90d2863b0adc2f78547063a0a341bf95b90ae20c1c860857f21961aa42d7885902550dfe146829d21950c7612b837f063a255c0d58fca86ff01ec3a142a9844a518c33e82a9219631d412b8b9285534d8403d827f0872022c23b87431ca6571c6c54279844a088c7748e8b04f23bac154946326c23b1c7528ee30d56095c0d582e5169624b44ab42a99cfa00d415482cf11223a92154ce7d1d8e073418e42799b7252047638e7d0bea0c7206cc07101d202b405880d904f252041118db900f609fc1548477011617d4901887f080e255c2d68966855352041118db900f61d0c327952d2406127213cc2b7044a17bc13c82a91dda15041bf806905ca15842b98843109a05fc3e083051a2e3b84253817101390dfe776807b059e4d8476582bd857a0272154c223044a0adc13c856100f609fc2f785430ae6210c31882a91ba211dc045837b1cca04fc16781cc8553150c2b98849107e0adc14c84250c660aa47538ee5059e1ab476442a98a8615cc42388530a4216cc75182cf1d8909e62f78e8d1d1e150413c8299084a11047448e870d5215fc42a85ae84f311dc04584391d11036605880ad01d20adc038827d0bde0aa413c80d905ba0b3c31b901700d2150407b816d005e04843b191592c41036603d827f1ba20dfc0b98225099e0b7c80b900104ae404435781ab01b227e2267c28d073f07342a9437f822a05b41bf42bd8e860c7213cc2a9016203a4038807b04fe09e408a816d057a0b3c6e8837f8e8605ec8e542bd856e05b42a182bd06fe1aa40d388571fc10dfe9f88fde857b05b4017862f0c663f7c4398769025509e62a180b1055200bc07482b700e217bc15e82db059e3e0c7ba860f04f20a642128d7f123a3dfc437851d06fd09e61fc82791ef90af631580ad01d201c413e82bd0cfa0e7c7ff813f0aa50e7e03d827f073e2e4c4e1808f084f1d0c58a439f8d561aa47fd42bd815a03a47c1828d04ae1aac6e88b92855300bc05882a90a86140a154c0b101d20adc15482dd059e18dc03482e505790aa603880e9044a02c401782a900f60e7c3a1840784fe37440bd948d23950e7e05881ff805e07fa18ec257084d0af60b694030f121ef418242a9856e0b7c9b0806905ca500c3c487b11a2e23140ffc5410a0502c605680e900e209f4058822300f609fc0ff8db923b2193c25294810bea0694a968957063a022c14c887f07f2257415482bc863b0ecc24e41ff856e0894111807b0bde0c74017839f1fda3fbc7f88ff30d52150c203803f034e225c0ff8fda880f04fca31867d0aa63f921cfc225073e013409f94630cfa154c840439f8bde088c11282b700f60c74017839f214642a43548547080e00fcb068897209607fe167952d039a07fa203c13f28c619f42a9907c873f088c112831d073e04fca31867d0a3e356458a808f17250e7e36b803e863b3ae475a8eb71d763a0c21c85610a4102c605680e9044a088c13a807104fa01ec2f78f331e0e1584058831d1e6e3ccc79a8f311f8e148218ece5d1b7252042fa8f291ebe09360bd8a5481630adc2b880b11b7252042fa95eb1b4502c66f38f371e663cd42a083e30e3e212441f8afb0c6502b6074827500e209f403d80ad0e1e089413f8655282a567c1d989b509de572474c831d08da0f6428640ad8e1e089414c865507f23a6203dc1a304fe00f405880ad00f651b407486c30cc60e7c03a80870c06182403885570f4254b413a9263049a101c37786b3174e539c17c440786b20b3c20386b2849b02c4038829907c603a4045827f007a02b403d866303420adc03a85ef007e133caf782cf009a31f42a383070a2e)))) (q (q (ReplayFast.packedGroup 6 0x43ec772841722150c26255948d094a285427893891aed0266a7e91c305661c346bd960329c2315450a80990b710b664ff8a53248628d204cd0431aba0fbc0d394d280bf0bb42278441089a109418484ab01a63ae484d8f35214a00fc036802f034e02643a687490ece1cf416c932b00bd0c26176844d1d72113c79a90ab01a642a46ac8ff085db034c14c80e307f20dac18482ed21523ae484990ab0a860cbc5a690a1006218ba176c29901c60dac184867d08e6030413f827b01da039c07782730ad256441c081d305da28842ea87070bf2219442e880b230e19949829489008a466c1fe822f010a31122b4c0c104fe448ca678e132af252a4106948b06520cfc1a382190d5a0acc285856929ca47f2184c6b30612163e13f827886130a641fc858f06d6038c368827301da09ecac884b90d66034c2ab94b51692518c15b82cf05da00fc2e18309034e22f22c7c6b3018209fc2c746b386d619f2356d397150d163e2c79122889703044f7436b9b4237ac356827b09560a641fc80e306d65124327855286d7112c1e2836a8d5b03b46f584ab03991aae32784f487df44441f790fa8d3b03b41c2469b860e535218dc0e10636476a2ecc4550bb248ca33bc133056519be255867c860b0b9415d8de91bbe0c12331c4f9244a13f452d84d9197d194e99a8a228c7b01ac61c82388c6f09fc0548b13068a32b2317c4a7007d165625784550932165491946098c121c621b5c0c11536027a195c36b0656229a301c0c117ce0cd417a4385870a3bea300c67d172517c632a81890da10996329826512c117be0608af3135e322c66683ff16e508563868214881b103423445d98b2a23722e3c46d095d16e62dc8ab713920bfc55945b98b66273c17d89ca8b670c0417e8ac88b5f0a8410c458fa99e16a4a5440538372014c09645738b4a14146e14539839a027c498845d02e6069229ac691263114860d0836e8a33294c4f48549139d058e19491dd02c50c8e34d832283cf079c748450d83721b420f2c1e50ac9140e1fe8cc2842b53ac33d8567042a4802280c3150bb1116e2829144863f1c0c28289fa819b116c1de86de81930334064831e89f334d467085c6815f172471a80ae89df0d3c6b2422d845a19242b3941529d6085424444e591b6071a271ccc906d9137e5ab93eb1725134e40b836e899f46c468a448d842e437a240c489153a37ca236c1cf20765714b44441187da137c422440781520c562848314800b181c00243ff8e120824047929f068a0afc3ec81d70eea06b408a817a87d31c54aff43c789f218f21e2d0331b550f060708b6c876b4fd41ef439f803e3474028438b82fa264a1c2cbeb0a710cd6060833527010dfe060837e866b030433983350caa0dfe13d8be6866b480433786730182018c37986e304f609cc2f882ec863b030413f959485db030413f856927e50af61ab9550815302a45c1815709b227d20abd2eb171d02c634e931881530bb44fa80a92aea0bb40bd89f481530bb44fa8db712ae0cd417689f5063a02a45c4818701620af48da848b070a12dc08a81570b821b44194959b0eda460441087d329f64d6c5aa835716c5055e17689f502ae0af4269831d018225cc1bf85310b76435436886ff0e220ca42468b62870b0c743248b8e86ff4dfc76c8486857b199c5c740b192ae0c740548b89030e0cd417689f5018225cc0ab8b7b0162122424292dd2c760f2437186eb29be564c82f8f45091620a419488210a6a1b3ca7d86510caa5004a21920b16a902a64ab82ed13ea03044b981570c7a4aec24c932303d6066c3379445095a12bc05496f3227610441e882bd1e962dc219ac2ed13ea0c746db89570a0e13fc5bd8b8925763864a58866f2de50c7617689f517220c7428484fd12ae2bdc5c4431d866a0c745b18ad524490cd61768db713e90bb65c78d9d0cce4e8c5c882ed0dc21c548a78b63171213f443e83011ba22ce2176c95705da2e4418e8b63066a2d1c17f88b0866b0bb45c88957063a2d8c8e687d90f9e05845c788231b3236ec5c443318cce193c38a8676863b2e3c18cc667061f1c5433f42ed85da2ce45c7864b07690bb64ab82ed06520cd45aa8693104e2e3a176c11b05da2e2431a960329bd0bb61e28b8e85d3199c8e0914e85cf199ca8f42bd90fe023c5bd4095902a02541ff42a987220a0a14dca7714f6169c4f842938aa234da13eca832c1e27da13ccb8d066109d64a889551276250c300893c849b2a0c17689f6845b192418c41ab87fa0e9c21d417f8aca498413341318e06163c9a4412b85a64642090d32f2266140208fc25104ae1e8a074c9c90a12288a056c807015903662428487089e0fea058c4852b761222056ce6925aa3b9203dc22f2dc5013e895826e8047083410589a6800f118422a400580f617bc13e807101d2088c05680b1000a001c01182db05ba0b3c02783e316a604ac2a0811f02620a6c9f88eee809f14646e8952d1f7a0fdc52f402380f61d0c0118e5f1ba2154a011c0070bde01ec1118023024215043a1804f23b254b47de8a551e120a4c78f404f8bde01ec1118007009e008c0908dd10e8606ac1fb895f13560362090ce6d1b0204aa011c22500f617bc16f867d004639b46c0812080470b7c01183f70241008e72f80231cdd013e15b822300f617bc1f18dd1009e39b472b8e5f0a82) (ReplayFast.packedGroup 6 0x89a1bfc07304f603040f3867d2ccd0dae26d95a2865703b477d4327847e31a2144c27b00e6199c9a184990b1a4e941b440e380660eba03fc0ed04f601cc02f855125f201fc93a910c80ff01cc2a892f900be12dc07180730aa24be403f805f04fe0a242e3836a851350142e387ae81c701cc4c980170aa24be4077827301ce09ec071805f018209fc193962d159624d42de836b0512575c23783dd06560f143d3436b81da09ec03f80e300e603040dd860301c25662193c0730aa24be402f84b6848f476c07041e780be1a72039c32704f6079c039805f0182091cacc95a7063a12749c08709068a49ac32a87d910620dac26d905f296229fa1b5c247064e0c74060959904f6569c039849d068a49ac3ec883103ce19549c0955f00be467ca588cd8866b16a491f432780be079c07182250caa12dca3195c8848f35ec0f34163aac232ba04cc0c12abe09fc1a392250a0a117423c846f048e058c04c42478b4e0cd20f3c27b03ce01cc060955f048e0c24193847908de0cd61b5833512ae0d1c47b89d509b62bb21b5c34906d642b426d895e86d723dc53984db19790d264fc84db16e90c9e03981e7048e0c24060955f064e0d241b58b7f0a0e49042eb827316510dae0608345242a23dc473937509b625b42398cd4869301cc060955f03ce091c18483271ba22c52193c33512ae11741a38505064d0cd62848349064d0c2613f8dc70182557c0cd94d70a2a490441586db0bae210416c83090d6e2be2184c27315490b661398bbc8337030428c847905b2066c2a482ed89b6323216cc4db15b9091e039824704fe02a403982d915ca32b4644933b08f220ac64a879d1c110b6613f80a901820b6423c8ccf02c6297216cc27f01520b641a392250a12141422e42d984fe2c4c31b88e719c9079e039827f03ce02a412382d905da2c4c31b8ccf11ce11e467242ed84fe02a42d68099068e058c912847908310b6613f937908f23222123c24709b60262123c0c104fe136c54241e780e603040f3824709b61462123c1e700e6030426d8a55244a37449b741e780e6091c4ab82d912be079c9518b5a85b301cc4ab847905b216942848d3d16b90b6623c807312ae03045b38b7f0a0e239c43e8329141e22aca2d424784fe169c0f384791ba2318a0f3cdd119a1058e1a3922509b614245784099818209fc52a89db2546293a039c27302c601cc060809900c609fc2e48443084a01fc07681a100be034c0f3817309b639a4768903f1749079e139816301820264031827f00e617242a885c526da11bc071827b00be136c26c8c87197e0bfc16c87871899058e10880ed00e6030404c80630612166413d816305da091a039c0c10132018c0f3807300be09fc16c827c80e701cc076958480e7079c060809900be01cc19a847908de0f64aad82db2a010cd6060806300be163c16cc13f2a0102b6060847908de0f64b36407383ce03b413d80c10132018c02f80c102e6136c05682d900e611e46e893f285b303045a284791685079e04c81e7027e52320f3c1e7031e0b6413982ec85b3030404c806304f603b40b18211048e0d649b9424784f6030413f8681244a09cc16c8a4e83cf030404c806304f603b40b1821103ce0c2413982ed048e489482089ff046228d2184c35923b90bb607680c10132018c13f82ed150a13f453e813f1f710bb606082110132018c13d80ed02c6079c14d89ff14a6490c2828a350f6e027a14dc0c1041a522c47b8a0d140a1414237809e83cf0ca48ee868082c70844060827f015227a4139820d13c2058ca45409983ce084407680e10132374491c409983ce03b402f80c101c611e404c8385013d02660d0809902de04fc01f41e780fe068402f80d301da09cc2b894d903ce422c8548f35298e426c01b8545291e0eb20f3c27301da08440f382730ae203b403f805f06ca374422a858e83cf04fc51b40999d723ab40f38e5c80e7030413f94cd0b4e50b202fc27b00e60bb423c84250182416cacc805f05da113c22083b9217a4184252867c80bf01cc176847900be02640cdc4db16b5026606089e880bf01cc117805f05da0834385809904e611bc060838f0fa2461c225948913c10266139805f00e6136426d870b041a08bc176844d08f20e3c3ec87d11062461c04c8bc5177e50543338bc723864e6c2768bc0813311bc23c948916d501ce139805f00e60bb423c84ab089e0304a5a85f505ba193c0d2849c80e70bb4226844f00be01cc11784790182039c07780450aae52d42a793812b4e21f491787d30f3a026414d958508ce4c6c0cd84e6853708bc19494631a32096401f90af034e127204cd4b50aae2d24ae4849d0652518c3d5825880bf09cc13d809900be0bb422684790182153c1bf8a2106d60304aa2827f2702569c26d827d066a57241ad91e724b619c2126c0c104fe135c14d40998a9e0bb423c846f07b20304aad405f85da11bc23c80c100be0264126827b06120304237847904fe30d41c081d306d6175494b95a686d703049ea424d8132017c176846f08f2030413d824d027e0cbe5f3830987b2556a126c2ed089a017c22782730182018c04c827f291a443c126409980be0bb4227844d08de11e4060867d04f612ac04c86ab05da11e402f867d09560304237844d089e09ec04c948d2386110432784a5061213c41ec916f2712)) (q (ReplayFast.packedGroup 6 0x1cc02f80c108060c74acc82190b520cfc0778a31211603b473840ef8c8219442f193812ab619cc2308dff0a5d039654b8218815b026406080ad08de11e413d807f00e6505419740ad88f2026403f805f018203b413984550ae203841e096032b31029603f94150131018e072827b018202b4077809f13d2026403f807300be04940319519014a115418d95f481cb09ec06080ad01de027c4f4809900fe01cc02f80e508aa0404092c0e714a1040603980e50132030403191e1048d03be060827b015a27a413f8a4f01de273c1d6857a81df026403f805f0182018c19540ad80e602b404c807f282a0862073c5f72ba102b603f80e7015a0264386827b00fe01cc324863881cf026405680e704220404077805f024a192402f84ac824b19246fb870d0f1e058428684b6820301fc0568627013102b613d827f195603bc056820704f65374700847308f24b1c64d8c97194e17542d4892e81df02b413d80c101de44b4103827b00fe017c13f94dd08e611e46558c97193616a42ea908b248203b4a8140ef815a026403f862701de09ec03980c104fe0acc17e85b317ca310c1a5965281df0264324870d2bfe01fc06080ed01de03842248a8a815b09ec5b2809904f61364b018b608133089c0928099015a040413d80c1026a11bc239809f09b6320a09ac27b04fe04d403980c1031e3b7c5fe96bf08024de49ce8c9105d2324a0c7c27b00e6030413f8479031e2f9464484d72b8a327a0c7c47904f601fc02f80c10b4e063c5248a450baa09cc70389ff10ca02fc405845f077a3b6a0c7c27b00e6030420d84db0f0e285209ac27b01823264529847905d90406092822700e604041808135183e11e426d8c14826b02b4080834704f601cc09283012a52026411380c104fe489426d84d9026a0f9c364846f077104d6039847918320ba460b4101815a089c03980c104fe027c2378101144622fc50f8a19068e23da080c0c1044e027c23780ad024a09ec039827f05f60cfc0808be5146643cc515410181320304113809f014a11bc23c821100fe017c1ec955b0f0e19a495081010cc641640c9818c820301fc02f824d1db502b6092822700e603040808135013e278c17d80ad13c904d603981250202089ca6d8301015a2cca080c22704f601cc060813481330494113827b00e6030404c8101026b2d744f4847909b61af2080c09912ae09fc054827b00e65124060955f24ce1f64418933b02690266080827b00e6512491281350a12026209ac0c100e6089c092827b2892489409a846f08f2017c27c87870c2e52ca09ac09f06022aea080c22704f609fc080847926f20c2464a410184f6030413f8101149e136c6444101826a09ec039944906e2049406085490a32302417e811b189232bc080828c826b089c13d827f08ba066c5724125826a11e413d8073024a5124076807f00be030422a818f0332255c1bf8b670a120daa0c7c05f026a01fc0768455031e066607683dc831f09ec0608125026a11e44ab837f1162599209ac27b00e60494a248371018204d4113809f08ba046c14680e700e603bc06080411a110496076807304f613d40cc82270182063c09292fd06d24e9425484990cfa448a0c7c0ed00e609ec27a813d01ce03bc00480c1044e066404f805f09b613646738cb719b6199c99e801f031e34349f68a010cfa05841b49127003a091440b412585120304113827b03323b7c1c7827f024a21f49bc93871925049613d82890182089c0cc8edf013e0e3c09a827f19ba30742d381252b621b6c156862b0cfa0fbe1398bcc851306641c7822704f603045be8b7f1dee177c27e828916f1066607780ed04f601cc27280ed00fe017c22a83ef08f203bc13d80c103322db45b7828924710666060847904f60fbc237838f01de039c039805f16da420c91c80ad18ca09cc499805306d215c48e1819887df017c03f80ed08aa0f76b2480e0871f03bc076827b00e60ca48ee862486ff2bac4ab429ba89206443124135853611e4039827f06fe1b241c7827b00be03b407080e7283e420c12b83dd03d204d463243dd80e62a4c294853104e654ea1bfc38f01da0dfa14dc38f044e09ec03980c1013e0a6c55d8179043213641448c16877357745fd8c1111ee30321c7c27b00e60304a1f847927990dfe03f8eb900be422c019807304f603048de822704fe03841bf809f17fa306c60f8cc509b61c8496c437f80fe017cb24845485374c0c5fe8347183d089e03f805f065601cc212827f044e2a3413d80c1237a0a6c6048c3714460fcc17f8be90cd24a841398ba129160ca456594488537089c14d827300e609ec06091bd04fe0b646028b950a0a175c6d442d9868e4ce214dc07304f6030411391bd04fe02a459e85790bae09cc58b422783ce089c060827f06fe0b64180833f15362a14912827305350b66060827b084a09fc9bc8cad14a6081c17e8c4905b213649208ca3258e307216cc27f195a175c16c437f86fe0c04113834d0b5a09ec03980c104fe14141039285273a1b6c6d48be5194a4b1c568437f844e09ec060827f06fe293c1c783ad8bae09cc4ff438f8a0a1b9c315867d14a10dfe113834d2671089e212827b018209fc05481e7044e0dfc3158385071e27a4b318912871f1094180966f040e4eac36d8578870b2d9c18089f8844f09fc0548a9b0b4a) (q (ReplayFast.packedGroup 6 0x340258d930a36156cb10851d0aba17cc0aa92f51ef6047408a9001036212a424b814082ab169ca4090052001047629185b7105249b2060c093063d013e0aa804f03763332027cb7102aa030408e95c115e2013c667835100be055c02189ad1822297451284ef09663cea0abc155009e055c0218a5c82af013c0ab94b882ab047402f89ad144a02a40b08c1100be26b40608cc7023a2bc41948dbd0ee6450423d8cb90eda20843e1804f02aa085cae081a9199e0e84636868b25ce1d3c34a90b7251608bc5e18c4b050a0ff47a0883883530304663811d15e20ca46de9181105608049cd4161809e055410b805f135a0ca40608cc7023a2bc41b08139199e4eb43818dc519e618ac04c95c282ab013c52e8ccd02aa055e19894c082ab055402f80c1023a2bc452e95c11822521408d8e7b02e600fa0aaca5d00be26b4060811d2b82289479881731cd104760aa8a89009e297408e8daf297104760278363199e04745b84155809e05547ad8cce82ab2dc402782131a72047652e804f023a3044b0094b8823b013c6668715023a195c636411d809e29740608cc709fa0d3466686850426062c08e8157256e05520abc4fd0d0a1c0c3e188810d6a18ac484411d8182331c0c5830b06ea0adc1038c4b265e052c17e82870f96077450e9048809f32240608cc7009e32cc27d92250352322402780c1198e32cc27d9225065221f495782b30cee47c2027c05f135a32240b0811d010e055c1168b710506040491787d90fa21d643e1847b1972033c2f5804f18da11440db404f8182331c196868b0316013a0dbd35506ba06dc368411d80be26b4644870b0182331c08e816100be08b4a5c924d14b905860608cc7199e13f464496b516e1055e02f89ad19121c2c0608cc7023b2bc4ae081870bfa02a2069c05f0911030606980c1199e1c0c0fd811d191205841058cb301461414098882b15e221040ab835518da2da49d840d382c2034c24380c1199e058448a891710c249bc578850118d9030608e8c89042a484c0b080c12362297210ad249042a189c66642158b12110c54a41fb823a32240fd8ccf2426070c5788c11069602a20fdc32902c2055c2038af082af04746448daf1999047608e81570353333c1a380a882af04741948691104e333208ec16101a604740d48ccf03f62bc44738cb30816511424c8cc119e613640ab8a5c83f7497c1168cf2835304740b0820b0e1644c43ec883126764ce4578886119650476a38816081832dc457881fb144a030418a84bf199e1d540e18691230230441a5811b199a06b4413818506ae31b2060c0bb02a902be2a489cc80db0fdc6cf4057a4d2139cace9312807341f402b90b300da02bc060828d00720ec43f487451d8e03d47fe40af80da015c8598433219501b608e8425015e01b208ec0c1051a05c408e817b013d047602b90b301820a340b890d10886114486590c103520474ac08214823b03048688451051a06a422190c12196015c859811d042b1fa4aae83aa823b030414682b920a60b14869805721660adc0b880390ed6047407880f9224e0b1c863406da196015c85980c1051a3cf40d481cd086a117202bc0c1051a3b1c0b6803100be05ec10a816b21a21bc414c8f3d0882073486581a92182274444d889d127215fc02b806d218e129486986d10d52277a036c06d01f23094a114215842a1ce486842159d8e03040bd828d02da0ecc04f82151e7a10e4865421581820a34763816d042a027a060cec7048a05cc865822721a23ff425584a721a61b4433e90c70d520c1454380c120a5091611390d1048a0c1c7638ffd0096091c85942459d8e089c8688ffd0096017c03a8f3d048a42cc21b824782e62712122cffd1d8e017c03a8f3d005e149485d84a702e6104486342278c0e03ec85985511d8e017c03a8f3d005e2fac9b094812182414c869842b044e488c6bf42278a96151c859816b21a10306060816505aa01d479e94b51d8e432c859955d086a4e9c7fe40afa1a2181c212805f044e02bc86942278c0e109402f862b09c219f4097421583461cbc29d4211aab258d20f3c2170fd9066ea3c927f294506661699496831f064c411931b03c24aa20abc157182206640d0834111ce489465985092b82333c348870d2c4649642dd860482af063c65992c915e2055c9128509199e192c10a418f831e06669648af0831f239c0abc34502ad058602f89ac82ab09c45e141499c5e4e0a0a3cad705aa057209ac22505aa207a092d50d15ad040608095c527020404002815511d217ba080d5452a5a3702077c2cf292d03b664e8c5705fe29ca072c99129e202a2056c99509fa263a052c88b0db656c463c40998cde05ea03fc14702921caa039d5712755018eb418bfa80bf039403180c1015a079c052922f0fa2461c5be807f01da01cc04f809900be59ec23984b70da2334ca1480e1045e52241f740e581da026413d807f00e6030415980e50e1a18e2076c0990c9203bc080806301ca0304056922f0fa21f0c3ec880b16fa03b4239809900fe01cc02f912304320cfc3288cd30baa0fec50083bd2de602cc955845908be2f341fe81d722ba165c11782412ae631cc7a08311050e314a080c0ad04fe338a077c07f01ca017c19540e5815a018c04c827b00e603041598d1f0b5e039447340ed815a1fbc031809900fe) (ReplayFast.packedGroup 6 0x35c1f284651a261bf45138667004207d46cd40d7a76638c485f902f1e761fd485840a58c0e0554031c04f0136181ca5a83fb08d6264c00b8063280a1c549e9867e80c7026c23582710c0e34cc2a687110b76158c316404fa96a0294027846d0b761aec36085632de5013e05286c71c6a042430394b50136013c2de81f32416035c1f2404f814a38d41c5955f29021b1c3038599051a0f140ed806313a227ac1be804f0e120a7a052c607280a181c141944b0a9a181c40995d70b1650d497584ad07c6470c08491a11c3e189401c85c529fa10940da862b001a0fec32383bd231a12e46ce8e190dfe029483a8db500661374a40856127950296303859917ca07bca088159014a03b22c5d1c30212153430388132342387c3128039289610940da81db296a0e2c0068a1520ea36d42b08fe483b752d4aae41b58212181c3d794048213181c2a8809b1326006c0da861d224e042414190ff03b6162c2dd91510cd23632084c993003606d4893861d28ce52d404d85511ad604248d941b5a8ce52d425b41098b8216ec52681e1021206d22cbc60703c6033c8f48282882b1c5c00e440f978e2c7c1ae92d1154d04be47682b28137512c2cb860701a622942a8867d025e103c7ad83612d8e026c10c440f8c0e17fc13992cb0505026e30380d30aa217fc2cb940f0cfa04bc6918b59013609cc2d9840f0d423db479882c528ca3bf2207c2b7288a1054934903b03d207ac179840e8b67165c33e837b86f611745be808f0659165e30380d308db181c2e486490c0e172432a86c10d8e1534a898d251a66026ca2194811b420fec25784c71a8609cc23696e3124a0a0a2c7c4fd24c915c644781d722691036303850d081a1534a75445f8c0e18ec35d8df90a350ae626d8bde83df117c0f7830105fa0ae202bc57100ad1636b2884ae881b14f42f1840c8aff0de405d875e8ad30f2c94e454787a61e120abce1d162d017e02f8156836f017c0db40ad80be02b2072c05f01c9066e02f819a84cb017c13241ef80be07ba29dc05f0be111fe02f847e8903017c240422d80be08b2011c05f0045036602f80d884eb017c13a42a980be0aa20dec05f037914be02f94948a47017c914437b80be0dea28ec05f29dd025602f80948a37017c4b0441d80be107215ac05f0569146602f8d608a1b017c72c450180be361a27ac05f1b15139e02f8b4e89cb017c68844e180be4bca259c05f0b7d12b602f8628892f017caf4418980be0622097c05f025d122602f87f0890f017c6b7448580be263223ec05f137111e602f963288e7017ca98446f80be342a22fc05f1301116602f949a8383017c0e040d180be0342225c05f2aed112602f957e886f017cabe443580be532a219c05f23950a0e02f82828437017c10d442b80be2542213c05f12f1108602f89828833017c4ca441780be2612208c05f130d101e02f893e8807017c4b5440180be24ea1f7c05f12e90f9e02f899e87bb017c4ce43d780be250a1e0c05f12b10ee602f8968875b017c4bb43ab80be26da1d0c05f12950e3e02f895486ff017c4d8437d80be251a1b5c05f12dd0d7602f897a8663017c4cc432f80be2692196c05f13650cae02f898a863b017c4c8431b80be26ba188c05f12f90c2602f893c860f017c4bf430580be25c217fc05f13110bb602f895a85d7017c4a642e980be2502169c05f12a50b1e02f89c28573017c4cb42ad80be24e214ec05f12c90a6602f899a8513017c4e0427f80be251213dc05f134d09ce02f8484849f017c4d1424d80be26a2123c05f1375091602f898e844f017c4a7421580be26f20fdd449001907761eb8ad683630d5488b865683530f249bb41619f8e10e484b41578a620f7c1758468823b15349a085e31219003608e8ebd001a05ac764400d823a3af40068e5f0072017c2cc85411d8a10e40ab84411d8215fc0b081b11d961b4433e81a90d52270c04785b5109e129c8b994231d8506c608e8ebd095605820d4c11d1d7a3b142cc800d1d961b4433e86a9084d058608e8ebd1d8a166400681cd240652d40b08ecb0da237443548b1482c3003472f811d1d7a055c2208ec11d8a0a34a5a82b71c7612947614157801a397c76284390b32047475e893109563b2c36886a90cfa339a08ec00d1cbe04740ab828d053a3b120abc11d001a397ca408ecb02ae3b2443c87e50fc620fc4298ec51ec6148a0abceab29023b2c2a893611d3e0774761815702c21f7a08eceab001a397c08e8e9304aa3b242a88beb1d8206a476181b1051a4d84a408e9f1d9607762108e848363003472f803908fa03e43ef8d471d8906a60068e5f023a3a4c12a8ec917d63b042158eab007215140ab87df02c20a340d4920306fa3a7c16b846c83530e9c25b41618aa200e425493611d963a7c3188e8482af003472f8beb1d8210ac01b80390a8a3f0208ec00d1cbe00dc01c8e850ac2047476484370ab5055602f8486823b00e40068e5f006e3a142b083a700e25b5c212855a81af34cc3bd8df880eb169c033400d81ae017c03a811d02aa05ec00641558e5e3b042168ec4823b00e402f8075089e3af4a95824f1d09035e0d18ec880cf0014027400d878a027a005c541074e55746ec87e122b2002c8a58e8480170e9caae816502f637643f091590fca20fc3f487510fbe203c01b84370a82019c2ed80d70016))))) (q (q (q (ReplayFast.packedGroup 6 0x9720f5c091180a24440f592c903e50246048824717fe11c40f54247882e09941238c0884cb244410c4247817a091c5fe84170122284c10180c1165d091e123847717f5091e048824683d7091c5fd40918122302420b92c9156e06d618a8b2e812306d45fd81eb25922adc20b847708e22ff45ff80910a0e02f489a425f84be2ff46018c0518122cbc1328b95082e024c2d296e3045e082c9d7882b0f3a0972132c4170d0a0a3a12fc417180630145fe8bff152220144148de2848f136c50941f584be38120dac1b5043107ce55b841718124b4459741eb8e06078e10c81c3922230220dbc509246220ac420918110521f0c41a870306ea560c940818503661a1c3e680890d6a183c49b857f0eba02e431e41b587c608b20d1c15501a611043c24197811e1c1c2b841898eae1452090c337024105660108b9e8293550c8e341438a9656a209dc70308b504ae0108b48823b0084900411380421b42086c02124ed0426010961a820b00840db404f856e013a07dc105083d033e160889681970a8c40f40c786720432052cadb07b9026e3369660810b04cc7dd405b83d61fda010c04f2a5a37440529599009e021430385512ba6088c01080a502aa0f5404d844d00b612dc0a482dd27425b8c6e880c709ce172caae405b810a181c9d080a50136113401085510b8a38640278dd12a5a031c16f946505aa016c0ac85cb010a181c9d085510b8a013c16a946500b63744063859909be255a052c04f1ba254b430380a505be51940c440a5809e026c2268451010a181c9d080c7096e0b740cb80a5078a05ccaa18fbd240a132a052c607010a00840278223013611341fd84af098e0a4c37f85512a364e849fd8e0b2ba60f4425b8149077a11ac22885c51c3254b406384250b324e2413a80a50286504405e80a9150a34fc4ed40c7810a013c30380c706b206442a89416818f181c027809b018e0a0c1af8918818f021408480850c0e031c37986e50525031e01095c5009e026c13781eb03c6032c063918902764c0422980a72312031c06581f12c2e04ac08940858c0e021437680210136170405994a703450216027809b0b7600842e08c070c0e021414180cf023a1b140da809b0b7600842e080fb093607cc29e40fb81f604740e181f38c0e068c01041c3809e026c2dd80210b82301c30380850506033c29e9361282503ee08e86070d8a013c04d85bb0042170460380850506033c17080fb0347179c0aa40fb8b8216ec30394ff01f612d208ec04f013616ec01085c1180e181c0428283019e348436690ff059e541a067c6c10d76354c4714085809e0d848f481e30136181c3098f610e22170401081c3234e54540c4850d07a60552010c04f0c0e033caeb8085023a026c0f982df02d620940108d9a82b300340ac8e312712017415a41599e9a2d7a042c09b010a0ecc1fd40858c0e056406793a10aa217142c481f305be068c042864f2701021610b8e2902ea46e40a9808522e107ce06786072a16026c22681f2832f0694070895682b3181c1418dd1019e181c38c950b2bae04240cb867511a205620cbc60705250566303950b0c0e15441118d8309c1033e0cb86bf0d8a056404d8607009e0d841ad8283019e17ac235850d073e356a0cbc159013611ac0ac809b0b2e181c0cb804f04ca54542e085bb0a1a088c0fa8533234e0f7c388801f00420a0c7058d1d0a1e565c9c041f581360564303804f04ca37740f9c11d2b0d065e04d85c10b76117c37a4159a6b2026c2dd85c1009e05640cb86070386062425941c38caa013a0cbc64b0de9056604d804f0c0e0ca41b083650c261ddc0cb80a919560474303870b22621f6441881590c0e2c420cbc09b009e0d8430981970385076e27f865c838754b4709419781360ca402786130b3223dc027952d0e6905660ac905f048d056604782bf017a2fdc675411d823a05640278197036b181ca96867d0311065e08e81590136065c1d9804f0c0e575ca8585990a9a3b9c409951b03be3744a96846b07f60ef48c68283072a1bfca67965f08f9065e02786550d22181cb47952d0311056604d86070886013c0ac85bb0b824924818836103d60a0c6bc849f0a79056604d804f032e0d7c0ac41978136110c027926906da0e4c30395d72a16154411182cf052651f40ae8dd10ce90476303811d032e013c0e1950b2bae06d40219380836b1c541ca81df1dce19f20cbc11d032e0d840274197823a0e4c04d804f032e161c2c496310b0a4c6427b84a103d207ac16e8055024a19f430f41978c0e15442e241598c0e4e842a884e326da171208ec09b023a181c14184430a6a492481881e903d6065c0288055009d0476303950b2742154427085c503d6162482841098c0e4e8206bc47f16e503266548cfa814b39a47878f69112a3d22031d1b10266241a027d4b528ce12dc031804f014a181c6c283931a52199c6b686c71a66362408480d702aa181ca8595d70136114420681eb0192134a06bd3f51ab50296027809b0a9a181c03180a50e2216ec8f481e104e2035c299861b0bda47fc1da851a81af1534027809b014a16ec8f481e100c6181435d80430a7a37e4b0c9380814b52d40ac80d7014a1bac30c91c30239056602786070e2a501206bc109009e15343038813004e018c021809b084a37841ca81df014a115c228844309ee) (ReplayFast.packedGroup 6 0x2d921b9c5d71ea509d6a878cae840b0ea43d7840c839708840478288835f09d41c784fd044d02063978081050600848b38081050606bc086c3a504dd0206010821306c61c44909810d261e02043478d4d08d65792040c02106c64c3cb0a92130e22084c8128081039506be08291da835b04b4047816993be169c15a412d871e169c1e8407580ea01e200fc017003e4612048c263050501e6668809114c2338418c809109f2024403c8cd1228650b4007407980ce0dfc105809114c232345ba81af245e1f643ac8cd119c257146278205178e1dd40b7803f28c205a425f847b016a075c65e812d04de0f5403c412d95ea257c0d64079827e04b4aef8079088e0da47944169812229841bf8067191a06bc0b7803f04162dd491787d90eb2334467087d12b8a313c1028bc70cce05a41b98021010e024c04780d5196e2bd43ae818f027a4824665818b18e2038411f967d29f2129c2ec4205a5ca4d4412a8204835f02440b98a608123024466892c9236205ec71884c9196e0554205928709ee12a42b3407f80fe1152048c37f0416019c8cf882f228220ac8c092c902f62bd408a81af16e901fe205815480931c1c82f882f10b6450441487c3230e20d40c384ff04160de42eb890b017615fc1e191a50986363c9dc947500921584035808d0a8201fc048444d8cce032605380a12679001600280c881af001406b41a3800a068a02fc00500bd039600280e4888700142f74441800a14ea06cc00501b109d6002827485530014154427d800a09f2054c005015110e6002852e875300141d440c3800a030a218c00518c51076002841c885b001428c442b800a1b22214c00509c9107e0028cf2882f001461441d3800a074a206c00517c90fae0028b8c87bf0014a6743db800a5322141c00505050556002815487a3001421543b7800a2b0a1dac00517e90ec60028a3e873f001463f4399800a2e721c5c00514110db60028c22866f0014676432f800a29ba18ec00515050c0e0028bd285e7001419742e1800a0c7216fc00515c90b560028a1e85a3001465542c1800a29da15fc005145d0ad600289da854700145ed4289800a0a2214fc00518a10a4e0028bb2851f001461b4279800a2ab2139c00514f9097e00288b8849f001467b424d800a22ea123c005149d08ee0028b08845700145894221800a2c4210ec00504e5034e00280d283f7001467141f3800a306a0f5c0051509078e0028cac8387001467241bd800a33ea0dac005185d06a660a83b3183d06965c993a9058d05aea5a956282c3419c179412f87920f440de412b8436342207cc24d16ce023c574406d865201b2067c677025d022e1b881fa81075ba418b82d10cee0da2036c1bb289100de1fd83e500cd0046795800f283e53640198f331c963c1a007c0371d5a003c0b58eb8801f00dc75680111cba113c0078eb3094a3ad475d867d0d5201b4758842d19ce04ac6fa406d80221cbc72e400f8022397401b8ead089e116474885810aae1e8475783991d6e1504036803f01f2003c75d95ef1d6a003435782530456020a008c0870021003e306855f07d612ec11088110e520c0c0078526802300dc7568eb700223a0a036c0371d5a2b1472e8eb700da3a0a01bc03700423ae201bc3a7006d020e3978eb0806f3ab401b8ac52d9a1cbc758842907621f7c3f487bb0ed612dc562803f007a57bca4c91d9001a0adc74e80f719ae048c74881a10c1500de7568e5d1d6e3a0c01b8599242215842ad40119cba01b401f8561043a150475a808308823ac40088ebb094a3acca5b8e3a80233ad40d38439006a1664b5984310022033c2ee800d1d663a744e98e908107397401f8eb5034e10e4498854f011611746f5812b04f101b62b0821d1d6a12ac2538ebb1d6600443068eb11eb211040418e9080c301b4030806d07ee0584255803f039a06940bd8da682c312ac0bd853880c3166421c816109561494252803f00c2423a036c06d0b321b4428f82570c0101b6794907b087216647f2856100da06a42a784ab0da2147c67341a9843a41ec2209077094e12ac83c8011210101b6794907b087207340d2845d001a05ec1e2806c8307011c2ed417f899e15ac33f407180e2325c0bf81b516b905fe64a8707049e082c64b8c910352060c28a866b106a075c0bf41838cce4e8c0c18c1d29ae13b424c93250d32133400e41a9813e05bc5ae8c910cce060c9d18c99192a093c9bc81c303521d6c0bf81d703c612fc1de808707f65914af883b7094e07840af929483c7199c38381830042093ca088c8f0792547c1fd84a71f8506a6383824f0306082c41a886727364e4c64981a9191d070e5ae824f08ba0c5464c8911192d06d6127867d2592192422e83151931060e0698071811601c20bfc09f036a2ee4127820b192e324426d8667190605fc05e8c8f07921e149bb943d2dc505fe7089143187d01be037817f0e8d01fe708875d280601fc3c5417f817606140c1817e836b098c14140918b0201ac017806509aa1cec39f87bb0f020f6c344823a8027078c0098ab7036a105a009c1c308ae0244139821904ca4b2450981eb0026063c26c8c0083d7099460484172592284c10181c3012230142ea8da9165d070e5ff821903d611ac0e18bfd082e2cbc0498091180a16a424b869f263e141412f882b24ca1e74194862511ea)) (q (ReplayFast.packedGroup 6 0x58c932834704a2004c82092471c8905d60108f6b02c70ae4607415d812a055422b806f084a015c01080870de211140748c0f09b6373c5ef40e98b4e1c1c1058da91b86440c89a86a721d6174405b84051b6502560aa806f00ae0084205809501cb02849b6926f1c06016c10981ec812b064c1bf81cc80df082c010806f158e169c04a8abd0df2330c04383fd121e055204ac06f01ca02542358ab909ae136c10c8abf115203a204acac70e0e082c918809524c903960378ac70b4e1c1c1058ac127364e7404ad31105ee5122037c08f25a201bc6198bf709fe004c70e818c80df01bc968840b012a49a45fc409580de4b4419c865d08d601e426d80e909ae08644548c2c80df4b440478707084a309c05e828108f607d48e4842b077a06a41fd40578652015c0d080950a9201bc20c836f0cba2aec27f8c3324de49a461383fd059901be0ce806f06ae025438380570652039432e84ff17e6352c1388b9a81cb0ca42108245030a1a2c82f88290f864adc0e7409580ae01bc138839905c202ec0d080e504020c54972828f0ea60d5c06383b480af0254170806f076e3d6c147832906aa0ed43438e3303e61c0c1d6815d072209c41cc8057036a13f49b191bb0f95016e95f86ed03264a1c20592a91c42016a04ac06f02c602541768f5b083102560b18707075a057403783910652008404a8f5b06aa2fe41388ba10bae02ec3d292b3125630cc0438c1f0326102c1bf81c6812b01bc04a832902c62b1c1ab8320812b01bc0b18ac706ae2ad41d68175012a4acc17b41758d2201bc1ab815d07260e440108b3b081614d471581e909e212940cf965108d605d455c84db1391058e1d6815d06521a7c2d3939d02c649941ed8ac106de49bc55d43db8652058c93285050b4e01bc1c883db04e204cc926808711462e5ca0e817487b701bc1aa832902c6499428283ad0b4e4e740ae839107b60fb49218b971736015e95f840b0326015c37684f31c424aa492b805b80b61cb423443ed97de284426d846b17d90f6e138806e82c701bc176835502c50eb6037820b05c20bb47ad83550832058e0b181cf84e20eb20aec06f07260ca40ae82e106560bb438385d51eb60d5420c84211c0e0dd4343885d10be20ec42088e10c56196433d821882bb073c0ae8abd076e01bc1c9802104320db4563836f0b4e140c934436d8c9238aa0aec06f1eb60d540ae836d184e2fc4921827117310db60ae836d010e08740c9806f1eb60e4c1c8802124e6071c1bf83fd1986169c3298d9d04310dfe27984a708a90db60ae806f06aa3d6c10586f917f24acc0c6c271174105760378355076a0db40ae808708f61d4c8c3952304e20e620aec32900de3d6c1478355076a1a1c105928503e6064c8b4936d07260e440109273038e0b5470a84db00ce0ecc2be8a5920b203840c6815d07b5073e105806f0652073c1bf8f5b05de0ed41b681b5051e1a1c0c580bd0e064e6c27e939d105244d412a935685df0bbc613858f18410bbe2ea83a510ca0bbc7038c32874b1c1c105802110621d64405851508f644bc702925102f2021c1f683fd121e303a177c0bd0baa1c1c10587cb10ca381c9c985fb11de23c45fc85a30b3e0dd40c5868b251e42dc41e82550c2215740fa87790a4e1304177866086ff01bc10581cf06520edc190cac1156a1e9417bc2711541073e194835506ae0edc56094c3158d06760108627043101be03780210bee0862037c21912220674037832900264d6c3e988410642073cae282f70ca50c869ad87d91062083414791c3082e4e6c8a781b4839f0ca4009935b0fa6210417b81cf04510bdeb02862b0cf908a603c81f189b6288a0e7c32900260a0ca3083692386489433e862b039e4b648d086530482529c00e419d80de0ca4009935b0fb2202c14182b306d206740f881ef22be470c33e81cf23420904a7e840d03de15f400e84150ad2529c1de8be31c0a136450c41cf951e073c1148179076612ba0f8c1f1050506761b4832900260a0c91291c3033a07c63d786b9062e07c4a30826e833b285419084db0cce13b45ef406f922221ea035c565009601ac017806e8303109406941778932208c0f484f282c710849218402829750ec0258d2e80e310946fa8a2c8047052c657827b00462b9c18a8b648047052c657802305a205dc03881630a0a4c7c415880110820604043843d07fa49a463388df16c90606168817700e209ec0a58caf0a0a058c0108f6b01262d920bbc19302ee326c9438499194211ac26b8c8a82ef064c0a58caf0046008413d82d102ee13cc24c8ca109ae322c4878b65010e1be20bbc2d10baa052c657837f04f5052e011827b05a20e940a58ae722724b0496b8c9b07fa02f4928880d0eb60374043924d0932384a0a5c3a504f60b4422881772b2e29440a58e0082ef06841d2853504f60084009845303be07a40ce8c672ade2d941b3808f0da24c3c3c181812512311c1438f1f2ca205da0c0c01314a2235417b8c4682970674633837503020e94348802304f60b4424c84f107fa102c64d80bd0baa353c0a58d99188d114e1d282d104f611469248b3b07fa326c1668b64874b09ec1688071074a004c2288ae70a0e0b2c5b24451a5924b5c52884db0102322a1d2c071004209ec168865502125724573832916ca141c32e437f87fa4944402885d1c0e) (q (ReplayFast.packedGroup 6 0x1ac444487cf246e122c25681d511020b4c073809f05e20e8417382eb097a01b441d40f783264aa498d40e781ce03dc7ad838e81ef03dc16980e7022e07441be851309ae0bac069815b0cce21743e188650f9e084c0378013031e089c91b848b1b32134417481e902be2b7c95483d700560284923411786fa0f4426b82d305d603dc432883127364c7c113818f013d03de07383d10802221403540e784fe03dc073838e81ef08b416940e786fa01bc00983432672489416984d7013e13f4175818f044d01be1e8806f01ce09fc20089bf071e04b41a380f70d061a1411392bf11ee0e8207bc0e704fe10044df838f068e04b403783d1095a23dc37483a109fa089c0c9928708d612641be84d705d5039e13891f3042604fc4198145032606ba037c401013e01bc1b2835f071e0b6413f406f804201bcae4838e80df04fc04f840105b209fc037833b0fd60f5a037c3d10a0a00842d490cc80db175c035c2710611015e9c983a080770f44256931e805300a408b8c30806b48c44158841230220a43e1820b0e0e1a1c0d995830f9a4a0419e900b237e08e414893bd0f2900a6918882b2302082c0db81190051004e10c803b0806015c073806d0026082c46688cf0e0e01ac488803506524c2c0c48174806b244401d8b3d02ee01ac4ab806f13c6100c02b80e7246220ac8c088290f86082c46688cf029e2cdc09e8b2d250200a407b81b3006a06da09ec03b00de278c8eb813c829f16942cd85a1246220ac420918110522084402959b1b7a1a14ac5927b006a045c04491bf25da18344359173101e1e0438d9439092a0efc702406b80da004c01d840301ce0684035817480df00ec0378131a592255a037c03b04ca2cf40368013043245fc59a95fd1656053c95c83290806015c0739231105e216c4149187106a082c46688cf0e0e04c41388b1702ae175c6c791a500de4ee20bbc03b0806015c0739231105e216c03680130e0e4ee40ba40e7843205dc07381a100da004c01d815d167a40f42828b3282ef039c0368013034200ec4f1821902ba05da0bac271162d039e01d89571c9e13fc0ce8b3680db00ec0108383043201b40ba80e71c9d05d6036803b02ea08644f18021282a05de59e8d1b0a0a2ccc0c7813d89b22cd2036c3830076100c0ba821913c6457c43e809100da0acca6d8b170c4a19a495087af055605dc09e94fd10a105de01d817513c60e0c201821910fa536c33482f903c2457c03682b305360ca40e441758076100c1c1802102ea457c43e83291b9e01b4a248575219105d610c838300760084a0a8d1b1c9e21ec493406b80ae175c10592311c3a363c414882f28ea490442d854100ae175c8c38565009646942c0821f0f8600bc01d815d0e2a1c1c4ab88cf167a4cdc6d2806b1bc24edc194823682bb06ec1b1895680df15fc2c0806a80af02a401dc057007601bc009815d02ca08640dd828f257a0d1c1db9339244a07cc20b84fd031e06d20aec03b05c2015c0ba83b7062a0574147417580760b5402b8dce80df086401d82e100ae06ec38a828f1bc20c541db403b80ae05740ba803b00ae1064a99806f02ee373c114417782ea54cc23581752a6600ec20c806f00ae309c0bc808702ee07344938193027a4c6c3294179807610640ba953300de015c010847b0ea620146e792510ca60ff4487844d043105de01d8419184e0e943ec81752a6601bc043825726b60bbc923801282eb015c0ba819f0336373c0cf803b02ea066c0c6870700ae194c10c817702f206a4432846b2726309a0bbc667031e4d0c24c84ed02ee4494a8f8590835310640bc83a508d6309a0cfc05702b9063602b815d02ea066c01d807900ae06320cdc03b083201bc55d418d9b9e07c20bac03b00ae06340ba819b033e08640dd807900de4b240f8419f82ba307a0cdc175124617540c6803b00ae08640dd8c2708d6307a0bac03b00ae05d20c6c03b00ae02b40bac41902bb06ec10c414381024b5a056c707041648c44918dc3012645144168829105620d498886dd0db617542e985d1226a1f0c410879d1002075c0ec80b70172000421e843f07360fd42a280ff027613a420488c10ffe455404a877d052a1a2405686148277486c98a840881ff087c12e40ad8a8a0fd41cd80ad012a097410f830d002a04ec20487fb22e620fc3ef81431bb603fa09dc4e9091e21ac0a140ad8ffe21d4204814309d102563cc823d04b900ee38385a7012a02b4105815d007648c493289231b8601cc4159311067617442a1879d1002240c049813b018210fc05b800107ea09741c4823c80771a7c02b8abb02f2084c0c9891f03920e5401d86e10d46066a0aec0ad041602542d3869f00ae004c1a392652bc64ce455d81790db6373c10c888b013e18ac26c9325182d02b604a85a705fe14140568013041a21c2056c0570a920bb40568dcf080d02b604a82ff0a0a169c0b28207090a01cc10c862b07d1025605685490d3e0254176841109b640f420340ad8a921a7c235815d06560bb40ba85d502ca081c6d480ad090a063c10c415d8d3e05720bac5490d3e015c19582ed080e175410781331c0e072442f81910326210421080ad11bd057604a83e30b4e109402b802102ba004c1a38dbf2bc6174c1d98163982642d20aec06f00ae36bc10c4095812a169c0378057004205740e6813302ea) (ReplayFast.packedGroup 6 0x21c0508445089e01ac53980a308d606441aa87eb118613e4419864508e901ae0108033013e000402b85a701d2228c035805b1409028e0518056815b015c10589fd141a281c19d94c2814728349598a4280d7015c45184fd140d000601980a900d609cc00082b500ae082c05181eb0e0613f49cd8829105620d43e188410fb6241412380ad1b5e0c7205cc3f1002502b6342832906aa0d7c35a83b1002618ac7b3831d12120afa051c033015201ac1398001056a0084159810507620204051836306ca062c345824723561f443e18313050a004c99782bf281a3d041ef40a383760c72040c32906660056ae480128003008402b808f030e13fc5fb824700020cbc05e934b241e02040f540018042115c02b808f17ee091c27f81870416097c126831503d602041ce8dbd241e45dc91d83b10eda02dc05c80010f961a2c85b928f104224a49fc84e90ffe03f400a406b804202a4019809f00ae028c123870b00d60ad404783452bc21f643ac847b065e49bc1d88be103d6189c18e406b80d6028c12380a90066027c0c980ad08d64a1c033849909ae0b02056c021013e02b40f5862724be0f7a056c057065e02f41c687d910160084216815508aa0ff4066406b8146091c38580a90066027c02b808700d60ad4072832f017a372c94d82b3068e07aa035c0870146091c38580a90066027c0108057068a57843ec875908f60cbc937840b0762113c5f0806b0c4e07aa051c03301520c7404f802100ae189c38a81eb062a0ad4037d36d0af901ae1ef84991c72398c2c64033806601bc0f5802100d6141c27d82b504e6189c92f8143083d01ae019806f03d601ac159887d1eb6091a035c03300de07ac02b80210152024c21282b51bea485412380811e7600cc0548057242a091c03781eb01260d5c1d8818500d6483a040c34b0672004c1d886550db101be02b8033041602a404982d9063e091c035c0bb04e20e2a019c08100ae01bc04980870066082c03589f90af21b6c0628271065227e44f48343012f5614009406b80ae01bc049806a8103015c0378093113e2284019820b0e0e27842eb857913f20a0c1b1921313e613ec7ee818913cd01be02b806f0b52228c04080330506025c7ad8a0c812f015c2d488a30a0a3724009960114150206212821d00de16a40198425012e034c1e4878507fa02042128057014648c4b4f8510814720ac400843b074e0fea04bc06f012e028c53d80ad045a29e2056c8b300de16a402b82810066082c38383e3028629d427d8de3066a451489a8923105220ac0eb80b70172000436d85d30ba2208440084eb09d210fc2a2813a81470b641388a4a812f01bc2d4803300ae082c21280d3012e206c40c88011052378c98f80a303564b3a04bc05700de16a44518281006600841f180970a0a13ec05180dd015a3dbc736878d1e25037601084611eae02b639292ce814700843c283cb0146064c96b927f1c7e2a1c326856681472a04a0a8a7e812f16a4140820b0e0e48c419a9145226a248c41581d9016e02e400086dd0ba617443ce880101fe10fc21e854502760ff407584c480df015c1058425113e01ac4fc96630b4a028c13b882d1056278440e8801087e10f41fe818107c601bc22b8785077a0f244f8831f00e615e40ec80b70172152c36e85d30ba213143538001027501be02b820b00d627e4051882f10b61694383939313dd01ae01982b303421094069814313e613ec43e89e902ba27da019c03300d616942d489f913e627dc010862680d700cc21280571bea21fc06983e30042228c03589570a0e49b44158801087e10f41d383fd0d3623f42a280e30fbe1a94a1d8f1280d7015c035850725a219741a580ac80d71094069821d0042276403593750d22588c4ee406b80ae228c4e3889b07c6115c105870724620cd48a28923226a20b441586dd0ba617440ec80b70172000440e8801087e10f42a283fd02761e141de83c9098a275a019c42500ae21fc06983e304161c1c27d8de3105220ac41788211002450442d806b12ae226c2d48335228a5a3406e843f0a8a00cc36d85d30ba2075c05b80b924f101ae02b8de31056460443f8dbd065201ac2d285a913f206ec4fb406b80ae21fc27d84251bea00847b5405780d609fc02b803b055a4854200405780ae089c01d84ff055901ae200803b055a015c113818707a20084383905f0a9220a41c787c3073a0f5c3458339256e01aa02bc057071e008431382d280db479c92c8dfa80af100401d82ad0a920f4201dc03b04e20b4c01d871501ce015c0a18401071e0f44184865724860f5a01dc0e700ae050c200812d071e01bc009834d07a209fc1c688f70fb20e84418846b0076027a02bc2d307a21c1c0378013044e015c1c782b30c9206ec3868d7106520d8c1eb827f012e455c3e282e880af1a7c02b812d0801015e11384fd0d0a0b4c02b862b00da1c54aff822700ae18ac16980e70d0a13f4036890905d20ddc38a83d10e0e0bac32f811702320ecc31141198d0a13f403680570c560b4c037801312120ba438a83d1013e048432b83d6822f173c369406d80de004c13f84ad06864a0a02bc4fd0d0a0b4c07383d10e0e1ac49d588891102221c0e881d50f9e216c91b848b00da045c17582e700ad045e07383d10e0e12f441d85d508d60e82036c4fd0d0a4eac0e883d10e0e)))) (q (q (ReplayFast.packedGroup 6 0xca40188329002a373c00c805b05a21c1c13d80230652005414191fd00762b9c6eb8013011e15c40938de5226a045402e80bd2372326c8f587c9054a08fc84381dd00a9016e194801500320cfc009807500b5017634981e902a2054c8f582a70446435a02dc3290063373c2a940158032017c02d80150062011402e827b068e0b1a022ca51068e2a1a018c0310072017c1fb805a802b005402f805b0062006402283f70071011601091fb00ba02041f340158062006401080152702017c02d841d006200641418021008a5b8c12086d10bce5bca03ac0212b91016e03a805b003200c40068021002b041401d801480eb016c00c8031001a47f4159800e80b700c400680190fba0064018800d001e016c1a395a680b72a1c6579529115609d2028c13f0025013619b85a719dd00c600c82830062017c0d183e4808b039c02e8a511c4e29c2018c019050601fc00c828300a2016c007841d04c6017c010807b0062011485494c7209a3fc42b7943b296a37ac3c482b7281642aa022c5a704fa0174163403180320a0c028805b00f609ac007826300421a7c9c0809f296a155c0228deb1ace0adc1b2835b240200fc239821b23b600c402681550a8e01d41ea80b310d621cc3528769014a07dc03e8ad701e2043c0918d7d28765832052c5cd021616c204fc02102aa034c2f383d508c2115401e84730382027a03dc2cf062e34aa02dd5c52701014600c828300b6571402896df059e03bc159949080b70ef419480190506017c0e9807b0a020acc02d82752dc6169c117825b0f3e1f5c1c695a680f710dc0e9828300f6036c02e8a510e120824713913107021f4cb71879d1b5901ee21b81d305061d4c3aa88050f3a381412c807b0701016e1de83d903a609d421b80ad070100ee54b834b15cd0066138805f014a00ec00c8307053a175c2a4857b058e0cb406b80b5017e0eac07591e906c20d5c249801307ce08c426d80570c420a6438e8287203613fc02d40fdab9e004a06bc0d701d7085c073c4db00ad035e2eb857b065a1524163870723d20d5c1f380c71052136c82f805700b7016c10a40198076017c05280d701ce1c1c10584db2622135c28a936f08ce085c00f90e700320f1caa7854919e9039e02f803b01ae029401084db073a039c24e8d4b1481039e010820b0e0e4c441ce85d7017624ac48d82170652039c3d292b31a962c3402d837a81cf2b64639905f21ce14d463d40d7814a2abc2a484db17ba282c48d82170652197428384ff179a2f6402dc53521cd00ee02f80d701ce02947ad803b042604cc3f580eb176a2f7419d86870b4e082c14080c5273a2f445e68bd9249a028402d40eb914640f4218403b860e0b1c01d924302661fac1f340d781ae039e02f84db00d500ee26d803a814b0a24151820b017602947ad81bd0182136c0fd903d0001035e043924c814b0a2405d80210396088425f83150ea606f4063839d073d019e0108ff1010a42a202fc0671222017a042c28304c61584696407fadc60552033c05f00ce034c03f80d701ce2b1401e80a1010a0acc05240e9870e003a073c105004211540ac815523b60d8c0f6407f81ae00845798cd90a0e32d429a847900fd035e01094b50caa572cae4810902020b6c22180a5801e4f8c01f40678636082c033870724624c445e282711916040443e4075a96a0adc3194069a9021cec3a286a5109a500c6f782e305ca2c0c034405f82aa017c14196e3045e02942f5807900ea0ca462f96112bba0d1c2239087044602142f3841a80eb019c03c870100ea096c3cf879d110e1f5c42f838d0bf21b6c470862b0cfa322a052c07900ea019c3bb895f04b61e7c3eb87050a922b7202fc07900ce09c402f80d301ae039c2078e31269e0292073c0d700be034c13880790426378437092bf01d21fac27e80e681d300845628041027e3c94a5a800681af017c069807504e2035c033840f00f20294013807500ce00848668f6b023e148a06bc42501d252d4378958480bf034c1c9827100f2019c02f95fb06a6103c052c06724861524569405f80be09c4194807900ea019c06b8355014a039c9b484fd273a1a14440926503a21f0c1ae92b707b903a6010900f222243ac44a8ee481cf019c5e0924318d50296a7b92570552016a02fc32900ea09c403c806700be103c442924310be1e744208261014a12242a4936924de2bba02fc39304e20d7c1aa94f7004219f4a7e867f0b2636e42aa8667002e033477c846300bd03965ee8b151902352c16340e3886e0e040e986f904e9027e41280a7013d03762358380819b053400e409f81423112038c5cb00e100ce019809e815b1c042d39410804f2b14056802706aa37d422784b6815b57bc0134077a71202b2013c027158a1faa013cac5090e11cc01e9457004e01dc8ec832525e21bac37086ed0d2e0e540f082f90562143c2b684b109460f4c1e78154815b0b2c02b406b80ae0004056808700d6115c0fa83bd01b102b6019809f00423d6c109800100ae491c0668a0d015a169c0c981c706fe0ff42058cc314090336019809f248e008402b820b00021c1c109931125f648c406684fd248628f40c981c706fe0ff420592511475033600080570066027c9238f5b0416084c0518a43023e1e94540936d123e03dc1c9857d0d5901ae019809f1eb6015c10582130002) (q (ReplayFast.packedGroup 6 0x4c43b785090069037603680dc8167039c036c06d25d602ca036c021282a01b2073c02901e24b2407340f1805203c402b838b141a4b444e340f1a5d60372075d5eb001e2b1406a402982ca00a4036c06d01b900a60109415063200a4062c4d917ad00a60b280b706ea1a7c343802101d61c0401485a70676025410380c50e2a001c1f183190cfa35ac8e194fd0cfe18ac32c88e1110215f46e8883b0baa174c5e583b301e20dbc0b1803881e3084c6ab953926da4e745e74029816e03ac0148687012a081c38a96011b5e004c19480c516420c642be8d6b16464db458c87c7164900a64ab80b701d60cf446588c900520ee2075c0950632136418140b7976a008407580b7176d03ae0758bad0526109c0398b1a81d703c45db80eb25d627f2078c021016f1c341b680b708522a8a05bc1bb0652109c05b8b1a81d7109c0758aa3062a2c6a075c0eb0026136ca208baa81d703ac5d492bd06864ce49128aa3175a13f45d8818f175e136496489fc81d7109c149820b0e2a03ac0788aa31636169c932939d0cfa164c2828bb1175a4db400e40f181e21a7c15b852081e30a4c2138daf25722a8c58d89fd0a12046c0cb40eb86520d3c6d78aa281bb02545ee40b385060a8c036830700424b2410b891b155e0ca4593865d0a0e13fc8d8817b003e2f345ec8ac5016644ea036c0dd177601b47ad8aae80db0c1c50582a30e0e03ac009811b09b22f5406e8bbb0e222c9c1a581970c6a141c5ec8bcd0d2201b2075c0dd0042573c5dd40dd87060a0a064c35f002502de14981db1761025618380dd05064b241518b27000e03ac009835f00e657ec5e686e3019101ce00383e30b4e082c28285730af24c7c04980c124ca01cc2e885d3105602dc19d85430aee1e7404a884c819355e4064958481d70a8c59380dd05064b241098dc90a0a13f45e68bd901ee55e2073c06b13c1037606e8aae81c70cf401440dd81ba4b4459340dd862a02a206dc20b040e015a06bd35b11d61f64043880b2c26243a06ac173070d034e4f3833d13f1032e2a085da817f226400940b388260dfa056c3770cbe20f2053c5d51c0a1a343b840a581aa1d740b380f3160d00a60c287010a121dbc01440a1968227a204fc441002501f60108039001a01f479f409d9e663c1c79b85430109026e00183e08047004c01194b5013a0aec7c98f751f1e2254739407f814e02842e6812e80e3009400383e304c6008401c800d00e200bc04d8fff00fa052c03f94b48137003401c800707c61504042809b004a00e4006807104aa00c40dd8ff51fae09ac04f816502da01fc10d84f5051a4cc48e2409f801610ca04dc0390a8200940068071005e001c1f18263296a01fc0a5889307f23fda03fc025007200340388031037605940b6809b09e901c600383e300423cfc7848541010900c60128263004200c4a5a808b06e2268401c80711e7e3c2400c8f3880e301c40188371134200e404594b50026098c03e85a701f20c040d692eb034901f6010956680e300c41b889a10072022c009802500e201f4179807f011e0b7a03fc00707c6098c0108f3f1e1216aca5f407d8072009400383e304c60c04000851725d6210c0e586a528763c22038c1e30602000497581bc806354b403f80711ba200c2038c07f007254b46e8807100fa026e03d828c810300bc0a5407f844a0b3c02e946305ba05ec33e807d986a10dc0e992d104e901ee46881350486051a038c00d004a001c1f18263004210bc0b6814b1ffe06b4784405f84da0094010805f0aae52d487f953501c2017c2ab90ff296a18fc13685e5019617aca96807c80bf09b42f586ed0dca1bcc012802100be19e46fb807b00fe02041928a0f00e2318401c800d112a4882040c1e905f246c403e407f84da17ac37686f3294a454c0ca91b9254201f6aaf84f501c501ee136802501c1017e13685e50bd2009400383e3004252042aa809b21fe187402f863b2c2a190c48391b917ce038202fc61b2902008403d91b7141e28b402f95ea80f70b741b8405f8042318401c800d051a22542a2814102da3fec78481a7116d00f6003800f07c6098c010908b1fe242a42a293e9075d00965628087000e05ec1388025001e00fc0b7800100ae00cc03e83fb077a11ac25692b5149212dc31594990caa4b645394025958a00f4a5a80251ba209c40bd8021089e01fc6fa4025807a52d42ab80072a0a43fc012846e807b00f403d91d90aaa5264164805f04660584a8285b080bf001c1fd83bd04e22b140bd808703a610dc02f84732abe5b8c95a838080bf10dc0e980210566017c13a948d0e0200cca0880dc80ff00cc02f948c80fb001c39283f9089e1e1410e407b958a12da03ac1110331017e0e982b30b4e09d202ec8d1024a090c40f405b86c2004a02ad4810a3d00ee0c9931a8063283c45588fe80331dfca1d4015864e09048ea4007800e153c00a40078032005400395ef0cf9001e00c801500be00848e1867d07ca36e400b8155144e001c2404023858a2cfa00cc019002a017c2a780211e96557412b85e080331b0c00ac05f002a008c00c803b02f5006600c828300fe005491a817b0cb60064141803100be55d496491b100420b6c1f2836701a6055411f8b3b0bb100c60188023002a006402f817b02720dc401dd5752ab900c600a88e921ee034a011c0150032) (ReplayFast.packedGroup 6 0x14fc296803d047e014c89d83e3008e0f3421c85da80a73cac84480811fcd00f691a817b0506018c13782af2925008e00a891105060ca41b2822505b60b3c02e817b00464f54016c437001a30d2011c17b122203a402b803308d6028c00689dc803b03a4b718086802b01dc15b836906e20a0ca5a832925920fec011867d29fa52046dc85552932111c00d802d00a603bc12080150f5e1bfc01e8205056e4b24044846b084a07bc1de83e3003a16542ac808d00da0bf41808e431892029c620408d856e07bc051808f2822169c046408f94920bec515408d81da035ca564089806636547508396807b52d4074803308d6000402b83bd0b2a028c01e85a7295a24045394053a9fa19f404794e3224d008e03b82b7296a0fec1b892c903420da414183290c120234077826d04d608fc6878ba300a60adca5a809b2cce11240118093004a022204dc00f007e22d411a408d856e0da41b8819105060ca4b71808d00b2518c0df85290136571458191a10dda0432046d6e3296a02b40748087814a021c012808c815b2f9cb72954b096d029607080e9014501de00982dd05b612dc00982db02f60b7433e8283059e089402e8329014a0a0c1d9807706f60d641fc92cd08590296043802527aa003c01f816f006611ac04640a393de000402b803301ae27a204acdd12b31023e48891c3234101260b282830092010a046c057000256ac4f4406da32e003c0b88e7880bf03544f5404b89fa45b2013d33b105e216c8a08829230e1c042eb8373098602ec8d293b904d215042b0943722b61e42008c27100910036008808f03fa017c006802500520a0c972804b004e1d4c40280d9077a4aac18a8c76803309c4017400d80be0026008808f00420684004828304c600c479a8f07001e3ccc00c842d1e5500260038011011e0684138802f005205947de948128d619f40068391153e1474004400d8022023c0d0800d06a2172c0de963f08ce3872006c00d02e63ca202fc007011e017c2358011034201dca40867d218a001c047805f08d601dc08a819700d901de7de817b006501b600381a12d6e0044003808f004211ac18a81c30a0e39a418a808f08d6070c41b81e300da09c40178f5f278e0faa036c271005e05cc79a405f800e0684b5b401180de0ca403b828300da001c04780250cfa022416d80130022017c19b82d1017a1bea02fc011000e01dc037808f00da0ca4141802501120b6ca5a83fb077a010433e81fd03424ad464d93b507fe02d40954011800e01dc037808f00da0ca4141802501120b6ca5a83fb0342017c1b3844728c6010433e80212dc60f34967846b2ab200ac0088161020e030c92a86a10cb9022633e817b1f7a00cc0008a5111d611ac538407780da001c0d0806f06c209c400f816502d501be089806d800e023c01081a1290201b4138801f1f7a11ccaf7814901d60f14129948c80db001ca40817b011e0a0c0128fbd00660ecc003948102f6023c14180251f7a0004019864903fa0fec23583bd256a29c2035c6550025019613880288097023c0fe80bb25ca031c3a940498506007e024802f1ec252d4024821702f62b14017891b25d60e8c0f38137091a3d8400f917f25f214a48044049805e0084014804901b60e74488800100ae00a45208d4b25662774043836302b1012600080570e2200841f1889f114227dc0ae836d009227ca017c04b005e27dc00080570052036c383931124620194356806b13be4e2404791d70145019602b800125a201ac4ee402f8052012c18c8065005e35ac0008057006600a406d8707262248c46e8806b052e4e22017c3290e2a000402b803307c627c44fc889f1142036c017895706aa279c343806d09fa01bc4f9406d8e0e175c4918d8f246251cc2d088291062461c05681e4805f1c1c05d83790a124cec0178d8f00da44d2032c715000200a402b80bb07c60de41ca8de103f201944ab89f9113e228438385090776467c0178d8f226a034c036c829030a023404480a51861019638a839503be3784014800100ae00cc010806502d2277c45180af010e039a032c715072a078435c81f91bc2000402b808f00523874968938901463744b56404ba5d6012c9648221009606f4054817b022a4b241a881cb2a99012e036802706160f8c0148077012a4b244ab850907de00be2eb80bb1246363c70e92310b3600bc41491870786099c02591d30f2e019204ac21725920254058c5490539025696485a70bae008405d820b25a2248c060845d0766439c82c846680ef1c1c2eb821717264b2416380bb041624ac988923119ce119c05890e680db01b45c992c901c901b60368b5700da4b242a48ad880db00a492181310e0e142419e818502f6045461840359ba2004a014c283006a00a406e835700ee4bac036407781ba4bac03b803500520d5419489e1138e0e2c952805680ef00a401a835501ba0c6426c830315520c449688b22806b02cc04a80350daa0a0a01ac0b701661a7c01a8095018a004c14187151b5e0e549a681df01e203cc1c5807713c103ce0098035012a13bc2be80fb064503c613c8957155613f46e483c081cf15f4398890f0a6214dc8fb92f0818b02cc6e88094816f02cc04a92b9050502ce01a828301ba0af495c806d941a0c640624035850600a605b8029016601b44f080dd2bfa2c640548b290772))) (q (ReplayFast.packedGroup 6 0x1c0c07b804d000a506200ad4b70cfa0054a4082fd01d1005e00182210632136411d401580061c542c98daf063219f46b58db9053e005c8e7400b8006019400985a70d3e001c010800b04064e14562888522f221740b9918724fa0382003c0070027004c1f7800300ca004c00a8003003e0c6426c8304802b000c38a859300260dac26d8057042e45fc04c84cf07c9004e0018015002602a40048065003e059400c94b707f60ef406f92ab29520f245c0401980060054032801f00260c6448884d9170d0056001801900860054acc40198006006400ac003002600540dd92b906910056001871500260e4400a8667092205fc04c867d0c920f9403c4015861e000a009c0030036004c00a869f00420024032802f02ca52a4ae2880900aa03a200dc0030026005403280492b31004e0018015002636bc4ab869f0012019401793c709dd004e001801525721c54009401580060024a5b801b002a02a4380869f00ca00bc2eb80bb02ca080ca5483fb2b8a0ef41e4880901d25204a588b8100962e2a00dc003002a00661c89238802b4bac0018009072600546ce94b70722008433e867f07f6164c6dc848300ca023400b809b0189005600a867d02fa36e200ac0030726004e248867e801f0594005c01900050026001802101fa000c03280090016000c0108007003e003c00985a7270a520433e80510161004e01a82c6801f00d4144400b800600240328021006a002c07e8003003e080c0068021002a0324007805101d20f1406a948d0026094c3df40158406088458a85a722f21e8c06a8173045e00cc0754013837a0cec1cf400f8172000a005c0070013002401a83ee8013000c0328009003e059401080352952236446b806d00162e4c02d871100d645ec365400b800602a400f820307c6175c2bc800b16fa255c1d9821301920fec03f80968017038c0134009800600d40098217017d000e0108091003a006c00783e3000646c4964817b296e520456292eb0016142c9448b0323d602cc0048071295d002e562801d296e006c82b808b00720024005806100d203d2007c021003a006c0b2800702f64b244ab94b729022b1433e800f019604042c18014801f006c0bd94810cfa0074711852d0a7e2b140be94b72592001c04881652c162e1409495c51f1252bc031800f2b1a01740298181030600aa00ec0bd0037024400e804f296e006c06683e30006008c0128029001e00b4a40803f01aa00c402b805300de0162018c555290252dc053402d974602740338257007202147f24029810e02d402285a7069a01f2011c01d009e029401186d11ae652040554023803a0294a5b800f009e008c6b994810059008e00e80a5009e008a00dc01d296e013c048867d122235cca4085551a62006c02f83e3000600a4018800f007e03a402b8053001a0162018d4811ae607340184029922200740278029001e00b607489e9018e0d0c4fc4029a9fa244433e801d009e00b41c287af0d7200a430e80c32612011c4ab90572baa13bc051405f800e01cc007958d00bd01ce00394fd122219f4048828b005a1ebc35c802900ea4c2404a955c808b0114159806f0541011605b8cae805b0284041859c803b03441f1809100420074001802d004a0114a4080e9002a01ac0e68a54808b00840688003006a027c010801d01a2000c0168091006a0084012804500a201cc1d990c506f63cc2039c021004a011402883fb077a01cc35682c7079200345828ae9120208aa039c0210a3d01161f180e9008a0052016c01d006a00b4a4080e913ed00b601080d100061b4401a801d01a2008400180238a3e2e4a00ec03500420344048800300da008c069802500e601dc03d80cf003a00b411980af02c101ee0488025011e00c2039c0350122034c012802101a2000c03980cf00e200b404491fc80e700d404880d301a200c403d81d3086e09d4039809327e501ee06980910062009401080d1000601ec0e640d3806a108a068c035019b001cacc40cbaaba3b5c161958c812b136c04a40c7a0fe1eb483a95d91389031680480cc812b554c1a1834113bd018685a81ff1e71002e7ff8ff500163c2200ac00f00720054794806120fd004e04a80128093098c0244029a9c600a2018c03100510096012802880f700a403d8012803f098c00f402f84c600ba03fc26300fd01c6038802881170adc04540c3856e55aa05ed52d0025018e15b8062816f0adc1f940b5856e0ea2059c2b70b7902be2d88028815b0adc67c40a7856e54fa052c2b72ccd026e1318d18812723e4009408f8bea004a046c26301a102264558012810f0adc2244083856e536a040c2b7086901de16b801280db0894009405d847e00a2023c241005100f6131824880670b6c00940238446004a00ec64300250056007803920fe576483a87ad01950026794803920fe002c83a4003802a244401180030012599c1598449001a16ba004c01302f64b24a31852d007a020c90394af038a0034a928ae68007008ca5a83fb002a0a0c194800f008e00741358009008252040818211025604740df81b905ea000cade8c3a8013098c1f1803f01d2015c019846b01460094004805300b35b3c45a401d802a2444011804705060ca400e8059008252040708df7240252a43c98e0a808f003ca5a83fb0506098c1f1816502f64b24a318ac506ce) (q (ReplayFast.packedGroup 3 0x52dc1fd80e1077a0f2411787a90755002e003800b00060024000805705fa1364006808106320cc2006c003000257146b5844a8003001c000800b82ca001600880028003000c00980070012019400f800105c60bf40748ac51606388c29580e1049600f40d880ac8003000c0038065003e004c0068001000a002c7ad8acd2b8a2c2a005cc5d2b8a4e5a002c003000e019400f8001063235ac48884d918b1000634f8007001e000c032800b0002080c009800d00120d340038021017600149c29481008219f411080c1273a07ec127803b07bd00160018009002652dc01b83bd00021a7c2d68017042600540fd83df08d6) (ReplayFast.packedGroup 0 0x6004c00380010012002c032800501d22b14a40867d0896)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36638 : (runProg 6 (evenMask 217) (s36638,get4 s36638 0) p36638).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H3_R1_H4_R1.H3 := by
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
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
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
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
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z729 := (m.upC 14 0 [15, 30] (by decide))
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
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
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
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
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
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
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
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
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
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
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
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4049 := (m.poolC true [11, 13] [16] 0 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4057 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4059 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4097 := (m.poolC true [11, 42] [16] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4109 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4111 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4253 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4255 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4257 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4263 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4305 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4307 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4417 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4423 := (m.poolC true [26, 28] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4617 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4731 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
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
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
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
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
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
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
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
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6121 := (m.poolC false [9, 27] [30] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6165 := (m.poolC false [9, 57] [30] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6249 := (m.poolC false [18, 29] [30] 0 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6445 := (m.poolC false [24, 57] [30] 0 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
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
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [18, 24, 45] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [18, 27, 40] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [18, 29, 40] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [20, 24, 45] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [20, 36, 45] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h44 h48 h60 h82 h84 h86 h88 h104 h106 h110
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u20 := (R u84 Z970 84)
  have u83 := (R u88 (R u84 (R u82 Z997 82) 84) 88)
  have u92 := (R u88 (R u84 (R u82 Z1007 82) 84) 88)
  have u68 := (R u88 (R u84 (R u82 Z1008 82) 84) 88)
  have u116 := (R u88 (R u84 (R u82 Z1009 82) 84) 88)
  have u24 := (R u88 Z1182 88)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u108 := (R u44 Z2242 44)
  have u112 := (R u48 Z2454 48)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s36638 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3672,(R Z7352 u83 83),(R u1 Z3 1)⟩,⟨(R u48 (R u15 Z762 15) 48),Z4956,(R u48 (R u15 Z762 15) 48),(R u48 (R u15 Z762 15) 48)⟩,⟨Z1875,Z5536,Z1875,Z1875⟩,⟨(R u88 Z2889 88),Z6526,(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨(R u65 Z238 65),Z3873,(R Z7642 u92 92),(R u65 Z238 65)⟩,⟨(R u88 Z1228 88),Z5050,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R (R u104 Z2078 104) u112 112),(R Z5707 u60 60),(R (R u104 Z2078 104) u112 112),(R (R u104 Z2078 104) u112 112)⟩,⟨(R (R (R Z3123 u92 92) u108 108) u116 116),(R Z6747 u68 68),(R (R (R Z3123 u92 92) u108 108) u116 116),(R (R (R Z3123 u92 92) u108 108) u116 116)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4508 u60 60),(R (R Z7812 u110 110) u116 116),(R u65 Z434 65)⟩,⟨Z1406,Z5164,Z1406,Z1406⟩,⟨Z2356,(R Z5954 u68 68),Z2356,Z2356⟩,⟨(R u63 Z3266 63),Z6899,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z618,Z4813,Z618,Z618⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5395 u60 60) u86 86),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2707 49),Z6165,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3467,(R (R Z7065 u83 83) u116 116),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3733,(R Z7424 u92 92),(R u65 Z25 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4977 u60 60),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1922,Z5561,Z1922,Z1922⟩,⟨(R u113 Z2953 113),(R Z6588 u110 110),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z282,(R Z4059 u86 86),(R Z7676 u92 92),Z282⟩,⟨Z1264,Z5088,Z1264,Z1264⟩,⟨(R u106 Z2116 106),(R Z5741 u60 60),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨Z3182,(R Z6808 u68 68),Z3182,Z3182⟩⟩,⟨⟨(R Z483 u42 42),Z4628,(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1495,(R Z5318 u86 86),Z1495,Z1495⟩,⟨(R u49 Z2518 49),(R (R Z6018 u68 68) u116 116),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3320,Z6961,Z3320,Z3320⟩⟩,⟨⟨Z671,Z4849,Z671,Z671⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5430,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2764,(R (R Z6280 u83 83) u110 110),Z2764,Z2764⟩,⟨Z3533,(R (R Z7114 u92 92) u110 110),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3774,(R Z7484 u110 110),(R u82 (R u65 Z69 65) 82)⟩,⟨Z1064,(R Z5000 u60 60),Z1064,Z1064⟩,⟨(R u104 Z1951 104),Z5600,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u106 Z2997 106),(R (R Z6690 u110 110) u116 116),(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R u79 Z328 79),Z4148,(R Z7709 u116 116),(R u79 Z328 79)⟩,⟨Z1298,Z5110,Z1298,Z1298⟩,⟨(R u44 Z2197 44),Z5776,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨Z3214,(R Z6831 u68 68),Z3214,Z3214⟩⟩,⟨⟨(R u106 Z505 106),Z4738,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨Z1512,(R Z5341 u86 86),Z1512,Z1512⟩,⟨(R u49 Z2542 49),Z6068,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3355,Z6991,Z3355,Z3355⟩⟩,⟨⟨Z711,(R Z4901 u60 60),Z711,Z711⟩,⟨Z1786,Z5468,Z1786,Z1786⟩,⟨Z2796,(R Z6404 u92 92),Z2796,Z2796⟩,⟨Z3587,(R Z7142 u116 116),Z3587,Z3587⟩⟩⟩,⟨⟨⟨Z163,Z3829,(R Z7608 u110 110),Z163⟩,⟨(R (R Z1102 u18 18) u24 24),Z5020,(R (R Z1102 u18 18) u24 24),(R (R Z1102 u18 18) u24 24)⟩,⟨(R u104 Z2004 104),Z5654,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R Z3042 u60 60),(R Z6721 u68 68),(R Z3042 u60 60),(R Z3042 u60 60)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R Z4364 u60 60),(R Z7745 u116 116),(R (R Z379 u24 24) u40 40)⟩,⟨(R Z1337 u92 92),Z5140,(R Z1337 u92 92),(R Z1337 u92 92)⟩,⟨Z2300,Z5810,Z2300,Z2300⟩,⟨(R u127 Z3248 127),(R Z6873 u68 68),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z557 79),Z4759,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1539,(R Z5367 u86 86),Z1539,Z1539⟩,⟨(R u49 Z2598 49),Z6120,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3412,Z7015,Z3412,Z3412⟩⟩,⟨⟨(R u79 Z743 79),(R Z4937 u86 86),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1817,Z5512,Z1817,Z1817⟩,⟨(R u127 Z2840 127),(R Z6464 u92 92),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3633,(R Z7330 u83 83),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3684,(R Z7360 u83 83),(R u1 Z7 1)⟩,⟨(R u15 Z766 15),Z4963,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1897,Z5541,Z1897,Z1897⟩,⟨(R u104 (R u88 Z2905 88) 104),Z6538,(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩⟩,⟨⟨Z249,Z3878,(R (R Z7649 u92 92) u116 116),Z249⟩,⟨Z1238,(R Z5074 u86 86),Z1238,Z1238⟩,⟨(R (R u104 Z2082 104) u112 112),Z5714,(R (R u104 Z2082 104) u112 112),(R (R u104 Z2082 104) u112 112)⟩,⟨(R u63 Z3137 63),(R (R (R Z6775 u68 68) u83 83) u110 110),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u65 Z446 65),Z4524,(R (R Z7837 u110 110) u116 116),(R u65 Z446 65)⟩,⟨(R (R Z1420 u20 20) u60 60),Z5180,(R (R Z1420 u20 20) u60 60),(R (R Z1420 u20 20) u60 60)⟩,⟨(R u48 Z2364 48),(R (R Z5966 u68 68) u83 83),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨(R u63 Z3273 63),(R Z6921 u83 83),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u15 Z630 15),Z4817,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R Z1628 u24 24),(R Z5409 u86 86),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2732 113),(R Z6236 u83 83),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3503,Z7072,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3758,(R Z7432 u92 92),(R u65 Z32 65)⟩,⟨(R Z938 u20 20),Z4982,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1930,Z5574,Z1930,Z1930⟩,⟨Z2961,(R Z6616 u110 110),Z2961,Z2961⟩⟩,⟨⟨(R Z294 u86 86),Z4076,(R (R Z7685 u92 92) u116 116),(R Z294 u86 86)⟩,⟨Z1273,Z5096,Z1273,Z1273⟩,⟨(R u106 Z2172 106),Z5746,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨Z3194,(R Z6817 u68 68),Z3194,Z3194⟩⟩,⟨⟨(R u106 Z489 106),(R Z4688 u60 60),(R u106 Z489 106),(R u106 Z489 106)⟩,⟨Z1500,(R Z5326 u86 86),Z1500,Z1500⟩,⟨(R u113 Z2525 113),(R Z6026 u68 68),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3324,(R Z6971 u92 92),Z3324,Z3324⟩⟩,⟨⟨Z690,Z4858,Z690,Z690⟩,⟨(R Z1733 u42 42),Z5443,(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨Z2769,(R Z6290 u83 83),Z2769,Z2769⟩,⟨Z3542,Z7118,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3797,(R (R Z7574 u92 92) u110 110),(R u1 Z90 1)⟩,⟨(R (R Z1071 u81 81) u86 86),Z5004,(R (R Z1071 u81 81) u86 86),(R (R Z1071 u81 81) u86 86)⟩,⟨Z1957,Z5607,Z1957,Z1957⟩,⟨(R u106 Z3003 106),(R Z6702 u116 116),(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4253 u86 86),Z7721,(R u79 Z341 79)⟩,⟨(R Z1309 u18 18),Z5116,(R Z1309 u18 18),(R Z1309 u18 18)⟩,⟨Z2230,(R Z5781 u60 60),Z2230,Z2230⟩,⟨(R Z3224 u110 110),(R Z6837 u68 68),(R Z3224 u110 110),(R Z3224 u110 110)⟩⟩,⟨⟨(R u15 Z517 15),Z4742,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1516,(R (R Z5350 u60 60) u86 86),Z1516,Z1516⟩,⟨(R u49 Z2547 49),(R Z6086 u110 110),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3373,(R Z6997 u110 110),Z3373,Z3373⟩⟩,⟨⟨(R Z720 u110 110),Z4907,(R Z720 u110 110),(R Z720 u110 110)⟩,⟨Z1796,Z5473,Z1796,Z1796⟩,⟨(R Z2803 u86 86),(R Z6436 u110 110),(R Z2803 u86 86),(R Z2803 u86 86)⟩,⟨Z3594,Z7151,Z3594,Z3594⟩⟩⟩,⟨⟨⟨Z194,Z3837,Z7622,Z194⟩,⟨(R Z1154 u24 24),Z5026,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2029,Z5662,Z2029,Z2029⟩,⟨(R u127 Z3051 127),(R (R Z6727 u68 68) u110 110),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u88 Z393 88),(R Z4413 u60 60),(R (R Z7763 u110 110) u116 116),(R u88 Z393 88)⟩,⟨Z1350,Z5147,Z1350,Z1350⟩,⟨(R Z2318 u47 47),(R Z5826 u60 60),(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨(R u127 Z3252 127),(R (R Z6881 u68 68) u116 116),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u44 Z574 44),(R Z4784 u86 86),(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R Z1548 u86 86),(R Z5373 u86 86),(R Z1548 u86 86),(R Z1548 u86 86)⟩,⟨(R u113 Z2632 113),Z6128,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3418,(R (R Z7031 u110 110) u116 116),Z3418,Z3418⟩⟩,⟨⟨(R u79 Z747 79),(R Z4941 u86 86),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1822,Z5520,Z1822,Z1822⟩,⟨(R u127 Z2850 127),(R (R Z6484 u92 92) u116 116),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3641,(R (R Z7335 u83 83) u92 92),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3699,(R (R Z7394 u83 83) u110 110),(R u1 Z12 1)⟩,⟨(R u79 Z786 79),Z4967,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1905,Z5548,Z1905,Z1905⟩,⟨(R u49 Z2927 49),(R Z6556 u110 110),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨Z262,Z3885,(R (R Z7657 u92 92) u116 116),Z262⟩,⟨Z1248,(R Z5078 u86 86),Z1248,Z1248⟩,⟨(R Z2104 u42 42),Z5719,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u127 Z3153 127),(R (R Z6781 u68 68) u92 92),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4548 u60 60),(R (R Z7849 u110 110) u116 116),(R u65 Z452 65)⟩,⟨Z1468,(R Z5190 u60 60),Z1468,Z1468⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z5980 u68 68),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3294 127),(R (R Z6929 u83 83) u116 116),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u79 Z647 79),Z4823,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u88 Z1646 88),(R Z5416 u86 86),(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨(R u113 Z2743 113),(R (R Z6248 u83 83) u92 92),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3519,(R Z7103 u110 110),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3762,(R Z7441 u116 116),(R u1 Z37 1)⟩,⟨Z1025,(R Z4989 u60 60),Z1025,Z1025⟩,⟨Z1934,(R Z5579 u60 60),Z1934,Z1934⟩,⟨(R Z2987 u60 60),Z6628,(R Z2987 u60 60),(R Z2987 u60 60)⟩⟩,⟨⟨(R Z298 u86 86),Z4092,(R Z7693 u110 110),(R Z298 u86 86)⟩,⟨(R Z1285 u81 81),Z5101,(R Z1285 u81 81),(R Z1285 u81 81)⟩,⟨(R (R (R u106 Z2185 106) u108 108) u110 110),Z5755,(R (R (R u106 Z2185 106) u108 108) u110 110),(R (R (R u106 Z2185 106) u108 108) u110 110)⟩,⟨Z3198,(R (R Z6821 u68 68) u92 92),Z3198,Z3198⟩⟩,⟨⟨Z497,(R Z4724 u60 60),Z497,Z497⟩,⟨Z1504,(R Z5330 u86 86),Z1504,Z1504⟩,⟨(R u113 Z2530 113),(R Z6040 u83 83),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3328,(R (R Z6978 u92 92) u110 110),Z3328,Z3328⟩⟩,⟨⟨Z694,Z4867,Z694,Z694⟩,⟨(R Z1737 u42 42),Z5449,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨Z2776,Z6312,Z2776,Z2776⟩,⟨Z3559,(R Z7124 u110 110),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3811,(R Z7584 u110 110),(R u65 Z127 65)⟩,⟨Z1084,(R Z5010 u60 60),Z1084,Z1084⟩,⟨(R u104 Z1966 104),Z5622,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u106 Z3008 106),Z6710,(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨Z349,(R Z4263 u86 86),(R Z7730 u116 116),Z349⟩,⟨Z1320,Z5127,Z1320,Z1320⟩,⟨(R Z2238 u108 108),(R Z5788 u60 60),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R Z3228 u110 110),(R (R Z6844 u68 68) u110 110),(R Z3228 u110 110),(R Z3228 u110 110)⟩⟩,⟨⟨(R u79 Z539 79),Z4748,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1520,(R Z5354 u86 86),Z1520,Z1520⟩,⟨(R u113 (R u82 Z2574 82) 113),Z6094,(R u113 (R u82 Z2574 82) 113),(R u113 (R u82 Z2574 82) 113)⟩,⟨Z3380,Z7001,Z3380,Z3380⟩⟩,⟨⟨(R u15 Z726 15),Z4911,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1800,(R Z5486 u60 60),Z1800,Z1800⟩,⟨(R u63 Z2808 63),Z6444,(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3614,(R Z7171 u116 116),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3847,(R Z7631 u116 116),(R u1 Z212 1)⟩,⟨(R u88 (R u84 Z1213 84) 88),(R Z5034 u60 60),(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨(R u104 Z2062 104),Z5671,(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨(R u127 Z3062 127),(R Z6733 u68 68),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z406,Z4419,(R Z7767 u116 116),Z406⟩,⟨Z1364,Z5154,Z1364,Z1364⟩,⟨(R Z2342 u110 110),(R Z5855 u60 60),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R u127 Z3256 127),Z6888,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u44 Z581 44),(R Z4793 u86 86),(R u44 Z581 44),(R u44 Z581 44)⟩,⟨(R Z1552 u86 86),(R Z5379 u86 86),(R Z1552 u86 86),(R Z1552 u86 86)⟩,⟨(R Z2668 u60 60),Z6140,(R Z2668 u60 60),(R Z2668 u60 60)⟩,⟨Z3454,(R Z7035 u116 116),Z3454,Z3454⟩⟩,⟨⟨(R u79 Z751 79),(R Z4946 u86 86),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u44 Z1832 44),Z5524,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨Z2860,Z6494,Z2860,Z2860⟩,⟨Z3649,(R (R Z7341 u83 83) u92 92),Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3716,(R Z7411 u92 92),(R u65 Z20 65)⟩,⟨(R u79 Z792 79),Z4971,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1917,Z5554,Z1917,Z1917⟩,⟨(R u113 Z2943 113),Z6564,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z269,Z4048,(R (R Z7664 u92 92) u116 116),Z269⟩,⟨Z1257,(R Z5083 u86 86),Z1257,Z1257⟩,⟨(R u106 Z2110 106),Z5724,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u127 Z3164 127),(R (R Z6790 u68 68) u116 116),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z470,Z4588,Z470,Z470⟩,⟨Z1479,(R Z5314 u86 86),Z1479,Z1479⟩,⟨(R u49 Z2510 49),(R Z5992 u68 68),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R Z3316 u112 112),Z6936,(R Z3316 u112 112),(R Z3316 u112 112)⟩⟩,⟨⟨(R u79 Z658 79),Z4832,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5423,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2753,(R Z6254 u83 83),Z2753,Z2753⟩,⟨Z3525,(R Z7108 u92 92),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3767,Z7451,(R u1 Z44 1)⟩,⟨Z1046,Z4993,Z1046,Z1046⟩,⟨Z1944,(R Z5586 u60 60),Z1944,Z1944⟩,⟨(R (R Z2991 u42 42) u60 60),Z6666,(R (R Z2991 u42 42) u60 60),(R (R Z2991 u42 42) u60 60)⟩⟩,⟨⟨(R u15 Z305 15),Z4109,(R Z7701 u110 110),(R u15 Z305 15)⟩,⟨Z1291,Z5105,Z1291,Z1291⟩,⟨Z2189,Z5765,Z2189,Z2189⟩,⟨Z3203,(R (R Z6827 u68 68) u92 92),Z3203,Z3203⟩⟩,⟨⟨(R u106 Z501 106),Z4733,(R u106 Z501 106),(R u106 Z501 106)⟩,⟨Z1508,(R Z5337 u86 86),Z1508,Z1508⟩,⟨(R u113 Z2535 113),(R Z6056 u92 92),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3341,Z6982,Z3341,Z3341⟩⟩,⟨⟨Z703,(R Z4892 u60 60),Z703,Z703⟩,⟨(R u106 Z1756 106),Z5455,(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨Z2781,(R Z6340 u116 116),Z2781,Z2781⟩,⟨Z3581,Z7129,Z3581,Z3581⟩⟩⟩,⟨⟨⟨Z152,Z3817,(R Z7594 u116 116),Z152⟩,⟨(R (R Z1097 u18 18) u24 24),Z5015,(R (R Z1097 u18 18) u24 24),(R (R Z1097 u18 18) u24 24)⟩,⟨(R (R Z1998 u40 40) u47 47),Z5642,(R (R Z1998 u40 40) u47 47),(R (R Z1998 u40 40) u47 47)⟩,⟨Z3018,(R Z6716 u68 68),Z3018,Z3018⟩⟩,⟨⟨(R Z375 u40 40),(R (R Z4307 u60 60) u86 86),(R Z7738 u116 116),(R Z375 u40 40)⟩,⟨Z1324,(R Z5136 u60 60),Z1324,Z1324⟩,⟨(R u48 (R u44 Z2249 44) 48),(R Z5805 u60 60),(R u48 (R u44 Z2249 44) 48),(R u48 (R u44 Z2249 44) 48)⟩,⟨(R u63 Z3237 63),(R (R Z6853 u68 68) u116 116),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z550 79),Z4753,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1532,(R Z5362 u86 86),Z1532,Z1532⟩,⟨Z2594,(R Z6106 u83 83),Z2594,Z2594⟩,⟨Z3397,Z7010,Z3397,Z3397⟩⟩,⟨⟨(R u15 Z735 15),Z4916,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1812,(R Z5501 u60 60),Z1812,Z1812⟩,⟨(R u63 Z2824 63),(R Z6450 u92 92),(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3618,(R Z7297 u83 83),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3855,(R Z7637 u92 92),(R u65 Z226 65)⟩,⟨(R u88 Z1218 88),(R Z5045 u60 60),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R u104 Z2069 104),Z5699,(R u104 Z2069 104),(R u104 Z2069 104)⟩,⟨(R (R Z3119 u92 92) u116 116),(R Z6738 u68 68),(R (R Z3119 u92 92) u116 116),(R (R Z3119 u92 92) u116 116)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4464 u60 60),(R (R Z7791 u110 110) u116 116),(R u1 Z415 1)⟩,⟨(R (R Z1392 u83 83) u92 92),Z5159,(R (R Z1392 u83 83) u92 92),(R (R Z1392 u83 83) u92 92)⟩,⟨Z2347,(R Z5868 u60 60),Z2347,Z2347⟩,⟨(R u127 Z3260 127),Z6892,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R (R Z614 u92 92) u108 108),Z4801,(R (R Z614 u92 92) u108 108),(R (R Z614 u92 92) u108 108)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5385 u86 86),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R (R Z2672 u20 20) u60 60),(R Z6158 u116 116),(R (R Z2672 u20 20) u60 60),(R (R Z2672 u20 20) u60 60)⟩,⟨Z3460,(R Z7057 u83 83),Z3460,Z3460⟩⟩,⟨⟨Z758,(R Z4951 u86 86),Z758,Z758⟩,⟨(R u104 Z1845 104),Z5531,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R (R Z2883 u24 24) u40 40),(R Z6518 u110 110),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,⟨Z3665,(R Z7347 u83 83),Z3665,Z3665⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3677,(R Z7354 u83 83),(R u1 Z4 1)⟩,⟨(R u15 Z763 15),Z4957,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1885,Z5537,Z1885,Z1885⟩,⟨(R u104 (R u88 Z2895 88) 104),Z6528,(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩⟩,⟨⟨(R u65 Z239 65),Z3874,(R Z7643 u92 92),(R u65 Z239 65)⟩,⟨(R u88 (R Z1232 u86 86) 88),(R Z5054 u60 60),(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨(R u104 Z2079 104),Z5708,(R u104 Z2079 104),(R u104 Z2079 104)⟩,⟨Z3124,(R (R (R Z6767 u68 68) u83 83) u92 92),Z3124,Z3124⟩⟩,⟨⟨(R u65 Z437 65),Z4512,(R Z7813 u110 110),(R u65 Z437 65)⟩,⟨(R Z1415 u20 20),(R Z5170 u60 60),(R Z1415 u20 20),(R Z1415 u20 20)⟩,⟨Z2358,(R Z5956 u68 68),Z2358,Z2358⟩,⟨(R u63 (R u48 Z3267 48) 63),Z6900,(R u63 (R u48 Z3267 48) 63),(R u63 (R u48 Z3267 48) 63)⟩⟩,⟨⟨(R u15 Z619 15),Z4814,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1606,(R Z5405 u86 86),Z1606,Z1606⟩,⟨(R u49 Z2719 49),Z6166,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3498,(R Z7066 u83 83),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3735,(R Z7426 u92 92),(R u65 Z27 65)⟩,⟨(R u84 (R u82 Z904 82) 84),Z4978,(R u84 (R u82 Z904 82) 84),(R u84 (R u82 Z904 82) 84)⟩,⟨Z1923,Z5563,Z1923,Z1923⟩,⟨(R u113 Z2955 113),(R Z6592 u116 116),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z284,(R Z4060 u86 86),(R (R (R Z7682 u92 92) u110 110) u116 116),Z284⟩,⟨Z1265,Z5090,Z1265,Z1265⟩,⟨Z2135,Z5742,Z2135,Z2135⟩,⟨Z3185,(R (R Z6814 u68 68) u110 110),Z3185,Z3185⟩⟩,⟨⟨(R Z484 u42 42),(R Z4644 u60 60),(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1496,(R Z5321 u86 86),Z1496,Z1496⟩,⟨(R u49 Z2521 49),(R (R Z6020 u68 68) u116 116),(R u49 Z2521 49),(R u49 Z2521 49)⟩,⟨Z3321,(R Z6968 u116 116),Z3321,Z3321⟩⟩,⟨⟨Z686,Z4850,Z686,Z686⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5431,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2766,(R (R Z6282 u83 83) u116 116),Z2766,Z2766⟩,⟨Z3536,(R (R Z7115 u92 92) u116 116),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3793,(R Z7486 u116 116),(R u65 Z70 65)⟩,⟨Z1065,Z5001,Z1065,Z1065⟩,⟨(R u104 Z1953 104),Z5603,(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨Z2998,(R (R Z6692 u110 110) u116 116),Z2998,Z2998⟩⟩,⟨⟨(R u79 Z331 79),Z4152,Z7710,(R u79 Z331 79)⟩,⟨Z1301,Z5112,Z1301,Z1301⟩,⟨(R u44 Z2199 44),(R Z5777 u60 60),(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨Z3216,(R Z6833 u68 68),Z3216,Z3216⟩⟩,⟨⟨Z506,Z4739,Z506,Z506⟩,⟨Z1513,(R Z5342 u86 86),Z1513,Z1513⟩,⟨(R u49 Z2543 49),Z6072,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3357,Z6992,Z3357,Z3357⟩⟩,⟨⟨Z714,(R Z4903 u60 60),Z714,Z714⟩,⟨Z1787,Z5470,Z1787,Z1787⟩,⟨Z2800,Z6410,Z2800,Z2800⟩,⟨Z3589,Z7143,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3830,(R Z7609 u116 116),(R Z164 u20 20)⟩,⟨Z1129,Z5021,Z1129,Z1129⟩,⟨(R u104 Z2007 104),Z5655,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u127 Z3045 127),(R Z6722 u68 68),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u88 Z382 88),Z4380,Z7746,(R u88 Z382 88)⟩,⟨Z1341,Z5143,Z1341,Z1341⟩,⟨Z2303,(R Z5814 u60 60),Z2303,Z2303⟩,⟨(R u127 Z3249 127),(R (R (R Z6878 u68 68) u110 110) u116 116),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z562,Z4763,Z562,Z562⟩,⟨Z1542,(R Z5370 u86 86),Z1542,Z1542⟩,⟨(R u49 Z2607 49),(R Z6121 u92 92),(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3413,(R Z7023 u110 110),Z3413,Z3413⟩⟩,⟨⟨(R u79 Z744 79),(R Z4938 u86 86),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1818,Z5515,Z1818,Z1818⟩,⟨(R u127 Z2846 127),(R Z6472 u92 92),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3635,(R Z7331 u83 83),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3686,(R Z7361 u83 83),(R u1 Z8 1)⟩,⟨(R u48 (R u15 Z767 15) 48),(R Z4964 u60 60),(R u48 (R u15 Z767 15) 48),(R u48 (R u15 Z767 15) 48)⟩,⟨Z1899,Z5542,Z1899,Z1899⟩,⟨Z2912,Z6540,Z2912,Z2912⟩⟩,⟨⟨Z250,Z3879,(R Z7650 u92 92),Z250⟩,⟨Z1239,(R Z5075 u86 86),Z1239,Z1239⟩,⟨Z2083,(R Z5715 u60 60),Z2083,Z2083⟩,⟨(R u63 Z3140 63),(R (R (R Z6776 u68 68) u83 83) u116 116),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u65 Z447 65),Z4532,(R Z7838 u110 110),(R u65 Z447 65)⟩,⟨Z1447,(R Z5181 u60 60),Z1447,Z1447⟩,⟨Z2368,(R (R Z5968 u68 68) u83 83),Z2368,Z2368⟩,⟨(R u63 (R u48 Z3274 48) 63),(R Z6922 u83 83),(R u63 (R u48 Z3274 48) 63),(R u63 (R u48 Z3274 48) 63)⟩⟩,⟨⟨(R u15 Z634 15),Z4818,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1629,(R (R Z5410 u60 60) u86 86),Z1629,Z1629⟩,⟨(R u113 Z2733 113),(R Z6242 u83 83),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3505,Z7081,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3759,(R Z7433 u92 92),(R (R u65 Z34 65) u81 81)⟩,⟨(R Z940 u20 20),Z4983,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1931,(R Z5575 u60 60),Z1931,Z1931⟩,⟨Z2965,(R Z6620 u116 116),Z2965,Z2965⟩⟩,⟨⟨Z295,Z4080,(R Z7687 u92 92),Z295⟩,⟨Z1274,Z5097,Z1274,Z1274⟩,⟨(R u106 Z2182 106),(R Z5750 u60 60),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨Z3195,(R (R Z6818 u68 68) u92 92),Z3195,Z3195⟩⟩,⟨⟨Z491,Z4692,Z491,Z491⟩,⟨Z1501,(R Z5327 u86 86),Z1501,Z1501⟩,⟨(R u113 Z2526 113),Z6030,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3325,(R Z6972 u92 92),Z3325,Z3325⟩⟩,⟨⟨Z691,Z4859,Z691,Z691⟩,⟨(R Z1734 u42 42),Z5444,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2771,(R Z6292 u83 83),Z2771,Z2771⟩,⟨Z3543,Z7119,Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3799,(R (R Z7575 u92 92) u116 116),(R u1 Z91 1)⟩,⟨(R (R Z1072 u81 81) u86 86),Z5006,(R (R Z1072 u81 81) u86 86),(R (R Z1072 u81 81) u86 86)⟩,⟨Z1960,Z5614,Z1960,Z1960⟩,⟨Z3004,(R Z6704 u116 116),Z3004,Z3004⟩⟩,⟨⟨(R u79 Z343 79),(R Z4255 u86 86),(R (R Z7727 u110 110) u116 116),(R u79 Z343 79)⟩,⟨(R Z1313 u18 18),Z5118,(R Z1313 u18 18),(R Z1313 u18 18)⟩,⟨Z2235,Z5782,Z2235,Z2235⟩,⟨Z3225,(R Z6838 u68 68),Z3225,Z3225⟩⟩,⟨⟨(R u15 Z518 15),Z4743,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1517,(R Z5351 u86 86),Z1517,Z1517⟩,⟨(R u49 Z2549 49),(R Z6088 u110 110),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3375,(R Z6998 u116 116),Z3375,Z3375⟩⟩,⟨⟨(R Z721 u110 110),Z4908,(R Z721 u110 110),(R Z721 u110 110)⟩,⟨Z1797,Z5475,Z1797,Z1797⟩,⟨(R Z2804 u86 86),(R Z6438 u116 116),(R Z2804 u86 86),(R Z2804 u86 86)⟩,⟨Z3595,(R (R Z7167 u110 110) u116 116),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3842,(R (R Z7627 u110 110) u116 116),(R u1 Z200 1)⟩,⟨(R u88 Z1158 88),(R Z5027 u60 60),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u104 Z2057 104),Z5667,(R u104 Z2057 104),(R u104 Z2057 104)⟩,⟨(R u127 Z3056 127),(R (R Z6728 u68 68) u116 116),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u104 Z394 104),(R Z4415 u60 60),(R Z7764 u110 110),(R u104 Z394 104)⟩,⟨Z1355,Z5148,Z1355,Z1355⟩,⟨(R Z2319 u47 47),Z5829,(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨(R u127 Z3253 127),(R (R Z6882 u68 68) u116 116),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z576,(R Z4785 u86 86),Z576,Z576⟩,⟨Z1549,(R Z5374 u86 86),Z1549,Z1549⟩,⟨(R u113 Z2634 113),Z6130,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3420,(R Z7032 u110 110),Z3420,Z3420⟩⟩,⟨⟨(R u79 Z748 79),(R Z4942 u86 86),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u44 Z1826 44),Z5521,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u127 Z2852 127),(R Z6486 u92 92),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3642,(R (R Z7337 u83 83) u92 92),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3701,(R (R Z7395 u83 83) u116 116),(R u1 Z15 1)⟩,⟨(R u79 Z787 79),Z4968,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1906,(R Z5549 u60 60),Z1906,Z1906⟩,⟨(R u49 Z2932 49),(R Z6558 u116 116),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z263,Z3886,(R Z7658 u92 92),Z263⟩,⟨Z1251,(R Z5079 u86 86),Z1251,Z1251⟩,⟨(R Z2105 u42 42),Z5720,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u127 Z3154 127),(R Z6782 u68 68),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z455,Z4552,(R (R Z7850 u110 110) u116 116),Z455⟩,⟨Z1470,Z5191,Z1470,Z1470⟩,⟨(R u48 (R u44 Z2467 44) 48),(R (R Z5982 u68 68) u92 92),(R u48 (R u44 Z2467 44) 48),(R u48 (R u44 Z2467 44) 48)⟩,⟨(R u127 Z3295 127),(R Z6930 u83 83),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4824 u60 60),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u88 Z1647 88),(R (R Z5417 u60 60) u86 86),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u113 Z2744 113),(R Z6249 u83 83),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3521,(R Z7104 u116 116),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3763,Z7444,(R u1 Z39 1)⟩,⟨Z1026,Z4990,Z1026,Z1026⟩,⟨Z1941,Z5580,Z1941,Z1941⟩,⟨(R (R Z2988 u42 42) u60 60),(R Z6660 u110 110),(R (R Z2988 u42 42) u60 60),(R (R Z2988 u42 42) u60 60)⟩⟩,⟨⟨(R Z299 u86 86),Z4097,(R Z7694 u116 116),(R Z299 u86 86)⟩,⟨(R Z1286 u81 81),Z5102,(R Z1286 u81 81),(R Z1286 u81 81)⟩,⟨(R (R u106 Z2186 106) u108 108),Z5758,(R (R u106 Z2186 106) u108 108),(R (R u106 Z2186 106) u108 108)⟩,⟨Z3199,(R (R Z6823 u68 68) u92 92),Z3199,Z3199⟩⟩,⟨⟨(R u106 Z498 106),Z4728,(R u106 Z498 106),(R u106 Z498 106)⟩,⟨Z1505,(R Z5331 u86 86),Z1505,Z1505⟩,⟨(R u113 Z2531 113),Z6050,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3333,(R (R Z6979 u92 92) u116 116),Z3333,Z3333⟩⟩,⟨⟨Z695,(R Z4874 u60 60),Z695,Z695⟩,⟨(R u106 Z1749 106),Z5451,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2777,Z6326,Z2777,Z2777⟩,⟨Z3566,(R Z7125 u116 116),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3813,(R Z7585 u116 116),(R u65 Z129 65)⟩,⟨Z1085,Z5011,Z1085,Z1085⟩,⟨Z1969,(R Z5623 u60 60),Z1969,Z1969⟩,⟨Z3009,Z6712,Z3009,Z3009⟩⟩,⟨⟨Z353,(R Z4272 u86 86),(R Z7731 u116 116),Z353⟩,⟨Z1321,Z5128,Z1321,Z1321⟩,⟨(R Z2240 u108 108),(R Z5794 u60 60),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R Z3229 u110 110),(R (R Z6845 u68 68) u116 116),(R Z3229 u110 110),(R Z3229 u110 110)⟩⟩,⟨⟨(R u79 Z543 79),(R Z4749 u60 60),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1527,(R Z5355 u86 86),Z1527,Z1527⟩,⟨(R u113 Z2575 113),Z6096,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3392,(R Z7005 u110 110),Z3392,Z3392⟩⟩,⟨⟨(R u15 Z728 15),Z4912,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1808,Z5496,Z1808,Z1808⟩,⟨(R u63 Z2811 63),Z6445,(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3615,Z7172,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3848,Z7632,(R u1 Z213 1)⟩,⟨(R u88 (R u84 Z1214 84) 88),Z5035,(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨(R u104 Z2063 104),(R Z5678 u60 60),(R u104 Z2063 104),(R u104 Z2063 104)⟩,⟨(R u127 Z3063 127),(R Z6735 u68 68),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u1 Z408 1),Z4420,Z7768,(R u1 Z408 1)⟩,⟨(R (R Z1388 u83 83) u92 92),(R Z5155 u60 60),(R (R Z1388 u83 83) u92 92),(R (R Z1388 u83 83) u92 92)⟩,⟨(R Z2343 u110 110),(R Z5860 u60 60),(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨(R u127 Z3257 127),(R Z6889 u92 92),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u44 Z585 44),(R Z4796 u86 86),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5380 u60 60) u86 86),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R (R Z2669 u20 20) u60 60),Z6146,(R (R Z2669 u20 20) u60 60),(R (R Z2669 u20 20) u60 60)⟩,⟨Z3455,Z7036,Z3455,Z3455⟩⟩,⟨⟨(R u79 Z752 79),(R Z4947 u86 86),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u44 Z1833 44),Z5527,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨Z2870,Z6504,Z2870,Z2870⟩,⟨Z3651,(R (R Z7342 u83 83) u92 92),Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3718,(R Z7419 u110 110),(R u65 Z21 65)⟩,⟨(R Z810 u112 112),Z4973,(R Z810 u112 112),(R Z810 u112 112)⟩,⟨Z1918,Z5556,Z1918,Z1918⟩,⟨(R u113 Z2946 113),Z6566,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z270,Z4049,(R Z7665 u92 92),Z270⟩,⟨Z1259,(R Z5085 u86 86),Z1259,Z1259⟩,⟨(R u106 Z2112 106),(R Z5730 u60 60),(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R u127 Z3165 127),(R Z6791 u68 68),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z471,Z4604,Z471,Z471⟩,⟨Z1481,(R Z5315 u86 86),Z1481,Z1481⟩,⟨(R u49 Z2511 49),(R Z6000 u68 68),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3317,(R Z6943 u116 116),Z3317,Z3317⟩⟩,⟨⟨(R u79 Z659 79),(R Z4836 u60 60),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5426,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2755,(R Z6256 u83 83),Z2755,Z2755⟩,⟨Z3527,(R Z7109 u92 92),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3769,Z7452,(R u65 Z66 65)⟩,⟨Z1048,Z4994,Z1048,Z1048⟩,⟨(R Z1947 u40 40),(R Z5596 u60 60),(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨Z2992,Z6668,Z2992,Z2992⟩⟩,⟨⟨(R u15 Z308 15),Z4111,(R Z7702 u116 116),(R u15 Z308 15)⟩,⟨Z1292,Z5106,Z1292,Z1292⟩,⟨(R u44 Z2191 44),(R Z5766 u60 60),(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨Z3208,(R (R Z6828 u68 68) u92 92),Z3208,Z3208⟩⟩,⟨⟨Z502,(R Z4735 u86 86),Z502,Z502⟩,⟨Z1509,(R (R Z5338 u60 60) u86 86),Z1509,Z1509⟩,⟨(R u113 Z2537 113),Z6058,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3351,(R Z6988 u110 110),Z3351,Z3351⟩⟩,⟨⟨Z705,Z4895,Z705,Z705⟩,⟨Z1761,(R Z5462 u60 60),Z1761,Z1761⟩,⟨Z2787,Z6342,Z2787,Z2787⟩,⟨Z3582,(R Z7134 u116 116),Z3582,Z3582⟩⟩⟩,⟨⟨⟨Z154,Z3823,Z7595,Z154⟩,⟨(R (R Z1098 u18 18) u24 24),Z5016,(R (R Z1098 u18 18) u24 24),(R (R Z1098 u18 18) u24 24)⟩,⟨(R (R Z1999 u40 40) u47 47),(R Z5650 u60 60),(R (R Z1999 u40 40) u47 47),(R (R Z1999 u40 40) u47 47)⟩,⟨(R u63 Z3031 63),(R Z6718 u68 68),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R (R Z4308 u60 60) u86 86),Z7739,(R (R Z376 u24 24) u40 40)⟩,⟨(R u82 Z1331 82),Z5137,(R u82 Z1331 82),(R u82 Z1331 82)⟩,⟨(R u48 (R u44 Z2260 44) 48),Z5806,(R u48 (R u44 Z2260 44) 48),(R u48 (R u44 Z2260 44) 48)⟩,⟨(R u63 Z3238 63),(R Z6854 u68 68),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z551 79),Z4754,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1533,(R Z5363 u86 86),Z1533,Z1533⟩,⟨(R u49 Z2595 49),(R Z6108 u83 83),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3399,(R Z7012 u110 110),Z3399,Z3399⟩⟩,⟨⟨(R u15 Z738 15),Z4918,(R u15 Z738 15),(R u15 Z738 15)⟩,⟨Z1813,(R Z5506 u60 60),Z1813,Z1813⟩,⟨(R u63 Z2826 63),(R Z6452 u92 92),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3619,(R (R Z7320 u83 83) u92 92),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3861,(R (R Z7639 u92 92) u110 110),(R u65 Z227 65)⟩,⟨(R u88 (R u84 Z1225 84) 88),Z5046,(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨(R u104 Z2072 104),(R Z5700 u60 60),(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨(R (R Z3120 u92 92) u108 108),(R (R Z6744 u68 68) u110 110),(R (R Z3120 u92 92) u108 108),(R (R Z3120 u92 92) u108 108)⟩⟩,⟨⟨(R u1 Z423 1),Z4468,(R Z7792 u110 110),(R u1 Z423 1)⟩,⟨Z1395,Z5160,Z1395,Z1395⟩,⟨(R u48 Z2350 48),(R Z5872 u60 60),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨(R u127 Z3261 127),Z6893,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R (R (R Z615 u68 68) u92 92) u108 108),Z4803,(R (R (R Z615 u68 68) u92 92) u108 108),(R (R (R Z615 u68 68) u92 92) u108 108)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5387 u86 86),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R (R Z2673 u20 20) u60 60),(R Z6160 u116 116),(R (R Z2673 u20 20) u60 60),(R (R Z2673 u20 20) u60 60)⟩,⟨Z3462,(R Z7058 u83 83),Z3462,Z3462⟩⟩,⟨⟨(R u15 Z759 15),Z4953,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R (R (R Z1868 u68 68) u108 108) u116 116),Z5532,(R (R (R Z1868 u68 68) u108 108) u116 116),(R (R (R Z1868 u68 68) u108 108) u116 116)⟩,⟨(R (R Z2884 u24 24) u40 40),(R Z6520 u110 110),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,⟨Z3666,(R (R Z7349 u83 83) u110 110),Z3666,Z3666⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3680,(R (R Z7358 u83 83) u110 110),(R u1 Z5 1)⟩,⟨(R u15 Z764 15),Z4958,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1894,Z5539,Z1894,Z1894⟩,⟨(R u88 Z2900 88),Z6532,(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨Z244,Z3875,(R Z7644 u92 92),Z244⟩,⟨Z1235,Z5055,Z1235,Z1235⟩,⟨(R (R u104 Z2080 104) u112 112),Z5711,(R (R u104 Z2080 104) u112 112),(R (R u104 Z2080 104) u112 112)⟩,⟨(R u63 Z3127 63),(R (R Z6768 u68 68) u83 83),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u65 Z440 65),Z4516,(R Z7815 u116 116),(R u65 Z440 65)⟩,⟨(R (R Z1418 u20 20) u60 60),Z5171,(R (R Z1418 u20 20) u60 60),(R (R Z1418 u20 20) u60 60)⟩,⟨(R u48 Z2362 48),(R Z5958 u68 68),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨(R u63 Z3268 63),(R Z6919 u83 83),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u15 Z621 15),Z4815,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1619,(R (R Z5406 u60 60) u86 86),Z1619,Z1619⟩,⟨(R u113 Z2727 113),Z6168,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3500,(R Z7067 u83 83),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3739,(R (R Z7430 u92 92) u110 110),(R u65 Z28 65)⟩,⟨(R u84 (R u82 Z905 82) 84),Z4979,(R u84 (R u82 Z905 82) 84),(R u84 (R u82 Z905 82) 84)⟩,⟨Z1924,(R Z5564 u60 60),Z1924,Z1924⟩,⟨(R u113 Z2956 113),Z6596,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z288,Z4064,(R (R Z7683 u92 92) u110 110),Z288⟩,⟨Z1267,Z5091,Z1267,Z1267⟩,⟨(R u106 Z2170 106),Z5744,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨Z3188,(R (R Z6815 u68 68) u116 116),Z3188,Z3188⟩⟩,⟨⟨(R Z485 u42 42),Z4648,(R Z485 u42 42),(R Z485 u42 42)⟩,⟨Z1497,(R Z5322 u86 86),Z1497,Z1497⟩,⟨(R u49 Z2522 49),(R Z6022 u68 68),(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨Z3322,Z6969,Z3322,Z3322⟩⟩,⟨⟨Z688,Z4856,Z688,Z688⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5432,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2767,(R Z6286 u83 83),Z2767,Z2767⟩,⟨Z3538,(R Z7116 u92 92),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3794,(R Z7567 u92 92),(R u82 (R u65 Z71 65) 82)⟩,⟨Z1069,Z5002,Z1069,Z1069⟩,⟨(R u104 Z1954 104),Z5605,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u106 Z3001 106),(R Z6696 u110 110),(R u106 Z3001 106),(R u106 Z3001 106)⟩⟩,⟨⟨(R u79 Z335 79),Z4168,(R Z7719 u110 110),(R u79 Z335 79)⟩,⟨Z1304,(R Z5113 u60 60),Z1304,Z1304⟩,⟨(R Z2215 u47 47),Z5778,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨Z3218,(R (R Z6835 u68 68) u110 110),Z3218,Z3218⟩⟩,⟨⟨Z512,Z4740,Z512,Z512⟩,⟨Z1514,(R Z5343 u86 86),Z1514,Z1514⟩,⟨(R u49 Z2544 49),Z6078,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3359,Z6993,Z3359,Z3359⟩⟩,⟨⟨Z718,(R Z4905 u86 86),Z718,Z718⟩,⟨Z1788,(R Z5471 u60 60),Z1788,Z1788⟩,⟨(R Z2801 u86 86),Z6412,(R Z2801 u86 86),(R Z2801 u86 86)⟩,⟨Z3591,(R Z7149 u116 116),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3831,Z7611,(R Z165 u20 20)⟩,⟨Z1141,Z5023,Z1141,Z1141⟩,⟨(R u104 Z2009 104),Z5660,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u127 Z3049 127),(R Z6723 u68 68),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u104 Z383 104),Z4400,Z7747,(R u104 Z383 104)⟩,⟨Z1343,Z5145,Z1343,Z1343⟩,⟨Z2304,Z5815,Z2304,Z2304⟩,⟨(R u127 Z3250 127),(R (R Z6879 u68 68) u110 110),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z565,(R Z4766 u60 60),Z565,Z565⟩,⟨Z1545,(R (R Z5371 u60 60) u86 86),Z1545,Z1545⟩,⟨(R u49 Z2609 49),(R Z6122 u92 92),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3415,(R Z7024 u116 116),Z3415,Z3415⟩⟩,⟨⟨(R u79 Z745 79),(R Z4939 u86 86),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u44 Z1820 44),Z5518,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u127 Z2847 127),(R (R Z6480 u92 92) u110 110),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3637,(R (R Z7332 u83 83) u92 92),Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3688,(R (R (R Z7392 u83 83) u110 110) u116 116),(R u1 Z9 1)⟩,⟨(R u48 (R u15 Z768 15) 48),Z4965,(R u48 (R u15 Z768 15) 48),(R u48 (R u15 Z768 15) 48)⟩,⟨Z1900,Z5543,Z1900,Z1900⟩,⟨(R u49 Z2920 49),Z6546,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z258,Z3880,(R Z7651 u92 92),Z258⟩,⟨Z1241,(R Z5076 u86 86),Z1241,Z1241⟩,⟨Z2095,Z5716,Z2095,Z2095⟩,⟨(R u127 Z3151 127),(R (R Z6777 u68 68) u83 83),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u65 Z449 65),Z4536,(R Z7840 u116 116),(R u65 Z449 65)⟩,⟨Z1452,(R Z5185 u60 60),Z1452,Z1452⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z5970 u68 68),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3291 127),(R Z6924 u83 83),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u79 Z645 79),Z4820,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1630 u24 24),(R Z5411 u86 86),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2738 113),(R Z6244 u83 83),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3506,(R Z7095 u92 92),Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z35,Z3760,Z7434,Z35⟩,⟨(R Z941 u20 20),Z4985,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1932,Z5576,Z1932,Z1932⟩,⟨Z2972,Z6622,Z2972,Z2972⟩⟩,⟨⟨(R Z296 u86 86),Z4085,Z7688,(R Z296 u86 86)⟩,⟨(R Z1282 u81 81),Z5099,(R Z1282 u81 81),(R Z1282 u81 81)⟩,⟨(R (R (R u106 Z2183 106) u108 108) u110 110),Z5751,(R (R (R u106 Z2183 106) u108 108) u110 110),(R (R (R u106 Z2183 106) u108 108) u110 110)⟩,⟨Z3196,(R (R Z6819 u68 68) u92 92),Z3196,Z3196⟩⟩,⟨⟨(R u106 Z492 106),(R Z4704 u60 60),(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1502,(R Z5328 u86 86),Z1502,Z1502⟩,⟨(R u113 Z2527 113),Z6032,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3326,(R Z6974 u92 92),Z3326,Z3326⟩⟩,⟨⟨Z692,Z4865,Z692,Z692⟩,⟨Z1735,Z5445,Z1735,Z1735⟩,⟨Z2773,(R Z6302 u92 92),Z2773,Z2773⟩,⟨Z3553,Z7120,Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3800,(R Z7576 u92 92),(R u1 Z92 1)⟩,⟨(R (R Z1074 u81 81) u86 86),Z5007,(R (R Z1074 u81 81) u86 86),(R (R Z1074 u81 81) u86 86)⟩,⟨(R u104 Z1962 104),(R Z5615 u60 60),(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R u106 Z3005 106),(R Z6706 u116 116),(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4257 u86 86),(R Z7728 u110 110),(R u79 Z344 79)⟩,⟨(R Z1314 u18 18),(R Z5125 u60 60),(R Z1314 u18 18),(R Z1314 u18 18)⟩,⟨(R Z2236 u108 108),(R Z5786 u60 60),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R Z3226 u110 110),(R Z6839 u68 68),(R Z3226 u110 110),(R Z3226 u110 110)⟩⟩,⟨⟨(R u15 Z524 15),Z4745,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1518,(R Z5352 u86 86),Z1518,Z1518⟩,⟨(R u113 Z2572 113),(R Z6090 u116 116),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3376,Z6999,Z3376,Z3376⟩⟩,⟨⟨(R Z722 u110 110),Z4909,(R Z722 u110 110),(R Z722 u110 110)⟩,⟨Z1798,(R Z5479 u60 60),Z1798,Z1798⟩,⟨(R Z2805 u86 86),(R Z6440 u116 116),(R Z2805 u86 86),(R Z2805 u86 86)⟩,⟨Z3596,(R Z7169 u110 110),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3843,(R Z7629 u110 110),(R u1 Z201 1)⟩,⟨(R u88 Z1159 88),Z5028,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u104 Z2059 104),Z5669,(R u104 Z2059 104),(R u104 Z2059 104)⟩,⟨(R u127 Z3057 127),(R Z6729 u68 68),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),(R Z4416 u60 60),(R Z7765 u110 110),(R u104 (R u88 Z395 88) 104)⟩,⟨Z1356,Z5149,Z1356,Z1356⟩,⟨Z2339,(R Z5835 u60 60),Z2339,Z2339⟩,⟨(R u127 Z3254 127),(R Z6883 u68 68),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z579,(R Z4788 u86 86),Z579,Z579⟩,⟨(R Z1550 u86 86),(R Z5376 u86 86),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R (R Z2645 u83 83) u116 116),Z6132,(R (R Z2645 u83 83) u116 116),(R (R Z2645 u83 83) u116 116)⟩,⟨Z3451,(R Z7033 u110 110),Z3451,Z3451⟩⟩,⟨⟨(R u79 Z749 79),(R Z4943 u86 86),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u44 Z1827 44),Z5522,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨Z2855,(R Z6490 u92 92),Z2855,Z2855⟩,⟨Z3644,(R (R (R Z7339 u83 83) u92 92) u110 110),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3703,(R (R Z7396 u83 83) u116 116),(R u1 Z18 1)⟩,⟨(R u79 Z789 79),Z4969,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z1911,Z5550,Z1911,Z1911⟩,⟨Z2935,(R Z6560 u116 116),Z2935,Z2935⟩⟩,⟨⟨Z267,Z4008,(R Z7659 u92 92),Z267⟩,⟨Z1254,(R Z5080 u86 86),Z1254,Z1254⟩,⟨(R Z2107 u42 42),Z5722,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u127 Z3162 127),(R Z6783 u68 68),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z459,Z4577,(R Z7852 u116 116),Z459⟩,⟨Z1471,(R Z5192 u60 60),Z1471,Z1471⟩,⟨(R u48 (R (R Z2478 u40 40) u47 47) 48),(R Z5986 u68 68),(R u48 (R (R Z2478 u40 40) u47 47) 48),(R u48 (R (R Z2478 u40 40) u47 47) 48)⟩,⟨(R u127 Z3297 127),(R Z6931 u83 83),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u79 Z656 79),Z4825,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1655 u92 92),Z5420,(R Z1655 u92 92),(R Z1655 u92 92)⟩,⟨(R u113 Z2745 113),(R Z6250 u83 83),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3522,Z7106,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3764,Z7445,(R u1 Z40 1)⟩,⟨Z1027,Z4991,Z1027,Z1027⟩,⟨Z1942,(R Z5584 u60 60),Z1942,Z1942⟩,⟨(R (R Z2989 u42 42) u60 60),(R Z6662 u116 116),(R (R Z2989 u42 42) u60 60),(R (R Z2989 u42 42) u60 60)⟩⟩,⟨⟨Z300,Z4100,Z7695,Z300⟩,⟨(R Z1287 u81 81),Z5103,(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨(R (R u106 Z2187 106) u110 110),(R Z5759 u60 60),(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩,⟨Z3200,(R (R (R Z6825 u68 68) u92 92) u110 110),Z3200,Z3200⟩⟩,⟨⟨Z499,(R Z4731 u60 60),Z499,Z499⟩,⟨Z1506,(R Z5334 u86 86),Z1506,Z1506⟩,⟨(R u113 Z2532 113),Z6052,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3335,(R Z6980 u92 92),Z3335,Z3335⟩⟩,⟨⟨Z697,Z4875,Z697,Z697⟩,⟨(R u106 Z1752 106),(R Z5452 u60 60),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2778,(R Z6336 u110 110),Z2778,Z2778⟩,⟨Z3575,Z7126,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u83 83),Z3814,Z7587,(R (R Z139 u68 68) u83 83)⟩,⟨Z1086,Z5012,Z1086,Z1086⟩,⟨(R Z1975 u110 110),(R Z5630 u60 60),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u106 Z3010 106),(R Z6713 u68 68),(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨Z354,(R Z4292 u86 86),Z7732,Z354⟩,⟨(R u82 Z1322 82),Z5130,(R u82 Z1322 82),(R u82 Z1322 82)⟩,⟨Z2241,Z5795,Z2241,Z2241⟩,⟨(R u63 Z3232 63),(R Z6846 u68 68),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z544 79),Z4750,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1529,(R Z5360 u86 86),Z1529,Z1529⟩,⟨(R u113 (R u82 Z2576 82) 113),Z6098,(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩,⟨Z3393,(R Z7006 u116 116),Z3393,Z3393⟩⟩,⟨⟨(R u15 Z729 15),Z4913,(R u15 Z729 15),(R u15 Z729 15)⟩,⟨Z1809,(R Z5497 u60 60),Z1809,Z1809⟩,⟨(R u63 Z2814 63),Z6446,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3616,(R (R Z7295 u83 83) u92 92),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3849,(R Z7633 u92 92),(R u65 Z221 65)⟩,⟨(R u88 (R u84 Z1215 84) 88),Z5042,(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨(R u104 Z2066 104),Z5679,(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨Z3068,(R (R Z6736 u68 68) u92 92),Z3068,Z3068⟩⟩,⟨⟨(R u1 Z411 1),Z4423,(R Z7773 u116 116),(R u1 Z411 1)⟩,⟨(R (R Z1389 u83 83) u92 92),Z5156,(R (R Z1389 u83 83) u92 92),(R (R Z1389 u83 83) u92 92)⟩,⟨(R Z2344 u110 110),(R Z5862 u60 60),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R u127 Z3258 127),Z6890,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R (R Z612 u68 68) u92 92),(R (R Z4797 u60 60) u86 86),(R (R Z612 u68 68) u92 92),(R (R Z612 u68 68) u92 92)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5381 u86 86),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R Z2670 u20 20),Z6148,(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨Z3456,(R Z7055 u83 83),Z3456,Z3456⟩⟩,⟨⟨(R u79 Z753 79),(R Z4949 u86 86),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1834,Z5529,Z1834,Z1834⟩,⟨(R Z2880 u40 40),Z6510,(R Z2880 u40 40),(R Z2880 u40 40)⟩,⟨Z3661,(R Z7343 u83 83),Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3719,Z7422,(R u65 Z23 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4974,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1919,(R Z5557 u60 60),Z1919,Z1919⟩,⟨(R u113 Z2947 113),Z6568,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z272,Z4051,(R Z7666 u92 92),Z272⟩,⟨Z1260,(R (R Z5086 u60 60) u86 86),Z1260,Z1260⟩,⟨(R u106 Z2113 106),Z5731,(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u127 Z3166 127),(R (R Z6806 u68 68) u92 92),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R Z481 u42 42),Z4617,(R Z481 u42 42),(R Z481 u42 42)⟩,⟨Z1482,(R Z5316 u86 86),Z1482,Z1482⟩,⟨(R u49 Z2514 49),(R Z6008 u68 68),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3318,(R Z6959 u92 92),Z3318,Z3318⟩⟩,⟨⟨(R u79 Z660 79),Z4839,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5428,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2756,(R Z6260 u83 83),Z2756,Z2756⟩,⟨Z3528,(R Z7110 u92 92),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3771,(R Z7458 u116 116),(R u82 (R u65 Z67 65) 82)⟩,⟨Z1049,Z4997,Z1049,Z1049⟩,⟨(R Z1948 u40 40),Z5598,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u106 Z2994 106),Z6670,(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4116 u60 60),Z7703,(R u15 Z309 15)⟩,⟨Z1294,Z5107,Z1294,Z1294⟩,⟨(R u44 Z2192 44),Z5767,(R u44 Z2192 44),(R u44 Z2192 44)⟩,⟨Z3210,(R Z6829 u68 68),Z3210,Z3210⟩⟩,⟨⟨(R u106 Z503 106),Z4736,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1510,(R Z5339 u86 86),Z1510,Z1510⟩,⟨(R u113 (R Z2540 u81 81) 113),Z6062,(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,⟨Z3352,(R Z6989 u116 116),Z3352,Z3352⟩⟩,⟨⟨Z708,(R Z4896 u60 60),Z708,Z708⟩,⟨Z1765,Z5463,Z1765,Z1765⟩,⟨Z2790,Z6344,Z2790,Z2790⟩,⟨Z3585,Z7135,Z3585,Z3585⟩⟩⟩,⟨⟨⟨Z159,Z3826,Z7596,Z159⟩,⟨(R (R Z1099 u18 18) u24 24),Z5018,(R (R Z1099 u18 18) u24 24),(R (R Z1099 u18 18) u24 24)⟩,⟨(R (R Z2001 u40 40) u47 47),(R Z5652 u60 60),(R (R Z2001 u40 40) u47 47),(R (R Z2001 u40 40) u47 47)⟩,⟨(R u63 Z3036 63),(R (R Z6719 u68 68) u92 92),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z4328,Z7742,(R (R Z377 u24 24) u40 40)⟩,⟨(R u82 Z1332 82),Z5138,(R u82 Z1332 82),(R u82 Z1332 82)⟩,⟨(R (R u44 (R Z2266 u42 42) 44) u60 60),Z5808,(R (R u44 (R Z2266 u42 42) 44) u60 60),(R (R u44 (R Z2266 u42 42) 44) u60 60)⟩,⟨(R u63 Z3241 63),(R (R Z6860 u68 68) u116 116),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z555 79),Z4757,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1536,(R Z5364 u86 86),Z1536,Z1536⟩,⟨(R u49 Z2596 49),Z6110,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3403,(R Z7013 u116 116),Z3403,Z3403⟩⟩,⟨⟨(R (R u15 Z741 15) u47 47),(R Z4919 u60 60),(R (R u15 Z741 15) u47 47),(R (R u15 Z741 15) u47 47)⟩,⟨Z1814,(R Z5508 u60 60),Z1814,Z1814⟩,⟨(R u127 Z2834 127),(R Z6454 u92 92),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3620,(R Z7322 u83 83),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3866,(R (R Z7640 u92 92) u116 116),(R u65 Z232 65)⟩,⟨(R u88 (R u84 Z1226 84) 88),Z5048,(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨(R u104 Z2075 104),Z5701,(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨(R (R (R Z3121 u92 92) u108 108) u116 116),(R (R Z6745 u68 68) u116 116),(R (R (R Z3121 u92 92) u108 108) u116 116),(R (R (R Z3121 u92 92) u108 108) u116 116)⟩⟩,⟨⟨(R u1 Z426 1),Z4472,(R Z7805 u116 116),(R u1 Z426 1)⟩,⟨Z1397,Z5162,Z1397,Z1397⟩,⟨(R u48 Z2351 48),Z5882,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R u127 Z3263 127),(R Z6897 u110 110),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R (R (R Z616 u68 68) u92 92) u108 108),Z4807,(R (R (R Z616 u68 68) u92 92) u108 108),(R (R (R Z616 u68 68) u92 92) u108 108)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5388 u60 60) u86 86),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2700,Z6162,Z2700,Z2700⟩,⟨Z3464,(R Z7059 u83 83),Z3464,Z3464⟩⟩,⟨⟨(R u15 Z760 15),Z4954,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1871,Z5533,Z1871,Z1871⟩,⟨(R (R Z2885 u24 24) u40 40),(R Z6522 u116 116),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,⟨Z3668,(R (R Z7350 u83 83) u116 116),Z3668,Z3668⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3682,(R (R Z7359 u83 83) u116 116),(R u1 Z6 1)⟩,⟨(R u48 (R u15 Z765 15) 48),Z4961,(R u48 (R u15 Z765 15) 48),(R u48 (R u15 Z765 15) 48)⟩,⟨Z1896,(R Z5540 u60 60),Z1896,Z1896⟩,⟨(R u104 (R u88 Z2901 88) 104),Z6536,(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩⟩,⟨⟨Z247,Z3877,(R (R Z7648 u92 92) u110 110),Z247⟩,⟨Z1236,(R Z5056 u60 60),Z1236,Z1236⟩,⟨(R (R u104 Z2081 104) u112 112),Z5712,(R (R u104 Z2081 104) u112 112),(R (R u104 Z2081 104) u112 112)⟩,⟨(R u63 Z3128 63),(R (R Z6771 u68 68) u83 83),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u65 Z441 65),Z4520,(R Z7816 u116 116),(R u65 Z441 65)⟩,⟨(R (R Z1419 u20 20) u60 60),Z5178,(R (R Z1419 u20 20) u60 60),(R (R Z1419 u20 20) u60 60)⟩,⟨(R u48 Z2363 48),(R Z5960 u68 68),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨(R u63 (R u48 Z3272 48) 63),(R (R Z6920 u83 83) u92 92),(R u63 (R u48 Z3272 48) 63),(R u63 (R u48 Z3272 48) 63)⟩⟩,⟨⟨(R u15 Z622 15),Z4816,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1627 u24 24),(R Z5407 u86 86),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2731 113),(R Z6234 u83 83),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3501,(R Z7070 u92 92),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3756,(R (R Z7431 u92 92) u116 116),(R u65 Z30 65)⟩,⟨(R (R u82 (R Z915 u81 81) 82) u86 86),Z4981,(R (R u82 (R Z915 u81 81) 82) u86 86),(R (R u82 (R Z915 u81 81) 82) u86 86)⟩,⟨Z1929,Z5565,Z1929,Z1929⟩,⟨(R u113 Z2958 113),Z6608,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z291,Z4068,(R (R Z7684 u92 92) u110 110),Z291⟩,⟨Z1268,Z5092,Z1268,Z1268⟩,⟨(R u106 Z2171 106),(R Z5745 u60 60),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z3191,(R Z6816 u68 68),Z3191,Z3191⟩⟩,⟨⟨Z488,Z4676,Z488,Z488⟩,⟨Z1499,(R (R Z5325 u60 60) u86 86),Z1499,Z1499⟩,⟨(R u49 Z2524 49),(R Z6024 u68 68),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3323,Z6970,Z3323,Z3323⟩⟩,⟨⟨Z689,(R Z4857 u60 60),Z689,Z689⟩,⟨Z1712,(R Z5441 u60 60),Z1712,Z1712⟩,⟨Z2768,(R Z6288 u83 83),Z2768,Z2768⟩,⟨Z3540,(R Z7117 u92 92),Z3540,Z3540⟩⟩⟩,⟨⟨⟨Z88,Z3795,(R Z7568 u92 92),Z88⟩,⟨(R (R Z1070 u81 81) u86 86),Z5003,(R (R Z1070 u81 81) u86 86),(R (R Z1070 u81 81) u86 86)⟩,⟨Z1956,(R Z5606 u60 60),Z1956,Z1956⟩,⟨Z3002,(R Z6700 u110 110),Z3002,Z3002⟩⟩,⟨⟨(R u79 Z340 79),(R Z4184 u60 60),(R Z7720 u116 116),(R u79 Z340 79)⟩,⟨Z1307,Z5114,Z1307,Z1307⟩,⟨Z2229,Z5780,Z2229,Z2229⟩,⟨Z3221,(R (R Z6836 u68 68) u116 116),Z3221,Z3221⟩⟩,⟨⟨(R u15 Z513 15),Z4741,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1515,(R Z5349 u86 86),Z1515,Z1515⟩,⟨(R u49 Z2546 49),Z6080,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3372,Z6995,Z3372,Z3372⟩⟩,⟨⟨(R Z719 u110 110),Z4906,(R Z719 u110 110),(R Z719 u110 110)⟩,⟨Z1789,Z5472,Z1789,Z1789⟩,⟨(R Z2802 u86 86),Z6428,(R Z2802 u86 86),(R Z2802 u86 86)⟩,⟨Z3593,Z7150,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R Z167 u20 20),Z3832,(R Z7619 u110 110),(R Z167 u20 20)⟩,⟨(R Z1153 u24 24),Z5024,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u104 Z2010 104),(R Z5661 u60 60),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u127 Z3050 127),(R Z6725 u68 68),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z4404,Z7757,(R u104 (R u88 Z389 88) 104)⟩,⟨Z1349,(R Z5146 u60 60),Z1349,Z1349⟩,⟨(R Z2316 u47 47),(R Z5816 u60 60),(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨(R u127 Z3251 127),(R (R Z6880 u68 68) u110 110),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z567,Z4767,Z567,Z567⟩,⟨(R Z1547 u86 86),(R Z5372 u86 86),(R Z1547 u86 86),(R Z1547 u86 86)⟩,⟨(R u49 Z2610 49),Z6126,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3417,Z7025,Z3417,Z3417⟩⟩,⟨⟨(R u79 Z746 79),(R Z4940 u86 86),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1821,(R Z5519 u60 60),Z1821,Z1821⟩,⟨(R u127 Z2849 127),(R (R Z6482 u92 92) u116 116),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3639,(R (R Z7333 u83 83) u92 92),Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3697,(R (R Z7393 u83 83) u110 110),(R u1 Z10 1)⟩,⟨(R u79 Z785 79),Z4966,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1901,Z5546,Z1901,Z1901⟩,⟨(R u49 Z2921 49),Z6548,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z261,Z3881,(R (R Z7656 u92 92) u110 110),Z261⟩,⟨Z1242,(R Z5077 u86 86),Z1242,Z1242⟩,⟨Z2102,Z5717,Z2102,Z2102⟩,⟨(R u127 Z3152 127),(R (R Z6778 u68 68) u83 83),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u65 Z450 65),Z4544,Z7842,(R u65 Z450 65)⟩,⟨Z1465,Z5186,Z1465,Z1465⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z5978 u68 68),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3292 127),(R (R Z6928 u83 83) u110 110),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z646 79),Z4821,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R Z1631 u24 24),(R (R Z5415 u60 60) u86 86),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2739 113),(R (R Z6246 u83 83) u92 92),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3517,Z7097,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3761,(R Z7440 u110 110),(R u1 Z36 1)⟩,⟨Z1023,Z4988,Z1023,Z1023⟩,⟨Z1933,Z5578,Z1933,Z1933⟩,⟨(R (R Z2986 u42 42) u60 60),Z6624,(R (R Z2986 u42 42) u60 60),(R (R Z2986 u42 42) u60 60)⟩⟩,⟨⟨(R Z297 u86 86),Z4087,Z7689,(R Z297 u86 86)⟩,⟨(R Z1283 u81 81),(R Z5100 u60 60),(R Z1283 u81 81),(R Z1283 u81 81)⟩,⟨(R (R (R u106 Z2184 106) u108 108) u110 110),(R Z5752 u60 60),(R (R (R u106 Z2184 106) u108 108) u110 110),(R (R (R u106 Z2184 106) u108 108) u110 110)⟩,⟨Z3197,(R (R Z6820 u68 68) u92 92),Z3197,Z3197⟩⟩,⟨⟨(R u106 Z495 106),Z4708,(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1503,(R Z5329 u86 86),Z1503,Z1503⟩,⟨(R u113 Z2528 113),(R Z6038 u83 83),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3327,(R Z6976 u92 92),Z3327,Z3327⟩⟩,⟨⟨Z693,(R Z4866 u60 60),Z693,Z693⟩,⟨(R Z1736 u42 42),Z5448,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2774,Z6310,Z2774,Z2774⟩,⟨Z3555,Z7122,Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3810,(R Z7577 u92 92),(R u1 Z104 1)⟩,⟨(R Z1075 u81 81),Z5009,(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨(R u104 Z1963 104),Z5616,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u106 Z3007 106),(R Z6708 u116 116),(R u106 Z3007 106),(R u106 Z3007 106)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4259 u86 86),(R Z7729 u110 110),(R u79 Z346 79)⟩,⟨(R u82 Z1319 82),Z5126,(R u82 Z1319 82),(R u82 Z1319 82)⟩,⟨(R Z2237 u108 108),Z5787,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R Z3227 u110 110),(R Z6840 u68 68),(R Z3227 u110 110),(R Z3227 u110 110)⟩⟩,⟨⟨(R u15 Z531 15),Z4746,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1519,(R Z5353 u86 86),Z1519,Z1519⟩,⟨(R u113 Z2573 113),(R Z6092 u116 116),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3378,Z7000,Z3378,Z3378⟩⟩,⟨⟨(R Z723 u110 110),Z4910,(R Z723 u110 110),(R Z723 u110 110)⟩,⟨Z1799,Z5483,Z1799,Z1799⟩,⟨Z2806,Z6442,Z2806,Z2806⟩,⟨Z3613,(R Z7170 u116 116),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3845,(R Z7630 u116 116),(R u1 Z211 1)⟩,⟨(R Z1181 u83 83),Z5033,(R Z1181 u83 83),(R Z1181 u83 83)⟩,⟨(R u104 Z2060 104),(R Z5670 u60 60),(R u104 Z2060 104),(R u104 Z2060 104)⟩,⟨(R u127 Z3061 127),(R Z6730 u68 68),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),Z4417,(R Z7766 u116 116),(R u104 (R u88 Z399 88) 104)⟩,⟨Z1357,Z5152,Z1357,Z1357⟩,⟨Z2341,(R Z5837 u60 60),Z2341,Z2341⟩,⟨(R u127 Z3255 127),(R Z6885 u83 83),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u44 Z580 44),(R Z4789 u86 86),(R u44 Z580 44),(R u44 Z580 44)⟩,⟨(R Z1551 u86 86),(R Z5377 u86 86),(R Z1551 u86 86),(R Z1551 u86 86)⟩,⟨Z2659,Z6136,Z2659,Z2659⟩,⟨Z3452,(R Z7034 u116 116),Z3452,Z3452⟩⟩,⟨⟨(R u79 Z750 79),(R Z4944 u86 86),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1828,Z5523,Z1828,Z1828⟩,⟨Z2859,(R Z6492 u92 92),Z2859,Z2859⟩,⟨Z3647,(R (R (R Z7340 u83 83) u92 92) u116 116),Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3706,(R Z7397 u83 83),(R u65 Z19 65)⟩,⟨(R u79 Z790 79),Z4970,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨Z1912,Z5553,Z1912,Z1912⟩,⟨(R u113 Z2940 113),Z6562,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z268,(R Z4044 u60 60),(R (R Z7663 u92 92) u110 110),Z268⟩,⟨Z1256,(R Z5082 u86 86),Z1256,Z1256⟩,⟨(R Z2108 u42 42),(R Z5723 u60 60),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u127 Z3163 127),(R Z6784 u68 68),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z460,Z4579,Z460,Z460⟩,⟨Z1478,(R Z5313 u86 86),Z1478,Z1478⟩,⟨(R u49 Z2509 49),(R Z5990 u68 68),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3299 127),(R Z6934 u92 92),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u79 Z657 79),Z4827,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5422,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2750,(R Z6252 u83 83),Z2750,Z2750⟩,⟨Z3524,(R Z7107 u92 92),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3765,(R Z7450 u116 116),(R u1 Z42 1)⟩,⟨Z1038,Z4992,Z1038,Z1038⟩,⟨Z1943,Z5585,Z1943,Z1943⟩,⟨(R Z2990 u42 42),(R Z6664 u116 116),(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R u15 Z302 15),Z4104,Z7696,(R u15 Z302 15)⟩,⟨Z1288,Z5104,Z1288,Z1288⟩,⟨(R (R (R u106 Z2188 106) u108 108) u110 110),Z5760,(R (R (R u106 Z2188 106) u108 108) u110 110),(R (R (R u106 Z2188 106) u108 108) u110 110)⟩,⟨Z3201,(R (R (R Z6826 u68 68) u92 92) u116 116),Z3201,Z3201⟩⟩,⟨⟨(R u106 Z500 106),(R Z4732 u60 60),(R u106 Z500 106),(R u106 Z500 106)⟩,⟨Z1507,(R Z5335 u86 86),Z1507,Z1507⟩,⟨(R u113 Z2534 113),(R Z6054 u92 92),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3337,(R Z6981 u92 92),Z3337,Z3337⟩⟩,⟨⟨Z702,(R Z4881 u60 60),Z702,Z702⟩,⟨(R u106 Z1753 106),Z5453,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨Z2779,(R Z6338 u116 116),Z2779,Z2779⟩,⟨Z3578,Z7127,Z3578,Z3578⟩⟩⟩,⟨⟨⟨Z148,Z3816,(R Z7593 u110 110),Z148⟩,⟨Z1096,Z5013,Z1096,Z1096⟩,⟨Z1977,Z5631,Z1977,Z1977⟩,⟨Z3013,(R (R Z6715 u68 68) u83 83),Z3013,Z3013⟩⟩,⟨⟨Z364,(R (R Z4305 u60 60) u86 86),Z7733,Z364⟩,⟨(R u82 Z1323 82),Z5135,(R u82 Z1323 82),(R u82 Z1323 82)⟩,⟨(R u48 (R u44 Z2247 44) 48),Z5802,(R u48 (R u44 Z2247 44) 48),(R u48 (R u44 Z2247 44) 48)⟩,⟨(R u63 Z3234 63),(R Z6847 u68 68),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z545 79),(R Z4752 u86 86),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1530,(R (R Z5361 u60 60) u86 86),Z1530,Z1530⟩,⟨(R u113 (R u82 Z2577 82) 113),Z6100,(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩,⟨Z3395,Z7007,Z3395,Z3395⟩⟩,⟨⟨(R u15 Z732 15),Z4915,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1810,Z5498,Z1810,Z1810⟩,⟨(R u63 Z2815 63),Z6448,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3617,(R Z7296 u83 83),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3854,(R Z7635 u92 92),(R u65 Z225 65)⟩,⟨(R u88 Z1216 88),Z5044,(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨(R u104 Z2068 104),Z5686,(R u104 Z2068 104),(R u104 Z2068 104)⟩,⟨(R (R Z3118 u108 108) u116 116),(R Z6737 u68 68),(R (R Z3118 u108 108) u116 116),(R (R Z3118 u108 108) u116 116)⟩⟩,⟨⟨(R u1 Z414 1),Z4448,Z7774,(R u1 Z414 1)⟩,⟨(R Z1390 u92 92),Z5157,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R Z2345 u110 110),(R Z5866 u60 60),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R u127 Z3259 127),Z6891,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R (R Z613 u68 68) u108 108),Z4799,(R (R Z613 u68 68) u108 108),(R (R Z613 u68 68) u108 108)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5384 u86 86),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R (R Z2671 u20 20) u60 60),(R Z6156 u110 110),(R (R Z2671 u20 20) u60 60),(R (R Z2671 u20 20) u60 60)⟩,⟨Z3458,(R (R Z7056 u83 83) u92 92),Z3458,Z3458⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z4950 u60 60) u86 86),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u44 Z1838 44),(R Z5530 u60 60),(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R (R Z2882 u24 24) u40 40),Z6512,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,⟨Z3663,(R Z7344 u83 83),Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3726,(R Z7423 u92 92),(R u65 Z24 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4976,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1920,Z5558,Z1920,Z1920⟩,⟨(R u113 Z2952 113),Z6572,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z275,(R Z4057 u86 86),(R (R Z7674 u92 92) u110 110),Z275⟩,⟨Z1262,(R Z5087 u86 86),Z1262,Z1262⟩,⟨(R u106 Z2115 106),Z5740,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨Z3177,(R Z6807 u68 68),Z3177,Z3177⟩⟩,⟨⟨(R Z482 u42 42),Z4620,(R Z482 u42 42),(R Z482 u42 42)⟩,⟨Z1494,(R Z5317 u86 86),Z1494,Z1494⟩,⟨(R u49 Z2515 49),(R (R Z6016 u68 68) u110 110),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3319,Z6960,Z3319,Z3319⟩⟩,⟨⟨Z669,(R Z4847 u60 60),Z669,Z669⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5429 u60 60),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2757,(R Z6272 u83 83),Z2757,Z2757⟩,⟨Z3531,(R Z7112 u92 92),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3773,(R Z7464 u110 110),(R u65 Z68 65)⟩,⟨Z1063,Z4999,Z1063,Z1063⟩,⟨(R Z1950 u40 40),Z5599,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨Z2995,Z6672,Z2995,Z2995⟩⟩,⟨⟨(R u15 Z320 15),Z4120,(R Z7708 u110 110),(R u15 Z320 15)⟩,⟨Z1295,Z5109,Z1295,Z1295⟩,⟨(R u44 Z2193 44),Z5774,(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨Z3212,(R Z6830 u68 68),Z3212,Z3212⟩⟩,⟨⟨(R u106 Z504 106),Z4737,(R u106 Z504 106),(R u106 Z504 106)⟩,⟨Z1511,(R Z5340 u86 86),Z1511,Z1511⟩,⟨Z2541,Z6064,Z2541,Z2541⟩,⟨Z3353,Z6990,Z3353,Z3353⟩⟩,⟨⟨Z709,Z4897,Z709,Z709⟩,⟨Z1785,Z5467,Z1785,Z1785⟩,⟨Z2793,(R Z6402 u92 92),Z2793,Z2793⟩,⟨Z3586,Z7136,Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3827,(R Z7601 u110 110),(R Z162 u20 20)⟩,⟨(R Z1100 u24 24),(R Z5019 u60 60),(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨(R (R Z2002 u40 40) u47 47),Z5653,(R (R Z2002 u40 40) u47 47),(R (R Z2002 u40 40) u47 47)⟩,⟨(R u63 Z3037 63),(R Z6720 u68 68),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z4348,(R Z7744 u110 110),(R (R Z378 u24 24) u40 40)⟩,⟨(R u82 Z1334 82),Z5139,(R u82 Z1334 82),(R u82 Z1334 82)⟩,⟨Z2295,(R Z5809 u60 60),Z2295,Z2295⟩,⟨(R u63 (R Z3247 u47 47) 63),(R Z6861 u68 68),(R u63 (R Z3247 u47 47) 63),(R u63 (R Z3247 u47 47) 63)⟩⟩,⟨⟨(R u79 Z556 79),Z4758,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1538,(R Z5365 u86 86),Z1538,Z1538⟩,⟨(R u49 Z2597 49),Z6112,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3410,Z7014,Z3410,Z3410⟩⟩,⟨⟨(R u79 Z742 79),Z4920,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1815,Z5511,Z1815,Z1815⟩,⟨(R u127 Z2837 127),(R Z6456 u92 92),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3632,(R (R Z7328 u83 83) u110 110),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3868,(R Z7641 u92 92),(R u65 Z237 65)⟩,⟨(R u88 (R u84 Z1227 84) 88),(R Z5049 u60 60),(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨(R (R u104 Z2077 104) u112 112),(R Z5705 u60 60),(R (R u104 Z2077 104) u112 112),(R (R u104 Z2077 104) u112 112)⟩,⟨(R (R (R Z3122 u92 92) u108 108) u116 116),(R Z6746 u68 68),(R (R (R Z3122 u92 92) u108 108) u116 116),(R (R (R Z3122 u92 92) u108 108) u116 116)⟩⟩,⟨⟨Z429,Z4492,Z7806,Z429⟩,⟨Z1400,(R Z5163 u60 60),Z1400,Z1400⟩,⟨(R u48 Z2352 48),(R Z5938 u110 110),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3264,(R Z6898 u116 116),Z3264,Z3264⟩⟩,⟨⟨(R (R (R Z617 u68 68) u92 92) u108 108),(R Z4811 u60 60),(R (R (R Z617 u68 68) u92 92) u108 108),(R (R (R Z617 u68 68) u92 92) u108 108)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5389 u86 86),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2706 49),Z6164,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3465,(R (R Z7064 u83 83) u110 110),Z3465,Z3465⟩⟩,⟨⟨(R u15 Z761 15),Z4955,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1873,Z5534,Z1873,Z1873⟩,⟨(R u104 Z2888 104),(R Z6524 u116 116),(R u104 Z2888 104),(R u104 Z2888 104)⟩,⟨Z3670,(R Z7351 u83 83),Z3670,Z3670⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36638 ok36638)
