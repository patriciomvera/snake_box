import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1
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
private def s32648 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3473723) (lf 8707908152260916215888) (lf 90117)) (node (lf 1564823) (lf 1134992876326060048) (lf 1564823) (lf 1564823)) (node (lf 120410416439435) (lf 927841584031465526) (lf 120410416439435) (lf 120410416439435)) (node (lf 139104127639757) (lf 8707773004689676255240) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 1677860873) (lf 3457393) (lf 1677860873) (lf 1677860873)) (node (lf 1548429) (lf 702645112269930520) (lf 1548429) (lf 1548429)) (node (lf 53331750412305) (lf 1117015860944175200) (lf 53331750412305) (lf 53331750412305)) (node (lf 16980549813) (lf 936830091722522644) (lf 16980549813) (lf 16980549813))) (node (node (lf 3422773267) (lf 918817891968114712) (lf 3422773267) (lf 3422773267)) (node (lf 9076653869361651925158) (lf 981870486713909276) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1794253) (lf 12819185706) (lf 1794253) (lf 1794253)) (node (lf 68727329366077) (lf 1062977062656868388) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 101715631349909) (lf 100066497790006) (lf 101715631349909) (lf 101715631349909)) (node (lf 516143) (lf 117653516058670) (lf 516143) (lf 516143)) (node (lf 7315693605) (lf 7453115184498247565320) (lf 7315693605) (lf 7315693605)) (node (lf 3416479) (lf 103366441533496) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1597575) (lf 3162439) (lf 1597575) (lf 1597575)) (node (lf 123156108116120) (lf 119858847760400) (lf 123156108116120) (lf 123156108116120)) (node (lf 59928820162573) (lf 1135007169977909302) (lf 59928820162573) (lf 59928820162573)) (node (lf 131407344877774) (lf 81373255860236) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 11476787339) (lf 3391869) (lf 11476787339) (lf 11476787339)) (node (lf 11289920815357025861650) (lf 927840489486008344) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 15034097868) (lf 12818907144) (lf 15034097868) (lf 15034097868)) (node (lf 16577880279) (lf 107762072190996) (lf 16577880279) (lf 16577880279))) (node (node (lf 10182728842672787832836) (lf 918823944650850332) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 12416639129) (lf 7527091322972686172188) (lf 12416639129) (lf 12416639129)) (node (lf 1135030266031079580) (lf 882810542942093372) (lf 1135030266031079580) (lf 1135030266031079580)) (node (lf 16980484285) (lf 9002902911963730853926) (lf 16980484285) (lf 16980484285))) (node (node (lf 6107389979) (lf 117658683621440) (lf 6107389979) (lf 6107389979)) (node (lf 1663171) (lf 1117015860944044078) (lf 1663171) (lf 1663171)) (node (lf 7986798631) (lf 8559955857719852957704) (lf 7986798631) (lf 7986798631)) (node (lf 3293461) (lf 7674728343549600366652) (lf 3293461) (lf 3293461)))) (node (node (node (lf 4630683653) (lf 3539279) (lf 4630683653) (lf 4630683653)) (node (lf 56628540203047) (lf 112155286831120) (lf 56628540203047) (lf 56628540203047)) (node (lf 130306155323589) (lf 981896874993221696) (lf 130306155323589) (lf 130306155323589)) (node (lf 8255332403) (lf 6936777489418304241676) (lf 8255332403) (lf 8255332403))) (node (node (lf 9887797112474035109892) (lf 112161125400643) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 103916265447603) (lf 837753097870065688) (lf 103916265447603) (lf 103916265447603)) (node (lf 1728661) (lf 909804096918732812) (lf 1728661) (lf 1728661)) (node (lf 136905775554793) (lf 846770192460890148) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 12147925125) (lf 4496818222) (lf 12147925125) (lf 12147925125)) (node (lf 94905178124558541550600218) (lf 8265060165114212745244) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 17248821457) (lf 1044943978019749958) (lf 17248821457) (lf 17248821457)) (node (lf 2023663) (lf 8560172049193664806954) (lf 2023663) (lf 2023663))) (node (node (lf 33537319477261) (lf 1135020366734786638) (lf 33537319477261) (lf 33537319477261)) (node (lf 1035945575865442498) (lf 102266661896250) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 13282196226605860044900) (lf 7453250292487068925960) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3178789) (lf 108864805060676) (lf 3178789) (lf 3178789)))) (node (node (node (lf 4765048839) (lf 3490145) (lf 4765048839) (lf 4765048839)) (node (lf 1400875) (lf 1008923970718318608) (lf 1400875) (lf 1400875)) (node (lf 114912858267791) (lf 8043708269816829296716) (lf 114912858267791) (lf 114912858267791)) (node (lf 1675405039932162148) (lf 8560172032700990390284) (lf 1675405039932162148) (lf 1675405039932162148))) (node (node (lf 13892706439) (lf 117658683621392) (lf 13892706439) (lf 13892706439)) (node (lf 31339772796967) (lf 9150503878454858579992) (lf 31339772796967) (lf 31339772796967)) (node (lf 1108007568553951382) (lf 9932890132) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 8389615675) (lf 936856480001851428) (lf 8389615675) (lf 8389615675))) (node (node (lf 14429642899) (lf 117660831875158) (lf 14429642899) (lf 14429642899)) (node (lf 1423172670715281436) (lf 12080513070) (lf 1423172670715281436) (lf 1423172670715281436)) (node (lf 1925351) (lf 15570821224) (lf 1925351) (lf 1925351)) (node (lf 116061638501487749844697152) (lf 7305793456577180106802) (lf 116061638501487749844697152) (lf 116061638501487749844697152))) (node (node (lf 6936696433977169445004) (lf 83567178874896) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1477237857751433224) (lf 113261778174030) (lf 1477237857751433224) (lf 1477237857751433224)) (node (lf 16040943787) (lf 7674674271766769500168) (lf 16040943787) (lf 16040943787)) (node (lf 3326251) (lf 115462009143366) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 548871) (lf 3350935) (lf 129757942218856) (lf 548871)) (node (lf 2214830097) (lf 4295344144) (lf 2214830097) (lf 2214830097)) (node (lf 8634004080183119200394) (lf 1116992771199598646) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16980484325) (lf 9002947931467330224136) (lf 16980484325) (lf 16980484325))) (node (node (lf 83572078723204) (lf 3178869) (lf 83572078723204) (lf 83572078723204)) (node (lf 129754989936780) (lf 819738698689396760) (lf 129754989936780) (lf 129754989936780)) (node (lf 5436448785) (lf 127556167467103) (lf 5436448785) (lf 5436448785)) (node (lf 8121147495) (lf 7231871355800711905300) (lf 8121147495) (lf 8121147495))) (node (node (lf 10403094675) (lf 89620399128600) (lf 10403094675) (lf 10403094675)) (node (lf 1515577) (lf 1134992876326207516) (lf 1515577) (lf 1515577)) (node (lf 14698520733) (lf 846774592856358962) (lf 14698520733) (lf 14698520733)) (node (lf 14020102025499227553852) (lf 97867675353126) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 828750302635278484) (lf 927843788759089210) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 11806208975238779568160) (lf 136347495432238) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 15906709733) (lf 8559919828922833928200) (lf 15906709733) (lf 15906709733)) (node (lf 3211529) (lf 8560172056890246201400) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1335443) (lf 3539273) (lf 1335443) (lf 1335443)) (node (lf 352291) (lf 138550545711120) (lf 352291) (lf 352291)) (node (lf 12249124497688531337228) (lf 1008908577555349562) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 111225898279995991999184976) (lf 936825693676011532) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 13624500363) (lf 3539325) (lf 13624500363) (lf 13624500363)) (node (lf 133602945179827) (lf 1116991673835913240) (lf 133602945179827) (lf 133602945179827)) (node (lf 12470404365078690807826) (lf 1098983321566609416) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 16577650871) (lf 8560181044298291658772) (lf 16577650871) (lf 16577650871))) (node (node (lf 1243008891927830532) (lf 981874339434151964) (lf 1243008891927830532) (lf 1243008891927830532)) (node (lf 16711622837) (lf 7527109337371195686940) (lf 16711622837) (lf 16711622837)) (node (lf 778327) (lf 1098983325056270396) (lf 778327) (lf 778327)) (node (lf 1056863) (lf 114360350015526) (lf 1056863) (lf 1056863))) (node (node (lf 14698127515) (lf 136350381572160) (lf 14698127515) (lf 14698127515)) (node (lf 15369609413) (lf 1135043453861691438) (lf 15369609413) (lf 15369609413)) (node (lf 15638257863) (lf 882780298319003656) (lf 15638257863) (lf 15638257863)) (node (lf 3490073) (lf 108864268189756) (lf 3490073) (lf 3490073)))) (node (node (node (lf 13221568645) (lf 3277139) (lf 13221568645) (lf 13221568645)) (node (lf 10847144912192639614982) (lf 7516717072) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 15906480325) (lf 1135019264605519936) (lf 15906480325) (lf 15906480325)) (node (lf 16443662547) (lf 7674674273965792755724) (lf 16443662547) (lf 16443662547))) (node (node (lf 10537246853) (lf 138549404860483) (lf 10537246853) (lf 10537246853)) (node (lf 134702859460787) (lf 9297996766251510611992) (lf 134702859460787) (lf 134702859460787)) (node (lf 2007237) (lf 9395757068) (lf 2007237) (lf 2007237)) (node (lf 141303956283577) (lf 909824986230177828) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 1677910023) (lf 7516569635) (lf 1677910023) (lf 1677910023)) (node (lf 102816351084699) (lf 963856089681149980) (lf 102816351084699) (lf 102816351084699)) (node (lf 876645) (lf 1044946177043005514) (lf 876645) (lf 876645)) (node (lf 9445859000902036996286) (lf 111062083518506) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 10478020867438799962132) (lf 1117012565295038554) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 5436399685) (lf 113261777895488) (lf 5436399685) (lf 5436399685)) (node (lf 1925227) (lf 8707628889501600137224) (lf 1925227) (lf 1925227)) (node (lf 3309861) (lf 8707773037675025088580) (lf 3309861) (lf 3309861)))) (node (node (node (lf 11208302727) (lf 3228003) (lf 11208302727) (lf 11208302727)) (node (lf 10994736874783047434250) (lf 123152819290128) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 8191291231262545068174) (lf 981896876469731404) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16712114419) (lf 7674755338759085572108) (lf 16712114419) (lf 16712114419))) (node (node (lf 44531361882121) (lf 7516741648) (lf 44531361882121) (lf 44531361882121)) (node (lf 65424767508503) (lf 9150548914451132366872) (lf 65424767508503) (lf 65424767508503)) (node (lf 12765696389844703002698) (lf 108864469516324) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 16980599019) (lf 1098986069003108388) (lf 16980599019) (lf 16980599019))) (node (node (lf 7896026202252887867526) (lf 12080930928) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 103916399665309) (lf 918834384642424878) (lf 103916399665309) (lf 103916399665309)) (node (lf 1990891) (lf 15838576735) (lf 1990891) (lf 1990891)) (node (lf 141304157634784) (lf 8560181060790966075442) (lf 141304157634784) (lf 141304157634784))) (node (node (lf 221199) (lf 1008889885857349648) (lf 221199) (lf 221199)) (node (lf 50032947060747) (lf 119858847940698) (lf 50032947060747) (lf 50032947060747)) (node (lf 9224444023324234301610) (lf 103363220307976) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3522863) (lf 114362765934666) (lf 3522863) (lf 3522863))))) (node (node (node (node (lf 1106053) (lf 3473729) (lf 1106053) (lf 1106053)) (node (lf 4362346521) (lf 7516569616) (lf 4362346521) (lf 4362346521)) (node (lf 44535388921925) (lf 9150503894947532996662) (lf 44535388921925) (lf 44535388921925)) (node (lf 7584211051) (lf 127552476479496) (lf 7584211051) (lf 7584211051))) (node (node (lf 5033271307) (lf 3252619) (lf 5033271307) (lf 5033271307)) (node (lf 11142328850567594852390) (lf 1008889885857529880) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 7584096337) (lf 666607518017028104) (lf 7584096337) (lf 7584096337)) (node (lf 7986896951) (lf 93468420816916) (lf 7986896951) (lf 7986896951))) (node (node (lf 14161207443) (lf 98966515769372) (lf 14161207443) (lf 14161207443)) (node (lf 66524816023577) (lf 918833290499686428) (lf 66524816023577) (lf 66524816023577)) (node (lf 1843357) (lf 860290895269298232) (lf 1843357) (lf 1843357)) (node (lf 16980598973) (lf 7453331373773036159014) (lf 16980598973) (lf 16980598973))) (node (node (lf 1269787) (lf 102265521045562) (lf 1269787) (lf 1269787)) (node (lf 11806492703664705568800) (lf 981896874993221678) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 15906676933) (lf 6272559592575707807752) (lf 15906676933) (lf 15906676933)) (node (lf 3326221) (lf 111063023042616) (lf 3326221) (lf 3326221)))) (node (node (node (lf 872488965) (lf 3293515) (lf 872488965) (lf 872488965)) (node (lf 1466531) (lf 1008906378532012048) (lf 1466531) (lf 1466531)) (node (lf 114912724082829) (lf 8265060181606887161914) (lf 114912724082829) (lf 114912724082829)) (node (lf 13577380161132323209296) (lf 6789149493632830849036) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 42332338626571) (lf 3473791) (lf 42332338626571) (lf 42332338626571)) (node (lf 133603213631667) (lf 7527091320773662916632) (lf 133603213631667) (lf 133603213631667)) (node (lf 16309215443) (lf 860280996711710732) (lf 16309215443) (lf 16309215443)) (node (lf 66528440295481) (lf 8560226080294565445652) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 12147925139) (lf 1116982328255512604) (lf 12147925139) (lf 12147925139)) (node (lf 1531963) (lf 918820090991345692) (lf 1531963) (lf 1531963)) (node (lf 1827031) (lf 13154902084) (lf 1827031) (lf 1827031)) (node (lf 909407) (lf 129753513033766) (lf 909407) (lf 909407))) (node (node (lf 14698111115) (lf 1008918477656555596) (lf 14698111115) (lf 14698111115)) (node (lf 1630279) (lf 981884786405228598) (lf 1630279) (lf 1630279)) (node (lf 16577781959) (lf 1044909887320260616) (lf 16577781959) (lf 16577781959)) (node (lf 3473693) (lf 9002920938456868274236) (lf 3473693) (lf 3473693)))) (node (node (node (lf 882786900221427845) (lf 3391835) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 1515687) (lf 963882476215304208) (lf 1515687) (lf 1515687)) (node (lf 1695823) (lf 1117012562409111616) (lf 1695823) (lf 1695823)) (node (lf 16846315731) (lf 7453331359479384997900) (lf 16846315731) (lf 16846315731))) (node (node (lf 1171471) (lf 12080930832) (lf 1171471) (lf 1171471)) (node (lf 134702591025301) (lf 981868287690801176) (lf 134702591025301) (lf 134702591025301)) (node (lf 134154513055892) (lf 1062954524816015372) (lf 134154513055892) (lf 134154513055892)) (node (lf 9445854497302812360888) (lf 909828284765110308) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 3691175943) (lf 138549404860462) (lf 3691175943) (lf 3691175943)) (node (lf 9224227824150620029082) (lf 1134992876326748188) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 942187) (lf 13959422032) (lf 942187) (lf 942187)) (node (lf 8658067553) (lf 129753781469226) (lf 8658067553) (lf 8658067553))) (node (node (lf 10537361549) (lf 1135030262339436640) (lf 10537361549) (lf 10537361549)) (node (lf 5436399625) (lf 136351522422848) (lf 5436399625) (lf 5436399625)) (node (lf 7449960491) (lf 7453286321284087955464) (lf 7449960491) (lf 7449960491)) (node (lf 3227943) (lf 115461874925636) (lf 3227943) (lf 3227943)))) (node (node (node (lf 11208417415) (lf 3178861) (lf 11208417415) (lf 11208417415)) (node (lf 15771984011) (lf 1135043453861691408) (lf 15771984011) (lf 15771984011)) (node (lf 1712209) (lf 1117004865827897420) (lf 1712209) (lf 1712209)) (node (lf 16443662517) (lf 8560226075896518934540) (lf 16443662517) (lf 16443662517))) (node (node (lf 10035389081661512728584) (lf 734172511369134104) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 65424633159703) (lf 1116976278525575192) (lf 65424633159703) (lf 65424633159703)) (node (lf 14698569883) (lf 1564708) (lf 14698569883) (lf 14698569883)) (node (lf 16846250203) (lf 13556596772) (lf 16846250203) (lf 16846250203))) (node (node (lf 31337759301641) (lf 138550546030716) (lf 31337759301641) (lf 31337759301641)) (node (lf 12685058205) (lf 1135007169977434158) (lf 12685058205) (lf 12685058205)) (node (lf 8929278100447367282850) (lf 1099005865245966440) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3227907) (lf 114361155321906) (lf 3227907) (lf 3227907))) (node (node (lf 1319067) (lf 85764994203664) (lf 1319067) (lf 1319067)) (node (lf 99740291179273090748661770) (lf 1135030263480287328) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 68726792478797) (lf 107761266884616) (lf 68726792478797) (lf 68726792478797)) (node (lf 3277107) (lf 127556905664586) (lf 3277107) (lf 3277107))))) (node (node (node (node (lf 1597573) (lf 3178821) (lf 1597573) (lf 1597573)) (node (lf 6510092321) (lf 102266661453840) (lf 6510092321) (lf 6510092321)) (node (lf 42336231399437) (lf 9150566945342316298294) (lf 42336231399437) (lf 42336231399437)) (node (lf 7449927727) (lf 666609713080860684) (lf 7449927727) (lf 7449927727))) (node (node (lf 9597722763) (lf 3539321) (lf 9597722763) (lf 9597722763)) (node (lf 32439284424723) (lf 819754098428919832) (lf 32439284424723) (lf 32439284424723)) (node (lf 123709085573325) (lf 882810539452432392) (lf 123709085573325) (lf 123709085573325)) (node (lf 16712130803) (lf 103364025614356) (lf 16712130803) (lf 16712130803))) (node (node (lf 7748434236364146507923) (lf 837759151358033948) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1405189058732695576) (lf 98966516400156) (lf 1405189058732695576) (lf 1405189058732695576)) (node (lf 2072781) (lf 12819300408) (lf 2072781) (lf 2072781)) (node (lf 17249050813) (lf 107763280150566) (lf 17249050813) (lf 17249050813))) (node (node (lf 6107144219) (lf 112161125400640) (lf 6107144219) (lf 6107144219)) (node (lf 614467) (lf 1135019264605519918) (lf 614467) (lf 614467)) (node (lf 7986815079) (lf 7453151213295266594824) (lf 7986815079) (lf 7986815079)) (node (lf 3457297) (lf 127555697705016) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1409392645) (lf 3457357) (lf 1409392645) (lf 1409392645)) (node (lf 1315106069256880132) (lf 102258876825616) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 15906480331) (lf 9298167921729048674362) (lf 15906480331) (lf 15906480331)) (node (lf 8255348851) (lf 91268860657676) (lf 8255348851) (lf 8255348851))) (node (node (lf 42333143965709) (lf 10939293712) (lf 42333143965709) (lf 42333143965709)) (node (lf 8929061901273753084066) (lf 8264961083723387158552) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 133605361377491) (lf 882810539720867852) (lf 133605361377491) (lf 133605361377491)) (node (lf 13872528070710259515448) (lf 8707908119275567382548) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 99516071190661) (lf 100066497314862) (lf 99516071190661) (lf 99516071190661)) (node (lf 32439015923739) (lf 1116978477548437532) (lf 32439015923739) (lf 32439015923739)) (node (lf 1585320401457250336) (lf 1098986074036666436) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 2105583) (lf 7674692304856976687146) (lf 2105583) (lf 2105583))) (node (node (lf 15944730714125) (lf 1135019267223158860) (lf 15944730714125) (lf 15944730714125)) (node (lf 98531217821735768159698950) (lf 1135007173736103990) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1908841) (lf 8560036922513145774088) (lf 1908841) (lf 1908841)) (node (lf 3440927) (lf 127555966140476) (lf 3440927) (lf 3440927)))) (node (node (node (lf 2617319431) (lf 3375457) (lf 2617319431) (lf 2617319431)) (node (lf 1515657) (lf 1117004865827602448) (lf 1515657) (lf 1515657)) (node (lf 114912858300615) (lf 136347495825472) (lf 114912858300615) (lf 114912858300615)) (node (lf 2007157) (lf 7305793435686459179020) (lf 2007157) (lf 2007157))) (node (node (lf 3154239499) (lf 4496818192) (lf 3154239499) (lf 3154239499)) (node (lf 1098979476296319124) (lf 1134990677303099416) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 118211661586583) (lf 882810540257738772) (lf 118211661586583) (lf 118211661586583)) (node (lf 1153058410180968632) (lf 936852081955274788) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 10268893319) (lf 112162266964044) (lf 10268893319) (lf 10268893319)) (node (lf 35738222026781) (lf 12080119854) (lf 35738222026781) (lf 35738222026781)) (node (lf 1925349) (lf 14094426194) (lf 1925349) (lf 1925349)) (node (lf 8658034753) (lf 7674692309255023198258) (lf 8658034753) (lf 8658034753))) (node (node (lf 10805813389) (lf 83565970915344) (lf 10805813389) (lf 10805813389)) (node (lf 7046995977) (lf 1008918478797406284) (lf 7046995977) (lf 7046995977)) (node (lf 16846266603) (lf 8560090965708674318344) (lf 16846266603) (lf 16846266603)) (node (lf 3195179) (lf 8707908145663846449220) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1122313) (lf 3285391) (lf 1122313) (lf 1122313)) (node (lf 1400973) (lf 6862891440528599253016) (lf 1400973) (lf 1400973)) (node (lf 6510223439) (lf 1008923971792142422) (lf 6510223439) (lf 6510223439)) (node (lf 16712114405) (lf 129751768203276) (lf 16712114405) (lf 16712114405))) (node (node (lf 1812111379) (lf 89620398735384) (lf 1812111379) (lf 1812111379)) (node (lf 135802102669491) (lf 819740897712652316) (lf 135802102669491) (lf 135802102669491)) (node (lf 1843419) (lf 12819152934) (lf 1843419) (lf 1843419)) (node (lf 2072701) (lf 14093533220) (lf 2072701) (lf 2072701))) (node (node (lf 10330428900450345598984) (lf 918834390481076278) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1564735) (lf 102262098051118) (lf 1564735) (lf 1564735)) (node (lf 7047258181) (lf 6567671468958578475016) (lf 7047258181) (lf 7047258181)) (node (lf 3293443) (lf 129754318340146) (lf 3293443) (lf 3293443))) (node (node (lf 1269911) (lf 918820090991050768) (lf 1269911) (lf 1269911)) (node (lf 129206509478091) (lf 837769590544482358) (lf 129206509478091) (lf 129206509478091)) (node (lf 13429734148749317144652) (lf 8707754990291166740488) (lf 13429734148749317144652) (lf 13429734148749317144652)) (node (lf 3211577) (lf 115462680232016) (lf 3211577) (lf 3211577)))))) (node (node (node (node (node (lf 155653) (lf 3506491) (lf 9003074071839315427408) (lf 155653)) (node (lf 1564815) (lf 12079972368) (lf 1564815) (lf 1564815)) (node (lf 129206509461643) (lf 981884780365217846) (lf 129206509461643) (lf 129206509461643)) (node (lf 16980484331) (lf 9002920909869565952008) (lf 16980484331) (lf 16980484331))) (node (node (lf 9739988966106397196292) (lf 3482023) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1941693) (lf 9150287705672744402968) (lf 1941693) (lf 1941693)) (node (lf 62127843434513) (lf 1135043453861691504) (lf 62127843434513) (lf 62127843434513)) (node (lf 16443547829) (lf 9932406804) (lf 16443547829) (lf 16443547829))) (node (node (lf 5570256915) (lf 918841536568459288) (lf 5570256915) (lf 5570256915)) (node (lf 9076653869361651925142) (lf 1008892084880785436) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 2072795) (lf 11409285162) (lf 2072795) (lf 2072795)) (node (lf 14020102025499227619436) (lf 1099005860212703268) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 101715094446217) (lf 1135007172595253302) (lf 101715094446217) (lf 101715094446217)) (node (lf 1564859) (lf 119852807749678) (lf 1564859) (lf 1564859)) (node (lf 7852564549) (lf 7674476113383164837896) (lf 7852564549) (lf 7852564549)) (node (lf 3482023) (lf 7305793459875714990136) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1204363) (lf 3211591) (lf 1204363) (lf 1204363)) (node (lf 1335331) (lf 123157382692880) (lf 1335331) (lf 1335331)) (node (lf 59928551661581) (lf 9298276005921082507318) (lf 59928551661581) (lf 59928551661581)) (node (lf 62129856946281) (lf 8559955859918876213260) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 13624270987) (lf 3416479) (lf 13624270987) (lf 13624270987)) (node (lf 92487031319406406267060242) (lf 981883685014552600) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 1728595) (lf 9127583752) (lf 1728595) (lf 1728595)) (node (lf 16577880247) (lf 8560172037099036901396) (lf 16577880247) (lf 16577880247))) (node (node (lf 1243008891927830546) (lf 918820090991370268) (lf 1243008891927830546) (lf 1243008891927830546)) (node (lf 16711622839) (lf 819740901605031964) (lf 16711622839) (lf 16711622839)) (node (lf 1826911) (lf 12819333180) (lf 1826911) (lf 1826911)) (node (lf 9445872513900345131196) (lf 7674755353052736733222) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 10537361555) (lf 119857706909760) (lf 10537361555) (lf 10537361555)) (node (lf 1728707) (lf 1135030259721961518) (lf 1728707) (lf 1728707)) (node (lf 6912794663) (lf 8707529810309797806088) (lf 6912794663) (lf 6912794663)) (node (lf 3326229) (lf 107764756545596) (lf 3326229) (lf 3326229)))) (node (node (node (lf 4630814725) (lf 3162451) (lf 4630814725) (lf 4630814725)) (node (lf 56628003266567) (lf 113254932676624) (lf 56628003266567) (lf 56628003266567)) (node (lf 114912724033677) (lf 1008918473160097856) (lf 114912724033677) (lf 114912724033677)) (node (lf 7718199347) (lf 97865930522636) (lf 7718199347) (lf 7718199347))) (node (node (lf 9887797112474236461060) (lf 113260637044803) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 101716973740181) (lf 7527109335172172431384) (lf 101716973740181) (lf 101716973740181)) (node (lf 16443400389) (lf 936825694683004940) (lf 16443400389) (lf 16443400389)) (node (lf 136905775554745) (lf 11408850980) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 6641530511650192507012) (lf 112161125400622) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 103916399648939) (lf 918820093407363100) (lf 103916399648939) (lf 103916399648939)) (node (lf 15101206689) (lf 936859779543466058) (lf 15101206689) (lf 15101206689)) (node (lf 2023615) (lf 108863060230186) (lf 2023615) (lf 2023615))) (node (node (lf 33537050976269) (lf 981902377450422358) (lf 33537050976269) (lf 33537050976269)) (node (lf 963883583311200390) (lf 1116994974249844794) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16712016103) (lf 7674611221371986198536) (lf 16712016103) (lf 16712016103)) (node (lf 3195173) (lf 7674755369545411149892) (lf 3195173) (lf 3195173)))) (node (node (node (lf 79187223900077411688054791) (lf 3514795) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 32438747488267) (lf 117655261069328) (lf 32438747488267) (lf 32438747488267)) (node (lf 131405532717255) (lf 927853680941187148) (lf 131405532717255) (lf 131405532717255)) (node (lf 1675407238955417700) (lf 8707745985290935238668) (lf 1675407238955417700) (lf 1675407238955417700))) (node (node (lf 113259295359110) (lf 119857706909712) (lf 113259295359110) (lf 113259295359110)) (node (lf 31339772796951) (lf 9298077831044803428376) (lf 31339772796951) (lf 31339772796951)) (node (lf 1108007568553853078) (lf 1062930883168428052) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 8255332411) (lf 13153894436) (lf 8255332411) (lf 8255332411))) (node (node (lf 12282159239) (lf 119858848358490) (lf 12282159239) (lf 12282159239)) (node (lf 1423205656265465914) (lf 136351522422830) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 1990887) (lf 15570108511) (lf 1990887) (lf 1990887)) (node (lf 17249050873) (lf 107764085456946) (lf 17249050873) (lf 17249050873))) (node (node (lf 270363) (lf 918817891967762448) (lf 270363) (lf 270363)) (node (lf 1663051) (lf 1117005969366122574) (lf 1663051) (lf 1663051)) (node (lf 16846250187) (lf 101164197019656) (lf 16846250187) (lf 16846250187)) (node (lf 3359023) (lf 127556637229126) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 155659) (lf 3375425) (lf 134155988795496) (lf 155659)) (node (lf 4362346525) (lf 112155286683664) (lf 4362346525) (lf 4362346525)) (node (lf 8634058123378647646346) (lf 1135007169977516086) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 15906676941) (lf 115457848393736) (lf 15906676941) (lf 15906676941))) (node (node (lf 1138699) (lf 3277173) (lf 1138699) (lf 1138699)) (node (lf 25841409253391) (lf 837753097467314200) (lf 25841409253391) (lf 25841409253391)) (node (lf 62128917192781) (lf 134153237332063) (lf 62128917192781) (lf 62128917192781)) (node (lf 8121147479) (lf 7674593213570546450452) (lf 8121147479) (lf 8121147479))) (node (node (lf 12013707411) (lf 1116982327987077144) (lf 12013707411) (lf 12013707411)) (node (lf 35737953558553) (lf 819754098697355292) (lf 35737953558553) (lf 35737953558553)) (node (lf 16980336797) (lf 11945893938) (lf 16980336797) (lf 16980336797)) (node (lf 139105067245805) (lf 6936804525309719674918) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 828746454143238280) (lf 963872585778118714) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 11806492703664705601592) (lf 138546787123246) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 16443580645) (lf 8707493781512778776584) (lf 16443580645) (lf 16443580645)) (node (lf 3178765) (lf 8707746009480191049784) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1597587) (lf 3162443) (lf 1597587) (lf 1597587)) (node (lf 417827) (lf 100059853537296) (lf 417827) (lf 417827)) (node (lf 114912724082885) (lf 102262098100282) (lf 114912724082885) (lf 114912724082885)) (node (lf 13577380161132323242088) (lf 9395535884) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 7453250302387237781643) (lf 3359103) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 102816485367955) (lf 1135006072345427992) (lf 102816485367955) (lf 102816485367955)) (node (lf 12470512451469747699730) (lf 860268902083624972) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 9150697582724241866934) (lf 7674755343157132083220) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 86321931657363) (lf 1008895937198424092) (lf 86321931657363) (lf 86321931657363)) (node (lf 136901614280857) (lf 8264979100320919928860) (lf 136901614280857) (lf 136901614280857)) (node (lf 778319) (lf 891820491177246788) (lf 778319) (lf 778319)) (node (lf 1007727) (lf 8707800042780114944038) (lf 1007727) (lf 1007727))) (node (node (lf 12550627475) (lf 138549404860480) (lf 12550627475) (lf 12550627475)) (node (lf 13758931077) (lf 837769598329110582) (lf 13758931077) (lf 13758931077)) (node (lf 15638257831) (lf 891787497707962376) (lf 15638257831) (lf 15638257831)) (node (lf 3522841) (lf 7674755365147364638780) (lf 3522841) (lf 3522841)))) (node (node (node (lf 10000375941) (lf 3342675) (lf 10000375941) (lf 10000375941)) (node (lf 12282290311) (lf 136347495432208) (lf 12282290311) (lf 12282290311)) (node (lf 13758931085) (lf 1117005965339246656) (lf 13758931085) (lf 13758931085)) (node (lf 16443662515) (lf 101164465455116) (lf 16443662515) (lf 16443662515))) (node (node (lf 13758472325) (lf 89620398407696) (lf 13758472325) (lf 13758472325)) (node (lf 134702322573461) (lf 918817891968090136) (lf 134702322573461) (lf 134702322573461)) (node (lf 1613973) (lf 12818939916) (lf 1613973) (lf 1613973)) (node (lf 136905641238713) (lf 11945787428) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 3691192343) (lf 10939662382) (lf 3691192343) (lf 3691192343)) (node (lf 138001260109995) (lf 8265123215508996046876) (lf 138001260109995) (lf 138001260109995)) (node (lf 942181) (lf 1098989372571549770) (lf 942181) (lf 942181)) (node (lf 2105473) (lf 114360618450986) (lf 2105473) (lf 2105473))) (node (node (lf 10478020867438799962124) (lf 1135026963804553306) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 7047012421) (lf 119858847760448) (lf 7047012421) (lf 7047012421)) (node (lf 8255283307) (lf 6936777487219280986120) (lf 8255283307) (lf 8255283307)) (node (lf 3326245) (lf 114362363281476) (lf 3326245) (lf 3326245)))) (node (node (node (lf 13355786375) (lf 3309923) (lf 13355786375) (lf 13355786375)) (node (lf 10994736881380117200906) (lf 1117015860944044048) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 8781650092566125297806) (lf 9150566957436944203852) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 136905641320629) (lf 111060070252556) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 10035172900632860393480) (lf 136350381572112) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 30239992635415) (lf 1008889886931681304) (lf 30239992635415) (lf 30239992635415)) (node (lf 12765696389844703002650) (lf 111057050353700) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 16980598971) (lf 936857579513495588) (lf 16980598971) (lf 16980598971))) (node (node (lf 1253401) (lf 136351522422819) (lf 1253401) (lf 1253401)) (node (lf 139100906021045) (lf 1008906378532012078) (lf 139100906021045) (lf 139100906021045)) (node (lf 1925283) (lf 16376127604) (lf 1925283) (lf 1925283)) (node (lf 3162371) (lf 9002902918560800620594) (lf 3162371) (lf 3162371))) (node (node (lf 778267) (lf 83570400100368) (lf 778267) (lf 778267)) (node (lf 58829979607051) (lf 1117012566435889242) (lf 58829979607051) (lf 58829979607051)) (node (lf 1941613) (lf 7305793433487435923464) (lf 1941613) (lf 1941613)) (node (lf 3162419) (lf 8707800062571324244042) (lf 3162419) (lf 3162419))))) (node (node (node (node (lf 1138821) (lf 3506497) (lf 1138821) (lf 1138821)) (node (lf 6509830169) (lf 136347495284752) (lf 6509830169) (lf 6509830169)) (node (lf 59928820162635) (lf 9298077847537477845046) (lf 59928820162635) (lf 59928820162635)) (node (lf 7584211047) (lf 129751499767816) (lf 7584211047) (lf 7584211047))) (node (node (lf 5033287691) (lf 3424633) (lf 5033287691) (lf 5033287691)) (node (lf 11142328850567594852366) (lf 83570400280600) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 6510223377) (lf 105012487553032) (lf 6510223377) (lf 6510223377)) (node (lf 7986798679) (lf 7231925398996240449556) (lf 7986798679) (lf 7986798679))) (node (node (lf 12013756563) (lf 98966986522652) (lf 12013756563) (lf 12013756563)) (node (lf 1405158271937331224) (lf 963869286773473308) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 16980385997) (lf 846777891391242296) (lf 16980385997) (lf 16980385997)) (node (lf 141304224719085) (lf 7674692302657953431590) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1946378259) (lf 1116994973108994106) (lf 1946378259) (lf 1946378259)) (node (lf 1597507) (lf 1008918473160097838) (lf 1597507) (lf 1597507)) (node (lf 16443547845) (lf 6567707497755597504520) (lf 16443547845) (lf 16443547845)) (node (lf 3375377) (lf 114361557975096) (lf 3375377) (lf 3375377)))) (node (node (node (lf 1409359877) (lf 3342667) (lf 1409359877) (lf 1409359877)) (node (lf 160531180961796) (lf 100063074762768) (lf 160531180961796) (lf 160531180961796)) (node (lf 13758980293) (lf 918836586081779770) (lf 13758980293) (lf 13758980293)) (node (lf 13577380161132188991568) (lf 6936723446222775697420) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 42333143932939) (lf 3506559) (lf 42333143932939) (lf 42333143932939)) (node (lf 133602945163411) (lf 7600878297068635340824) (lf 133602945163411) (lf 133602945163411)) (node (lf 14430134419) (lf 860285394758287372) (lf 14430134419) (lf 14430134419)) (node (lf 70926621122665) (lf 127553281785876) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 86321931657349) (lf 1134996726765027356) (lf 86321931657349) (lf 86321931657349)) (node (lf 33539064487979) (lf 963856087936139292) (lf 33539064487979) (lf 33539064487979)) (node (lf 1827023) (lf 13154115652) (lf 1827023) (lf 1827023)) (node (lf 115457138689183988937637950) (lf 134151559610406) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 14698373275) (lf 112161125695564) (lf 14698373275) (lf 14698373275)) (node (lf 6912925767) (lf 1008906384169500726) (lf 6912925767) (lf 6912925767)) (node (lf 16577781927) (lf 1062924286098178056) (lf 16577781927) (lf 16577781927)) (node (lf 3490077) (lf 114361826410556) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1105927) (lf 3490139) (lf 1105927) (lf 1105927)) (node (lf 1368201) (lf 981896874993221648) (lf 1368201) (lf 1368201)) (node (lf 44535523139655) (lf 123152819290176) (lf 44535523139655) (lf 44535523139655)) (node (lf 16846315699) (lf 7674692288364302270476) (lf 16846315699) (lf 16846315699))) (node (node (lf 1140973575) (lf 100066497314832) (lf 1140973575) (lf 1140973575)) (node (lf 134702859460757) (lf 1008889885857677336) (lf 134702859460757) (lf 134702859460757)) (node (lf 1761367) (lf 1062926485121916940) (lf 1761367) (lf 1761367)) (node (lf 1153058410315284664) (lf 936849882931986468) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 5838659591) (lf 100067639058486) (lf 5838659591) (lf 5838659591)) (node (lf 9224227824150619963546) (lf 9298275991627431346204) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 942115) (lf 14966980688) (lf 942115) (lf 942115)) (node (lf 8658067521) (lf 134151828045866) (lf 8658067521) (lf 8658067521))) (node (node (lf 12684861595) (lf 138549404860528) (lf 12684861595) (lf 12684861595)) (node (lf 7047012361) (lf 138550545711168) (lf 7047012361) (lf 7047012361)) (node (lf 8255266859) (lf 7674647250169005228040) (lf 8255266859) (lf 8255266859)) (node (lf 3309863) (lf 127556503011396) (lf 3309863) (lf 3309863)))) (node (node (node (lf 13355901063) (lf 3244397) (lf 13355901063) (lf 13355901063)) (node (lf 129205167022219) (lf 702645107840745496) (lf 129205167022219) (lf 129205167022219)) (node (lf 5436465229) (lf 1135019264605814860) (lf 5436465229) (lf 5436465229)) (node (lf 139104933028069) (lf 8707800028486463782924) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 10035389081661512712200) (lf 89620398587928) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 93696104730989123407855638) (lf 1134990677303492632) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16846119115) (lf 778276) (lf 16846119115) (lf 16846119115)) (node (lf 16846250171) (lf 945870276460675108) (lf 16846250171) (lf 16846250171))) (node (node (lf 31337759285257) (lf 138550545711171) (lf 31337759285257) (lf 31337759285257)) (node (lf 16980091061) (lf 102258876825646) (lf 16980091061) (lf 16980091061)) (node (lf 1876069) (lf 1099008064269221996) (lf 1876069) (lf 1876069)) (node (lf 3252619) (lf 115460666966066) (lf 3252619) (lf 3252619))) (node (node (lf 1319063) (lf 98966515712016) (lf 1319063) (lf 1319063)) (node (lf 99740291233316286277107722) (lf 136351522422896) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 68727060930661) (lf 8707745983091911983112) (lf 68727060930661) (lf 68727060930661)) (node (lf 3326259) (lf 129755928952906) (lf 3326259) (lf 3326259))))) (node (node (node (node (lf 1138823) (lf 3260741) (lf 1138823) (lf 1138823)) (node (lf 10805813401) (lf 12080119824) (lf 10805813401) (lf 10805813401)) (node (lf 59928551710733) (lf 1008906379606097974) (lf 59928551710733) (lf 59928551710733)) (node (lf 7449731119) (lf 6789068428839538032652) (lf 7449731119) (lf 7449731119))) (node (node (lf 10403029131) (lf 3187075) (lf 10403029131) (lf 10403029131)) (node (lf 63225878470707) (lf 837768496938434584) (lf 63225878470707) (lf 63225878470707)) (node (lf 123159329751244) (lf 891817738707189768) (lf 123159329751244) (lf 123159329751244)) (node (lf 16712130791) (lf 7305793440084505690132) (lf 16712130791) (lf 16712130791))) (node (node (lf 1220629) (lf 89620667170844) (lf 1220629) (lf 1220629)) (node (lf 12416639157) (lf 1116991674104348700) (lf 12416639157) (lf 12416639157)) (node (lf 1679517) (lf 12348809272) (lf 1679517) (lf 1679517)) (node (lf 16980549869) (lf 8707745999584586399782) (lf 16980549869) (lf 16980549869))) (node (node (lf 3959644179) (lf 112155286855744) (lf 3959644179) (lf 3959644179)) (node (lf 680003) (lf 1135020364117164078) (lf 680003) (lf 680003)) (node (lf 7047274567) (lf 7674512142180183867400) (lf 7047274567) (lf 7047274567)) (node (lf 3490065) (lf 129754720993336) (lf 3490065) (lf 3490065)))) (node (node (node (lf 2483134469) (lf 3359055) (lf 2483134469) (lf 2483134469)) (node (lf 1315106069256880132) (lf 918836583665713168) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 13758980237) (lf 1135009369001164858) (lf 13758980237) (lf 13758980237)) (node (lf 7852679251) (lf 8707610877302113878028) (lf 7852679251) (lf 7852679251))) (node (node (lf 9887580933094851559428) (lf 89620667195420) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 8929043885775664726162) (lf 819738702581776408) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 8929206034056095482002) (lf 882782499154460684) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 13872496543863466164280) (lf 801731996492808228) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 10268876933) (lf 102265520603182) (lf 10268876933) (lf 10268876933)) (node (lf 67623924949035) (lf 1134992876326354972) (lf 67623924949035) (lf 67623924949035)) (node (lf 1585337444088922144) (lf 936857586962661446) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 2105535) (lf 103365502009386) (lf 2105535) (lf 2105535))) (node (node (lf 33537051025429) (lf 981897979403911246) (lf 33537051025429) (lf 33537051025429)) (node (lf 127008023109831) (lf 102266661503034) (lf 127008023109831) (lf 127008023109831)) (node (lf 66528037642343) (lf 6936741458422261956616) (lf 66528037642343) (lf 66528037642343)) (node (lf 3473695) (lf 129754989428796) (lf 3473695) (lf 3473695)))) (node (node (node (lf 4764803079) (lf 3408225) (lf 4764803079) (lf 4764803079)) (node (lf 1908921) (lf 1135019264605519888) (lf 1908921) (lf 1908921)) (node (lf 131405666967755) (lf 138546787516480) (lf 131405666967755) (lf 131405666967755)) (node (lf 68727597867109) (lf 7453367388276404027404) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 3154239495) (lf 112161125400592) (lf 3154239495) (lf 3154239495)) (node (lf 1098981675319574676) (lf 8043699234030272217112) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 135804116066455) (lf 909808494965243924) (lf 135804116066455) (lf 135804116066455)) (node (lf 2056315) (lf 12616957988) (lf 2056315) (lf 2056315))) (node (node (lf 12282175639) (lf 112162266251331) (lf 12282175639) (lf 12282175639)) (node (lf 68723839311931) (lf 112162266251310) (lf 68723839311931) (lf 68723839311931)) (node (lf 1990885) (lf 14093639762) (lf 1990885) (lf 1990885)) (node (lf 8657969249) (lf 103366038880306) (lf 8657969249) (lf 8657969249))) (node (node (lf 10537312397) (lf 98966247243792) (lf 10537312397) (lf 10537312397)) (node (lf 7047094281) (lf 112162266546252) (lf 7047094281) (lf 7047094281)) (node (lf 15906726091) (lf 8707664918298619166728) (lf 15906726091) (lf 15906726091)) (node (lf 3244331) (lf 9003074065242245660740) (lf 3244331) (lf 3244331)))) (node (node (node (lf 13745036271623) (lf 3375473) (lf 13745036271623) (lf 13745036271623)) (node (lf 1941675) (lf 702645109048705048) (lf 1941675) (lf 1941675)) (node (lf 7583965263) (lf 1008926170815397978) (lf 7583965263) (lf 7583965263)) (node (lf 136905641205941) (lf 134149814779916) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 3422724115) (lf 83567380529176) (lf 3422724115) (lf 3422724115)) (node (lf 100617327796375) (lf 837755296490569756) (lf 100617327796375) (lf 100617327796375)) (node (lf 15101288653) (lf 11140849702) (lf 15101288653) (lf 15101288653)) (node (lf 68727732084845) (lf 15570108452) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 84122774184073) (lf 918841538581725238) (lf 84122774184073) (lf 84122774184073)) (node (lf 532543) (lf 1116994970222805038) (lf 532543) (lf 532543)) (node (lf 7047258149) (lf 6789032397843495747592) (lf 7047258149) (lf 7047258149)) (node (lf 3318163) (lf 134152364916786) (lf 3318163) (lf 3318163))) (node (node (lf 1269903) (lf 1008892084880637968) (lf 1269903) (lf 1269903)) (node (lf 113813212455051) (lf 7527109351664846848054) (lf 113813212455051) (lf 113813212455051)) (node (lf 13429788193594314408012) (lf 7748542312855034740744) (lf 13429788193594314408012) (lf 13429788193594314408012)) (node (lf 3277113) (lf 127557308317776) (lf 3277113) (lf 3277113)))))) (node (node (node (node (node (lf 286725) (lf 3522875) (lf 127557442535506) (lf 286725)) (node (lf 8191210140627507527822) (lf 100059182383120) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 8634058124478226456770) (lf 1008906378532094006) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 15906726093) (lf 114358336749576) (lf 15906726093) (lf 15906726093))) (node (node (lf 10268778631) (lf 3506545) (lf 10268778631) (lf 10268778631)) (node (lf 1941645) (lf 9297861658262689251352) (lf 1941645) (lf 1941645)) (node (lf 6510223437) (lf 105012756471820) (lf 6510223437) (lf 6510223437)) (node (lf 9298276040563618513076) (lf 1044916484390027284) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 5570453523) (lf 981874339165716504) (lf 5570453523) (lf 5570453523)) (node (lf 9076653869361651826838) (lf 85769423536156) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1794205) (lf 1044940128319766570) (lf 1794205) (lf 1794205)) (node (lf 114852675792889672658419772) (lf 1099008059235991588) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 6789122479188201341064) (lf 102265520652346) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1564855) (lf 123151745286190) (lf 1564855) (lf 1564855)) (node (lf 7852564517) (lf 7748263089678137262088) (lf 7852564517) (lf 7852564517)) (node (lf 3383707) (lf 7674728341350577111096) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1335435) (lf 3424585) (lf 1335435) (lf 1335435)) (node (lf 303139) (lf 12080513040) (lf 303139) (lf 303139)) (node (lf 12249124497688531386436) (lf 918836583665762362) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 70926084186217) (lf 828739301008506892) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 11476885643) (lf 3441021) (lf 11476885643) (lf 11476885643)) (node (lf 102816619602099) (lf 1008905282778824728) (lf 102816619602099) (lf 102816619602099)) (node (lf 50033618214931) (lf 1044940126038065160) (lf 50033618214931) (lf 50033618214931)) (node (lf 16577781975) (lf 8707745989688981749780) (lf 16577781975) (lf 16577781975))) (node (node (lf 1243006692703223812) (lf 927831143905607708) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 136901614297241) (lf 9150404801462079504412) (lf 136901614297241) (lf 136901614297241)) (node (lf 794719) (lf 12617244732) (lf 794719) (lf 794719)) (node (lf 1056887) (lf 111061815083046) (lf 1056887) (lf 1056887))) (node (node (lf 10537361547) (lf 123156241842240) (lf 10537361547) (lf 10537361547)) (node (lf 1613893) (lf 136347495825454) (lf 1613893) (lf 1613893)) (node (lf 16040927463) (lf 765686706262540296) (lf 16040927463) (lf 16040927463)) (node (lf 3408153) (lf 8707746011679214305340) (lf 3408153) (lf 3408153)))) (node (node (node (lf 9463472261) (lf 3195219) (lf 9463472261) (lf 9463472261)) (node (lf 56628540137479) (lf 117653516058640) (lf 56628540137479) (lf 56628540137479)) (node (lf 15906513101) (lf 112157702848576) (lf 15906513101) (lf 15906513101)) (node (lf 16577896691) (lf 7231952416195958210572) (lf 16577896691) (lf 16577896691))) (node (node (lf 10537246859) (lf 119857706909763) (lf 10537246859) (lf 10537246859)) (node (lf 134702591025331) (lf 837753101091291160) (lf 134702591025331) (lf 134702591025331)) (node (lf 14161584277) (lf 945860934504169484) (lf 14161584277) (lf 14161584277)) (node (lf 136905775456441) (lf 846774590507466788) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1237015) (lf 119857706909742) (lf 1237015) (lf 1237015)) (node (lf 103916399648923) (lf 9150503880653881835548) (lf 103916399648923) (lf 103916399648923)) (node (lf 141302345375905) (lf 13557555274) (lf 141302345375905) (lf 141302345375905)) (node (lf 1958111) (lf 8560181056392919564330) (lf 1958111) (lf 1958111))) (node (node (lf 85835946946058649289785356) (lf 117658683834454) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1035941177349128326) (lf 1135009372759359546) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16712016101) (lf 93467615510536) (lf 16712016101) (lf 16712016101)) (node (lf 3227941) (lf 111063828348996) (lf 3227941) (lf 3227941)))) (node (node (node (lf 9597689991) (lf 3539297) (lf 9597689991) (lf 9597689991)) (node (lf 58827831894059) (lf 1008926169741606928) (lf 58827831894059) (lf 58827831894059)) (node (lf 113813078204559) (lf 8265105227498765598796) (lf 113813078204559) (lf 113813078204559)) (node (lf 1675407239156768868) (lf 108861046964236) (lf 1675407239156768868) (lf 1675407239156768868))) (node (node (lf 9346855575561) (lf 123156241842192) (lf 9346855575561) (lf 9346855575561)) (node (lf 31339772698647) (lf 927825093638864920) (lf 31339772698647) (lf 31339772698647)) (node (lf 9076798001593970114710) (lf 1098983322371915796) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8255135803) (lf 1044942872669356068) (lf 8255135803) (lf 8255135803))) (node (node (lf 14429642887) (lf 119859855130714) (lf 14429642887) (lf 14429642887)) (node (lf 1423205656064114716) (lf 138550545711150) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 1892547) (lf 15838576703) (lf 1892547) (lf 1892547)) (node (lf 17249050849) (lf 8560172053591711318066) (lf 17249050849) (lf 17249050849))) (node (node (lf 270351) (lf 927825091356721168) (lf 270351) (lf 270351)) (node (lf 50033081294923) (lf 117659824685142) (lf 50033081294923) (lf 50033081294923)) (node (lf 16846250155) (lf 8560117987306438590472) (lf 16846250155) (lf 16846250155)) (node (lf 3457327) (lf 129755660517446) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 548883) (lf 3408193) (lf 134156257230956) (lf 548883)) (node (lf 6509830173) (lf 119852807602192) (lf 6509830173) (lf 6509830173)) (node (lf 8634058124478159274122) (lf 8265060179407863906358) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16980484301) (lf 8707809033486695284744) (lf 16980484301) (lf 16980484301))) (node (node (lf 1006739467) (lf 3309941) (lf 1006739467) (lf 1006739467)) (node (lf 61026049810471) (lf 83567179055128) (lf 61026049810471) (lf 61026049810471)) (node (lf 53331750395921) (lf 860264503768612872) (lf 53331750395921) (lf 53331750395921)) (node (lf 8121147447) (lf 91269397528596) (lf 8121147447) (lf 8121147447))) (node (node (lf 14161191059) (lf 1134996726496591896) (lf 14161191059) (lf 14161191059)) (node (lf 66524816023607) (lf 837768497206870044) (lf 66524816023607) (lf 66524816023607)) (node (lf 1843405) (lf 12819251250) (lf 1843405) (lf 1843405)) (node (lf 16980599029) (lf 101166210285606) (lf 16980599029) (lf 16980599029))) (node (node (lf 828750302635278472) (lf 981886984287633466) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 96718788228421268288241696) (lf 927853678659469358) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 15638241477) (lf 9002641686692668473352) (lf 15638241477) (lf 15638241477)) (node (lf 3244301) (lf 108863999754296) (lf 3244301) (lf 3244301)))) (node (node (node (lf 7158066364012550996100) (lf 3244363) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1368227) (lf 918834384642424848) (lf 1368227) (lf 1368227)) (node (lf 14027432139) (lf 1116994970222854202) (lf 14027432139) (lf 14027432139)) (node (lf 13577312605488510992464) (lf 1044912086343516172) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1155085) (lf 3383707) (lf 1155085) (lf 1155085)) (node (lf 133603213615283) (lf 6863008534118911098904) (lf 133603213615283) (lf 133603213615283)) (node (lf 12470512453668770955282) (lf 666609717040283660) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 2039929) (lf 111060607123476) (lf 2039929) (lf 2039929))) (node (node (lf 99516071190675) (lf 89620667564060) (lf 99516071190675) (lf 99516071190675)) (node (lf 16711622809) (lf 837755300114546716) (lf 16711622809) (lf 16711622809)) (node (lf 1843423) (lf 909834889686761540) (lf 1843423) (lf 1843423)) (node (lf 1007711) (lf 9002947947960004640806) (lf 1007711) (lf 1007711))) (node (node (lf 14698111123) (lf 927853684363739212) (lf 14698111123) (lf 14698111123)) (node (lf 15369543813) (lf 100067638247478) (lf 15369543813) (lf 15369543813)) (node (lf 16040911047) (lf 936823494652755976) (lf 16040911047) (lf 16040911047)) (node (lf 3375389) (lf 111063291478076) (lf 3375389) (lf 3375389)))) (node (node (node (lf 13221601413) (lf 3424599) (lf 13221601413) (lf 13221601413)) (node (lf 15503646887) (lf 138546787123216) (lf 15503646887) (lf 15503646887)) (node (lf 130305886822541) (lf 1135020364117164096) (lf 130305886822541) (lf 130305886822541)) (node (lf 16577880275) (lf 8707691942095406694412) (lf 16577880275) (lf 16577880275))) (node (node (lf 13758603405) (lf 89620666875920) (lf 13758603405) (lf 13758603405)) (node (lf 103916265447573) (lf 927825091357048856) (lf 103916265447573) (lf 103916265447573)) (node (lf 2007189) (lf 9396019212) (lf 2007189) (lf 2007189)) (node (lf 141303956185273) (lf 846777889042399268) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 5838675991) (lf 7516741678) (lf 5838675991) (lf 5838675991)) (node (lf 7010609527555859234970) (lf 9298167905236374257692) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 942183) (lf 945870277333106768) (lf 942183) (lf 942183)) (node (lf 8658067577) (lf 115460130095146) (lf 8658067577) (lf 8658067577))) (node (node (lf 86322065875085) (lf 123156241973344) (lf 86322065875085) (lf 86322065875085)) (node (lf 4765294601) (lf 123157382692928) (lf 4765294601) (lf 4765294601)) (node (lf 7315742795) (lf 7231925392399170682888) (lf 7315742795) (lf 7315742795)) (node (lf 3162407) (lf 8560226106682844512324) (lf 3162407) (lf 3162407)))) (node (node (node (lf 11208351879) (lf 3342691) (lf 11208351879) (lf 11208351879)) (node (lf 12550758539) (lf 136347495825424) (lf 12550758539) (lf 12550758539)) (node (lf 8781650092566125265038) (lf 9298140910026889052236) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16980549875) (lf 8707773006888699510796) (lf 16980549875) (lf 16980549875))) (node (node (lf 10035389073414974177288) (lf 138549404860432) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 65424633258023) (lf 9150593950447406153752) (lf 65424633258023) (lf 65424633258023)) (node (lf 12765696389844702937114) (lf 114362027737124) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 16846315739) (lf 13288128548) (lf 16846315739) (lf 16846315739))) (node (node (lf 13745439023113) (lf 136351522422851) (lf 13745439023113) (lf 13745439023113)) (node (lf 12685107357) (lf 100063074762798) (lf 12685107357) (lf 12685107357)) (node (lf 1990851) (lf 16375513183) (lf 1990851) (lf 1990851)) (node (lf 3187075) (lf 111062620389426) (lf 3187075) (lf 3187075))) (node (node (lf 188431) (lf 1116976278524854288) (lf 188431) (lf 188431)) (node (lf 99740291233317385855918146) (lf 123157382824032) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 68727060930667) (lf 7453367386077380771848) (lf 68727060930667) (lf 68727060930667)) (node (lf 3195187) (lf 9002947967751213940810) (lf 3195187) (lf 3195187))))) (node (node (node (node (lf 1204357) (lf 3522881) (lf 1204357) (lf 1204357)) (node (lf 4362346513) (lf 138546786975760) (lf 4362346513) (lf 4362346513)) (node (lf 44535388921869) (lf 9150512902146787754038) (lf 44535388921869) (lf 44535388921869)) (node (lf 7584211023) (lf 134149546344456) (lf 7584211023) (lf 7584211023))) (node (node (lf 2885902347) (lf 3449251) (lf 2885902347) (lf 2885902347)) (node (lf 11142328850567594819598) (lf 1116976278525034520) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 7583965201) (lf 860280996443275272) (lf 7583965201) (lf 7583965201)) (node (lf 7986798647) (lf 97866467393556) (lf 7986798647) (lf 7986798647))) (node (node (lf 14161240211) (lf 98966516031516) (lf 14161240211) (lf 14161240211)) (node (lf 1405189058732695606) (lf 981883685282988060) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 15101173917) (lf 945860937456959544) (lf 15101173917) (lf 15101173917)) (node (lf 17249050869) (lf 8707709970787567370278) (lf 17249050869) (lf 17249050869))) (node (node (lf 1946378251) (lf 1135009371618508858) (lf 1946378251) (lf 1946378251)) (node (lf 565315) (lf 112157702848558) (lf 565315) (lf 565315)) (node (lf 1099008067021611204) (lf 7231790284410349322248) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 3408145) (lf 8707800052675719594040) (lf 3408145) (lf 3408145)))) (node (node (node (lf 2483101701) (lf 3375437) (lf 2483101701) (lf 2483101701)) (node (lf 160535408844834) (lf 1116992771199516688) (lf 160535408844834) (lf 160535408844834)) (node (lf 130305886871749) (lf 9150503897146556252218) (lf 130305886871749) (lf 130305886871749)) (node (lf 1990771) (lf 7231871351402665394188) (lf 1990771) (lf 1990771))) (node (node (lf 15944059559941) (lf 3539327) (lf 15944059559941) (lf 15944059559941)) (node (lf 133603213598867) (lf 7896026202248525037592) (lf 133603213598867) (lf 133603213598867)) (node (lf 14698569875) (lf 860288693293219852) (lf 14698569875) (lf 14698569875)) (node (lf 66528306077753) (lf 129752305074196) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 99516339658901) (lf 1134992876326379548) (lf 99516339658901) (lf 99516339658901)) (node (lf 33539064422427) (lf 1008892084880932892) (lf 33539064422427) (lf 33539064422427)) (node (lf 1843297) (lf 1044942878508122180) (lf 1843297) (lf 1843297)) (node (lf 2105595) (lf 6936804527508742930474) (lf 2105595) (lf 2105595))) (node (node (lf 8043618171440365453450) (lf 1117004868713644108) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 5839052807) (lf 100067638640694) (lf 5839052807) (lf 5839052807)) (node (lf 15503777959) (lf 7231871349203642138632) (lf 15503777959) (lf 15503777959)) (node (lf 3522845) (lf 8707800054874742849596) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1006706695) (lf 3539291) (lf 1006706695) (lf 1006706695)) (node (lf 1908903) (lf 1008918473160097808) (lf 1908903) (lf 1908903)) (node (lf 100949364644900102929465358) (lf 1117015860944044096) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16309182643) (lf 103363488743436) (lf 16309182643) (lf 16309182643))) (node (node (lf 3154255887) (lf 102265520603152) (lf 3154255887) (lf 3154255887)) (node (lf 846777897163571348) (lf 83570400428056) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 12618104422856248573974) (lf 1098983321835044876) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 1121531563521933496) (lf 12348489764) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 5838921751) (lf 102266662314042) (lf 5838921751) (lf 5838921751)) (node (lf 9224227823600260169882) (lf 100067638165550) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 106994141370981130044981282) (lf 1044949475577888848) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 8658034801) (lf 6936804531906789441586) (lf 8658034801) (lf 8658034801))) (node (node (lf 88521223348365) (lf 1135043456478969976) (lf 88521223348365) (lf 88521223348365)) (node (lf 7047094341) (lf 927853685504589900) (lf 7047094341) (lf 7047094341)) (node (lf 7181262891) (lf 7748434226463977652232) (lf 7181262891) (lf 7181262891)) (node (lf 3326247) (lf 129755526299716) (lf 3326247) (lf 3326247)))) (node (node (node (lf 13356032135) (lf 3260781) (lf 13356032135) (lf 13356032135)) (node (lf 1053944578863022218) (lf 810733705034432536) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 62127843434573) (lf 9298276018015710412876) (lf 62127843434573) (lf 62127843434573)) (node (lf 16980582645) (lf 115458116829196) (lf 16980582645) (lf 16980582645))) (node (node (lf 1204243) (lf 837759151089598488) (lf 1204243) (lf 1204243)) (node (lf 93696104730989123407757334) (lf 9298275989428408090648) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 14698504347) (lf 127556167467044) (lf 14698504347) (lf 14698504347)) (node (lf 16846119099) (lf 13959299108) (lf 16846119099) (lf 16846119099))) (node (node (lf 10330320810210796666888) (lf 837769597188259894) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 16980091037) (lf 918836583665713198) (lf 16980091037) (lf 16980091037)) (node (lf 7315726437) (lf 5460866824533992112136) (lf 7315726437) (lf 7315726437)) (node (lf 3260675) (lf 8707809056576439468082) (lf 3260675) (lf 3260675))) (node (node (lf 1319055) (lf 837755296490422288) (lf 1319055) (lf 1319055)) (node (lf 99740291233317385788735498) (lf 138550545711216) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 68727060930637) (lf 7453376393276635529224) (lf 68727060930637) (lf 68727060930637)) (node (lf 3424567) (lf 134153975529546) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1204359) (lf 3293509) (lf 1204359) (lf 1204359)) (node (lf 15100813469) (lf 112162266251280) (lf 15100813469) (lf 15100813469)) (node (lf 59928820162629) (lf 9150593966940080570422) (lf 59928820162629) (lf 59928820162629)) (node (lf 16040943823) (lf 7231790286609372577804) (lf 16040943823) (lf 16040943823))) (node (node (lf 11476770955) (lf 3219847) (lf 11476770955) (lf 11476770955)) (node (lf 11289920815357227327522) (lf 98966247571480) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 14027440332) (lf 936853734980976648) (lf 14027440332) (lf 14027440332)) (node (lf 16712130775) (lf 7453367392674450538516) (lf 16712130775) (lf 16712130775))) (node (node (lf 15944596496403) (lf 85766403784732) (lf 15944596496403) (lf 15944596496403)) (node (lf 101717107974297) (lf 1135006072613863452) (lf 101717107974297) (lf 101717107974297)) (node (lf 2072733) (lf 14966784056) (lf 2072733) (lf 2072733)) (node (lf 139104664527037) (lf 7674737338654227218470) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 6107127827) (lf 112163272884288) (lf 6107127827) (lf 6107127827)) (node (lf 1614019) (lf 1135026961187029038) (lf 1614019) (lf 1614019)) (node (lf 7047274535) (lf 7748299118475156291592) (lf 7047274535) (lf 7047274535)) (node (lf 3522833) (lf 134152767569976) (lf 3522833) (lf 3522833)))) (node (node (node (lf 4630618117) (lf 3457359) (lf 4630618117) (lf 4630618117)) (node (lf 1368103) (lf 1116994970222805008) (lf 1368103) (lf 1368103)) (node (lf 130305886871693) (lf 9298276008120105762874) (lf 130305886871693) (lf 130305886871693)) (node (lf 7852679219) (lf 93467883945996) (lf 7852679219) (lf 7852679219))) (node (node (lf 9887797105876965343236) (lf 10939293742) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 8929061900174174208146) (lf 9150404799263056248856) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 1728709) (lf 891817738975625228) (lf 1728709) (lf 1728709)) (node (lf 13872528070710259417144) (lf 846767993437601828) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 12147957909) (lf 4295344163) (lf 12147957909) (lf 12147957909)) (node (lf 67623924883483) (lf 7896125283639350624284) (lf 67623924883483) (lf 67623924883483)) (node (lf 12987084341976450596896) (lf 13289119814) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 2056439) (lf 7305793452179133595690) (lf 2056439) (lf 2056439))) (node (node (lf 18143888187405) (lf 1008919577168183374) (lf 18143888187405) (lf 18143888187405)) (node (lf 118211393151111) (lf 918836590645182522) (lf 118211393151111) (lf 118211393151111)) (node (lf 66528037642341) (lf 7231889363602151653384) (lf 66528037642341) (lf 66528037642341)) (node (lf 3490079) (lf 134153036005436) (lf 3490079) (lf 3490079)))) (node (node (node (lf 4764852231) (lf 3440993) (lf 4764852231) (lf 4764852231)) (node (lf 1908873) (lf 1008919572671741968) (lf 1908873) (lf 1908873)) (node (lf 114912858300559) (lf 1135043453861691456) (lf 114912858300559) (lf 114912858300559)) (node (lf 13724936103172250681444) (lf 7674728317161321299980) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 5301985295) (lf 112163272884240) (lf 5301985295) (lf 5301985295)) (node (lf 1098981675520925844) (lf 8265060162915189489688) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 1108007568553951430) (lf 936830092729516052) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 8389615731) (lf 1044938474622779428) (lf 8389615731) (lf 8389615731))) (node (node (lf 14429659287) (lf 113261778591822) (lf 14429659287) (lf 14429659287)) (node (lf 68723570860061) (lf 119858847760430) (lf 68723570860061) (lf 68723570860061)) (node (lf 1876163) (lf 1044950575089516626) (lf 1876163) (lf 1876163)) (node (lf 8657969217) (lf 8560136024794692288562) (lf 8657969217) (lf 8657969217))) (node (node (lf 12684861589) (lf 819738698689216528) (lf 12684861589) (lf 12684861589)) (node (lf 1477237857751449668) (lf 1117004869854494796) (lf 1477237857751449668) (lf 1477237857751449668)) (node (lf 15906726059) (lf 7231952413996934955016) (lf 15906726059) (lf 15906726059)) (node (lf 3260715) (lf 111063962566726) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1140924423) (lf 3408241) (lf 1140924423) (lf 1140924423)) (node (lf 15906349227) (lf 7526974227183351070744) (lf 15906349227) (lf 15906349227)) (node (lf 5436465169) (lf 9298167939321234718810) (lf 5436465169) (lf 5436465169)) (node (lf 16712114357) (lf 8707908114877520871436) (lf 16712114357) (lf 16712114357))) (node (node (lf 5570207763) (lf 918817891967852568) (lf 5570207763) (lf 5570207763)) (node (lf 135801968418983) (lf 85766202310684) (lf 135801968418983) (lf 135801968418983)) (node (lf 16980386011) (lf 882810541734133802) (lf 16980386011) (lf 16980386011)) (node (lf 68727732019261) (lf 15838576676) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 101715094462613) (lf 927841589735833654) (lf 101715094462613) (lf 101715094462613)) (node (lf 516155) (lf 1135009369000722478) (lf 516155) (lf 516155)) (node (lf 7852630117) (lf 7231754255613330292744) (lf 7852630117) (lf 7852630117)) (node (lf 3326211) (lf 8707908135768241799218) (lf 3326211) (lf 3326211))) (node (node (lf 1564827) (lf 85769423388688) (lf 1564827) (lf 1564827)) (node (lf 120410282221707) (lf 9150422830154240180278) (lf 120410282221707) (lf 120410282221707)) (node (lf 13429788191944845590604) (lf 111059801817096) (lf 13429788191944845590604) (lf 13429788191944845590604)) (node (lf 3359035) (lf 129756331606096) (lf 3359035) (lf 3359035)))))) (node (node (node (node (node (lf 90119) (lf 3277117) (lf 134154512400466) (lf 90119)) (node (lf 2214830105) (lf 102258474074128) (lf 2214830105) (lf 2214830105)) (node (lf 8043708269824413548682) (lf 100063074844726) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 139104127590605) (lf 8707800026287440527368) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 10268778629) (lf 3539313) (lf 10268778629) (lf 10268778629)) (node (lf 15906349197) (lf 98966247424024) (lf 15906349197) (lf 15906349197)) (node (lf 7583965261) (lf 1564767) (lf 7583965261) (lf 7583965261)) (node (lf 2023543) (lf 1062930883167944724) (lf 2023543) (lf 2023543))) (node (node (lf 10134659219) (lf 1008895936929988632) (lf 10134659219) (lf 10134659219)) (node (lf 9076653868811560468630) (lf 1116978477548290076) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16980336845) (lf 1098983323848310826) (lf 16980336845) (lf 16980336845)) (node (lf 14020102025499227619388) (lf 6936777503711955402790) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 720660063086346376) (lf 918836589504331834) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 35738222010401) (lf 7516717102) (lf 35738222010401) (lf 35738222010401)) (node (lf 6778560549) (lf 76974940848136) (lf 6778560549) (lf 6778560549)) (node (lf 3457287) (lf 107764488110136) (lf 3457287) (lf 3457287)))) (node (node (node (lf 1597579) (lf 3457353) (lf 1597579) (lf 1597579)) (node (lf 319523) (lf 136351522422800) (lf 319523) (lf 319523)) (node (lf 12248998395249496195084) (lf 981886979388473402) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 62129722695761) (lf 882782497342259212) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 13624369291) (lf 3506557) (lf 13624369291) (lf 13624369291)) (node (lf 100617462112403) (lf 98966247964696) (lf 100617462112403) (lf 100617462112403)) (node (lf 12470512453668972421186) (lf 1062954524547579912) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 16577781943) (lf 108861583835156) (lf 16577781943) (lf 16577781943))) (node (node (lf 1243008891726479364) (lf 963859940924637212) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 12416622745) (lf 9297978754052024352796) (lf 12416622745) (lf 12416622745)) (node (lf 778331) (lf 1044940129527726140) (lf 778331) (lf 778331)) (node (lf 1056879) (lf 9002920926362240368678) (lf 1056879) (lf 1056879))) (node (node (lf 12550643867) (lf 10939662400) (lf 12550643867) (lf 12550643867)) (node (lf 11953940561512599404548) (lf 138546787516462) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 16577798375) (lf 846751500763168776) (lf 16577798375) (lf 16577798375)) (node (lf 3424537) (lf 9002893916859104002108) (lf 3424537) (lf 3424537)))) (node (node (node (lf 10000343173) (lf 3227987) (lf 10000343173) (lf 10000343173)) (node (lf 10847144907794593103878) (lf 123151745286160) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 14027432077) (lf 1117004865827602496) (lf 14027432077) (lf 14027432077)) (node (lf 16846332147) (lf 7305739392490930634764) (lf 16846332147) (lf 16846332147))) (node (node (lf 13758472331) (lf 10939662403) (lf 13758472331) (lf 13758472331)) (node (lf 103915996995733) (lf 9150422813661565763608) (lf 103915996995733) (lf 103915996995733)) (node (lf 16443400341) (lf 945832893937762316) (lf 16443400341) (lf 16443400341)) (node (lf 141303956283625) (lf 891810587452260388) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 1677910035) (lf 123156241842222) (lf 1677910035) (lf 1677910035)) (node (lf 138001394393267) (lf 9298077833243826683932) (lf 138001394393267) (lf 138001394393267)) (node (lf 1153045214564843680) (lf 13556768842) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 1958079) (lf 7674755355251759988778) (lf 1958079) (lf 1958079))) (node (node (lf 10477894764999764770828) (lf 119857707090010) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 1035945575395639430) (lf 112162266251328) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 136355080093924) (lf 8560054936911655288840) (lf 136355080093924) (lf 136355080093924)) (node (lf 3260709) (lf 8560199085085080240196) (lf 3260709) (lf 3260709)))) (node (node (node (lf 10134560903) (lf 3162467) (lf 10134560903) (lf 10134560903)) (node (lf 10994520702000933650442) (lf 119854284357648) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 8781650092566125297862) (lf 8265123241897275113548) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 139104933028083) (lf 8560181039900245147660) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 18143082815497) (lf 10939662352) (lf 18143082815497) (lf 18143082815497)) (node (lf 65424767508519) (lf 9150512885654113337368) (lf 65424767508519) (lf 65424767508519)) (node (lf 1794139) (lf 107764957872164) (lf 1794139) (lf 1794139)) (node (lf 16980599027) (lf 1062957271447273508) (lf 16980599027) (lf 16980599027))) (node (node (lf 14429905047) (lf 123157383241824) (lf 14429905047) (lf 14429905047)) (node (lf 12685107381) (lf 100059853537326) (lf 12685107381) (lf 12685107381)) (node (lf 1892515) (lf 15839256684) (lf 1892515) (lf 1892515)) (node (lf 17249018081) (lf 108863597101106) (lf 17249018081) (lf 17249018081))) (node (node (lf 221207) (lf 981868287690473488) (lf 221207) (lf 221207)) (node (lf 58829979623499) (lf 1135024765922148438) (lf 58829979623499) (lf 58829979623499)) (node (lf 15772246187) (lf 7748479262460251439112) (lf 15772246187) (lf 15772246187)) (node (lf 3506479) (lf 134153707094086) (lf 3506479) (lf 3506479))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3440961) (lf 9003074085033454960744) (lf 77978150488493595035746308)) (node (lf 2214797329) (lf 123151745138704) (lf 2214797329) (lf 2214797329)) (node (lf 1679437) (lf 918834387058524214) (lf 1679437) (lf 1679437)) (node (lf 1135037413930598604) (lf 9002956938666584981512) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 2885787659) (lf 3342709) (lf 2885787659) (lf 2885787659)) (node (lf 61026049810447) (lf 918817891967942680) (lf 61026049810447) (lf 61026049810447)) (node (lf 62127843418129) (lf 666607515869544456) (lf 62127843418129) (lf 62127843418129)) (node (lf 7986896983) (lf 7231889370199221420052) (lf 7986896983) (lf 7986896983))) (node (node (lf 12013723795) (lf 89620667023388) (lf 12013723795) (lf 12013723795)) (node (lf 66524279136281) (lf 98966516006940) (lf 66524279136281) (lf 66524279136281)) (node (lf 2072801) (lf 11946156082) (lf 2072801) (lf 2072801)) (node (lf 16980599021) (lf 7231970444888118886438) (lf 16980599021) (lf 16980599021))) (node (node (lf 828750302635262088) (lf 1008908582051905594) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 11806492703664705601568) (lf 963882476215304238) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 16443613413) (lf 666607514057605128) (lf 16443613413) (lf 16443613413)) (node (lf 3293453) (lf 8560181064089500958776) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1089541) (lf 3260747) (lf 1089541) (lf 1089541)) (node (lf 1400995) (lf 927841584031383568) (lf 1400995) (lf 1400995)) (node (lf 130306155323595) (lf 1135009369000771642) (lf 130306155323595) (lf 130306155323595)) (node (lf 13577380161132323242064) (lf 1062926485121433612) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 15944059559947) (lf 3408255) (lf 15944059559947) (lf 15944059559947)) (node (lf 102816619585683) (lf 819738699360550936) (lf 102816619585683) (lf 102816619585683)) (node (lf 14698602707) (lf 76972189581324) (lf 14698602707) (lf 14698602707)) (node (lf 66528440393833) (lf 114359142055956) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 10268876947) (lf 85769423708188) (lf 10268876947) (lf 10268876947)) (node (lf 1116994424628740248) (lf 9150422815860589019164) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 1827035) (lf 945863686705791044) (lf 1827035) (lf 1827035)) (node (lf 974959) (lf 127554489745446) (lf 974959) (lf 974959))) (node (node (lf 12550627467) (lf 963882481382768716) (lf 12550627467) (lf 12550627467)) (node (lf 1026932878448541828) (lf 918834391621926966) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16040911015) (lf 9127100424) (lf 16040911015) (lf 16040911015)) (node (lf 3391773) (lf 8707773033276978577468) (lf 3391773) (lf 3391773)))) (node (node (node (lf 13221666949) (lf 3359067) (lf 13221666949) (lf 13221666949)) (node (lf 1035927981061849222) (lf 927853678659469328) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8707800064226900869260) (lf 119854284357696) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16577880243) (lf 7231970430594467725324) (lf 16577880243) (lf 16577880243))) (node (node (lf 918820095354028164) (lf 10939121680) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 134702859493557) (lf 963853888912883736) (lf 134702859493557) (lf 134702859493557)) (node (lf 16443285653) (lf 1044940126306500620) (lf 16443285653) (lf 16443285653)) (node (lf 1153058410315284712) (lf 882806686598234148) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 3691175955) (lf 136350381572142) (lf 3691175955) (lf 3691175955)) (node (lf 9224227824150620029098) (lf 1116978477548830748) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 843843) (lf 13960208464) (lf 843843) (lf 843843)) (node (lf 8658067569) (lf 127554758180906) (lf 8658067569) (lf 8658067569))) (node (node (lf 10537361557) (lf 1117015863829921888) (lf 10537361557) (lf 10537361557)) (node (lf 7047094343) (lf 12080513088) (lf 7047094343) (lf 7047094343)) (node (lf 7315742763) (lf 7305712368694143107080) (lf 7315742763) (lf 7315742763)) (node (lf 3211559) (lf 8707800059272789360708) (lf 3211559) (lf 3211559)))) (node (node (node (lf 13355835527) (lf 3211625) (lf 13355835527) (lf 13355835527)) (node (lf 15772115115) (lf 138546787516432) (lf 15772115115) (lf 15772115115)) (node (lf 8781650092016033906830) (lf 1008918474234003532) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 139104664576181) (lf 114358605185036) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 10035389081661512728588) (lf 138546787147792) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 65424633258007) (lf 9298167903037351002136) (lf 65424633258007) (lf 65424633258007)) (node (lf 14698569931) (lf 114355585286180) (lf 14698569931) (lf 14698569931)) (node (lf 16846315707) (lf 1044943972181000228) (lf 16846315707) (lf 16846315707))) (node (node (lf 31337759301653) (lf 138550545711139) (lf 31337759301653) (lf 31337759301653)) (node (lf 16980091067) (lf 1116992771199516718) (lf 16980091067) (lf 16980091067)) (node (lf 1990819) (lf 1062977068226936936) (lf 1990819) (lf 1990819)) (node (lf 3219847) (lf 9002920932959310135346) (lf 3219847) (lf 3219847))) (node (node (lf 86441664369572614215221262) (lf 1134990677302771728) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 99739700883462732043010058) (lf 1117015864970772576) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 62129722712141) (lf 7674728314962298044424) (lf 62129722712141) (lf 62129722712141)) (node (lf 3227955) (lf 115462277578826) (lf 3227955) (lf 3227955))))) (node (node (node (node (lf 1335429) (lf 3547567) (lf 1335429) (lf 1335429)) (node (lf 6509830161) (lf 100067638165520) (lf 6509830161) (lf 6509830161)) (node (lf 59928551710789) (lf 963870383332311094) (lf 59928551710789) (lf 59928551710789)) (node (lf 7584210991) (lf 9003056017858387312648) (lf 7584210991) (lf 7584210991))) (node (node (lf 5033517067) (lf 3506553) (lf 5033517067) (lf 5033517067)) (node (lf 1466419) (lf 1134990677302951960) (lf 1466419) (lf 1466419)) (node (lf 62128917192721) (lf 860285394489851912) (lf 62128917192721) (lf 62128917192721)) (node (lf 7986667575) (lf 101165002326036) (lf 7986667575) (lf 7986667575))) (node (node (lf 14161436819) (lf 819744752848519196) (lf 14161436819) (lf 14161436819)) (node (lf 1405189058262908952) (lf 1008905283047260188) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 16980385949) (lf 12348547128) (lf 16980385949) (lf 16980385949)) (node (lf 17249050861) (lf 7674728331454972461094) (lf 17249050861) (lf 17249050861))) (node (node (lf 3959660571) (lf 112155286831139) (lf 3959660571) (lf 3959660571)) (node (lf 581699) (lf 1117004865827602478) (lf 581699) (lf 581699)) (node (lf 1892455) (lf 7305577260705321746440) (lf 1892455) (lf 1892455)) (node (lf 3440913) (lf 115461069619256) (lf 3440913) (lf 3440913)))) (node (node (node (lf 4630585349) (lf 3391821) (lf 4630585349) (lf 4630585349)) (node (lf 1315106069256880132) (lf 1135007169977434128) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 112713566560397) (lf 9298077849736501100602) (lf 112713566560397) (lf 112713566560397)) (node (lf 7986913395) (lf 7674593209172499939340) (lf 7986913395) (lf 7986913395))) (node (node (lf 42332338626565) (lf 3244417) (lf 42332338626565) (lf 42332338626565)) (node (lf 6863008549520194945170) (lf 8043600154838469885976) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 16309182611) (lf 860290892316508172) (lf 16309182611) (lf 16309182611)) (node (lf 13872528070710259515496) (lf 134150351650836) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 10537345173) (lf 12080930862) (lf 10537345173) (lf 10537345173)) (node (lf 67624059232299) (lf 85769423683612) (lf 67624059232299) (lf 67624059232299)) (node (lf 1585337444088922192) (lf 1062957277017636932) (lf 1585337444088922192) (lf 1585337444088922192)) (node (lf 2105591) (lf 101166478721066) (lf 2105591) (lf 2105591))) (node (node (lf 1286173) (lf 1117004865827602499) (lf 1286173) (lf 1286173)) (node (lf 56630687883271) (lf 1116992775226589238) (lf 56630687883271) (lf 56630687883271)) (node (lf 9076870068535266164902) (lf 91268592222216) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3359007) (lf 9002947960054632546364) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1543577607) (lf 3318163) (lf 1543577607) (lf 1543577607)) (node (lf 15637733513) (lf 112157702848528) (lf 15637733513) (lf 15637733513)) (node (lf 100949364644900102929432590) (lf 1135030259721961536) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 9224480056519836713138) (lf 8707709956493916209164) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 5301739535) (lf 10939269136) (lf 5301739535) (lf 5301739535)) (node (lf 1098981675520925874) (lf 1116976278525181976) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 135804116164807) (lf 81370236092436) (lf 135804116164807) (lf 135804116164807)) (node (lf 1153058410315186360) (lf 1062950674377408548) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 10268893331) (lf 12080930880) (lf 10268893331) (lf 10268893331)) (node (lf 1548349) (lf 102266661453870) (lf 1548349) (lf 1548349)) (node (lf 1892581) (lf 1062963868517261392) (lf 1892581) (lf 1892581)) (node (lf 8658034785) (lf 101167015591986) (lf 8658034785) (lf 8658034785))) (node (node (lf 10805813397) (lf 702645106632753168) (lf 10805813397) (lf 10805813397)) (node (lf 5436383241) (lf 981896881033134156) (lf 5436383241) (lf 5436383241)) (node (lf 16040960235) (lf 97865662087176) (lf 16040960235) (lf 16040960235)) (node (lf 3162411) (lf 134153572876356) (lf 3162411) (lf 3162411)))) (node (node (node (lf 7305658333200028598407) (lf 3342701) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1548459) (lf 6715317487938654404632) (lf 1548459) (lf 1548459)) (node (lf 44535523155985) (lf 1008919573745631310) (lf 44535523155985) (lf 44535523155985)) (node (lf 139104933028021) (lf 127552744914956) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 1543675923) (lf 83567178965016) (lf 1543675923) (lf 1543675923)) (node (lf 101717107957911) (lf 98966515859484) (lf 101717107957911) (lf 101717107957911)) (node (lf 9224371956382669815962) (lf 846767995786592294) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 9298289549712696230074) (lf 1098992666072973348) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 10330428900450345598996) (lf 100066497396790) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1135011022429913244) (lf 1008908577555300398) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 7852597349) (lf 630578717038575624) (lf 7852597349) (lf 7852597349)) (node (lf 3285391) (lf 127555295051826) (lf 3285391) (lf 3285391))) (node (node (lf 1564833) (lf 85766202163216) (lf 1564833) (lf 1564833)) (node (lf 120410416455883) (lf 1135043457619820664) (lf 120410416455883) (lf 120410416455883)) (node (lf 13429788193594314408036) (lf 108860778528776) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3178809) (lf 9003056054142271029322) (lf 3178809) (lf 3178809))))) (node (node (node (node (lf 1335431) (lf 3342661) (lf 1335431) (lf 1335431)) (node (lf 15100813465) (lf 113261777895440) (lf 15100813465) (lf 15100813465)) (node (lf 44535388872717) (lf 1116992771199991862) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040911055) (lf 7674512144379207122956) (lf 16040911055) (lf 16040911055))) (node (node (lf 13624254603) (lf 3375485) (lf 13624254603) (lf 13624254603)) (node (lf 11289920813158002606098) (lf 918833290231250968) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 15034097870) (lf 9127321608) (lf 15034097870) (lf 15034097870)) (node (lf 16712130743) (lf 7674728321559367811092) (lf 16712130743) (lf 16712130743))) (node (node (lf 15944596496389) (lf 918820090991108124) (lf 15944596496389) (lf 15944596496389)) (node (lf 136901614297269) (lf 819740898383806492) (lf 136901614297269) (lf 136901614297269)) (node (lf 16980222109) (lf 1044940129259290680) (lf 16980222109) (lf 16980222109)) (node (lf 16980549821) (lf 108862791794726) (lf 16980549821) (lf 16980549821))) (node (node (lf 3959644171) (lf 113260637044800) (lf 3959644171) (lf 3959644171)) (node (lf 1630403) (lf 123152819290158) (lf 1630403) (lf 1630403)) (node (lf 7986798663) (lf 81372987424776) (lf 7986798663) (lf 7986798663)) (node (lf 3277077) (lf 7453367414664683094076) (lf 3277077) (lf 3277077)))) (node (node (node (lf 2483200005) (lf 3490127) (lf 2483200005) (lf 2483200005)) (node (lf 30239724199943) (lf 1135009369000722448) (lf 30239724199943) (lf 30239724199943)) (node (lf 14027432133) (lf 963882476215304256) (lf 14027432133) (lf 14027432133)) (node (lf 7986896947) (lf 6789203536828359393292) (lf 7986896947) (lf 7986896947))) (node (node (lf 9887797112474236461066) (lf 10939293760) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 8929061901273685835922) (lf 9297978751853001097240) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 2007251) (lf 909832137485139980) (lf 2007251) (lf 2007251)) (node (lf 13872528070710125199416) (lf 11140382756) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 12147990677) (lf 10939269166) (lf 12147990677) (lf 12147990677)) (node (lf 94905178124558541550665754) (lf 8043699236229295472668) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 12987084341976450596896) (lf 13288333382) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 2056431) (lf 107763548586026) (lf 2056431) (lf 2056431))) (node (node (lf 33537319477269) (lf 113260637323342) (lf 33537319477269) (lf 33537319477269)) (node (lf 127007486173319) (lf 1008908583192756282) (lf 127007486173319) (lf 127007486173319)) (node (lf 8121098345) (lf 7305676339897124077576) (lf 8121098345) (lf 8121098345)) (node (lf 3522847) (lf 9003074060844199149628) (lf 3522847) (lf 3522847)))) (node (node (node (lf 2617434119) (lf 3473761) (lf 2617434119) (lf 2617434119)) (node (lf 127555698213000) (lf 113257214492688) (lf 127555698213000) (lf 127555698213000)) (node (lf 131405666967751) (lf 7896134317226884448332) (lf 131405666967751) (lf 131405666967751)) (node (lf 1675407239156768882) (lf 107761535320076) (lf 1675407239156768882) (lf 1675407239156768882))) (node (node (lf 13892706443) (lf 113260637044752) (lf 13892706443) (lf 13892706443)) (node (lf 1499191) (lf 918817894384107544) (lf 1499191) (lf 1499191)) (node (lf 999917328870719638) (lf 12819005460) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 8389615707) (lf 891820483057057828) (lf 8389615707) (lf 8389615707))) (node (node (lf 12282159251) (lf 117659825102934) (lf 12282159251) (lf 12282159251)) (node (lf 68723839311901) (lf 123157382692910) (lf 68723839311901) (lf 68723839311901)) (node (lf 1876131) (lf 1098993770618060882) (lf 1876131) (lf 1876131)) (node (lf 8657838145) (lf 8707709977384637136946) (lf 8657838145) (lf 8657838145))) (node (node (lf 12684861581) (lf 837753097467133968) (lf 12684861581) (lf 12684861581)) (node (lf 1477237857751449608) (lf 1135019268364009548) (lf 1477237857751449608) (lf 1477237857751449608)) (node (lf 16040943819) (lf 7305739390291907379208) (lf 16040943819) (lf 16040943819)) (node (lf 3309867) (lf 114362497499206) (lf 3309867) (lf 3309867)))) (node (node (node (lf 13745036271621) (lf 3441009) (lf 13745036271621) (lf 13745036271621)) (node (lf 15906201741) (lf 8264843990133075312664) (lf 15906201741) (lf 15906201741)) (node (lf 62128917192783) (lf 9298276025712291807322) (lf 62128917192783) (lf 62128917192783)) (node (lf 139104664461493) (lf 882786895388770324) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 3422740499) (lf 918823944382414872) (lf 3422740499) (lf 3422740499)) (node (lf 7010591510958326464662) (lf 918820090991198236) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15101288605) (lf 945860936517435434) (lf 15101288605) (lf 15101288605)) (node (lf 70926889558125) (lf 16375513124) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 88520954912905) (lf 981884785264377910) (lf 88520954912905) (lf 88520954912905)) (node (lf 516151) (lf 112155286831150) (lf 516151) (lf 516151)) (node (lf 7315693637) (lf 7305541231908302716936) (lf 7315693637) (lf 7315693637)) (node (lf 3350935) (lf 7231970454783723536440) (lf 3350935) (lf 3350935))) (node (node (lf 1237135) (lf 1116978477548142608) (lf 1237135) (lf 1237135)) (node (lf 129207314800843) (lf 918834384642506806) (lf 129207314800843) (lf 129207314800843)) (node (lf 13429788193594314358860) (lf 8560199052099731406856) (lf 13429788193594314358860) (lf 13429788193594314358860)) (node (lf 3391803) (lf 134154378182736) (lf 3391803) (lf 3391803)))))))
set_option maxRecDepth 524288 in
private def p32648 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2a404f8f371c9600ec84287c10eda1f343eb826b04a60cc478682bf05be09240308f8d078e136426b8304813b001404e906f1f0d0276424809d1f2241b41ea8f92a0db08dc7ce863b1f2e13bc2ae8559085a101422c9094813b08dc7ce88490c7a3d5c2a98551000a022c01185730abe156c68c8d1d20f2392c04d809d1e6e41f420b8f9b21123b5414390150f821db43eb826b06620af483682dca0fb41f40025079800a106483e484990923e6c83c90ad850a392a83cd079081e21247cd85911f0e106420f8f911f260f2c24e84591f1941e64248f9b000a164483e8f869093212476a50618e0217f2424c5eb000a08dc2dc859520de21224adc8711136219a424cf911092094c7864849800a027c725803b01523cdc2e785b90bd608dc2ca82250116008c00d85730abe15742ad85570b3a40543e0876d0f9a1f5c433826b0aaa0cc40048397073609247c68f9705be0f1415f83fb08b23e4c262842105b2256a002c2371f3a15cc2af855d0ab2001476a822520c23e1c2c880491f3600b48568e97007e42bc1298f0d0b3a41e43e087c70eda1ddc4338849073217342aa48499f2210cc42450af8c7618f47cb81171ead2126424840aa15b4184853c4cb1f0d08d61128234a14b089401d823aa12f17342fc5061a14a103c11b8f9d0aba156485387c10eda210c84b8045008e392c74b84191f2241842055097a14e1f1c3bb879f1daa010c002855f0aba00b407a90971d2e42ae09290a982d6022284bc0f50f821db44218395046e3e74085810d1eae3e5c31e84ab09a6425a853ced500864212852ced5008615cc851d09d103a1dec3e490a18086405284fc1b7024d42761ca83a6a137173c2fc50998e02152284bc55d0aae0f2c1e38f8c8353086c0c4400583523b5401d8e4b21123e6c00282811f0142262c88ed500863e1a002d0891e6e06a40358f8d0b3601a47868053003a3b542e78001044e08dc7ce85730abe156c11a87c10eda1f343eb87eb049209ac00282df06620afc7ab5089835201a478682270ae63b540218f870b223e6c8448234835306a403490791e1942561e58f8ca12722444395079844e41e20d4c01d00a601ac7c683cb1f0e16447cd87c10eda219c3eb87cd00d23c34113859b072e004411b8f9d0ae6157c2ae855b0ab2346412482df21263cdc2e785550c7a3d5c15f82bb066209ac04780971c963e4421b80cf081606a41b886f506a5424e0358f8d21123e6c2c8909187963e1a844c5590abe01ac7c6859b00d23c343e0876d0f9a014c113827504920b7c3e38777111608dc7ce85b90ae617ac2ca9089211e09dc7c0508f8e02198a844c01d1f3a157c2ad863b0c7a3e5c7ab83430576131416e42379daa164c7c38043044a163c7cd8573211208da846c7c92029422e20b84231f22027c72550898f921dec40e8ed50b263e1c02183950ae642247c88417074d422676a85931f0e010c1ca858b1f3215cc2ae8557074e10741e583d91f263e346f1845900d60f12424c84920c1421e3bb888b0cc542162b99014a1073b5401d82250ae608ec21183950ae61f243bd881d074d41e62b99078a1031aa40b38302a0fb42042b9907d103a1dec3e490151da9420668c8d1d007a010401b8e4b1d2e378c83fc09b20d941f61ca907b8ae60e9a415c82b1136206283cc2371da941de7c68459078941d61ea83d71f3241ce12e8de2a0df3b5483784cb1d2d41be2c88f9b0b9a0e642c98f9d0ae6022c1128d171a3600fc8378e4b013a3cdc83287c10f8e1db43bb876b0fae1e7c445826b097a41747cb81970c7603f433187010f0141c6228849ca0df16447cd85cd01164152836c01b00260264835c08920d305fc0bd82048f0b160c02083a68f03049c092800f040e05240e587ad0f5e1e143c087b70f4a07bc02a8178a0cf03f409350658b0a08ea831c6a902ce1382830c4e709de3e5c82fc39b0c7603f4256505d844a12f47cb80fd0476416e09390598f8e415e43c879ea0ab160401d82250732106c11d87c10f8a1db43b9882b0f1a21cc1f880bd0bf211442418f93087e1272829c6c10d8e1d22828c04d075d413e0a6868b02f2413635e85ff8f52218c44b45478a5a151a2fdc3a1209915262ff85490bf541362f380a90811406e1ce8441075d0426379834e820f042408382048fab08c4165901a88d714cc235477f8efe1f52825c7330c6222ac824c8ad10f5211e44d882a90431db44104005800a000c4234839910620e2823c89b0fad41160ae820490df1ddc424476f8ede21ba821c58d2069211e199863d05411fc63bb87f090471dbc41147ed905a224442347cf8f9e22743f6504187e240fe41887dea07b17f481dc82b113621c281cc74f0c6140de44e87cea06b0e7422183ae90631dec418503391361f32818c7cd11361fda3f7c7ef205f22443ed502d81e640ae42f902991061e62813c16102ca00b2812c16302be00b2811c15902ae00b2810c0d501e1407e3fe88ad113d0e3e1bd838e8f07185c245875b0a4e035410b853d10b2217c3c28783109e1e6444084ed01de106c317501d8586042c15d501b8216192c15d41a9834a06a4205501988463e7a80bc3cb07b237da80ac225046d404e39d873504da0d4a038c06d00e2081270cd013202a00c401a8e18a02b404c6c7803b1ae9404e0198039007e35da808c2190719) (ReplayFast.packedGroup 6 0x13aa26ac52909a9115e295845687df0e641f743f387320fca1f6c39907d912b61cd84ac8a77149429d45378a4a14da29cc5250a71438610c90e0a1b30e0c86c50b58a6242d2867c22f219d43261c190c88a7b085c29e47898ebe1e22845c5d52115417632a905c92b70e844ad4785872a1e12828c58121491e061be87808eef0e743bb5035873a414280ec04d206904261c1810888df14cc23743af873a0eba206c3a10819101e1d08406880b0e84202452f84624072234c53308d1119e299846688db14cc2364301870a0c02182c38506090c1e1c2830686ab0e0c1aa434f87060d3a1a6c3830699093e116824e856f08c415b42bb84620aea25dc3a309750f1e1cf83c689cb14c427244e38a62138a270c53109c10bfe1c282fe86070e1418142bf84620afa15cc23105710af611882bc84eb08bc13a43c5873e0f121e0c39f07810f0e1cf83c288130e84204440b8742102a26ec53109b9137e29884de89ef14bc27b50638a62418a3b9c2310ee542061c29080a087013482150ef9146228438350ed8b161a12875c17721d321743d3c8950f4d439e2b186848feb22543fa50e5834e0782446c81d1119438e3d0888ca1c314943af853aa02706bc80950df84160d6486ec1970391436e106886503921ed640b87b4a1a3086486850d98dd60d3a29fc5250a7d435e1c2815b05fd435642e8893912a224a869c1a5018a0782868c5250ebe14ec3eb838ea19f0e842f3857086a30e0c1a850cd83e207e40c247e18b9e023c2aa826910da16ce40487e08b5f16cc2d78748853f08ac14f50cb84360612864c6eb06a1431e6238b4506b230d2824c6310fc741243f150c581aa0a523bfc5a10c7e0bb42aa82490efe21b21a9c38306a5430e1c186eb06a5099e114808f04cd4306114808f04d542fe85f8fd307a63f0285fc3d9079a3f8a85ece4b02e6388285dc08f08364102554caa921762eb41888bb6a1770c2c1878bd095532aa454c830d153942e639e87350dad42de3a78706a16b057427050b38706191c3258354a0830e642ea9041211542c601e83a6a15f07c40fc8186a12b0e0c323864b069d422e114809704d50e9e2bf83a6903b215c40e508983e207e40c6508581fa00fc8329059a0b204923d0c8570f411e8e40487a28fb715842b186f68fa315642ad86f68f33125c10b875b0a4a185c1c080d50662216442f88ad11061edc3f188ab0f322204841829501de03c4317863104c2167402c808f0062173c2ba826b0fbe1f6c42b88910ef221a43e8800f0aaa09240a7869103de1ccc0c886db06a5420e30b838101aa0a4a83ec74f0dbe17d4384862f1142228c43e507b8ea60e3229ec5250eb6125c29e5079806a4052837c08f013941862be9060a0db16042e78229011e42941348fdba08e1f02366ce730ec61d22362c6c50d9a1d22774c09704d11fae44d87ea831f063c2c285811fb5063e773857d1dd1062e0c581f3031d417608b84ba85e70dfc179478986f61e22159c02d204a0acc18150559f96108c7374feb90163f3e45687e29f87149429e81c71f2f216c3d7c8a30f5d3d5e0ae818c9ce71ba437385709cd3177c3104d179cd23f3c68b8fc29cd339a420c84171ce539a67f584231cd137be0f480ee9a3706642764d178836105c72e495b813e102a439cdef1c0e108c6c148618a4a08643c4853d0faf204c3cfc86310c11e2610c83908f031b940d0833e8ef714bc1c186f50e911dde02783ae8ee7195408b82ba8db315544ad85fc8aa703ec09342398af608e20efc7c3113a1e22002c573000a3e642c68ed51f0e010c80a80051f3216347c385891f36420c72587c90ef620742a98f8103be00147cc87c90ef6207436c45538f921dec40e87c70eee222c0028f990b1a3e1c1ca8ed5008615cc1d380051f32162c7ce858d1f0e16247cd85730aba1564207841721163e44205908f09de18ec7cb41df881e105c7c881df211600147cc858d1f0e16247cd90831c96154c6f1876d808a033a36cc58d1f0e0e5476a804320f5154e0028f990b1a3e1c1ca8ed5008615cc2ae8559074e0f341eb840f1f1a3e4c22c8408846f10648564005800a378c76a822520da154c7c882370ae6157c2ad86d90b223e6c2e690150f821f143e3876d0ee61ddc3eb88730f3e1e042fe841b1c9609e41408f371f02025c135833306623d5c68b81b703b63a5c16e9067057a045c7cb4d17800a378c83685531f221b642c88f9b0ae63b5480a87c50ee621cc2e687810bfa106c725804d081e41bc0674781800a378c76a906d0ae61b642c88f9b202a1f1c3bb879f0f821db4421876b0aa63e4411b8f9d0e023e043c082811c951e0604885cd044a0e6468b8d1b0e0212f42658f971d2e18ec07e905d20aa1e040cc84ac8db300143e68de28dab1b6439b86d4a0db00d476a45538aa600146f1855d0ab241b47c38433081241f483c8f92a0fb00141ed8de2a0f311641e98f8ca0ef424c3e2506d800a0f646f1484983b6033a2a9c0051bc6154c3e6c3d91f0d154e0028de3013e392c01880a91e6e08a4045801b046e3e742b9855d0aae164476a8f9b0b9e40543e087c50eda1dcc433878d013a3e4c25e8f97073618ec2aa859b20ed0276018842101d202f2002c2371f3a157c2ae855b0aae3464002801b0046022c424854d0aa2154c31d863d1f2e3d5c76a809d1f22)) (q (ReplayFast.packedGroup 6 0x465c5fb8bef17e6289c45b8b63233a46845ee51a581de468e814885f0a79468636e896d12d6142c29e8beb0f322f0c8cfc1a10dca1e0a8cec51f17ed466e3c88876a33309d4144519797de45e65f98a2716c62f4410b86dd12da25ac29e91130f3245e28cac75306b644fa8c9c3e5107611528c8c6a10e91463e1f2918d8c3611528c5c6ef06a246263278748a30f186c149518580d602228bfc6f306a545e61ad8bc2916f45e445b917f0a1e2fda8c1c76b23031f0480a517f97e6289c58d8bdd017208243a785f516c645f606a86171f8545ee0cb8359039544ae1af912aa2f3289c58d88b717ba2fbc8bbcbf30172082429e885f205245d607780d516c5452e1ae914aa2e7035407748b7916e2c6a8b5c7510a7d22de513916b17a22fcc104875d116e446c1af851317ed45ae5138bef17a21b744b6896b17e645ac1ac91731785453e1af914ea2e72d8c8b8c7990a7945be861916d84c2420a8b5ca2717e6453c5f7516984c2420c5b151678dc20d02822c531208945963a9915d871e1c24413c88b101904ce413885e825704cc095802c8dbb2fcc8ae8bdd0dba123c51346dd944e1b741ba8bd1042a0d5c5f9911b22ba2f745fb85f5102222043a7862f0c2e2d8a8aed15d0a2a1b725f1c08101e122de4088881102620fc3cd849917c622da8b1c1370315458610c9112a2bf08641ab9112a207440c317515d97e62fbc1ab8a27042e45245e85123842e020488ac53f21d205e236ecbf3144e1b7488a8bef2246123c2898bdca2472c6c104835717a24474409879b0f66448c5ee80b91bdd448e88a8bef0a261b7288acbf32246445458d513b8eba44ea8adc1e9227d456637283e509d9455e1c6910502f145568128304a2a7037422b46dd97ee2c6c1ab8bd106ee289c5b18bf30662453c5f786dd091e45462868bdc8dbb0d5c8a78bef0c2e035488e880b1f9e0a5414988111102204c41f879b04161d4c1bd896d12d644ec8a1863110a617d42f685f32182167402c8bdd0fb2411c8178be3206e1f042aa8249046a1b743488cef10cd453e1059148a29b1bd427b514b8dc2065c1be8751041a149442c885b0ffa1ebc4458341067e07240e587090e0e22bc04785cf0c7a03ec05c85f910e2411c3f587bf04d20a7c34a861910cd452624b9112a28f056c181510f8c2a443a5f1c49917c618548a2c0d708ae0f4c318514381aa44fa8a0c04b019d44fe1c7911901dd44f630b913ba23a44e6883862ea24b17d43a781990dbe0f94384912509d944de38487b58f6a22a289ac1cb21f603ba899c1a109d944c60fa81ff030d44be0ad8304a1e343c429f4def9bde072a896d119071d44ae3a9838ea25316a423351278b6a0f1a892c809114d448e24b8a26a243160488fd05110ab41dc2fe47ab87f602aa319c7ab10a918b631987270c594476105911aa22b0d5c1069114a2371d741c751198f36204a88bc75f071d44565e891138ebe0e3c888c7d70a7d443e06b8454a21b40a4078510b910218c2884c1cb1f2e14fa883c815110d44163d48812a20714fc880c79f110943fe77480f0a1fb20ec3c950fba0521ec287cc86f103543de36f84eaa1eb049c00580c0a1e707fc0c650f18e12222c42d50c58a7a42c681580f08b6716cc3de5085805a41ee0978188a0cb219c42c50418efa2162816c06500ce08123ddc7790f75408624b902d0a7940460f788689f8703bc3178ee98f3a221a68dc6df110522de5f188b581ae03c2459c8810c5d201640288649163045c32a82bc915f1c1c2be87088f330e0c3cc47e184521f82159c38505651dfe113877e915b08347e148ab8b0a423a430c37b10c1228e21190b09143025c820489d8702431244dc37b20f522561129084874f0e541d348918baa3ba2441c5271a35218e01f906490af161480a4239844a08e22a9c0410aa508ce112823287230dec1c8429387020a4a135c22904d509a6114826887eb0e641fa4853842a408217ac37f05e909261138248848f089c123429587020a521f8c39907e10a461c08290854708ac15142a184560a8214ec22b0539205e1bd9010871b0dec1c6438b86f60e2a1c4c37b071112ae1cd84aa87730e5c1dc44a78736129a254c39b095113b629384ec88ab14ac22a44e98a4e13a23dbc8170f6d205640b8814900b205c40247e9902e1fa23d5c8170f551e7640b879c83df218c0f747b390c61eca41fc863107d202643188528f37218c3cd47a990c61ea2007c809001d1f2e40487ca8f2320243c847f390121fca3bcc8570ef11e3e42b878e80c7220c03148819106220241ec8831079209e44188268fcb220c3f2484d912a2132412c8951049222e45188a090a3228c4284837914620da3ffc8a30ffd219e45688668efb22b43be484f915a213a41dc8ad10751ff645687fc90f321e4445480790f2201a3fdc8790ff51d864488760905b2244416478d91221e323fcc89d0ff11efe44d87be8ed7226c3b548439136210a3b0c8b70ec11cce458873290db22d4399486b915e1cca434c8b30e65219e45587328aab21a42aa47bf90ce15523dec86d0aa91eee435855483df1ef40f747b98f7607ba3dbc7bf03dd1e1e3dc81ee8efb1edc0f740638f0e018a007c77d001d1de63bc800e8eeb1dd400747718ee2003a3b5c76b001d08ee112857d04750cfe1be833e86830df41a044eb8a4e) (ReplayFast.packedGroup 6 0x33b46738ccf0b02329401a8069081e325c6829015011e1f043e487c5208e1e3c8498269017a02742fc85fd0c2e1d3c824889c99db173c2e68d05192e3522674c333243532fe6588c97197d339e92e8cf524f6339c67c924d19d201a41e7843f19d934ae1e98d2aa4fb1f7c3c79212a4f7497467a8cbd997a33e2935d25d24d633e2034ccf904aa01a293cc56904e949de07e8d5f87060e1491882bf0c96357a2d9c5d50b66422a059c0b30ed549d693a857b0af2339a93acd350b0e33d2654c5610c1d01a667c8069195149ce082876aa4e30e0c1c291b782160afa2ffc14d236e17fc0bb526fa3e21f8c44e526d8d6a02c2935c3cd249a0f646a052698ad21a12933c5f10f7d499615c82b70ac600741274cbda49a0f2c1ec8cbc995349346548d351a82094c1e68ca49a7b023c05e4ca9995234f4931c253193134f692683cb197b094c64d4ca9a49a0f4c1ec8d2a994f15841274c97870632562f380a904e9324e20985f880d333e49268cbd0ae616342c98591070a155c12780690706156400d82750ab6007415f8c931ac20f4c69e4c939952329c64d8ca51926325464b85cf072e166c112863d0f7e1f0411a52618b9e1efa92ec25519f132f665e925d19f1497e2ea83f0a4bb094c6504cbd997a33e292dcae124af495c6084cbd80f249341c183850eee40d41d7801100260054017824f0ac2158c2d58275057e32f46b08d3d19e2337c6808d0d072e016c112857b011e03ec8c152598ac2102292bc30b061e311a92ac0350471494e3af8860a4a314ac06e81ee93bb277418689e0997b333c65e83d31919493e3bc87c8a49b0e14925c5b500ea093a924cd191ad61ad46b0495b8bb6256a923c58d0eed491604492438036033a920c7c10f921f14423878f21260fc405e84830bf1444e88981c8a47f024491ec7c90f1e03022fdc4590bf548ee03583c687e7025c2ea83f2a403480411a52398f8e48de43c865ca46b2d9c1878a8ca467415c3e391e8a4630e0c1c2922f822e195415f522d8bb6183a915c58d245301241d7522785020b72912c58d2069488e84985f6a44308cc90fd20d0179487622683aea4370004001826b0fde0a82603cc59061e301a90cc12521c6198290bc64b057148561ac8bc4a427023c06052118666483e2e790c0a41b1e343e2520b830e0cba904c1e103862c365878b0d06b62c72903c72106ed481601f91fca40716a41e352018cc247fe43c87c6a3fb04948fdd0570f8e40528fcc5850c7a47de33091f5911e47ce3e59014a3e3185c31751ef86fa1b8443351ed8eba44fe10a913ea313194c8c451eb8dc21c228f4c03f0465479e05c8209039547962c99034a3c71a2c35b51e18c2e125431851df8bba183a8eec1f909ed463606e918ca3b7108c75051d982ba061a0efc1df2029475e3b186750da547563b386d2a3a744641c851d1832e473e370833ea39b1d9c2a391cb8a1a12728e4c75f238f085c249853ea38b1f2c3de51c3852e196416d4b1b86ba2c6a8e0d025005a0a9c18151bf85560d428dec30f02961a3417a51bb897e13da8dcc16709c944561099114a36f1a2c35c4111822a044410251b59fe639e420c8fd4a36712bc26e515d8ea61b7c8ae51b18706069c10251af834e0d4a8d3c081234d1eae06f87aaa35b171c12f51ab868246a63ff880ca22f086488b51a18dca44ca8cbc21521061d747e7880b0721462e104874f01721fc28bcc867234137be104879b0f6637ba815d02b01dd04ee097813b005945de8cb80eea08314940a690410a7d45d62c78684a2e301641245169810205e28a8c6df0e112d8e5b181c8a26f011c04450fb82be0bfa41ec83d10bd43c608582b6a10b059c2714bf78ea243c25f9c8590a7d2fbe5f7818d031604ec8114bef810a021c811908497d700740a14bdd82aa1a5c8084bd180f203c25e1c0f121f607225dbc7b503952d8e3d988029637065c3709137039522ce42f872b1165289e02c859d0f7525b61a084ed1012200a4b5c26b00b206763bc87de816306744b58bdd01622fcc245851117dd25ae28d819c916f1bcc13783528f070e0c8c546dd808e40b4016451f8f4e203c1c8450b8b620f1a0cec50b144e02c40ce8bdd091a45420cec0b10a2606745f7450b97ee289c2858bef16362f44105912b10261ecc1af850d17ba02e40e5819909f22faa285c0b1033b125c5f940b782b60622058cbf3116e289c058851f17ba145c5f786dd0a1614f45f588591f9e02dc5e181a722d2430a05bc6e503421e0c5b140b197ee2fcc45b917917de14545ee84ff17d61b7c29385f517a21d4c513821506f625b44b58b6301aa185c3f8862f016e02c4442887b110e1e6c7e78867102a214c14a86870b420e4402c823d06120b9c5db8249060a1f4c0a28779033a1df28b3c38f0396444e3d988129ca7035c07748b7916e2fdc7298bdd222645462878beea227289c8bb8b1a9ca722dc5fb8b1b17e62d8c2898bef17a2289c10486dd12da25ac889835922e22f0a45bcbd11636394c05688b69ca7289c104912b10261e6c8ba48b7944e082489588130f3e45ac5f7835f116e1b7472980b922a11fc62fa917c8eeb05240a3829f0fe21dd20d2c19722cd068e0d181a50059459e1ae9166a34f052c0bc48298f3a20a28cbd0290f7122de8cb8511116d468643d862ea33b086c09b8188a32f))) (q (q (ReplayFast.packedGroup 6 0x33946948c8b01f640543e087c90f961e8440e8127213a06dc0df81bb190a0bac65a8bbb16ae0d7c65c8bc501b2143c3db8bbf10ca12143af853e996b06dc6428333196a341a688ccdf0c7a161c0218069070a03ec69b90150f821f243e387eb0f4221e414f81250cc20b840b586ad065e344269bc0fb0c7a161c02190150f821f243e387eb0f4221e4150855306ba198a697c2811995347e2c390a09a2b161431e9015053e33663f587c099ab44ac668c77d101532fe10591669973161c0218395044e08fc8c14cb1866632fc65880fb072a0e141ae83591972334438d8c0b17160a6c6524cb9882e17342fe4ca580d2089c1c18ca4996b01a4113838305360d645ac8ca5848208fc3de876b0b92022c13a4c8d80160a8244cc815113132263ac8390990b0e0c1c28bab175a0d645854bfb96422ffc1ac8bfa887b13bc21e4897842a4652441c459093918e6819824687cf33c41f385871a610f9e9188383070a0f9c4418cb9008632246628cab01fa18e466a864b19b20afc65a8015003a40543e487a1024a05ac0b98089191918e665c888307ce32246559231198a03f4642804307060e1431d9015112e1f243e387a110f2049409386610cc6081c31c4c89a462337c68a8d5d1a3e03f46448043202a225c3e487a1103a0494093878502d605cc0db840f1a0a329268fd2311aba03f40218383070a35c43258cd9057e347c00a801d202a1f243d0812502d605cc0448ca49a2b34543568d271a5e33e4693840f00860e0c1c290150f921e8409381b7197a0afc3258d6a9a5f103c0218383070a40543e487c70f4221e43308635057e03d484f8cbc9a571f2c4314d278086428a68ac04324620e1412d8d270cb240543e487a1103a1e1469581b720ce04a468a816b155234b61b882dc9a57103c32c8383070a32f491382b69a4f010c1c1838519f240543e487a1103a049c84e81b7081e32f415f8d218ac6156c2e34d05808a491267fc7c919fb207484e4cf981ea49da31cc30f062218e41ae8bf88c730a5c1c18385061e0c445fc819703961eb43fe833f23a218e43314cf58a5212aa44bc897202933b62c485c699b30e0c1c2864b058a0ae265cc883197233b466c48978c7603f41cd8069044e0de43e087c90f8e210c3d08879095612b483381250cc2198c345814d0dbe0664103874d0d7a413c44b8059101207bc3b5809309d933b61428d3719da0a046904ced807e48c46978383070a40543e087c90f8e1f1482387a110f2424c64c8d390c960afc00a802320ce06dc067840f087634b4676827919f933b62e785fd06ba422a64cc63b211d220e1f38383070a1f5493890f10c6a0b1c4418cb9046a1f1c43c8d211a720a144558d369107010c8fa8ccb070a0e0c87882c724e21f544418c9919da09746934a89861a0c445444ced8c6a22ac142825d1add326612e8d7091070e141c190f1058649c42ad86350ac61f544418c9899cf111c2504c998e761d0c3308d710da6171a4adc5f51f85220e1c2838321e20b0c938855b0ac61ab4034823d23590f9e034822707060e142ce8c99072a010c1f387d524e243c431a82c304721f043e487c70f861efc40e88790ede220c66a86331969220e2dc8285249201a42ce85c1213a19842f78d728c671ad433043e799be3264021839500d21674918822704721f043e487c70f42207443c895b0f0a0f646ac884301fa18ec83381250f7e12ac25686610cc6081c0a683e70dbe220c35a863302f1256e02182390f921e849188383070a256c6628cd501fa192c1ec8125057e32340b58ccf802a0074044495b808608e43e4881d0f42256c13c923107060e1467f8d0701fa192c093909d199e0afa4adc04304721f2440e87a112b6357c07a8127213a333e0db840f1979256e3e4881d0f4201a42ce8383070a03f4093909d036e103c4ad82bf197b005401180ce92b718d4325839500d2089c3e087c910861efc40e84ad0b9e175484e84e71ae6352c207895a993348c4697839b197201a42ce822707060e1464c82b721e20ae407a802319b218d42b4803f04ea08e467e87c110861efc25685cf0baa139c69b8d2d087b10f44ad4c99846a48c4697839b197201a42ce822707060e143e087c90f4232f464c8045050a34dc13c8cfd0b9e1efc31a9271057e336407a801d007e42aa65eccb9197a0a1469b4cbd80f21f1c43c8cb90b7248c46978069047a097c14082c51a4234e431d88aa993b1f2c11a4c9ba0ee17e2229c5f9089b47cc43b4069889a33e4129806908a60f3c1e98c9c88a7113467c825300d2493464d83db1a7501a6229843f00d1114e67c845324c6113467c924d1a55114e65e844d99f2094c92e8069194a333c2298d6f089a486a229d25d194a486c92e8ced199e33d467c924d1a823294673803500d2103c22184371aaa3524229926b1a0a025c82483f0a4d709e4667504999ce34d68f9883299eb339c92e806924ea16042268d6e999f49746528cf51ade34d492e8cf51ade32940348ccf04f634142ea8d49086a486a69ad25d19f249346a0806924ea11041e88d54999f497467a8d6f199e339c6528035202a497467c924d1a8201a420787c1108e49ac69a8441086a35546a4845301220fc267ad25d199e32940348cf51a92024482487c90f1e02746aa843f243749ac69a504999ce160483c4cf5a4ba) (ReplayFast.packedGroup 6 0xa8293dc0fb2329020e01a8082a28b12548a24cab8c8632aa6b8c03b1ae1339601d8ce4a07b104c81e45b3873216ca820c21320810ace2b682b28c6715dc3194d4980623522937c61724dd469e10791a6a317123c8c5513d8eba44f28a1c2152285448e2499122a4c7169493151a5842e469282ec03d20b9357e01c8d5e992715d46495251870249428c7c0dd231d45660d09158a2e708548b95149842e45220efc16303bd018e0ad80629967010c65951d186ba4742895c20b225549de106916a9eaf087c7ab48a3872a228a448c2291121218e1128862902f1d7c40b5275a4ea49dc4ca8359126549de1ad835f123149d64c289ab06ba246a935c3cf1dd9349e2c38d2684d3023c2e78268a10b0fec06f846898ef1aa4842483d8b4a169c3a442f38d1a0bca22bc53f107a115a2b2c5650aba171a534c0730785297652e83d707a23f0252ecdf7079237c223cc47914ba11f424a8c7694bb11e452e847b14d1498e2eb85890ae111e6249849108f2297a637c5ad078929560378204890b29542498491090a295a52acc6f14d2121c52a4c6f892a122463741df84960c12041c1df010549861088176a4bb082c10a821113ad49361ac8b16a28b185406b881310221e6c41f8881228a03c2922c61d0ae1469606a84972349490606b84830c2a115a90ec0a709ea102a90dc7630d9d47f633e86d4a3f7185469551f3833246b28dcc20d039146b610681caa2f7082c8bd4aed861a0c2c5764dc9807e37228cac63d053d461e16282baa2cf03f4902515b8c961a126aac03f1aa942a685491fca24f3f6c8454d5d807e3572885c4bb09a1438e01f8124a1c31644026921ca043085c81045f9845215d4930444d8b9e00ec2bd844d0bf143562bd91f2a193042c0a14bc384122f0a123c59d00b2091a855c2190ebe0e443eb90e0a14320fc22a509f8a5a14cc24f508f8c96042c16582bca11b011404450678e3614826e4c63b1b92419a416c771105a3442838d0d50d79417620c909c9bff02a42f3840c9bf3192c15e4df5a3f604826e4d0e30cc536961818305055209342b84da381ba461a6ccc20d1b27327c29f4d9181fa18ec3dd4d6f991e0e42695c75b092e14f464fd1010c611e3605e878d0ee132463ae838a991f442c4084827904e1c1a453c3a320b922962ed840490d701ac1e147ff891e02e4104874f06be456c8b346938d1605343ac83110722203c3d3884d112605e4344c4d507a61af2320c6f503660d4a30cc35f06ba2b02276c6410dc20a820a9c075224d040e1b590c880c70c84182405da11a018c83881530206017431d83ab009200bc00990510f82210c25684e7081641443e08847044a18646fe405d805e054c838858502063574112863b00920e6c43188950f821f243e388430f4221e425684ab20ce198c3308527029a06f40dc874d0dbe1a2c38488a5114e213440484d509da02443bc805d193e07ba2eec061048d054e07e81038092013c6cf40638092013c03180fd1b3d018e83880630c760124027802f0022040c6c78d99044a161404891810ac217241cd88430f7e1dac25584d3076e35ba081d0710092040c0a9908d1a5642342c280490206054c03185c90c7600bc1cd884b111e1ef425586610d5a17742cd83b710c615843e0876b012238046768dfe8bbb00442b084d3078e01246fb4153844a08a46d985dd1b49040e0248103044a36ba081c57d0b9218ec1cd81030f7e00bc03185610c760eac02480110736211c42184ab09a60f1c0a9876b076e36ac6fa8619883615f4431903d1a8238120a9c091076637d2081c7c110c64232031d08d02a60a5c017804f0092179c2ed85c90c760e6c112858500c6405407e81030f821f1c6488c8f1b46364482387bf10f222ac83690c10cc6198430c86e10e9a1a2443587ff067d054e024804f211a018c08280fd1b25018e2c28011005e012431d85db0bce40543e388790cc2198c3a682250b920e6c3e087bf1086158425684ab0a4e134c36f83c71b9237143498225011e41b43b583810c32054c06d8243076e018c3994dc99b9237e404783b70ed542360248daea0e3012470a505b8c1e15842ec85d70d8a33b2827c581202941263c7908ca07b02442e692409ae716a41e24d71a0b641426b7c3c71b2d357e0e190669abb070c6aad05b2029352e2f3840a8bf3108431385f89a93108407480c29a8341c46884d3b8eb24042649c5cd0c4e324a688c0910b9a344269cc5cd07e134de1e98fe49a5316748b84d1188360fc2683cfdb2181339682c90508cff1cf439b867f0e45336605380a906a5331635491b8997315642ab8459078a32de00d8408996b02442e6841b207a0fc2659c03b006a35f2658c26d035e0d32655c1050542336480a4c8b8f8e08ca642d01504922eae81b87c28d9733c41f38d310086161c6978c850d9632cc6558cb701f640543e087c90f8a1f2c3f587a12126049c65882a1097e190c66246cb9a4634342c3804300d20e1480a87c90f42207484e840f19162eac1708cdf01f6049c09281b702d6346419786cb1ac20f646828ca09917010c2c390150f921e843e087cb1a1a337c1ca80fb024e1a043f584bf1ab2190c150829f06660d741ac8d01194a2e2a5d5c383070a2eaa642c2db191634325d5cc8517562eb428e835b1771322e2c38043072a01a41c183791a22)) (q (ReplayFast.packedGroup 6 0x384a9c7c5810aea3bea9c6ce8302e63b52734c4631cd14e2e75081731f0d4e26811818ca443023c9105387807e36529c2c57f031d3c7602d80591e39323e3ae8c8f22394dbe0cb8cbe98030c3c6004a7794ee4dba64fc21106224dfa44cc75911320e4253bc31114ed307685f85bf193d2bb62df863095732bb460e831115714e0e0cc91b8a70315ec958537f8eba0e42558c30d06222ac29bec75d0c5d14de29b9101a20218b29bdcc1b06162baa733c3cd1ccd4de609f82dca6ef1d6c881462b8eba18aa9bac6770da14dce33b86d29b4b441c88d4c3986364bec6d24b4d87b6361a595cb4d06b60d7c5954b4d98720d645a65371822e13423dac6e1032e1ed2275c6df033213aa3dac7b50e114dbe592830b150530f615f82da900b49dc40281a4983b2bb460e4bfd958e0c2c5fe44b5835a12d2597cc3d06b60d7c5974c3d96a60d6461e52cfa59e0b729b6caf50616308a9b5c58f22b54bce39292f2a6d327d45265367879a397a9b2c1f903fe02ac8115109842e44228acc85122b142868508812a21302e4884489991321aea51cc061049127de08d817693eb27d44fb835d14714d8e2fa91eaa03f407c0d24c578eb2315a4fac35b06be27d29b0c211040e27da9afcf9326bb3ffc35a8ffaa6b7175c307535986ce0d4a613c6df184d4d5e3048570a6ab222c38153539492122c52053518162286c18889da96ab0c345aa534f943602c41868a16a627046c16c52cf86ce4b3a60fc2a526260d4251ac68d061a307a4f6c497091a31121dcc061077127764f689dd06220c3c51549ed949627b41858a3488af1d4422b534d94520d7c4f9534b8eb21d545244077877a01da9a4c21d0a8d4d1e5bf85f517154d162e686d8a217140488553439b5e0f4477653419f963ff420b8fe8a67f005c01280cea4870044921533d9cca0f4c73b53259c0a4c947c94a7794f60c3453b4aad95820c345564c578e9a315a848cf8d21223e6299dc367054a32c2337c66f05520b5a1efc26d015504ce09983dea673010c01f8ea0a66f1d641c64c29966a30a41ae8c5696530d6c59453359caa3eb420c8fa2896b12d427b53338bea2fda998c64b05754c5698a8bcea53b1d5c3ac8c52983f1d6494e4abb95760c3456a4c07983e301a94fc759253d4cbe25984e0a65b4cb499783db079e37da997ce1107a23f8a996ce051fbe0f4c7fd51c183be4702995c4bd09ed4c062949300a6533ee47d183d91bd1297652e8e051f960f347ef53279c0a3f2c1ec8ffaa64b05cc75753238b1a4bda990c5f516354c7e62d8b3706ba30aa972cfb91f520f4c6f442b383be0aca8edd2e523b54c762c492f6a6372fd41af8b18a6332bdc1af8b64a62b2c641ac8bc08e8b1d1c39f87450e724c5298bc09b0132081298ac5af049d040e1528103262707e4181531187b2361a951c22f0462268c9518984a61f4bec4bb468986221a2280fd01f23d54c360a28306a6170c3c5aa530986120c02983c13d064e062a970c31d25c1455e2b185690c411a260a6868b04221d641af889b22ae203c42688930d114c160f984e0a60712c427053018d1647ba97fc3290cfa475297ec04b02854bee116823106014be68f786e106ba227c3834b63a3a20d740cb8b62a5ef16942e352458c3e491297ac2ad06a143a68748174a5e74b942b84e579f5e395c7d252f19d423a9c1e68d9ea5df0ca433591d4a5db3e6c7c384231c9502fe2df80bea5d71ce43a083290cd61b42974c4b125cf138426e816507894b961d1839f09b913b62768662a5c708c41d186550ae102fe18680bea5c30aa48a34eef9dde0f3477252df8caa13428edd02709c51c9625890b48d7f3ad48ed8e208d771afc39286baa5bb02e473252db841a27da945c75725154b667fd8fcb07963f7a3dac7b50391355607e8d54a5af05340ba528f86524a3a96ac7570a7d4b4e1529080a5a3059c18350dba1b614fa967c2bf05b1360e6c18e7107b23972966c06b08d144563ad9114983f0c441858c1ea5970c6c16e52c99d423a9c1e58eb2a22b052c88a52c783f20c1a179c14b05e542fe3ad853e8a6f1d6c29b5017a17e405a962c3d907a63b7a961c04321394b0634185948df71bec43343b98b460ee295fc417074d1ea63d48178a57b059c18246398c721f0295dca2508fa2f82911d2230f8917762d185dca57307cc2a3529982264a6295bc20b256b0d7c44d52b3a01239dc2118fd290a3214440652b18076412469e52af9c263f541e68fe486870d0c16c52ad8eb2455a955c0b113b60c3c50b52a981622ed41878aa6a2af08448ab526b9dea49ac77d52a780920222061c75701854a966d78ef507ae3b8a951c1b306a94a866d783db1df54136346904d234d4a7e108929da53a0e32775cdad1dd63b8294ec8990d794a6e5e7881717d9305e0a6814b182d405e70890171be14a661a282bca52f1a340a59010a52b1d5c949c2130a7d205e10c8816a507004c94152919b5e3b8c1e68eec9dd70f34775528f8e721d0433d85c50da104ce099853ea51b00cc6d4528b841a030a875d0eb0a7d4a2608582baa50f041c0a148178ebe444440b5071827a0b72061d0710a7d02fe34686bc8003030c00080be9ae701ac6b95285885a32e2728c89310fd18a642f88810c51393e72884171c9d395e20c8e56a507006c044528180d60f1293fc63d01f6) (q (ReplayFast.packedGroup 6 0x24be2fa892e91d306f405c81ef11d223643ae8868a83f504c90986ff037a4042a0ed0470f82414231fc63f2021506e01c81c30181326e2c08c9b20a150661ae8c24881311642045417842208544f45415a6ae1c8a257c677095d504e2e785fca73f089c9cf5411891642faa07c63b095950362c8922c886f10dc02646398c724052a02c21f03111f5e29e87d726fd4fe606a91768cf319e43348570a6f70b2484041b18b520f020d6c1b10359148e02285229807028c2044bb78436061a568cc650e092ade5db870694cf299c188830d156d299e568830f180513de23384f708d5043608684c927f2097453351dd8b1e183a82cd1e9007e03ec82c4c7983661bd41a84c65915220541c74a61a6f6314a529c3a10b1e5012086c10d09f2294a0d6c1ad00591fb6195818a895f1d8c19586d2821b294c08684af18f2298469f83d1194512e625c8c64895f1fb42574c658d424b9a3f6c7ed0b52358a530c501245112be2578a53021a0f14940801114ce14041d744af94a629842578c6498f334cc1e48d3e98cb14a42928c7894cf34cc1eb8ca294c3294c294852514ce29842448c6494cf294c238940d14ce1d0439f846323ba1382533c47114ce294c0ff846b07ee1212533ca6708e250341dd810d09c21a742e344f783f6119427b540d89be13740ff94038e8211b2826c30f20994c168b3869d2609294e529940294cf1fb46b14a538a1a299c2938487092a294a533c52718d21224533514d8366453263cca61092a31e2632c50118c9502e37686f10ae1502697b85c70b5211b2a01c5270a4a31ec24a8a64a7ff169c35085708fdb0f546999409280604346b683db27fe356c20784331a8e41ac3f683eca8130f54a03c4bd1a65500ea0183d51a65500ea0184491ad150162ed857098c312bc63043f58076215a04bc52b0a4e025c2ea83f4a8070f5408683db1a664ffe9148ca2821b35b4086858d1ac64ffca00c4bd1ab54ffe679906b1096132c3e58ce1007e08e2026c04d019d331e25e8cc687df14ac29383ee821b04346b653fd8982331a9fdc4c11ab5043608693f99a660f546b150f9808a4fc2835c63b0a4e14a42534d73a7ee157642587cb10c5148e04f802c821b34cc2c4857307ae0f249fc93fb194634fc6798d7300860e9c6ad909d00d6321c2af855d0a46206440f88470f960fb46a3846510c63384023810d005a029c83543a78a4e14a431d90f9074d4fee2c48d68a1f343e425353f9883a35a21f6c52b0a4e17341f643ef81220fba9fbc5270a5203f425453f58b2211241d753f383b64fc604f80cea7df411c04a826b03361daa80dc59120354fb6321829ea7d7116479e53cf81ba4f3a7a0c3850d3e1d226a5c0a91a953cf603a93ec80e301c41274dbd9e7a3d041e98dbca58b397c73283cb1ced3bbe9f592c51ddd4fb62da83c4a7d736c46d483cb1b55138e35284e2a3ef16148fb46518ca219343a453838b220eba322c6470c8a1d2268ec35f2705346668e8d1904094fa618890aaa7cf1a6c34c8570a7cb12543ae88531dd247828b4c39103da203c3d391688a3f0854185851f234d4d5e3019356a7c71854241862ea3a708548e94325864a44ba9f0c69d0d9d474e8e980f0a2d3083c8b453dd84ba1b5235bc755092e4f7442e885f1126220435b93df8e5e18c29eec217092e14fa9edc3110f114f6692480b086d30da48d753d78b621d229eac83d0b8d4aee95d849508f6287a9e9c2151b114f4630b8aeca77f08541c751e38b7e185c9df91e2a28b08543ae9145071d1f8e30b82950fc62bb63aa8aeca79f186c8c693b905294f368e980eea797056c0c24df5807e37d2896c215225a03aa9e4c06f08cd4f1e2d485c6a78b16fc35e53c38c960afa9e0c48323d94efe728863080df0f1c037846a990b0c2c64244058bc610129dec6750da130763aa849118394eee33a921a90c31d6443053b9907e1f9a9dbc21f22cf1d9c2a351398eba44e41c541298b0e459a091c1290006048a9d8c22500b2493e92782329b331d6c6cc4fe7a0160f4c7f353858b22110430753618b22112430751bf815232548df802c98530d6c5a84b2b965630a2981c75b0ea2316a6e4c5851b9132662be8c98a5c309b49d8457f8b0e15fa95ec5eb2709315e3ab8c56a53b083c9b051538d424c0a874c75525390bce18782f2a0b7186c8a94f958d464b82392c6a10e493e2e35492bc9cc7160469a4e5b8b12416a3f8c48f0fe11dd60a587749c931a0416e4c6f88be31ba68bcd171cc6107421084131cb539167c58e49083a10847224e499c92108c7c24f8b9f2a3e2c20f8e4c8a771d5c29d4fc9842643a2736cc4518660d645a14e639cc6105420f8fc89cc7398c2088e6ca76b134445382daa7673ee41ea8fa2a3ff39bc7f484191f95441611a91ff0cc905e60bc910507114ec60d79358a75f0d64618462b8c564dfa9d6c68127570dcc83853a1a7424dfa9d4c2a521b118a63ad86290a7d4e9e09e818aa74b10842098e6aa7473e4c6f183db1f3118862d6845f0c4118ae883862a9b134e8488d4d7f9afe0f2c6c4469384221a4a9d0d10726f9497e04b925ea73f01843dd539d8af6403a2bfc57f0af23c029cdc57b0b02161c7ec53998c7a198a9cbc63b0cc54dbe1ac936e9b271d6c6c953958cee486a9c9cea307ae3682559c30d15654e468048ffd07b6) (ReplayFast.packedGroup 6 0x2ec004800d1a460f9c2c087c5212601a43e0904704d20a2c1138c8706f20e143a186f906ea1c7c90d85f70c4a2c2c48a8b0f016208fc186876b27de0e2c10a814f19a11746678854f20a2359a2a9c00d04ee348a2a7c00d19f10f9e1c185cf0b9a340464a8d44850f06dc1438ccb00120e0c0068d2306ee1c7c6b587211ace15f437c81bd1a6233c401d90150f8e21e425e93971ab10a1e00682811a450036006854f19be00241c183851ad633c401f8585050e40543e087c70f9621e42a98d670e0232645e2897317722d946ac92311a1a03ec31e833307cd154e14382850aa50a1e678854f19be35ac0de8d310df20a1c25e8d588aa7153c66f835700120e0c0fb81fd2412332a2a7c1bd099634c21f3cca51a010a7664e888e8013002468692311ab2080410181f703fa00346b5863b053a348c16382c119e2337c68c8585007e03f480a92050f8e05cc43c8ca10c6609746b0429d801a35ac0048d0d246235640de8d31053a359c38084cb19be33c4143c63b050d0a7614e81bd21c234c214ec00d1ad6002468692311ab206f46988ccb0996337c01c8d5f20ae1f1c42b8cf0850f161401f91f50cc500260048297037a34c400684cb05b500360de84c91a610026678806903ee07f4100820300120b3468c82e105a635ac2c281bd1a6208d43e087eb232a04142628d5880130a046658cdf01f633c401f8357037a34c4643806906f20e141b983710012012465082330f82411c81982831ace09dc680808f20da483c9d8828d0a9e0034170917080130a0c1b883730502332c6788cdf007e0d5c643806906f20e146b390510b021f043e490470f1e09dc680808f20da173c9078287051a0ce419d840f223e484c004800c850f33c41408ccb20a21f04823837106e60d5c14b81bd1a62321c0348379070a023c836920f051a003418482d904fb164c1d741c18b1a0eba0ded1911ace0a0c0de8cf107ce343402185872322359c691827d066632ac25f8d58837b33c41f38d0d0086161c8c88d67190e01a41bc8d6b0c7a1b2c14381bd1a460b5c42b87c10f8e411c3f58879100e154c37c865d04fa18f4199829d2182099c150836506c60bac17685d10ba60a2c08081c11a75154e02188570f9220742c391911ace349c82e840f1a8a176c21e8d6107b20964650427d84f634020ded1911ace161c6b583e71a1a010c13e8d01202a1f2440e87210f8e21e43d087c1011e18f41ca8069044e321c1bc8d2723ee4174331840f1a8a1d342ed843d1ac249242ce863307b21abc16687bf19be17442e980fb0aa6049443481bd0eea1ea221ec5890c1d0a1e67891911ace332c21e82871a4510f68c88d6704fe34041f38d0d0086161c42b83330f8232ac8238d59211610f46a246cb99e246446b386cb192e0a146654c9787ce34340218587211e348c69384191a8a325c6808333195613046ac508fa322359c1c181dd240d1b2e67883e71a1a161c8c88d67074a337c36580fb1aba33e61418d2287cf48c41f383a507060e1467c90f109a133e69188d5907ce35ac31d80432322359c39d874319f249c416185630da647dc676924899f348c41f383a509a10f9e1d283e70b0e0e0c1c28659211e192c66f82b919f20b246ae8d22a83b108c693400985c20022908d41d2421507e3f582270c7a03ec3df876b048a46528c8d41f2322103c2118417199635149f9c04b27e5507ea0f84232321507e1d286caa323349c67845318a6246429f6d189057d256e3a7895aa7bf156c307521989063622578c63b01fa48620f2c345057d03ce6038af081db03b40f280f2a7831d544078811112622049ef86bca74b0dfc0a587b68e0707dc10081868cb7196c2f98702a6c707e41a852f98ea6066465f52f581ae4f028d5c359223a065c8d5520d8dde4bd2884c48d221144063a79362a0ab125c880853ca0031114307429d8c7a0ccc14e4fd98cee1b527e6c69f0dad267630b8d2a920726744cc802c91ff240c47f802c964f094c7c54b2381620c4454f4a2b820a4fb249ac57b046924be497841f08464002497cfd908423f3248ec5db081523be2e185c50ae123a601d9015241a02ea46cd0550842107472f489b91364e947f4841b1cdd226e7fe8e79082a3fca31fc56b0abe183a2a6c5610ab2171a121c2a705fd03fe0d181e0801b00ec11987c90f1e1f04823822704d20ce419d828b001a03fc14c82ed05d608fc3bc8243126a24bc06042438b9e160401d82330f8a424c121854d0172082484d81ef0e9e21a22a6d2f90ea62362121c58111dd03fe2e78581007608cc3e4878f123a03fc88f80b9146d03fe00480b91456082c44d8753104d002601d82330f82411c134828b0b9e16043e290930fd640cc3e582272562426c104874f01fe0924004805f0c7e1ef207fc54d0b420a7c43480ff03dd003601d82330f82411c134828b06760ce42e785810f921e3c113863d001a1efc12182410b3a16843bc80ff01f623a448ec0c1164e17d459148e9807608cc3e2909311d21bfc8f788690f5a07bc86f8209145523a62c08c0b223e17dc2108c8e801b00ec11987c521261f04823826905160cec19c85cf0b021f243c787eb001a465417682eb11d22474a0f88efa23e02e4477541f8dfe47bc43487ad03de437c10488d8923b24d405d891d0dfe47bc10a880b113523a6a0f88e9126a))))) (q (q (q (ReplayFast.packedGroup 6 0xf2c96c9005088e21240678eb3036e03f46fa4129873a0e7c96283a31fc23f8c1ea92d9109204a475343eb8b0e41721d0c565073e0e8473143b59dda0f2c77d439386fe0dec189402b873a00ac7ee8fd680570e8c1ce8fd100563b8c1d08fc5073e3f041c9858507d63a841da8f87046a0e8c1ce8fd10c8615943e087c70fd621e4515863305c23f4c12b8f18876b15940108019030602221d9c2250f7900ae1ce8393073e3f041d08fc507463f447718f63211e3f5c1f58ea10c761614112856d005612b415d82bd198a0cc48a6896112ca0ecc1da84a50b663cfc13c8e5f0f7b00ec0489182895b0e8c1ce8fd10c7616141618f87240215941ce86b51ce10fae31d8585044a00fc43180fd0f821f2c42184ab095a0ecc1da87bd07d61daa847c39d1fbb3b8c26693391d423f741ce83a31fa203f42b28021003242a27eec565073a15ec738c25d1fa539ae11285810b9a471480a4e639fba0f2c12e8ff0916322c48ff8fc5082a397a643cc871f0d38d67388e3491bb46d446e8fc50836397a67fc451093d21260138019088e212267ec25d0ac9237620b88dc92f7106473b48ff806a114e2c0845291bb108c7354565873a0e7c94885651bee3f0488f80350b0e428a2b2c8dd05be0e741cf90172522095412d856d00560e842b292af11fe37c46fe8de31b6e43942c382e11bae0afc198827b202a449c6e248ff85be15b4015839d074200d41e68fc51f0e3c641708f63057e0cc447f8fdb046523fe13d908b1e7d159646e82df073a0e7c80b9291044a095412d85650ada00ac1c983a10746160447f8035079a3f147e88f871e32173417085a31ec60aec82787c10f7e18ec33e8fd691ff0e741cf92910b0237c4872908f19fe413a46ec8dd11fe0e741cf9017252209548478035079a3c6451c8bab046523761cf839d202e297412a856512f64abc46e839f073a23fc80b929104aa37c46db90e50b0e33f24bdc8ff073a0e7c80b929104aa16044bd8df11b6e439467eca3919fa1f4a4bdc581073a00d41e68f19147240cc8c048ff873a0e7c80b8a5d252209542b283a11bee3f747e08037223e23747f288ff1cca111c13c849d1cc63d0c228925e91ff161c67f905091bb11140158021004e00644bd820111fe020446e511f873a0e7c7e083a11fba105c20c92af050a399288cc2a506020bfc39e9362a1e31c7c26850e5806e010c6d74ff59cf610647fa50db8e7a1cd436950c18ec64dca847c39d074237c46fe84170832384c1428d869473168c51c50578da240fe39e8722a057085c0774f73842e40ac29f4f6f8c2e4dda7b6d14b24ed3dae05c800c9dcf0a9416b4ee586ba47aa764c48b0bea4dda1a1c34305b93b1e10d91b09cfb103c6934e7186be2c3271ad2151619074e00a801303a606d26eac7170e1e1d226b5c43908d5359e33d86d49ac30db48724d5f860a35662d886a924750f7e0d783de82671d6c2df81329a9f083486d4d4586b647aa5fbc20d17ed34ee3b193bc9a6316c434e923a850f10ac1434d2f8b1e1b3a691c5d70bb21d22614c60b0c0a15c2596d31f18522cb41af8c3a98530d646144d198ab249a2686c767269134065da8aa706162f3a67cc1610bed33c664a8367237d337e34e932e99a31d0439c86d68aff4e6c2bf8ee70aea3b92339c6670ce615c2665cefb0d6a3bfa65cc4211c6924be4978e7d125e39c4497841d1cc132962908ca189de134264ec4b50a41325e04880bc991b087c2a34c879f2610747cd4bc58c7a0a82458c8b10822106473748b19fd2107c7354891837603e4093488f866632341354857a4be40fc44847a9887248b239dc71b23b91b2e45890808d5f05742fbc69d09c1174e24593768ba3085c96a459b891e47c22a9c6a925a1153e93e920e89e71c0432e44e78b6a0944840824e880b116453443e787a63732059c42301663d8a1d6c4f3080902ce05984cb1d290a1e65c8459075e00440099259078902ce207841b084202cc0098287075e3db47b392851ee10de631d91f6850f3b2c14384bd0166004c207822510c61f043e38879075e16347bb83970b363dcc2be863b24ce4e5a143c4c91ef502ce25e83ad1ee60de4143805b1d9613240598f7a850f3d9c143840f0836153c1bc83e709cd153e2ac85610a9e0ebc00883c508b23db22a7c4c91ed5139e2ac8561075e3b24008840988b20f121d6c4211ee10de620782870ab212f426492291baa01741d74287850e0de2192c0b902450a1e2108f710992103c14383af00ba0c9420d83ad07ce3dbc2048f6a87cf106c05980591e123db49f58f66875b3b242048ec6864b016c1928f7a850f164c7bd828706f312f47b94287873a0eb42af8287005a014c192cecb016703f41cd8039044a218c6b880b30f810a1e2c9841b097a3db407a840f0816139c7658f7b10c61f04421940f1ee5080634f832483ef446407641dd8d164f120dec209017245f2060c359223902ee18593a0801b065c1ae81ca801300346918d2f0a9e359c6788287001206f46988201040607dc0fe83850e8600ec2a98d01011e17443e4878f0182103c2108d4f0176096c2658d190312128426491d5155102ee0068d23001206f4698820107061cec0fb83850e8602ec1bb81dd06f213249ec825924150de626486ce817735842a98d01011e33c401d854f1ace0a1c2e887c90f1e) (ReplayFast.packedGroup 6 0x233449380d5042a2f727bfc92d06be274a4e1c80b1f9e204c1c080d5042a2274485c2f103dd23d62948527138517fe11882d5027e08c416a813d0bfd22a63a993bf225623322ffcfdd081e03ac11882d70cb20b5408d925d0cfa133c44b8753071e20344458ecd121622a489285ff11e9242e185830d12153b367668d271efd17fe118822d0aa644944c58993062217fa454c975074646d44bf4897848a274c4768995121a275406a912521be260a075c23105aa046c122822f01d626ac4e988ed0c2e1d7410a8897277e204c3d991931266065c0e280ad051217ac24a8d88912f0cc444b40eb866208c416a80eb112f04fc93a47058e9e091405680cd0fe22662075c0eb134e1d3c370823105ae196416a811b045e464c48d91a9032e1c142f58289015a2ada382c74f0f6903ae11882d70cb20b5408d875306b6486407588a9102a4efc1c788cd042204d446540eb84620b5408d82d70cb248641ad87530dc208bc38285eb051204fc466892d0be60854056824506b61d4c4669143021a24b430b80d511761b84198838f1026202c3cd8fcf0ffa225c0758929052a01648f781a10eff0cfc3bf8340912f3f7427d8896a4330d6c3a986e1045e082c8958197102620343d9888b038a42843825193846249f28acc03527611c9e393926706be244a89dc231045a49a244bc0ad048a246449588cd01aa225c24b892c99d300f49094cab8c8633a4655513392ee0d7c48b4fdba1163f6c68f5125846208b4117834f069a1cf496350df8eaa091430b8381046208bc8da834f069a272c36d81910a4e4a5a850c5eb015a0a223bfc2650efd3f762af856b045e183c99f82889e73051417f4f138cea1b52662c68723dd32464409029045a185445a8631137701e44adc5b904bd25461bf8231045a08bc7ac8f391e260ce44a7c33b05d60bb4808494b8d0e0c1a23fc47f11c9251e24b8483137925164958359131d250e46b88d506b2233249fd14922c211fe23f88de927708549bf472792ae25c41ad895489fb1b841f2913288ab08bc14483571276239c4df89a7125a035c10a80b901de44fc3c987270ea620ec4e9845509fa0f944e3493b845e0a241ab88f309fa243c46f88ed119a235c30a85f52275243e48789251266246c2fa8939842a3312487c0b90412243c30a80d725ea256c4d5490f93821ffc4cf48f386ae24e41b7893b11e602e4104890f138226ec97c899e9277237c47688e3224a233249cc93911be238c46688d711aa46a48ac911a927323cc05c8209121e267c4c489378eba4dba487c61501ae4bd407789a323261e4a479c9251252246c30a80d707ca0854850911a919f0d6c9df48bd88ea123c46f438d888e4cfa122c231128609141c6890f06ea486449b438d848a1c2449d8943127e252c3ae8231041624dc1ac837305b60b5c08d830919220e32384c231045e0dbc86c4245926e254449f88cf121e0d7c10589430462251c95a88130f66091416d811b0e1224ec8da83b512891c2686f893e848b2544467890f128e250c4a583671276253c122832711e50916122831b1271091649f820b256a202c3fe81a523a21b840cb880d1116204c3d9880f0fea0d7c3ae88bd04460a6414d814b1fba047c0e58709115e023c13487e10fbe1a543bc824505e93f7649f820b256a324640987b321bd253e49f820b256a204c3d9823105b2046c86f4947928624fc118822d06120b6409e88f306220c2c938894e919f254449f926712760d6c4a588cf0a2245244a34943927e48c44a8894306be0d6c48792671275250e4a59231126e254432c893f0eba3f74487926706e224ec4a186e10e0a22a440a8c9104620c2493ec13f05a949c61ce89389fbb48c44a88659127e3f744a2927107453f7649f894b2462254432c875d236a24ec3708fdca4e322a440a912aa4d30c8c1ce5267846208bc1b68026a493122c8b052318d0224da4a1c22f0bd617d414480cd1285486609f82daa42b04f416c51b5836646d2905c231045e0dac86c41778d1a052c3d387f5112605dc17986b92413046c8e152079ab244ba900c7410e721b3a8ffc69b0b6d209e3a98827071547d613b8354a3c7168c9cf51c586ba2f4a8dfc20d0416082452351b5846208bc37a8354a353082c10488d69adf1d746b751918102474a7c1c75d0a3d37961e98f829bbf377c1e58de49f1f0f341ec8f8ea30711bc24f51278c2e449a8c0c76326e91fe63fc87c29e8b0f647a2514d827e39c28a5c69f25fd449e11e829499ab0dec0cc8cd4a23f1a7c1824fc78b7e3f1a889c68d061a1ae2875c37305b943963aa904d8b7e413286ec21126fd13963a084e4a1531a0483850a3842643aa847c75523c53f76413912a9ce30d9c15282d49cc70d7486e4cfda6aa216a662c615243125961af92f88543190c150496184360784424c1f903111fbe26686d48f7b1d4c8e946298eba18c22b6c47f0c2a18a20dec48f0379159630b85d2895b444c9df44a5817246921f5c67d027a0cac16e43b5841606640e443a38dbe1d4c38343a181221754135439fa35247421cec69f06010a86082833305421fbc8454129908e206482e4027834e0d32010cfa907963ee200cc0270aca0064010808880574b641e483d51fc5009e015839f19fa0ed40218587073a0e840b5802700320e8c80a87c9103a0fac96281290792)) (q (ReplayFast.packedGroup 6 0x67c46041c5845a3af405f82230c1a0a14719803b038a23043c641c5a492239a0cdd1171fd60a52041c0eb048a098c13281eb05ea149405f86f9070208c4111828d051609043478ec5071a1d7c88b880b010607140cb833d081e183445d88671ebe1a442c086d88107445c40982311d8a091411f82f50a4a02fc1c0822303de052c0a782e51eaa1c9c2f5860d050a390412d825900763d746e5857b24aa020c3e0819b11821daa393c2311d8a3d7c2c0822f051202b43af8259267e372c207808311fe1c1624b913e871b08c417a8525045e02fc86c891b03c6235c4d3875b092e44244a889990c1a0e34144468f848a0a2c146852507020ce4151894e85eb0864106891a85471d7c3ad89a683d724ac0f58245134a23944e680d5092a47b20f5c0bf045e02b4144860d136202e447241018202239408089a5125607ac4d88231045e02fc86c898f01d6091411680b9267e38cc14689cd0182123c38241eb846208b4105822f017e43644c781970c1a0a2405688e503d6204c9df83890eb20c241ce89ce83d71ecc0e54101846208bc05f90d9020207140f589190342141c49441eb846208bc05f90d9032e0664283898c838b08c411780bf21b207144c3819712410716118822f017e43640f181c5091a45820f1c985032e246a0cdc48d0ebe44fc05c819a838b07140cb88cc838b08c411780bf21b22352080c2450202035486888d6833f08b475e82311e0e02fc37c8223045e103c30682891e2a02b42e78581038a22e42fe80fb007e424c3b84101817e040430690d11236269c4cc875b2212235a0cdc219048a24b40cd8920820308bc14480ad0202067c48d892d229223320cfc525046208b42a98245070208340e5877d0f5e051440682ff222e0c844d0814d11f104063d6880b235a04020cdc61709163622080d117123503ae0758101134a24ac12288e5139a420c7f580c0820303ac122822f0202235c48d89a701aa08243ad9083092e1f9c7e7879b10f603bc85091f08203091411782190202233449680d50c2e420c24b87e71f9e1e6c43d80ef21424df2080c0bf048a0d640cb911710163f3c3fe83410e561b9414980d511ce238c924850711b503ae118822f017e4364122898f11aa264484187e70f3e14f205fc24501d60c2405f89ab13a623b430b875d042a067a05fc0eb03c602fc10a821111960c9c46840bf83c61d4c0758309046208bc1c880bf0db61cac36f86e1069e26344c888d50e0a123c24b898709f6263a05fc1e30ea603ac1848391017e0c9c0cd810111a1066e122861712d1040647a8968817f078c3a980eb06120e444058245017e04040cd86170612067e47a8390833707ac4c04101848a08c411688e711a6185c2a991252276238446a930111d502fe0f1875301d60c241c88101101e224c409819b033e239c4688329017e23aa0cfc391101609141c0819f0e0a04344e18866833f091406a839110260e04484814b03de04348c8419b848a0e04398861711ce242406a814b03dd040640787f503c603ac12c8309048a08c411781e703220d34080872f0c2e2644463835b0336067c0f5898105ea0a3476091591b7507ae18d8968820308c41178191069a07ac0f4880b1f9e078c3a980eb04b609641228381052a0a4c43385a1124e225c34b868b0d1e0a8c08087270672372c8b88bab12bd1c9e4ba913b132504061188da71d8a45c43e7810085470d6c393831b12e9040619c81010545257e01a8232912f202c7e781e9048a0a4c118822f03220d34470898b138a225c382492790163f3c0f482450526025414a8231045e06441a68927117223541ad819b06723b148ac8dca924f08c4116855310163f3c0f48245052a0e043a981eb10ce08bc0c8834d11ea26044c8890905da0d6c0408dca91eb1254382489786b60ce46e58f5d01d2189c72082851ebd1c16408888110261e6c122822f26fa42848b941e381d608c42af856b045e235c4d381e3112e06441a68985032e068448d89a30e0a0a24284860e912f03ac0f189a70e9e091430b88d701aa17fc1c08231045a225c4bb855322760c844d089a911f214a4345814d2021225e07589a70e9e235c4ab8327065223e482689a883c7235c10788f9064e255a075c0eb03c6255a2ffc6db0dbe1b8495141e38bfe078c0758245046208b411787530e4e23444af8969042a4efc29486171026202c7e78897032233dc1a68301198a255244bc24511a203541c08231045a23d479c81ee8bff03ac4b841e381d625c411880eb045a154c2ff8927112e078c3a98727071e202c67bcfcf046208bc0c8834d048a0e04468895312d2255484186170dc20ce4433889d05ce3d52493c231045a25c43938d0919ee344c1708952912f03ac4b885ff046208b42a980eb0e4e225c105912b1026202c7e788f5848a0e0411888d112a625a406a861703de0a5417582e51ea9225e07585ff0e4e1d4c118822d0aa60914468895312d2244c9df861724ce202c4e191ef12a917fe4ab80eb848a0e04118822f05aa0b5c07585ff1356235c4d3898501aa185c3a791b5069e0d3489292671346131c39e86db032207e44bb891b0a4e46a45ee84e1134117fe075823105ae0b54122822f0bfe04fc93a91b5069e0d3489284c70e7a1b6c0c881f91efe185c3ae867d027a4974270889711ea0d7c89982450702) (ReplayFast.packedGroup 6 0x46a446b838f1026202c9288fcf23de051414a868705e20c1c46941eb89fa020c1ab81eb06e60a6c8a2895c8537020c140828303d606dc014801f004a005c4d2851308aa240a0f5c4fd020206dc0418377053626144d5899f03c614ac3a786e10412091406a8617070215ac47c8327192207ac40087b90e660bbc8e8456b8a56091406a8617070215ac4bb82b3029626a43dc8329192115ae295824501aa0e04118822d0aa60c6c4d08c91029a1ee214dc083036e0ddc27e8357048a243c06a8617044608b4647875d27a647b49df85b90aea02bc05a881310161e6c7e787fd10a6420c14a807900b2173c2ce825f06520c6c193856b0b3e230c4c4897d23a20a6414d87ba8b3f020c1ab91448ad7082412280d5044626544e088c90db227544c1890d032e14ac37182b2820306dc27e8083236a040438488f313a214344dc4101810604041b388d082031be40db808306ce04044ae455f848a0e04118822d0aa644ec4d089a90d1641942e844fd89fa13fe4e6808306ae45844d344fd89fa26fc28789d3125a091430d852b12d213fc4e391b513221b840cb89a711ce24b410482450c3614ac0418357070208c411687531152204c405925110ce051434389c3060e260227fc8e7125a082412280d501060d5c1c0855f0ad6066436f89a70ea622a466a880b028a219c34389c311e22602080c2450c3614ac489820912e2020c1ab838106ee255c19891b50ea644ac4b188131016203436f915d101220fc7e7886711161c1c2be8d1b20b6368c2cf8637020113f604183750a1a0db447389bf136626444e989a70e0a204c40484ff09fa271a23fc94708fd331630b8d6e99871fc40c34a5580e6295261cc0b91bdd30a610d90cd03c12fbe432881527b52eae070802c816f0c7405b49cf827a0b524e2c30d266d0dae1b5895104de19fc2b84633892e085c862429d8b0a0a7431949b1844a493a4ccc20f0102264e87f8aec931716b49eb4975896e192c08c4019803233c2339c0190ce5257e00c8c2892a300649ab48ef803223ba33cc0190cf1148e00c8522928b0064a0a49438032502a498c01927fd06b600c81ac81ff006407f41a38032068a493c01927cd242600c915491ff00649c448f580324d92478c0191871238600c91c0919f006492248c78032498a095c019025504ee00c813a8dbb006436e48bb80322fba366c0190d99229600c8e72912f006481247f18032408a3ebc019204d00b600c802c8ae300642b847cf887222923dac01920a6179433c47ad807e47e20f5c231045a07ac4bb478d8506020a3bac231045a0c7486b4179842205e23b8c74f0fe11c9e10a83908e0b1d4c46746298ea63512273c6170c5101d603a84e683bb1d540ee44b98ac612e22b7c2190fad07162b781c4833f1a640cf46a18d42067a0f2c11303c91a5610c9416886f027c21b424382be090a21ac43528191a3e3af93028ba70dac9d445b3821a33722b2c10d19dd12be0868cc2871b04346ab433d821a350a17ac10d1a990b8e0868d5085670dfc94b42a386ba1ed2147c22b0ee9090601d9220847f0c4494f41c58d460aca0cfc56325d1066e18892ac820308a42d940bf8d324bba041c0bf0a3a020a075c32905ad020e05f850f01d6269c4d28083046208bc05f90d9038a03ac0418231045e02fc86c89a505ea269c122819b02020a220cdc2450c2e17ac9bb40eb833e020c0758231045e02fc86c82450702251429282f50ebe066c14485eb0c1a08fc48c892d12420cdc30b848b122645e405d86870d1a23c42578930847f09141ac89910aca261a0cdc231045e02fc86c8083128a0914056823f06b2066a11fc083046208bc05f90d9048a24b44a28101815a04020cfc23f033e269211fc19f134e067c0418231045e02fc86c897712ae250c118822d0aa6268411780bf21b2078c3ad82450702035424b9041063607ae86b88f8833f020c0758231045e02fc86c8245070208b44a2852505ea1d7c0cf8919122e24b419b8617038a42fc42c886510ce205434393090f11071624b8942833f08c411780bf21b2020c4a2875f05ea09141ac89910c2e067c2f5860d2206122c4c3419f846208bc05f90d901060d644a28289015a09140cdc991020346944a14083820207ac04189770ebe02fc122822f130249244bc860d051202b446984972285020e0f582f501d608c411780bf21b2020c48c81c5130a08c411780bf21b209140cd828b13221d7c118822f017e436492489870c1a0a24056870511a9066e118822f017e43641228991222e49240cd8813130e07a406a80db01b21ecc0cf41c5846208bc05f90d9048a185c4c8408383d60bd429280eb048a0e04118822d01063c1c19c81c50c2e0a3c4d39117102607bc0a582e31e1625a41938908838b08c411680831e0e03ac19d8339048a09940f582f50a4a0e040e2823f052a0a8c3f387e503de0bbc399423f83d60bd405f824501aa08fc2f5860d1332174c473423f845a091407580dd1d7a02fc37c8025045e0a2478a8581047e17f44388877108e1f2c92f8d1f1e2210dc787423f845e090414441c5846208b40418f0705320a6c075833b06720914131826503d614941c0822f0ebe445c0cd88131016035406d87b310ce1a540e282891e2a08fc120c40f267d08fe1168ebd0b0207ac17a80eb017e1be411186d91176))) (q (q (ReplayFast.packedGroup 6 0x22f623f8e5a917311fc8c448a988fe46c2088c47f02211b7623f86dc8f0711fc3c1488988fe40b22d7c47f0b5d1b1623f86c48d9b11fc366487788fe414a3f9c47f20fd041e23f81068e9311fc3a4420588fe08123f6c1970dc22ada3ddc9270da51e8e76582e11d7d1e2e23f81cd250d1e0623f8a550789049e0058003017903e607c81b9024d11fe23f909f1aa51dfe0e188e88e13414401d921e8db3168c3df461988964892303c44b206917e631d85f88bff002ca0d45f387324d122b5c01117d5157e12b818c8aa703ec0924533a466438a296c2e11471141e33e86d28287011c0a144ffa3ea0dda199c333195511fe296853308f10ace2c2939885371e8c43b426586163032131cb23178d09163a087390c3e18740a886d28447186453c835b14f507ae167937a83c718043038926839304f43f641518cf619ac2b840dd8c7a15f438085cf0cc6222482387eb111d017e06f80e1027500a615f82bb0592190200fc2bf05760b04320400f8106003c00f88ed06e6234200fc00f010600a41b8836706e6007c4ca893313a6065c10a824501aa020c1ab8381046208b430b875d223a1b64409880b13723f3c3fe889d2106017c4e585270f021b940f7894f10ce05144a5898280bf020c1ab84fb22922742014c00f048a0354041835712e20dd41b789571226255410a89690c2e1d7488e86d91026202c40a89591f9e2274014850712c500a637281ea803f020c1b989aa801f020c1ab82450462003c45c88d111ce1d3c46b837106ce233445488d50416203c409880b101a1b840cb87f50f661ff444591ab067e098c1328ee50bea17cc85b936f0392196408d803905b234f4194832706361e2c47588cb11a6507c8de400f803e103c06e845101060d5c014837106ce003c4d3892d1322085402f8501138d017e3a9838f101a222c40988090dc2259468d9165115e425c81d8552801f020c06e801f00520d9c1b8840f08a20d5c122800f1232261488e914f1026202c4c788091f9e13ec841898d1142346a007c74f048a185c04180dd09fe007c014836706e2103c06a845106ae0e04118822d0dc20a6c00782152236204c40588151f9e227402f89290a4e06840f788670f7605143438307122d017e12280d5042a185c04183572236202c7e7889d00be23143fe91d1032e420c1328263101a222c40987b30dc21d3c118917b095a42dc45780b502361964a0f82d90f820c9c194831b046624144e4897f0aca0aca02fc19701060d5c88d880d1116202c3fe881310121b843a782450c2e0e042938cd51a36219c457805f07321dfa007c74f048a03540418357070208c4111822d117e246c0f189a30412149c23f87b3101207bc0068e631a3643dc07b80af016a154c41987f30f96003c119805f02a228ac75d4553a4be344480f447f8dc21d3c122861707021f9c4018869113a474434382ed12ee0c6c987429b8a02007a14cc497053500a6207824501aa1144041835712d2255c30b874f042a446c409880b102a20247e79083113a00a41b689550dc207ac284896283d709141c08231045a149c0d0886703de1eec3438145060e254a014c6f901060ddc4898331236a228468d8962803f13fc12280d501060d5c1188029003e0094116801703d6256446089b306e20d9c30b874f1242240c4c38209223a1b840cb91ab04c6204c40588150f363f3c3fe889d23a211fc294810d0aca26bc42991590aa60a644bc447f8dc209141c08231045a47bc0f787bb08fd07ae04181eb091e25a41b88367125a269c4c880b90ea64dba0f5c6f90abe07ac2b5455f81060d5c122870912d113fe23884ff0abe020c1ab82450bfe25a44d9870986e224b44d380b90ea6450a2ffc2450c2e1be404183570052007c012822d002e07ac2b5892112b2240c1048c8f223616e42df8813136a1e6c194885300f2097a2b5c2450c2e020c1ab918b0bea4f4c48d41eb81060dc40f5455f88e2020c1ab824511b6239c30b874f0bea41f431788e310fa46d4445910111a913fe23880dd01060d5c24c84ff11ca458446b44ff89fe0854384856a89ff13fc12280d50e9e157c3cf879b01e214fc03c82450c2e020c1ab822d12ce0dc4040892b134a241c647832712b5157e04183571026446c4d2808306ae204c88d824501aa185c3f382952106200c3a789570a4a091406a838101060dc41b3891b0bfe26140f1855f23a2253c4bb4827846208b419090d68f77242c4364709842e14544d246e38e9e17d42cd46d98eba020c1ab8245091e02e48a146378f16484a30dc69d0da517461e98eec8b3f1b7c413456b842e082449544818eb618c222ac079031504063b3846b03ea151a06ec455020203744df848108ee273428689b289fb08247b5447f8d0e4c344bc445591ce040606e847f117a040428688da8203120c28689ac81bb020c1ab84fd01ba04042b5893f08a915ae10b875b10762fca22ac4fd0202267c06e9241048a0354178c63307a647ea080c10111ad0bbe06a86328537085c3ad9110820313f406e808306ae24fa06ec4fd01060d5c08080dd137a45144d240dd820213f406e808306ae14444929145123507ae122861701060d5c4b8895712b217d49e9410181ba2334041837111a1037612284fd0c2e04040f588df11ca235428788ed0e9e065c12280dd0a56020c1ab8231045a) (ReplayFast.packedGroup 6 0x372c87d4a558e8229527ddc55721cd372e0878dca99231d9c7e64be1a662192c089810f19220ae2278c4f109751b463b186d09347455c32245df8bbe268a50fcd1923b911d65f0848f08ea287a5f0ca2508ee2f827d4c31101613dfe08593709ed7278c56f849715b93d7e1c2869f11a132a62ab8ca88cf31b2433c4dc99ff23ffc77a8ec71b923aba4c0c60913013c1e0218f069ebb3fc420c8fd29eab1cac8b24f458ec626027a0c45924b24a0279cc7670d9d3c5645384d086930d24788d279057d3c2e96f910a9e0f00ec01f8e1c9bff37fc64a4edf9a9631e464a4ec79d5e39bc0e18fb29d8b1d0439f8657119d24c60e189309bff31e46ff4ec1919e11b22dbc73d0e7e16da75ec9a7121131d663a8c4706be2d1275dcb4318e60d7c6224ea98ad24f7a4bdc4d109f212ea361cff112f63f4a33cc6c311a219e2739c1f303c112e62b184b88177084405d40ff810603fa735c49527a103e601c80f89b8f1604a0946ef8eb2444a014c64b0051194e3778dc6880f194c2034e678c96461a21dc43b27e5337e241910e82c3058466f4e61801e00b2034c23d00d12f762948bdc895b082425643b387320eca05dc6170175396e11493ee82671244099465b8eaa196a72ccf931c9610547c848d991b23f5473c841f1ff90ad60d582b48fc318f43f04e4fa45e09bc9714e418142029445f41e585b2079416e4e3397e22f341af8b16957f020c095898886070c0c11682fe92134bec4844ab986220c3455f498d95722632700c26d06a937565e68aa506162eca132c26515b919ce33986d2856b020c15a83529b97044c1024dc7855a0d3a6dfcf870eee3a5a6dec12d031136ee5e6924d177d369e155834c9b2f3eb47dd84171f453606715841b1de10ad613782b506a135fe8e28bba9aaf325490690ce8e13106c384421384262b2a6a9cd531b02105c6c54d53884610647004cfd8ea233f429f4d51852e4742298c5310e91353649393ba880f0d1c15c40a7814e101a6a2cedb1a4e3e8a6a1cde91f720f6c7d9438b8eb20e2a697c139025a00b2691cfb31a2737a41e88fa89a130f4476f45afa4464052034c0690b5d33de46989ac99e315841e34cef8b3a18f4672c3991cd533760fc80ab112d33561a981ab121a0d3a0bcc14b02f1272615289c8995705742c88777030d00ae96c802b1f820f3c7e94c978b2248a2648c3830409312e164915a982b4d0c77a4c119b8a0f5c79f41078fe200b4083818894f329e47f24c0b872e478a558ce4f08364062542c223150905a634e816891f3496c47c8ab1159523e647c92568607269c1814c07934e451a602c5d90ded2fce1fc85e88d7b1d5435e45838b06161c95e8f0497df0d5437789b297d7027c23746518c8a19442684b6f9b0e4d9c7324b238e821ce43694abb8dde1bcc4774ab78b52138a55ac131005929e61e88e1294ab1cf42f489a694571cf42f44a178d36093a4eac64522e9274e0b98e1093a30fec23546cb8d96418a4e6ce770d6a39ea4d6c47f078d0c1e39e8347060d1c4638889ac938f271c6bf83d91ccd272e7098fd507b240224e4c31d228d271e72c8e6107a635f24e1c73d1a5e27062ec86ef0ae114c629886a50ae126fe552830f176526f650d89db0616285a4b8c97118b926e699e8d86931b30144c68c54936b084c4f049b38de615c24b4c9691c2526be85e8d86935b1c643a448f991f20c3c5ff49ab91a60f124d4c9a91d4636841e68ea8935326a41ec83cb1b2d26a66ca83d31d35269e35386a30ae126963468ab49347178c3a449a189921b524cfcfc92525265677d8ee307963bb24c8cdaf1df60f64771498f8ca61bda4c6c30f15a5259e4b38de889b701cc26d498b9f023ee435a8fbc9313086c0f0498796de0c2c54a498587b237124c1cdbd13063d146df498387960f346e34981924e1b424bfce772622397a4bec9691f3525e6519830b149125de4ae873d230125c6605830f15b125a60b98eb492cf05cc74c4963847a01a445c82fd11a215c24aec67712b31d8c39141d98e7a1cd436841d183b207441024957855600b215ac2b50ae1255649386cc8347068c1024953821600b24a5c0652599250e6fc82b902be24a2206c9430819251e1c182ab118600b20d4c7f1035124fe058930b150d24ce18680b0926300e43d0878f21e924b691e823281e7301c55d80f29257312c1858c149253447c18285a70b8d249601d9049123700ec64b49198d3a4b9a48bc5cd1935244e33c87ba921f029c05188be87fb3abc7fc8e6f1ffa0ff477a490d91720aea206c5e30819242e7fc8f711e963ecc1508fe88e13024438443fd81fa33920d6c1ad07fa02aa483c1af120b06ac016450b8da61a6415d44db89b6142a473cde9079a3ea20e6c04b02f605fc46188e7019e07344444903814e102a47cc30b06223042479c38502b60812476cbef252923ae06f849e8abf0cb43b3821f0d3e056c100855f0dad23a649891da89730f0425c8dfe91cf003c461804b0256033a472c21f02ba0622471c58725852386052820491bf0cb40c548db8636238246bd38d1b5d23562c0823488ff11fc52a48d388fe262a3dac47f0f69234623f8d22919b11fc76348cb88fe3752464c47f27d9231623f93d4918711fc98b465188fe1942322c47f0c8901c623f8070918311fc7a048bf88fe41a241ec47f1079)) (q (ReplayFast.packedGroup 6 0x1b6233846900da1d1226fc4bd09ba137c39b92b8927324e401c803f1c5124e6740803b1c3d11d623a89389ecf27f4524835f14dd3d767f38e149e173dfc7854f398eca3232010c0211f45297e2df8b2c88e7121c239848914bd0d1e17c83470e913cce5d5846c9e0f3c1c512849317d93c1e24a849114453bbe1c182b698df01ac6374ed99f42349c76c49d1805a2eac4e84e519ca22c62758c63d247208d26aec57b1ab93a7e6eb8f63079a3d9a728caf7161e29d405d8b0a9b9f0f2c6e74d9b9d3e3ac41ec8d9a9b1f03a49584bd58e161c4c4624b538e564dda5a4c61716bd2c967998d291c291ae63ab86b892732f545ed8a1d12722f1a589c54111a240024e1c0370082363a4abcf6f179d1ef606280c900591c9606280c9043604ac66146f782a6418c92546bd83f607d40f046bb8e4a257a33cc5bf0c5a394435e4267961e099c589451fa12a45d2133c69314e901de12c918904b6412428891890a1a19e419491930cf211c4141827b04b2096c99485eb061201dc32c82c523ba04245978b2d0b7e18b443f88930d7501de8c98ca90cf211c4141827b04b2462412d9329050a25fc041830909f246dc18d8251093a270c198851f05860aac0288f15175601dc4ab802d1382022c1ef857308b2260c77789a91e0e070c3bf87c10f921f1c82387a1100e099c091836106ca035404087bc8a3f3aa416d834f069a0424260873d0dee07e42708f3916923d745a78b5316722a0c592851f13fd3d7605c8c5b94e20d7c5254b4998b63d742df8b3716921a4c5404c5b81723d7462d85bf06be292279ccc751d762f762df8c3693872cbc59690170b7e11647ae8c368cf30a0c13d82592326462412d93290012020c586850d0a8232a45ee867913863ce4900869f19a92f76141827b04b2464c8c4825b265214347db8ea90a862c34142897f010617ac128849d163e02e48bd832f0a5e0d3c1a68cb10db60644857813b00ee02c45878af716322c2c589837b0eb208545ee517b88e20c241908b0f15ee2c6430b917a97bb035430b8bdca36f13e410f813d23b24ed262ccc59169e0d7c64151b5984631745d480bb15e935fe8ba850d1d512c3671a8d7f161946c612d9048a313096c6359188a35b0f646fe4c77877631da8d5c61710d146a662b87510eb6320a37bc6f7196224725d5c0df1755464e12d9183231309648245187919e12728c1c60d2303143c250513fa1562fb489f8b5e9d0b070c742517ba4ba4e82858d21d216144e630b913883af075c0e78204a2af169c465515581561f5a87dcad715ea0d7c5414bb3979a2ecc5af8aa501762fb286ec61716fd3e0e9e090dc8a3f1d3c28f4c5b98b6317457a8c8318463e0c5384c5b8b7e308462d8af321f629ba883d10726fd05760ae84e122671cdc899514795362aac1ad8a9c977f2efc5e6513f8c2e4e8289dc42f230544ce39e87410a6114be29782bb02ae061a892c38127f1447605c80eca20f441c31651139f8a3cfc1d08e5e98d7111425044bb98d612ea888c03d1c511d0e39e87410e8614c2481c5db1205443e7158ee308323bc2885c0a9069609d27cfc13f097e4b2a6d5cc43275e2d02614c1371b5630a2209c41d08263e7a67bc1fb040633da332c7db00360074332510181622f341868bb28f071e0c8628d08a077440481d5109914a1c8a881c47f040a1e0406f802ca0770dc481d5101826a36aa865c9a7225d40ee09a8c289b57032406287f12195238605088e09a131e0c81d43c9879234246d443c987920f5c6d550ff8d3a1b5a7c7c30f17f1377e1e389ad003606d265bc3c10786158465b4ddd9bba3e3c6ef50fb8eb2147a87bcde31bca3e1a858c45d04093ed62358e8701c20f1a7d5c081042e42c49494c139892304c1858ae284cb09946214ad18ea62b422f2c34b0bc901de0b280769f133e847d584171f6921d691b887488a7173c2294beb81322faa6f2c3cd1f1901de0708076963f4d3450d4a7794ee2c7c53d830f167137767c48de51bb943d64ee8493131933760ff8cdc8147028c10250f381622f341888aa4a1d308244f450e7a4a62b724abd2e112ae0d3a871ccbd25f926167a789851e7d437e46180cea1b309bc9ac50c584de15c27e6c2d7236e0b72473c8e71f45355e0ff85f680df01bc0d84ac996062ddc1ac8b84950b09dc6ab422384462a1456c835915912cbe5978fcc8ff30c643fc9014a17b13e420545e58bca1bda534cf3d14d142864d6846ea13f136c237507f8b5211ba3dac22f0f6941f60fa90f2a0d316a44d65065907a15c2829c9a7060929a67c583c114d216c4182504da5423bd2824d327209238441ea8df0a0930f6c1eb8fd2a0830c0426d82fe9a6f402469b8e128ba317446d74b4d969a39da81dd17f0ae140b64d38300a04f16a494845e18bc2179443b50259b960afa332c1b508fd197e332854b0cbd2ad60a08ab4a047044c1a9501f9b960af280cc2bb0ee633e2807cbd917b618cc50e4e87919e119a717ce2f03863a1a7f5d0e919012efe5df835b17e13f367e68c2d06ba317261bcfd31a4e3bea5a3cc3718920d645a347db8fb60f1a635c653036930d661a91a118d53f762c2900e85433fe47a58fe905423dc27dbcbc716220d7c5ef4f599f6e3d648fc8ed89f9b2cbc59c4f079e0e40523edc7db11a539ce0fc8e7289e313c42684fc9870a) (q (ReplayFast.packedGroup 6 0x2eac484917b8e82356423751699d2e3adc75986d524d917e61cd85f8a2ab125478b510d865619f486d4169918205a266fcfc312750f961f28cde83db217c0f6910c928b035430b89449f071d3c2fa93e29e370c447c14f17841e02043ac831122d2474a65ccf1719723c6a89fd2fb0602192c2b851358b9e09aa1cfc39f225519ce6d284e68427084c621821115b9084e10c82128c031d8c0f186010ce544c67c38d271da9442e1858bae9e07480c78144098b52102287fc0852111038e03280e28ca319444bd4fa183f63e82874c2471be1406e027901a838f082405c81c69b47416c9dc8da281871cbc0614e698c2e36226edcb4309222d022d6c5ad1cd11c2680487091ced179645c85e50e911aae2ce82488c9b35e40598dda89af135c2d8864d0d551cfe13882888e471ce439f87229b7b055c6de50d98dd61d9439147098e123bea6f6c8d3078d1c263848ff09aa7354c6f647198e321da2495c71b1255160e3758958831f160c0c750b5a5d64a3c4674679810619e2850d04924062972499c9331769395e217922c89eb19f496740a789ea029a558cab11cad408e3f8813b03113c1605b818902ae4b3a352c86b25021a9485a4f0382a6097a780cf051e0215f47814f058af615dc2ba8f049fbb2f3c9298bec8667173c1994fc38b7e4f026e5d015209e3f724dac2051b960d221aac1f906ee0d54117826d0fe11bee31186fa8d2b1a544da4eef8d2a3bbc1078a469f4307fc08c8baa9ecf081c8744f5f81ba3b0a777c695136a2b4a4d2c68b1349362e20e8d8a9dd7083c8924e55827e45026f6cdf31bda106c6be4e519efe24324dac21713692436777890c9c83286c8558a22959b497453d4ab395662b32482c11903e206223a3c74717990d361a68cb1120935760c0804b02fa04d486f4d4da6be02c2691c31d0161344e720813a85430a847d949558c062552683c07719ef132400f4cab899a062a51fccdd223d260628f8b0c92f325e44f5492b8c061c5c4c0478b947e24aa0fec1fd0f15316e3a192f287930f247754349814a0d2262cc5e72215300629a91a896bb1d9c87f49998de643624a9c23112a5253e1be894e9287192c4a14177861e05da4c9c495132500661178018928f08c44a349638462258a3c5c1f10f15251624a899886d7482c1b547bf810625120bcc30b02f1184630886130f7d2a8e0e2824d12bd197e43c865e938327048d74a3f862230024c3c987171127d60fc81ff22a924b601d892c93db0aec81182b881ff087407f40cb8196014248ec9ed26a5240e03c823d04bd028e48180a312390c7e18f80b092af44fc5ac895717991d0e39b87428e8f085c50d4703842e4b6a33cc9c106a514be0ad84f7934e23c215ac2bb056a0ae226fc9dd017229da23ac2551f150f161268304870b093412f431f96b20c44543431d961e0c4453a40bb979e0c44553401f803e144405d41bd965a1254084d36913ea28fc1ac8a00817701dc22480770b2248a43bb801f04f60a0c2f581090ece06f421a935b0c1e32a42ec8f5f065245ec58680bb043e32ac8578703226242848e640bb8ece0ebc008922904b64f841e38d131a46394424e846f01a207ec9958aa303320c74104913501722a7c5d78bc716b602ec5ed431d9452276c3a38a1a837b01dc2c8800f0c063532084c0770b2248a43bb801f04f60a0c2f581bd0a1e10d49ad860f19523aa4084821f1956061c8578703226226b40ad846f0a5e3e8423a4109837a0cbc03b85910506007c1d7850f04b60044914827b16ba32a430783c725ca0e14586810905f22c4c99641bd80ee16441d792290eee007c141850f0c1e3aa42ec81bd063a42bc67b41bd8636007c03b859105060ebc28784350c1e1764142827b24524d6c6548ea91aba004418484f7066245fc0fc81fb037a11c426f846b078906f62c8860f0b921ddc0de8e551e76341c18f41bd8b220ebc91485eb097a138434381bd1d7619e463a41bd98b63d9c87d929d18b246d43a78fc3167206f45c44fc3a7421ffc30b8b069ecf19e46e480811c1601746c34dc995e62a041af8ad498b73d9c33c8c5b13fd357600883c71aba096c24e932c9abb11bc18d81fb19ef436427b4c3d8412123c05c8fc288eb0424586847517612d7625e906291a3462c5ac42a185423aba3a3d29d22b913de00a804f18790c7e74c8fbd10c63b6a150cff901fa3bd47378d5d1ff5007e03b8cf700ee0a1400f851d086a0a0c13d831f16ba16448c486bd089212f49b09229075e4d6c6548ea90bb2004400a846b235e0f1415e82a11a450c7e2c8813f0a36147416d83af0c1e3aa400a85d9235e0afc18f876911a1007e03b8cf7003d080e101874708d5007e03b8b5d23120a0c00f827b0b22112425e9229075e00446e4843526c214849ad8ca90bb2190427b8b0d078a348a6e4c077097a0a0c14286f91b91353612d8d4c803f01dc00f8cf78892121225ac1f519ed007e194807723260a0c8c482db04f61da421a844926c2148475485d911a212d400f5193850a0a0c03b8b5d0df2462425e8dc8a313132c03b517b8bb20e0c08488d119a92ec65868fb291a30e1417c88d08cab11ac234861f078d045e32a81171c3d2d7622084a095472fa45e58bb1154602ec5ae4fe7929602227d0c7030b22128410f91d90d562c4a714c21f1b95387e5d588cf08d5) (ReplayFast.packedGroup 6 0x1f043e487c50f86211c3c790930ede0c1c5a6903521c2103c9c8925f192609e47a74307882a246c24a80e90b823842101c12b0c3e11ac0fa846707760efc2d485610aae114485082030a8e1d949b09391271e181c70c904d202a1f044238307169a40f4197cdfd07b63fc2183cfe91a2239ba133cd9f07b63aca101c61f08ce16a41df83bb08d607d409581ff030e22c42da85b1040611441338281050638649c883071ff63fa477a8f851cdd0c1e24287110e321d2425a832f060e0ddc28487da896b12141b385010fb5099e30f812b08ce0efc1dd90a1099204ac30f846b03ea07fc0c388b108ce16a41df85b10776155c85088cb04f2158406f827503f60784133832f04f64e442b3856305b60d2c15584b51c3e1da437c8959075612124accfe90b9a3b5a133c5610aae23c478380b11d8e099a465c12b0aae187c23383bf077622c48508cf70c0e0a22458c12b0c3e119c2d485b504bd04ae30f846b01be07fc0fa8467077e159c0958049005a022412c907a825722c455f861f08ce16a403b812b0da90d4614182dc825722c430f846b03ea459c55f88b10aae158430f846708d604ac03b89590b6a16a40ff856720a607d4465807903f603442b1867d099a062485c8ccf05760a0c1a88d3b27663b6269dc109165618cc59649598c3e119c2d885a91a75232e30f84670b62080c20788ca8257187c23383bf157e22c423580df0ace256484680451da604ac0d449598c3e119c1df846b01be07d40fd828312b12afe30f846b01be07fc0fa8467077e096455f908d0312159c09d4abf8aae187c23383bf08d607d406f8259157e48a468b85a9116201e4068916723fa403a639d1c50eba1d4c63951c5988a1d3c6244ed3865a423255fc567238a113a4accabf226e0782458c9590c3e11ac06f81ff03ea07ec23383bf0b6a096476985571162112491448b18b6a0a1414185610aae159c82988bb226e0784458913121ea3b1c53b4ed38ac2155c2b390531da642342b388ba9da73b4c8e2c04911760222769c44f1a2e3b4a7c2d0c31a213b4e24291c51da6349c7c251c5917623e28abcc4518e20c34607510da21a0b724acc50d12b14436697913692b3187c23385b104062564465c8cb1951256630f895908ce16a48ab855721aa345c12c910ca383143c342510da21a02c28abc61f08ce0efc23580df04064234022876d039a09642b381a8a21b2f6c50e8b5b0dce2f1a4acc61f08ce16a41df846b01be080c2b38959211a01143b68327039a06a24acc56104b2155c0ff856709ee435468b910d11f22562886c25903fe159c0fa8d2f031143562869228a18f502423c50c3a1aa20ca0e8c09f001e011487c8e6d0fe20742860cfe11c160f4c802507f88363ab27a2c589263a171c8ab8ca89cdb4234682806500ce0742528ca5913c629043498a509b5742044b18f8a9a7b4b4c0a98300986308ac9394a2ba5ee41fc2e3496d82c60bfa270ca2b09c106860d0896c86eb30c45e98375161d30c61b9837116752ee60588bb9061a2f4a5fdc571049a432a5eac58f17a91c96007872486db04dc1b64b47843604dc196818906db086c007836d1ac2434c06487f08dbb003c36e88fe96531f542854a3b807634f24accf931f320f547c346e985060b74058462b85aa133c16b453b920e430a0b4c7410e7a1cdc008801502d105de29d895d02ee18ac1ac8acb064e1ba40bb895d0c560d64565853b06ae41c2374cb29168e1a0429d462b82ee14ec5948b4706ae2b0c31590c70dd219dc88689588dd305dc561835716522d1c29d862b218e0cac7a2462b984a05dc5618e6d0a762ca45a383570dd218ac5fd46e99cda28ec24a85bf184a25745948b470d1a0c34945850f1b5518ae19386ad147618ac5ba86e7892a16fc06a93e512061f8a315c15b0106153427b85890cfe0954031417782ee25741ac86e682ef18ac29d831b02ee39b2373c62b0612309451d86e91b5615bc736462b82d618ac8d4895d06b22ca45a3862b218e30941888a3b1cda24ec409879f0a7a143c618462b96522d1c29d867706ae25dc373895d06b218ac5ba495d96522d1c73683570a7643044ae850f1681430633b832912ee0ca47a2c0830c12180c49390c092ef40fc4bb462b84222ca45a3853b0cee0d5c04185eb0c12180c7368f450c2e16e4315830b17f619bc477495da18e27e42df899d15fd14ee5e38b1106b22ef20bbcb29168e143c5fd86e7218e1d545988207178e0d5c6d5853b02ee2172373cbc716522d1c1ab80830dd236ac373895d1cda17ac3048603124e4e542dc905514811ba6594850f168d1b9e5948b470dce1ba45e3867706ae020c19488ef03b146f6056826105112ca68de8b29166146f61af9418a26744cc26e4fdb86b63f6a66ec1f503fe062232fc7850cbe206a52accdd14aa0c128dbc17320b146d648d878f0f9247a203ac07502a51b4634f86d083fb112464b41d58ad6019400881fd03aa2222884ce151fae0f6480545318a6237b25fbc6e106ba2fda832c7dd100e0d920fbc1f712753b5e44d8ed6a07f020c3b185c30b8a442276bcef51ffa4484737491d923a310a333c66711dd1c5639b903e8e1b1c54386864520c93b4676884171dad16be2c085aea35329045bf8c47188a2514565519388864792852c03b247e429284fc1ff213d46268e6849e9213)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x356c1f784c119c10fbe6b683f5095e14ac380803d0afa108c84e881f0f96218c0948ceb0a4e149421684ef07de319c22c8511167e31a458a83cb1a7d2c560868731191e32e2295c4230a4e1494295842d09de31b42878c668a5700f42be8423213a207c3e58863025233aa257d4071a660fd46b68d5b20d6212c3e584cb095e414466b44afa0d6212c3e5886319e50ee6295852907710fd603b8d6887df14ac293852918c2317a094c41902520fba03bc285199a0a0c6928d6d050a12bc6798dfb05c635b41428de719e60fd43e4881d1a66161482e82830a4e128403b8ce11a8e328428882dd03862c526fdc3f50f82210c83593fa9bcf12f46668cf307ea1f04421906b1ab512be2078445095e15941fa87c1108e0fbc21c833c9b3b1d9c30d4cf988623d021f6c41707d9310627c8c409973149c620852509f2310a613c6e1184d107620e8cb8915322a467c4d859f9a2c32665c3c708ca332a3bacdfb1c1e38346ce8d850eea379a661c21b001e434c6614bb7842a4f320d1c00f010e02140d14725801e118403581a2826b04d45db8159215e086c1b8872503c138b647790b89c53163c8004b1b8e9e2c6a700c67314e521562c088552029372e11c8dca8d2729b44f58a630d26292219fc197067d37b612980630111107620e841f08463caa20ece3b083a38da3e1ce2d1d0a3b72004c0090f85377e00490248dbb002436e41d1801207425eac00917a9371e0048e6c9b4f00247a2490f8012243a470c00911c11c36004870c8a6300242984da1801244ca6cdc0091bd9194600486509abb00246ae45e5801217921a3c009068d26d600489b49a270024689495580122552051c0090145354600490de9627002458941d78012075a0aec00902b9187e004861e8ccb00243324d3b8012377a684c00922051f6e00487da99f3002480f4cd5801241a23dac0090f69178600485e08bbf00242ef49a38012268a083c009020d26b600489ac93ab00244ea49ab801226aa3c0c0090f0111fe004847e91a7002446948c980122322462c0091189230e00488c28c8b00243224071801201c2665c009208922fe00488be917b002445e48b9801222e2088c0090221222600488888d8b002436246cd80121b3243bc00910ed1d260048748840b00241024cc5841a49dc7cb800c996f1604649d01520ee371a5f1c20f17c513d600a814109e9030e60e85bf0922030a618c2f323861bba60fc209041629025a6d10b178d2b9e36b85c51225068e004821b03452b36004818b010e041a55fc21f1175293e24a847b149d2ace25a933b1a5d19ae19483670cd5159e1e385670059285e22c8cb68e27163c116864b26d615c4385871300d126ce98c8b588f1b2cb4084848f02ed1cee004871b0b161e344d9873a8f1b0974264878d088a181450b8a5f8cd223ba50bc58b0b8e16a452e49b3a6b632a42ec887719d925de3728434913f19f49bc466b81061a7c88c8ee7183e093433d866b136506160428184854747ac151889f02361ff46a882d892b30dbc86c494f870246aa4a1c0091c52333a483cccb1da9232e0428087120d22c635a8eb6915702442e68a26911f01641d9488d8b7e3312416c399012220b23c5c78b15662b9a43ac207253a2b3235cc68d0d7121a60428087005920f60db8ce88fe7297c59747c3907a1b5a3c1cbab08d11dd620d87748aef106c84b45498aee189435988750a911dd62e6809120c2466ca0d43079b364e4c6cd83db060d198e2be8663111a228a3b7d0470fd618f444746d9872e1b6214ac61705291d961b982888dcb18340048f450106180c2c4825b124e475a33bc77705b9134e23880b1276e3c1a255c3290da90fa643c88aa876f39dc21081ad1ff60a1c7f143338b020cca0d6cff1082e3f4c0d684cb1d6506b6264900b035a12f480241ad9df63fc40d683e90c7603f401f82250732218c67287c10b2e210c3b584ab00a6134c1db83c71fc5157667c9063057506b62ae905e804b00940d645578cee155a0d0c6e5034114ee041853a87370e6c61841d580120752297c7750a5d073600481cc8d2b00243f94691809246122f7c741213d06ae0d58da6835f06bc70045559dde14d434a4349841a3d9a089c113069113a629e88591f9e420c8d2885f11021d6c2cd919f241e40bc2f78617091618c42ba889d044e16743ec903701aa18cc69483810a4a1e7c43486911076463c85d884f09d20e6c2aa470384321c0a25dc339129d045608a84ba8e33233c7da47118b16250a30fc42d2161181e0418d088b83020c3c14383870633520d6c01b035908c62c28eb0822f08c408b406f8b5201ba0d9c1b30dea4d622d8c41b2341155e194837312ed14263b386d71922285a25ac31b1ce112061bf874d0d1a1cca20ac13703510efe19686d4840f081c104820b13c10eee83e846e865f03c47748480860f36841ea8d9484cf03a473b42038c3e119c1df83bb0256428410188b10b52155c228904d04ce38147fd8fe91d5e00d41838e6f206a103c13c8f4b2186497a183c61f08ce16d479480591fd20e642d48ffb0af600d411285970ac6024480a87c120661dac8b880f501f60b7c7b883290575099e30f84670b5204ac82683bf077642841018267060e16142bd84c920150c1e30f84670b5204ac197904d007e0efc1dd90a10d5a11442cb8557202a) (ReplayFast.packedGroup 6 0x47e433b851123aa1d9c34f8383056a36147ad47398b1a19b41d78017002600f445e8f9d050612840b986770a222afc53a8a9d15562a9c54f87ff13b5024e8c08ea880ab015404989b08ccf089c51346438cce190a399c9dd092a03ca037c46708d601bc0b08baa8e63163499191290b8d0d060cb81ef10060d02396c37f06f60df45fc4729954e17d45554725934a2af434b8ae8865f085c197471d81aa03c487e918c8e170d7c8b046fb8b02429236ec16b240919b60c0866d1d5100f614186e4806f00f401b80431aed09ce2b481f903fe1f5c6ef827306a51abe7c5824d1b55199e55683111f1d190e5fe8c2c8b67261c5449234837306e40f741558c862cc40aa875913f208541c8880f112616cc59e81dd1685190e598830902aa0c345908b11168627e40aa8aff092a16fc10a80d50fc619cc11e8357223205da2d9c1551662190c18885b314f9190e0aa864316822cc46ed88608c872cc40aa864314fa199c5a1463f957642e20aacb3102aa2d0c4fc891f124647248a483570c7e05da0aacb43168a2d044fc86af02aa29f4040849516621d7418491d301aa2bfa357caff02aa29f4040849516621d7406a93e523a616e41858c91164105560aa8b308d2b12749db4667a2aa27e22d9c9f90b662d14321830d16822c8458884930d5227244ae91608c87190c472813d1621190e5a189f9061224ec40888811cd62bfa2d9cb430b6605569db8155093916ce5a085b310ca20544fc875d277e05dc1ab891f124618fe3cc8afe8b6727e429e8b4082ab2c44196815509ab1abc26088e482ab27e45a18aff0abe2c849db84710eba248459e869702aa16cc26a93be8b67087c1968dbd0abe1d9c1ab81770b6601e4042808711964f940168bab040a16e436b90b919b217ba2d9c21f1b7a062c84481390dba32c497087d521b513564078813102221343cd888109aa214c1e984e68af307c4424419b979e066c553456593fa29bc52489eb0d12298a2a5c42b08dd141e39c87410a0d14ae948803f25e1105620a876c8a531d645db45278e7a1a746cd449b80ca11ba0b2c43f09a1029e50b840908b2004400e81650936029c2a18d088a4b3b4476740cf8096033c87144ef8f8e154484344bb806a4e1a14dc0c900a1049614d8124895f4d3c24991008953087c47944a794f23ff2076d1a301d9000e001894e8903000c240444380063baa217c0030df50fd6001912487df000c25d43ed800640421e5c00322f10ee6001904a875b000c9d243a7800647ba1c6c00322ed0bd6001878685c7000c3dc41ef800607ba13fc0030ef9095e00187b683ab000c399410d800621b2082c00310cd025e033913680ef09740154003874e04146b482e30006025c03b813b099a12fc670810d008211641fa8d46821b000c04b85a9123206c2001c0031a7d025e1d3809707b2358a04bcca3074e358c2bc8cf3008634d408682e3000634fc13f8d47012e0fb40ea422d801e08b4022825684ff027c67c42578fe21db42888725093508b6035908c8277162c9e34129801e04ea001c00302520f2c6b141d59ad209fc6814003800634ca0c0c1810e3a075404188c6830318fc654818083ab2f5438588768303231c2c58ced030215c2094c25d000634cc1e68ca2820b0a140864003a802043403b80030b26407417140039a66000c40c88210251000e2938529045a4fdc08284a9094e000c2a5909d079a103c086807719c2328c687804b0d2a0b2c0e681d512a508b6422882302530ee41e683cb194633ec12b8d62821b01dc66683a705ea0fbc094810d1a7e0e3467093f7079621144378d631046206c1dc88a319f608b46b4438d80ee12fc6ad410d85ea04a40868543085a150422c80a7075a11fc4d5433d86164642094cccd074e00f403b8d4707ea04a46b485790e76358a086c33d08860bd40868445095d0cf617a84ef071a3334216842e821b0bd4086844509de0e348338076821b149c292838d09de2d2c66681c300ee196439687290a560cf428c810d18fa43bc43e433d89de0cf2086c5270a4a13bc08687310e5218c463d452b874e33342bc81291a8d13be2808442895f0fbc66683a7007a336c1fa8ce28887128417a438d8a3601dc1c6871b0b1e0e9c66685270a4a141463384190f52351a1c6c505067b0e9c66685270a4a319c2118d6885eb01dc17a84cd0b650bd603b833d097e0bd219ecccd074e01dc9fb886f1036228c1c6858f0e36110c20c87a90679110e4718564885f149c2928c67169602e453243a7874e34ca116c5ab045a33b421785db0cce10f221dcd310dad0fbe2668076820b190c0828cf4874f132403b41818bb221da03bc3a7030201dc66383a703020fbc6568d6d1ae632ba0c0c077097a01dc17190430302358c6b68d5b20d6212c3e5925519e506066ad83ef05c601dc2218d6d1946371c0b58ce1112a33ca067c0cf02fa060446143ef899601de69984af07de0b8c2958ca300ee13bc1e683d91a7e15f46b14077994600dc03b8d6907ea10ec6a3457d88b21024053849b0a8611fa295c4af07de0b8c6e381cd03a213be03b8d6919c2351c02083f483a343e40e8851108ba126a257c3a719990fd61f6882b257d0fbe17183a700ee35b42078447085a334c65d8cc107da20bc423886f10321e14656906b27f90e9e1718d6d07ea12bc01e8423074e)) (q (ReplayFast.packedGroup 6 0x344c74b42b5881e029c6f18049226108de7cc8f8d079e3e4c21f90908017070ca0d800b1be907460e8822d800a103c21f913083a3392c79b8f9303ca3e640e882831f02023c76a803b047200143e4840f0f1e506c1ea90a71d2d074676a81e51f323e4c79b8e4b089a3e6a002c0a71bc600149148f87067e127411681d11f3607948488459046e3e42116c005014e378c9148f87067e127412e8005014e378c9148f87056a114419f8f99212211647c8822d1f360a1413d82831c963cdc7c0925f114220cc1988791107a05da116c005014e378c9148f87067e3b542e690c307e23444045822d1c950cfe83a8f92856b010c76a41d1874a029c6f185eb082e321c97681d11f21079683980a7856a07947cc8619014d01be0378730814f3e1c05383d71f25029e0f28f99056a3b547c38587006a0a147cd800f20f21f241e6881d1f1a16a422380a7257e3e4215ac40d050607947cc82b51f260cfc1eb89771f0d0ad60f28f99081a3b541a58f871a3e1f043e490470f1e37941a58f8705063e04041827b1e6e392c00282b519d210240db8f91088a0e841988176881b3b54725803103ca3e640028f9b0b02103482883430f8e3e4c43c84211b1e40f41e88f371f223e3411785e70b5215c42e3863509721ab423187b504ee3e7476a858109e63e02206d2ed226110262d485c7001e116420485ad093e06c400d8d9d081a21da1a5c441002d0d0e21f8016867f392c76a8f9307ae3e1c0748f911cb2246c8da878f1d2e1f2483c8585099e3e7215ac5a91f0e392c2078419014e3e420f2c5b900f24e8c19f8f9b03ca3c3400283d307b20ad47c68f871f223cf480e84511c96344401890c31da90cfe856833f1f260014074827b05063b5479b8f810af64e041eb808f0efe103c6df433f800a3b542bd87cd24aa407480d87c91c963a5c3d0827b05063cdc7c0808f03861dfc0408122856b0f4c1ec8f8d050e3e1a0f2c23d137505a602189c28083010401f928c80bb2b2c571859f15b5016e5118b5f17e22fb455280d520723ba45f1402f807a00bc58f89b31c66267498d402fa2c200bc58b8209144500f650d8bcf16b226745e6402fa2c22d7c3398bec802f00bc25087670b1a096c1d780170b86244c2b4803d0b1a0ebc00b9186807b00bc2e1833f093a00bc25087670b1a0ebc008825b0da6149c9148777031605a486d88c1002e244c2b48511002a004c23883a50b7221d4287854309f200f4237820507c6433c0c881b503ca0e0c1ab82b500b6017404942b590ea024c4de805d8e72479c05c87b11072109a01ec58d09421ddc1d78017005e096c3b389130ad2143c25e85112452062c821887521b62304356803d08e216e4068845d0bd209dc13784f5056a2c34049805d1d323e040b989bd1a022a7453a80b923d90cfe2c6802f0b861284288803d075e005c82186750f6a21dc33e8abb06ee0a22017c4a1067e00bc12d858d0a9a0ebc009877704ea13241a1433f893a00bc12d858d0b8e16a42d38d21075e00543bb833f18ee137426192ce867f096c2c685c70b5600bc01e904305121d941d7801700262afc28885a71a42153423885b9067e1b6c31c433f86ce0d5c43a9229075e005c00a8777067e1964164902d0e5a13f422191a906961a4c30b8725029a1ca459947258e4a2b643a783b88e5326bc0a680b914891a4e60b8ad489fb21d427e86730e521a4c3368c1722862b7c05c8a8089fb21d42d9838910261ecc44c8b971752284c58384fd16f50cfe43a82d9259e0a5c478814506961ca43ac911b101620443fe88810c5a0cfc0aa85f516110cfe19f8b75140e1ffc5be4759974e2c141cf8b788e530dec43a86730d26035433693bf2286204c3cd81ef0e52065c05c8c328e532f8c540466d8eb21d4c641434b90ea110c8d4834b0d262cdc61580b9032e0fd21a5c38110ea185c3368a4b148a4d2c1a5466d8cda2ce44a28a7a8cdb02e48c583f5032e30ba221cb8914122e1c5c58b7f15fa2dcc3aa80b926410d2e34583b8805f1284287858d075e005c12d801309422afc017847126a2144458f805b8cda28a2017c58d1a4212848e0825b0b1a0ebc00984a10a22005c55f8471016200bc53a8f17161d00be2c690430eee0ebc00984a10a22110c12d92290b8e16ac01e854d06ae46644ac8fb70512005c55f85a90b2e00bc05c805b069618e62a088c4888712842c68d212382096c2c692290b8e16ac8218777075e004c250849d0a22005c55f88750b52169c2cb92f71a42153401e802f002a11c42dc8739012602e402d82bb057a0c144ac81ff1456102c3bd874b135e2a1c553872922f9016e238902d1552386c6bd8e251f3a39347188e471c7e03ec82c805b0b0218e41cb8d1522b2052c0ca84428e732c3c57b8b19042a19ca336ca25143a286c50185f5227101763ba805d1aea36346bc87ad1aed024e5ed8bc70ce62d6a01ec25b007a1ce42c687770cda3adc1d78093005e00549c2854d09421ab48ea869f09ea0aec74191f91d291ce62c683af012619b491487770e7200f49c288bd0a9a062c46b80150942475434f84f50576095476a87a315311ce601e87390b1a0ebc049866d002a48a49c288bd0a9a1ab425091d50d3e13d415d8dd70f5a385239cc03d0e72163413d83af002e024c463866d005e4e1445e8ca90a9a176414184a10d5a) (ReplayFast.packedGroup 6 0xcbe398934f0c2e16fc06a86e7065e264c3df872488f7125423d8a4313ca0c2c5174845926a347c8f48ea2907b2c9c47c4839891e4d4213ac569056209d2419c83309261254575483393d612444f446ed8dda1bc4716482f832e1b841f6482ba552002a414c0890812127a413c58127391b963728b369047259c7c042b99f9a0ae22dbc3530b6e19e2410c5a919d9169e2d38cec903f35f46c5887288eb096c23a47a3937e02c2209c20901721e8a208cf8908263ebc2088fa49037122478b44a9a11241f42544819a256214468d4803913a25ac14944159006003c3df8045018a033412c84149007003c3e6832720751f362888bcc8f7f1efc288837117991f2e1b887bf826e262435e8e73034642ba0c3c1370436061c66180c91ce51ee65e7835b178101c603890ff049d1b7607a86dd199d1ede0408be310520f8237dc41b0df51c3638d8e28830b05640c240098d36002236cc2270db11bce413870c804b004c012457b8de615ea336c75d0cd91ed638f8c4a8977010c25d47b18daa3532397c35713011c361908bfa8d9f0a9469e46a3892a337a343c58b0e1919be04189c0869b020c1a645d38c12255227ac22f1a2511b615282fe885f3f5c6938efe86d71b8c3b8887b015a3f3c8b6828884c73d546c441038206174c35386a306d5084e3a891c680bb19bc27a8ae31596098c1ad8ac3151e0d5c02e821315ba2b7c47e8901217e1e644f142639596017456e8adf2292278a02ec9e31596085433784f515c62b7c02e842f0d0e2b8413188f90b7e2a3c33980d50fc60d5c1ad846c8d0f2a3c56584f515c614440aa835f00ba278c10a866f15be19cc2dc91fd153d10be002805d959619bc27a8ae315be0c243d8851102aa0d7c02e842f227a2a3a02ecacb09ea2b8c288815506be1d9c184866f15be1a1c3978c8f0b721b3c32c805c885f2b2c27a8ae3061214440aa835f13c62b7c49d880b06f61d3c3da842f00bb13e402e47b5959613d4571851102aa0d7c4f18adf042a19bc3398a8e8f63278c56f8acb0cde337c570466f95be12544f144f589ea2a7c337850f15c22a7c1b989e309ea14740aa8c1f15962b7c56e85bf01861adc8a488f90cb23b9c0bb44f58a1e3dac565830921cd11b611e91191585079600f89a1002e48ac0e09247244a00440f29167097a13240fa93051646480c23684e5264a0ff20f2c9a1248e48ac00b858d03ca1b1c242818b264a2b745658a9f22be19da0f2c4c903c90c764678203063907964d0922b248e062c0e086d30d321a7c0f284f50b3d007e67b801e8f5b132416e401f85061eb42c88777003e005c28884c90a1e19dc7db84628f5b128400f46af8d5e492a00fc591050648a43bb84c9003e0b740c58a1d153e2f6c24a93248f5316142c090028f4717d458d479184b2002a3c3ca31092228ca3c2c49318a51dfe06a877b933a14f42dc877b10b11df606a82150eba4efc339880b0b721dee7e7912704bd1dd630b87930f363f3c44282950c6208f44ad4765979e3ea455347598702123c30b8739042a083c5608ad915ae2b3c370874d0bea1a2c1e547398c2e123c06a877101de1e6c44284e70c621d5462e473192662f3a394cced05111c961048b0e8e432d645aa80b08e2f028c6a582888e1f0e3c88d866c8dcb2d3c1888a808da30e3c88d8fea8d2727742d988f901e629dc252898c8cdf07442ab4639988a125452045ada02e130437b443d8a9a143c21e459f969a2a7a2c3c3f9094115ee137834e8a97152c021803b1cb915d619491fc8a9744447704037806e32cc6d480311c4d14be33e93dc8a4f243c69741e38ec6078c3a4409782f6025a232c0e108ca04ac1e344fd88da038495343a1801e127c1d084a089e719a4467887689cb293c631847d14ad13761b882da867f0e6419f43a38ea631941d143bd8fae00b45d583bd09ca11ba25ccd2121d9126e12c84cb04ba1324231446788ce1e0c0858ec488d70b74783437986f223d4235865522a6233a234ce8708d219243258fa088c70b7422ec98b0daa02c2226ccd123fd103609680b0881301ac24d43f1893e12841fd846e879f3a844988e5e87432eac2a541a98316020c4b0804503510de602f8cdc867f00c42ba88aa863b11ac6ab8718856b44ec236423780860de20e8d1830016074439080830e3608dc8758aa90dca24aa11bc00b0a3a0a140e885190e42020c26582b5125608dc53b88f913ba1ccc05c8d82856b1824301872101061c5c387871b0f76231211bd137045b01ac01541d18a321c8438b870f0e3608b46d3823703a2097c33780690f7d074611b81d10e421c6c04187170e1e4a0c886866f03be1a9c3df423783a208b4005851d0a3217ac1319351091208dc03c80b101760c742df82398c5a3ba488e423783a2002c116851904c64d442448da7063e097c06a823d01621f8c05d422d8e2e1c3c38d8b231181074638d81d10da2095410041d18c120744301852e83a314643048da702b61c84041871b0c06432c129822d03a202c2116cc6b043e06320f3c1e714c2124c4bc41e7892a12445188a47061627a20e8cf39090a4d7a0b7c703237e2cd2053c1e702de46e2005c0a70016112c00240a79f0e08b419f400b800a07940e882771f0209ec725840f1f323b547cd8581045e00ec0538de304721f243c7823700d60ad4044816b0016))) (q (q (ReplayFast.packedGroup 6 0xdbc2c146c19106405a343cd07154519266d2862c8bc316e48fe426386be098a2efc5b90ae90d4668383508b170c2c5b8455d8b861b52088c11112f5153e648869f0106475229dc5d11df507b604081ec8a5716342e344f589963f2a26cc5cf0edd09d613a90c50579133e5868f5887170e2c40788930ddd06ee04781bb0a9d09a6553859b16310676047819d04d111de23b8e52894b08440a589f718610d1641c876483a743cc3b28d23063e12949a8413b8276002a044c50d00d6127c23085190a02022425f81d31ab21b3c83187690fb5074e0058079099e03ca044c5010a3601ac044913705b20b740b28f0b09b20884102834503a5133e4c689dd05de16ca221c74f12e110365e091a117d10fd61bb8b0d00410e8e1bb84ce865f424412e90f6837f116c24e417b93ba123c47c402d8a3200b41b9818304ba1b5428784a1090a3532016c1bf010a0e8c12e80850306003c289802d018e111c6978f070f6100b60238085037e1c546f6818304ba1b540bd817f00f2003c14488e1005a34bc2068f0700160cbc39043a382f605fc02381371aa213d414441bf8306097436a8085008e04dc141860d04f614ec09e80b113164c540bb848723021ec202dcbed1692016a09dcb0f14ea0c2c58540cd8eba035442840838992162c066825504b61574494814507464bdc041854d0d0e12e488c8245027612fc266800b0e76231c12e85b90a564bc44739291255e413c2c087c90f4222440df8d55024605cc70541bf88e206dc0e181bf165a2cbc111810916de0fd478d8447088515762c580cd25ee0e8c041854d0d0e096c00588c70b7203cc4ee85b3133a2634288850d14ee1ce447c43a3899a003c2c580cd0aba04ec2a683a28abb13242ae80cd0bbe192438f90ec8bbf033487884b88abb003c1b9836706e203342c587b5118e091412e813b08e2095412d85b90a9a40b494890f725e23a7c3ac85b313ba416469380d50f6d13ce0f787e7052911f62fa905488f7456c68c88bc848b097412284c914b90e8e25f8da0848b04ec066c67d0e4e033436086c7118e09142ef847b0746340223dc6c70d82177c2b4800f019a11c42e1825504b6162c23a89290e3207cc8e68478874711c41d1847b0c3a04021d1c4911ba909160078a5e819b19f4066415186e20a22066c151019a097439d825b048a13349928447051219d4007825b0b16146c2868377093e18fc2794245819a09742668675001e096c2c59325093a1284279851115760ddc5868822845f15ec58641518b861b04363825b045e178457340cd819a054433e8245118e16e46958617150d091633e88c713b5054636088c704b605448eb8af282a303343a888c715aa033429a883313d6003c2e182550e762a4c06a916124a63dcc1ab80ad05120e8c2f08150819b096c46380cd048a0d5c12e8aeb15a627a4419877d152109162e1825504ba096c2c582451a1a459c00781f103e61c7c49482770cfa0ddc5f790b326621dcc264855d003a4282122c5112396003c12d858b0e3e19f4279863f06ed0336066867d08fa1cec46388490bc20914686916703e245fc14480ad153a29d449b8a9a848b21242b4871108fa020c12d8727048a170c36088c70b161b342888a7515562a744268a868d9b020c3668513230d21260418a5e8e231c9c12d85c304aa1b04463858b0cfa1c4489f89bc8e2319f43938255118e26f42f0825b0b1624a41ce81f922fe1c4223ec7270b860954463867d07471b0412d858b1a0224a41ce913f03f21c442f0917e848b170c12a86c10d8e231c12d858b08e2459c0f98929074634044f5815108fa177c572824502010e8e2388d0d10ea196424a89d7090e017427d89e113ce144c4f7835f07451c9e12d800a84cb03543938bb71092202a066c25b0016170c12a86c104b6162c0668929073a44fc0fc815f0bc245fc33e8df8819b231c57580830b861cec471867515de37540a885e113d215541448a91019a0dac13248e3918e29fc57586c104b627a441988e323ae2bba471cad3109a2a42463c25d04b632aa462c4c9089d22f68168aa88083010473f475993ba03cc26f87590b6522d68478a44915717146b341ed842e124c94981ed133d1aee0cc81c6899f2c3424d44698092163c64b84cf001e252c095887d08d21aec1e347dd8b1a4f1a2cdc13712c10dee3b1903f20ad0b8e24c93b6812b1d742cd8811277e053410a837b01aa0b8c19a80948b370354247902917c5025604a87970b3502563ae87a70b3640a43cd8811110a02549df459b81aa123c5f141bb8bea419489a409586f6085406a814d115622d413f80951f9e0a54185848f0eba166c37184e7226a1f743ec8807206e0d9469481bb02e922d63ae848f0f26202c43d9173277e166c37180b920ca483a455c48f01aa1d748c848a186be0552054c4831169028605080a908dd11fe23f8cca8233055c08c48999a422084743487d80923f9a43bd23b211226b2437c8cf22763b02436c86d1b9e3762436c3cd07b23da20d4c1370436434c0d448678a32369a1aac71f17c20d52431cccf2506003c04488db175601aca0148518eea45ca09ac00f026a04dc1b8821b010a33748698acc909b0354104912b06be212e409877d0f362f4239cc20901721ce2424cfcf237a0a4a32bc6990cad1efe078902905c51c965168495181d) (ReplayFast.packedGroup 6 0xb2c263852712150f16016860d0ed20de44d191750992341c1a8813d0af233741bc8671010e0f140428283005a18343b4860b050a09ec232886f0f56366c2b3850103563012232c3c5093e21ac03b43c586a200b41bc860b0c0a12fc0ae4351878a0e8c1a88283005a183430583791a0e0f1428d82532506020c302840f104644640248d450fe630da1e2c3791a0e0d4404191fc8747155468385eb08c90d46016851b06f2333c016827b0506182c30682530746020c68390b9078a37e432c860506a10f1630586050ef242541a783530fae0aec0fc83c48747103c683851f08f6146c1d18b0d1d9911ae554800a88cb002c87a80f30b663dbc4c643798506341c2329071005a10e4635860b050a09ec12e8085010e1ec41bc847888cb00b421c8c6b08920a0c683825d2506103423c846b129644da206cd071f961ec4377806b118d0d462aa8d070bd621f47838bb312ae34049bb8f6f0e5626cc5ac8ad116c90d2e2df853681d71184232405b8c1a00b668388fd0cee00b424282851d5209ec14184a11f9639bc30186ad21b61b542dc858904ba48b4075834b11c646bc2aa805b0d1e17ac282853f10b2217c42788810c5a2f6c20c840c8697152c1a58c9d057a133a075c02d11fa341c30186d50b1248b412a828321b609ec754828506a203ac0a0889106960ae2301c02d09420a0c654828504f61ca433b9049005a341c24284a119520a14141827b0e5223f43d883510cee08b409e9136805b128401641d1939a392a016c8fd1a0e180c304802d0ec61eea016cda70cee41242428d0711fa0a0c3d882dd005a074233bc4a10b22001447e8d070bd6325c14186770eee062c99287b1154a2a9c4ed85b920a923f6250848501060a1414188f5897e133415048ad915a07a47b943c99a4e0f22479c471218d1ae6041825e861f48344cc857085e74a5442e88930fea1d5c187814b05e61ae490490a291630a04737481f91623a5a3c2c785149112ee1c080d504ad107e20f881f084237ca20fc81f083e21ca132c21513f505a630b8264808305a425d804091e312242438a2491df12742398fca896f06b4804403f807e324a007c00f096d0fa600783e884eb003c13a447b801e11ea434c00f10d121be007886e8ddb003c37641e3801e078a293c00f0a4d0ef600783bc86f3003c1bc48e9801e42d231fc00f0c7d1eee00787ba84e7003c13947bd801e1ef2471c00f1851236e0078acc919f003c55f48cb801e232a463c00f221922f60078d2e9177003c4844531801e14c2452c00f14a922660078da08c03003c3004897801e27d2448c00f147d21f6007902c89ef003c27b486d801e3cca433c00f13a121460078e1e9097003c5d5415d801e05723a1c00f0e8521260078ab49073003c6844827801e432a38cc00f0e31208e0078ebc820f003c0834819801e301a3f8c00f134d1fa600788e880bf003c02f47d7801e257a3dbc00f12a11e1e00788ee8a47003c2914783801e294a3bcc00f124d1dae00788fe8e43003c47a471d801e236a368c00f119d1b2e00788ba8d5f003c4524687801e225a334c00f0fe1174e00787d68ae3003c2b845af84161c3a2c3c2cf1a310eae1d580ca8af74d1c5c341ef86fa07ba234c4691b3915b600785610ad20f1c760858708dd138624d8020896f13840ae447785c2018435543e790da3d941f38f6088d3020c5ae44678cea0dba22ec20b12ca20641af841b22b910f668381d0886b341c12f433f844e0cfa1f6c2d708b90fa6043821f010a041a01dc03b006236b202bc05701ee1daa1a5c641235e14821a2c71d12064f3a11dc23b0b5e1f1c2a883e8856302c494d80c31f861b445e64245817211da095c21501aa212c1c74117a232092c0078ab2821b1b7c0cc810181aa04341f687e905ca2272037c0b925890016002850f0c1a1212036c7870926125460d40059a0e4fd402780490756062c00f806d134200142648350800b0d14002406d850616449fa83ab26b6013c036843508e2341c122843d05ba040495d406d890a18141d58479086a003c23885911a0e01b4234887d129604ac18e8721022e48ec32a846719b901b62c88435090a0eac23c800f08e2341c141806d00de3a1c3c18669096e119c235406f8b2210d424283ab00da003c1588485086a341c12f873b164601ba158cd070b6a492c0a9807512be0aa415886ca80db11c423c8485001e341c44c825f0ed201b40a980750d5e11e400788cf24960aa4783406da10a1a1c036406f801e11c41d5806f08f10c76265822f845e1834117831d21c21be468384c905b2325c70c8f130162241c005916904661f1c43c834b0d6a3dec8db8e148697402c1598f76863b08bc68384c9001e0c7486d8b230ec600242e9431d90ce08be68384c905b216442f58435001e11240fe84bd1d52062c117834b1e0e1ec499285b91b4e2a9c4ed8aa5063a085c2b68aa0869708bc68381fd0892007c9b084c90a220a0c0c582d90af62c347d98823090e2a9a117cd0708924d8426482d9069612842888283045e118a3b7c00f0046007481147598b0a209a393c32d09961c9a39cd2cf12191c9e0c5825d13411c861d48c5a8293051c0a4877883df065c0f7471199fe34422d7c7010b5d1bbe1d2802a8d9f2ffc8b08c0c8d9b349c7e546c796a633f21e2c3230789160e0a9901686df)) (q (ReplayFast.packedGroup 6 0x140401641078e0609940b740a39a0e01c614182d7000900ee0fc87ab0ba500be3c284950922291a00fc47309c90016038802d0076162400f8d0701c6095401792f71042169c18080052276034483e800b10561e8c955877b127d001601d802f1042007c038802d000a038c52e4005874a0014117844109e900be683802f0aba028c01d858900e200bc68390db005a2c8c0f1827b04aa007c1ce80e30bd615a43dd82830e960d3c7838107144628645128a03143628a410c835b1cd1041e6838071050a17ac0838bf516c22f045f68bcf176a03545fb833d04d1041e01d85b90bd618b44438815020e2d945ab870516b1041e2f5803b0b7218b4442879b1a0e03545f18107161a06a48a341078bd649bc30b803b0b7218b443d8d071f021df45d68bd317760b9c1d340a380e21f5c0164071803e00ec2c4802f00e2341c8ea869b0d321f5c0838d9d0ece2c8c0519203003a194400d88cf0a2215aa051c01f0076162401780711a0e475434d86990fae028c083c777045d028e01d80711a0e00bc8ea869b04ba1a643db827b0ece0a0c2a78b2321b60e0c4738511161901c601d8da7003e341c01d858904aa169c180825d104209ec141860d00e2041c39a834f063a43dc4738aa911c62c32038c03b003e341c12a85a70602087c235403b850600bc683803b005a3c1c22287b08077341c01d8071014612a412f810fa496405a051c27b003e00bc68383ed00e2021c2888085069a143c5864071805e341c36a800b0162341c18f93510eca1b9c4a28a9c807700bc00f8d07000a08bc80d87b0805f1c6c2c7802f0076287c3428d191f76191c6908071270a028c24c86a10782007c683827b05060d3c1fa909103522aa2051c03b1a3201c49c2858f0d0a34843b480e3093e275422f901680e300ec2c786851a4201c407184c9209101c66bf803b8106341c01d802f00e2181407186b924964cb49c2901680e3341c66890b900761d9c00486450fad00ee01685110b1e183c2ec801f23be0a0c1a78b0d1a0e3aa40c08b5d195200bc01d86b92476138201dd24b049e094c00883af202d00be683802f005a3aa450f8181192100be00f8d072102163c302887d060620643f8815303e607fc017850d09720d442648582805f163c683802f06a2020c668913b265900be3b38106803f028c017803b003e0aec2b18d070286087c03840a38076007c9988d07057600bc12a86d501c60adc23590890ab6158c051402f8076007c15d855b0ac64cc415b8d07021e057401681610daa18042dc828304f619bc0978dd5137a124c017416182ba00ec00f82bb0ac64cc4683837919da097a0aec10f028700ec00f82bb2662341c32791d5155204be683800a821f00ec00f82bb0c9e156c2b4856326620adc3b98d0702ba043c8ea821f19da21dc12f88cb0ab609ec14185b6821f00ec00f82bb056e156c2b18d0701c64224051c28304f619e200fcd070076007c051801d049e49943a285630b5609ec306828313da1cd431f89d5025e3942051c01f04aa00b400f801d0076341c28480152706007465387131efd007e00a801f081e4e0c051401f8146112400f40a38216341c08780a30d723dfa051cd0701c65014667403b9a0e00ec0b08c9102fe028c0e881f5070a09340a180050b221ec49ad854512c5050e01d816103a2050c2a1904883eb192c8ba87130ac21eda0e8c03b1a0e058464881d10c96143c8ba41d18076143c0fa8d070076028c17d823d02fe05846488ea90402341c14182850dd2118c0e88fb7163e26cc47880b901aa1f8c58c420191520a0c14286bc83eb00ec0a180a302fe05842d685910eed050e12980a382fe00ec68381611f1608041c28ea90286028c39b8305225e058c087825f226e325c4bd414382fe0e147548d07007605840f881f303ea0c1439e825f12860af413d828306a5028e683803b02c2097c683817f070a3aa41008f8b0076325c051810f012e25ea051c17f192e00ec2a3849d1a0e08047c583050a2213e47bf8f150146050c02f917a870b143c01d42018076341c0b08c910c961c6c8ba417f8a1a00ea0b0cd070a9e04b62868da6820f2c4c2a3403b850a041c071802d1a0e09ec14186050c1618343f8812d0b7209544948f8b225e07e40f981ff19aa058459190db056a44ec1a984791cde00ec683800b1dea3ffc7028f291fbe3ecc01e85851e3a168c642914682c300b43058d070bd6002c479876521e60c7c2aa8f6e825b00b43058605020e038c096824d25c61bdc80b812f9a0e001422087b0825b341c071825e820f038c0168d070106192c1c287d681c700b4683837901060d441e28cd1010a021c071847108f2219c09780e308f211c41bc80831a0e0f146688351020e00b2071cc6b06a2341c1418087010a094c100802d078a0de40418cd10352183413d843910d2038c0b087d5025a0d345d84161805a341c083ccdd1ad5038e3348d0701c6041c0f8817f12ea1f5c2268161078510e61428351005a0de413d84cd1a0e33742bc8439015508061e2835104a608021e2cd0706a200b43058605078a094c41343c59a0e0a0c1a881a906f2020c016860d0c1609ec0058085010e0f142328471000a12bc9d981bd212a06ac368886688cb0d4413d802d0c1a341c14181a9010a0de4142840f18d639bc7d98f4b1dea1cbc047892d1d8e) (q (ReplayFast.packedGroup 6 0x29445f825d0982017c352849d005502960c181fb07d2029446581cd0a2204f400282890a1e0dda086c4ff11cd035e03f850f014731146248639021a196401e8c4501ae311c0518c3f0c721d3434590dd15da21fc43d8893074e0774612830906ce41c48d4410d81ae311c0518c3f211e2dfa06bc07f01ae0cb43b3810d0293170c34d86d6821b2dfc03f80d7188a185c520813b18e6028c61f855f17fe1a5c1bf851102aa307c393832d043e312443b832f021a310206bca41027631240518c3f00ba083c0a68c450c7231cc06b8bff06fe1a5c5bf80d50c2e2f8c3cb87930f4e3f3c13f8105074e469c84181910db630942cf826126b1035e03f83230a9d028e03f8a410146035c2af813b064601746398b7f188a18e45ae80d504ba1dd45f140d781461aa45208c472352018c31c823d16fe03543f18c448147311431c80a30a1e01fa051c0a30d3a01fc97f803c814701fc6238c4117fe1a346398c4916fe185c1bf86df0b7e0ee203fcb7f1886035c02e8a411336265c622891d00f7185c06a8381042e42fc3198f6f133a028c42c886500f601fc7e79083113a173c04781491cb6050431b4149875a09fc69481490fa5050606a814081af128406b4141832e064c40140d7923a310c6228b7f0c2e290406a82170c66267460e83d9188e3f2c19681e481a7112c21f8e6e807b034c228803d0a1a13e40ce403d979a286c0a08b0f04122f3c06986150906035c01e8bd305e2115a0a0c0d308a2146c282819c81a72f3c50d80d3092e2f34247828e81a72f241588bcf143604ec0ba814101a6286c09d82e309f209120bac175143604ec5e98bcf0a22143458788d1178d05d650d8a9d010205d2158c0b1179e286c5ac80d50c2e39ac4a28885153a1e6c0a08b0f041230740778bcd01720a3e2868bc6828314440a04245978e286c5e78bd3048a23445874245978e2f3c5e58bd30dbe286c3e684e916b106765e38a1b179e2f2c5e483e5107621ec0ce8f8317a5067650d8bcb179e2f1c5e483e51076216429e8bcd10821e7428b8245161d050609b814108aa286c0bacbcd179e18cc06a8b58814f16fc0408238807b2f3c50d80a7016216fc01e40d396b22c3c5e68a1b092e2f4c93b885f110240a406a82ef1cd62f8c03c80b1153a0cb43bd400d8a7a216c44587af10b21ff443284970ea20df477291d1032e00343708805015e1c1c31e828f0976034c13f413b8562029e28c819d014e05d402e81d102760a042878d07094223620cec0a702ea017424481d102760a042878d07099612f425083fc82eb0cb409d40d381a6067209dc0a70a3a074433a87630da61a7c0ba82b50a1e146441984a10276017405c88b0856b01e433a87630da61a6434f80050e4e062c94480790cea1d8c369869f0c3614740e883570a1e1464250848514ba42840a99243001623647b88f2905c21b3a0bac6750ec61b4c34f86d5000a2c8c30d851d0df205d4393850f0a323944250848504ba374c7e58e091c0e428431e92430cc639ba0bac0a70cea1b5428785191066128412e8e04814f19d43b1816b0102029c28c82b102ea1b54369825d0d3e143c25084851baa37820bac6f903a202040ba851905620014140850f09421214737827704b202d405c8dad1b8632dc70341758a3a0ac4053850f162d029e15a81d106ae124c8b080810a3a4a740ba8493010219d435686f90612029c36a85b90a72217442f882520520f8488e83a50cbe10ba15ac1d106ae124c8b086f906e905d6005832906462f3c88a8bac814f07441ab853910ba216c3d387af014e05d2158c37303a3074433a8d070e2a40fc90d41d18cea0dec01685131b3a10f434a821f000a3f64591855d017e1e1c12e88770bb60eea0b4c75d02d1055e0ab890480430744010806b26510a8e0418fb883a3366c010416782ce07420c3ccdd030d09ce1b3830e848b08241224265802a1dba09ac327026908be683828883b710b444140cf83b6033a100c35d054507d623884fc80ab00d402a41f382162ca20f1c37d068107460f98272833f0d743f64187830a236a0c0c6ff0a9105fe245933282df11fc3c0416182e648120aec58120a213bc890414182820a0412c81868283096419383090a2204dc857898906ae0cb478380b11fba39041588fc312761d1a097c51b0941038e47583f081bf17d456a405b87020b9c17484f2805b001402d802d04f60a14302860b01c61d0c03480df0fae12c48a9803b25cd037e0718285000a037c21a802d00d2016c302860b0e8609ec2da84e32366225c01d87ce81bf00b400280e300d2182c3028283050a09ec02d8d0701060b7406f85a50b522adc44c87e903fe13141f88a5c81bf1f5c39491530076067a02dc05b0009028e24b91a32055016e1418d0700b6020c16e80a3021600b4302827b025e146c838822101be20842d48d3b0ca61e1a06fc2831a0e016c04182dd0146042c01680e300d2037c425860b10de0ad42838d2081bf00b4071840f08f2127c0d884f5074a0f2202dc0e3005a341c12f815300d2016c224849f005501a60a083aa80b7341c071825f005a182c302828304f6016c097815d03fe037c070884b09ee21240d5824f05ba0b544c7867d0ed201a20aecd0701c6097c0a9802d0c160a0c43782b50ce24bac051907105520e8a083d1bf020d050e8138990825f) (ReplayFast.packedGroup 6 0x6ce0f08bed033a288c01e875d0366474a0f0c00b17da06745118081154a0cb4058803d0b7e08540f041ab83562a920f0cb491add06ce06a8b5e83572d7c5118bed033a00f478b80b1027602041078853028240a4408911b0a3638ca0d3c85316bd06562868a29007a13e44f9819514390676783850d092a3c1c2878a29143a00f428889f309f2065622e8a20828300f43ae86ad0282134c0a78511014206542fa8155065a21320cac005042a185c9e9835706d63eda0a7c6ad09a600f410a80d50eba185c250832d032a053c9e9937d22fa30f41ab8885015a1e7c2cd8b1d22d62c5a0cacbd917be453c14c870502aa2d1c5de414f81aa06743938fcb08463dca0a0c0d50c2e050404a8485029e3eac0ce8bd8829f053c01e40958282035430b803d012a053e24a8be31dd24df204ac03d0eba143c0a080d5010212545f191d30f2640a41848fcf102211a484193bf012a14447db40958bea02545f3414180ba185c01e813b042a2aac764918b154a04162888a74820300540118ccf0cd204340c440cd99124dfc63840b591861db2057c0f30c2e277406a8381015e1e4c3cd8fcf110a0a54318810505ce1ac460440af93ba03545f1405b8c2e03541c0805b020102a653b887501e6185c4ee80d507020c244268ad7155e23ec47b80a90d1a12040ca83cb20521f942f680ef01e202d40a040a981e6185c4ee838115ae2abc346810080fb25c455c936c804f03cc2d9861713ba03541c08aa90e6601f428b8515043a23e40548293004e0984107821506d225c456b8aaf01be1b6c3a6868d079502a630b80d50fce3f3c3cd887b17c62bb43718af4804f23e40d3873315520d9c07985b30c2e277406a830905260a54130823d0356009c05780ad01521dc44b840af83c20a241658da704be4a0c44488c6815302b43de8889019901f63998aa901e616cc30b89dd01aa0c2443a8a7705ca144c054829304c206cc03e80ad05c606645338c5118fe0d7c8f640a990ea185c06a87e71f9e1e6c43d8be301e22bb403c90fb0efa2b5a03ec9dd14ee0ba405780b505ca144c43a873315520d9c19880f30b66185c06a83810ca60a242f5812d0fae12642cb878b05e2221443d879b107e3f3c054905b231a0a4c14a807d072e1754845822902821f64401827f206e053c12442f181e6185c317937d08850ba61728513081e29dc43a8733066203cc2d9861713ba035455480ef1cde1e4c24c8fcf10761e2c149918d04c2422c0d987df05c620c40cc83f285cb29dc43a873315520d9c07985b30c2e277406a88f909be462c07787930f363f3c442829304c20b9414485eb26fa143c4b842e593ba16cc06a80f30e6621d447c84df01de1e4c7e78295047a29dc8c58aa906ce0c2468280cd0d720a1486c897085c7185c06a8381071a03bc3c9879b1f9e221414a8aed05ca3064604896518450b8625e8ef884f7207c759417b82f603ca096c283050a04b404188f4825b09ec68382e905c20b8c86d812c85d300141418d0705ba00b428680ce85c700141418d0705ae0b74085802d05c216240968b2322ce1d9c2a7800903e2181c464412d825a00b2170c28305c20b8c941840c85c74124170c0051a0e0a0c1d284f50f590af6188805c8307474473182972625028619680a08273062c09c876a8143028428681828143087c365821f0ece052426a8877010e1c9c9db855f0a220af402f818919ba0b8434a825d0daa42e466883f506aa02841c142e1888e10b41ef825d07e9017e286805e857b02fc01180790abe0aec15f82bd06ae273a15ec21f0abe0aec39693b708e2144415e8a4d17162cec61780d50412065c17080f0857b0aec9db84710a220af450a8a6f1402185c2f08c8e857b4edc238821f0a22085415e8ba716a230ec06a8853032e0b865e18793023609fc0a28188857b08549db84710a221d7488d91450256204c5848b9b18720b8c5cc42bb8c7e4b8215bc011003602143b542b586363e2a0f9c67d05b9070628681c0808707cc38d86f90a1e132428c848500850ac624a849114d50a3e77183d51df5010e7e58fe91dea3ff49a080430b9a21520f9c5190a06352c0f9871f0e36132428e828921f20916041904883f70a2487c86b883e710b48c041e595ee4dbc5ab41dd8e023ee20e6c0e716c506fe35785e90ae106765f885f517d9037e06f8ad883271a1c17f419188624fc20c6c4c905b5060e086818a82fb388483f8eb482df2a3420a8afc829b0aac434412183861e843c785ff024104a60ad9404819f0434094814d019e132c68388dc819f3574067414d80be087c0a693b70996297482485a90a9a48740b7414d821a05f402f84cb0306087c0a686c1037e1b120a6c6c10a9a05320c1c21f0e6a178c0a68c8c82b318742f4414da43a187c6018204825304f427c850f0252046c2888155143a2f6c0588bd70eaa066406b8fb7095904a6196810d814a04f402f8f57043e14440c6908909520564094850f029a005c0c1876703e6480c04190db1f6e04320c1d20301622ebc87b830d01ad0536094813d0fde05320bac30d03b905362658bdb17ba02c2094c21f00be05340c68159014a1274266812923aa1b5434c85ef08061e1a0a6c4cb0a1e087c02f818d02b204f42548f571e06001487b92af0e6217d45dc40a580be3d5c10f818d02b2132c850405f8996))))) (q (q (q (ReplayFast.packedGroup 6 0x15b424f8479214230541d287a909ea08d499287c70ff60c5c005422984aa097423a911f00e63c0a106d1ad1f89079662b866d180231520eed05503ba1ada008c2890022004c13a824e83b3480c0ec8d9a83c3088c59581ed0211074e3a08866825f096c09741cb827a000a0cec19d007906ee53690bf14d506ce195852f0391066e247819a82bf057c0b187bd1ce5069e1b38002833b4f0c060419b8bea08e20cac49d10d600aa0b8c3710005053e1b98002801b065c3a784970019050624b8b89151a0bcc18d8b66825f020c01e4125864e000a08fc67d0005041616b800281db144409740d1856232042498a6c81830b5400140bb85b2000a058c49f07ee128204ac48507ee11e2049d3310a1501ee4238d38807b0b74001403987b203b2003c9e100f627bc00389d701260d2401e805d13d627a4a088865102a122c04a9253018200e418481d30d26040c4ef409593d600f402e809313d2122c00389d706923dbc4ec403980f627bc00389d701260d2401e805d13d627a4a08885b0f5e2164427802d0072279c0e8867506de0d5c4ef85b123e5024e28789ef00f700f402e803913ce001c4eb845d13c100f64f0800713ae14644f7835f0a1a27a44199160807327ac01c84f913d2122c280805c807327ac28189ef13b2001c4eb803913d227841af913d0bea13ec02e40398a0627bc00389d70e162782003c0030a36001c28e89ee800f017428889e913d6122c4f08007027e19f492983091a59001e4f5805d0bea1d3c09f851113d2001c01c848b116500e64f585f513c227a42aa8007091605fc4328cfd06b6205432c89df09ba0a944ee8788800f27ac4f485552821000e01e811f000e000c2878039012602c4050809516c9001e04980b10072000c287807b000e050403d8b5b0ffe2bda04ac07b012a000a049c6ad00f600e40ce82150006143c0498f170b7e2aac28880bb1366185c9f28d6f00f20c242548bb88177024c01c85bf007201ec0ce80030a1e08543398b64812700e403d819d042a02ec2df86490bea01ec01c8215033a047c04940bb86be01ec01c819d042a000c2878f170b7e02ec28889b30c2e4f946b7807906120c342548b0a81770d7c08280028073000c2878bf501a202c401c8aa701762f943448125163102ee553807b0102000c05d851116310496001807b0a2a206c5ed40bb954e02ec001850f17ea0d7c95b819b102613e40a5880917d22ed427584a320c500e6068800300720c84286815b0006033ca02411f8a1a000a01cc0030a1e2fd42888b1906be05ac058875300f608545da89c5102620343d98809111613e45f486df1a3606642759151115e0ed40e580fd0aee00e409240d18006143c5fa807b0d5a047c28884d303662c6489588131872034208fc0030a1e2fd40038b1906be01ec55380810ea62d8406a912d017203462868bda80f7000c28785110329001e28880038006069c10c803c80070344001807b13e6280c30b851d1452001c0d3407b807a069c106800301a201ec0588a030c2e307206dc26d1cc101ee00181a701a206743858a2922be0742003cec90a362872001c07b0a3a03440ce803d034e047c05888ed01b601ec3ad914924a60d5c1848003000e46940f29021115a2a1c3758079023643341a984a104f239ba003c11f0162036c03d86f9007a03440ce81a70172001c5ad411f80f600f406881a7023b07441ab914881b7146403d4007842e14f40d5914924a6216442f879f06b20c347e78881000d01ee01e81a7042e034403d914f16ca185c08f80d1034e00f403d914f01b62d9203dc003023a01ea001c03d034e085c068875b033a2bdc14c93bf000624ea08ec1a7042e034428d811d029e185c08fcc1d0161047625080d1033a00b45b28b5b0bea3ff203dc07b007a03440ce9253034d01ee0d3821701a20674184807b0e56185c18f8b6515ee146c5ad85f519fa415432c85b90da901ee0d3821701a2047458e8a751d9201ea08ec11d007a069c8a480d0823b069c10b80d1023a2d94764851b16b504760d3821701a20674001400d801a04746a7407b81a206740d38915122201ec57b4031a172020c86d400d8a7a216c3d78217001a047c7314003a17e21647e7879f10ca185c9bb8d930eb646941779083113a00c40dd8335066e12ec001805b02e21ac418b90311a51036e0d3820d01a2067485f81b7007a4584385835703a22c7c4b9896f0f3238d2003c75b0c2e139c7b785bd0d62000c2e585fd10e2411c81980db04d6001c06c86ab0529036e149829101b609220d5c5bb0c263662068cf07007a06ac55381a70ebe28941148bf50e162c64068911710261e7c0f040d1843604dc3dc836d1ac2233405680d11ee508a60d581a70ebe289410b916106ae08a442f8865205220541c8830916c245cc0568269017214645ed42298ebe289410b853e83c3289410b916a83670d5c0e88bf506be1ee45a38b188357069c3af8a2516c203547d541a78356288c5f6819d03660c240d3910116be035430b815b016200f410a919d1cd616fc4c9887b0ce601e47e783571b7638cc844916e834f288c01e821517da06740f081a7077e16e43398b5e834f00f4511821517da1d740f0838f10261e6c0ce822900f2069a114c67517e200f40d9830917da06745119163162e21345af41e186ae07447198b47177d) (ReplayFast.packedGroup 6 0x4ec02f8141142a2e8c0ad82152236028424a8813152e1e6c040911d0a222c2209dc50f0276283a0adc15b174505061ab81d1174605040adc50d173105061ab81d101422a5c288835703a22854040805f092a26cc58480b906b207dc01c866b0b15047628889f0815f12ac001409389f2283202fc05f174e143c5cf807f8006143c01683730aae050409b810280bf01fc5828511173e1be400680c300be2db4335800280bf017c54987531422052c185912280ff284489588130f3e01fc1098b9e80ff44ac409835f142214345ca84891871017e37c809316da0c8403f8117173e12a40498b6d0df201fc08b8b9f02b60c8402f940480ff024c5b686f91422157c057807f173d024e0498ba5061a000c193800a81270b7c3a986f91422085419680af160a0d7c08e8767043e052439382b7012600e43708197000636f405f88ab09aa0afc2b883c70b9212b48b2936f023602e464d82d901062652049c21f0ece0cb416f863f0272233c1328093035d04e61968dbd057621a409c411d8df202bc5828a1103822e7a057cb470a2200345cf407f83822c12006c117007200345c5807f161202bc1ab81a3000502be0068b8b174e452450a407f974e28541ac9148801b045c01c807f001a28444a4894d160a124c7b6400d8e0600e437080af092e047449e894115fa0d740069277151a000c42c885b065a1ff43d7888b02ff060c32c90b6815f282405789f080ff00e4370807f142228240c2835b02fe146c505407f822e00e403f8b8706b6146c5ca848d102e0c240f0800280ff085c01c86e1022e14d428d811d00fe05fc1ab8b5903470ca444f411d86b6452208bc117034500e601c8b7b023a045c0d58b76823b00e45bd850f16ee040c09b8002807300e408e8b7c807307345ba8b7903562ddc5038003065200e457d81e186e2227a0e6c11d16fa281c5bc81ab16ee146c57d914f16e506ae2878b7d0356144457d41ab940e2de45b987ff0a1a2dd208ecb7316f2281c287811d16ed068e0618ba882830744064c10301920d5c0018327215103265c480c922922e92081c14102062d620a0c1a3020603245c383730282002a0d1c51d0612040c0d180c90d0206ac3ab8afd06e6146416e80d7023602e445641ab9712040e0d58ba50a3a2c1c00181e1061216cc0818b7b06b249240e641e18346494a0e6c519172d06ae28e81a311da29cc0d5831f24a506ae06481a311da2a4c8b0856f06b20c2454481031515068e064848d092e14645ca4137826e045c19393aa826f1a0408bc0c901862e2c5d3849711da2a5c2b7914906120c340018b71022e2c2409b8cdd0345045e1ab8359022e2df2064c0031426030c50a8a090a3a27c40e68a050636040c503835921a1030e06181850192282c0d5851b13e106ae0618a09015f0d7c0579160830b086450440c981862844a088865102a03244f880c322562822064c0c31426000c508941110ca205442d888b0bea1d441b88a090c52281c0d593db000e086c09b87cb06da061406080c9128d06ae50483090721030e0d581dd01862a545c48ba5035615bc8a483091f5216cc1ad914d16f5030e0f080c315264fa45c340c383c2085c0f3831f0185079e24b81e103ce06ac10b837102821be409f851b1a5a15ec32c86c683cf125c0f081ab042e23b428d805d0bea11f492986b50d8d07860d581dd826a000a0d1c1370436056c0d193ca839b0c3485541ab83562c1c582849715fa23b453988610b7e0c348a486b700062be41ab8659027a4b2a0d5c1ab170e0706249870a8357070424b853d229e216442d894117121ff444581ab039a2dcc00183670b7e0d2c0ee86b7002a1c046a241cd8ea21b841ae8cc5100a2fdc8e887070cb61f820e0c48d0e162e1c01cc48d0172085c8b5885b106e17d423e8039085102be2488a1080c32a5c53987ff00b900fe43a8a7b1c022a0200bcad715062bd41cf8ac6802b020c12a84cb0b1a097400b825b031602ec30c83431c3200540018d2d044200fc99280af00c2002a057c34304ba096c265858d04aa02ec00a8003007e4c9401e8367005a186491783fc80c31ab416f911f1f160c5c0fc8cd50ff6322c60a403f8316002c23c848503ce10cc7c582a904061c6200ac01704b62c8c86d84cb01761d9c0e088b91182005439c40178996096c01e825d05061f7400b8343094d005e265825b007a097414080bb052e09dc3ee80af002e0d0c60a401784b6002c26580031a5a097401e82811c3202ec14b8277031614ac2cb87dd04aa16e411987c12066005c6e28df71c2a36dc6c38061049200fc16f84de802f096c00584cb007a0974140818b0fba05cc003801701d20f44732401784b6002c0b9825d099600f41408e1904661f243d080bb052e09dc0c585b9002e103c1a18f4b1cde00fc7ff4017800e005c02e83251cdd02be12e84cb1c323adc7418e911b3e3a9c71080af07a2103c00b8eae807f161480a87c90f1e1f04823803f08a641b4907921314761bfc8e8880111024782057c585202a1f243c787c1208e324c120920f039a484a054c0af0151059e1d0886c80f71ab486d8451000617dc30d83bd02ce1d2c04585710c6a0ab40f08edb046647dc3e08fbf00f63ec2114c8bd031507fe356825b01062c8c2e2825504ba0b7c23a911f073a153c11481ff02c600b400182a90f0e)) (q (ReplayFast.packedGroup 6 0x55c3b4802d0afe140425986dd0fb64b2207ac0cf04ba21143e48025093e03d4060864b0206011421888290d061b42081c40f1a4e0f3c6a240f581e2033c12e88450f8240cc0128253081e0b240448d27001630dc78c8fc108ee3d8a078c67d019f0b741b382d904a6029e78584d1056a48ba033c38101aa1efa012c253005a097405380490186019c0b58085019e15e4012862b01e2031c43480f50a663aba078c8c50512316400c402580ce029c067851b020e09740168253018647f434081e519ba15e42618659001a103c03c8357050209dc1b382c91cde24e4462811904660f8c43487c901160fec012878f017a0d1406a80f10f2a40a444588110e1e31346138706819f019c0b5825d005a029c12980c323fa002c006875905ba489c696835706e624e408380c983ca4d7c03c87f9071e204c3cf879b10a606ea033c0a70992029c953806500ce4a0c66782dd1a5a0d9c11082050a0206d2061c00b009211e401780c301a20c44186883300da0214031824303a5030e23c872711d21a440fa40a7881e1b340538833005e030c33e80d10622002a061c02f014e20cc12e800b062212ac06840a7881e1b3403f825304ba00bc068802b240e01b4186800a80ff09742ba40618c56000a02fd1fd000500e63408002801b017c030800d00722a34067807e8073017c03080d714122e1c006850f01862bf401c8b89091e15ec05340c38a220032049c575000500e6001805f0126282400680c90f4a00e497f869d01862e0201cc05f00c2035c006850f17162e1c504853502de2a34209821f027200e2064c7af00be018406b80931412003428884f915fa1aec5c140c3841e020496b40938236017c03f8a8d01262e24061805f14122e1c8728b670636000a061c093023601fc061831f0015030e02f8a09170e018406b800d0a1e15ec06480931712046c03f8a8d0b7e02048048e1119523aa414281fd0d861e0c06140c980be046c03f8a8d001a040c002850d0191040e08d80830185032608d800d0a1e017c2bd825d12d23e6a061c05f141201fc546820f170e00342878b8b0e9e34b416e850d15fa0d9c2bd82010071024e08d805f001a2d64194914b0cfa47f405f80bb002a3dfc967407f80be2824006853502d6087c0b7807f17121d9c9db88df065a1c9c28681492312097446788e501ae21dc66880b917d64b1203fc05f1412003429a816b02de2e1c2878b8b0b7e018406b8003260e01e40cd40618a1a003603f80610126069c00640938006018404980c90ea2017c061811b141207b454640c380c2024c061832903e503260308093018602861f580028127017c5c5807f80fe01865c2805f8142000c0308093064e017c9d6811c80bf018400180a10192024c09b8a0f00be040c581912b101a222c40587fd10261ecc1af8215064e16fc08b836702fe00e208bc2a320e1040e00181350127018404980a102062a42030c093022e01842888a7280c3024c08b80070a1e017c0db8060822f045c287800300be144410f813d016e056c09d8a1502822dc20adc05f13e22be40a0c30d0d4504ee08b821f000604f405b805f04160d7c09d8a050b7e28d209dc117043e000c09e80b7064e239402f912b0ffe203c449813b0a1a05d45b4413b8a1a2e3a08bc5110275024e04981170a1e017c50a80a122aa2ea208bc093014205ac081811d022e14745814117814205ac0818a0f00be045c5c9848f0192327c40987b3101e224c3fa87a70006024c08e8373062206dc05c852903d237bc0e38ac9023612d42528b6a822f028404985190239024e050816b0206017c0a0805f0126056c3ff91550142045a0adc05f012602848aa8511160d024e049851113e211740c2414181924554507413b8a1e028402f8a13160e2ea43ff81178a1a2e5a064cba10192045a08ec1171745040e08181168143000c0ad80a10a6a00b408e846700be124409d8a150e1627c209dc13b0142086402f8491217e219440a8535005a0474233914912760d5c4d9866b03062be4580830b0dea31e40a08a7283070474335805f014214d40168467229e2dc45ce830b0dea31e454b8141a5c20aac43481c88277028410c805f092242fc42d87af023a14d4016846700060d9c19480a100be1d7433e907105ba046c09d81ed152e453c539413b942a34744f8411d814201fc00640a18142047409d851b172504ee28880a080c3143403040a1828208540508003065204ec581835f2256204c40587b30ffa19f48fe80150306000c33e8329023a0d9c33590711d9a2dac1858a9082ff1b840bf4183830600e209dc14100be028408e850d02aa44ac40587fd06be1d9c194813b017e22ac0a485710356069401c899906ce19ac13781f116d23cd409c830b00c106ae1948149115615c408e814100be02841af9145171a44ac4098809092a085413088571a362e4437683ff02b217ac2ef864883470ca43b38149017e22ac2b887d706ce09cc137828903e2111c8b341858a1a282a0a0c11d14161434507411d81420504507805f090e04742fa820b04c50506050805f0ffe0504581800302b70ca40f0414180be02843ff848f042a17d4207813b0a220504030815b0aea452c2dc8af90616441a0adc05f0ffe08542fa89b322ba13e458041418142144402f87ff042a17d409d84f903662c044d9915c8143) (ReplayFast.packedGroup 6 0xa00fc2830012062c020818f202a1f243d0801f0046349c1e686bf0016236446e817303b6001c96e812280470024020818f202a1f2440e8d271aa600840ed92af1146361a010c41f10e5007e004818b00060d5c010801f27160174003837100463f2c01285b9007e02e472f40258012097c80b93eb11b90086207801f0012062c9c580070082063c80a87c1108e00840118fcb04aa16e4216800b1d4200240c5938b000e008c020818f1faa397c07280e7202a1f1c3fd83930f921e843e0903302c203e407b82f504ae20944438f191fae3f141ee85dd02ba245c30b9038804703a472f40218012097c8249017139625fc2168f3d08a234447e2401f9be200260018009027a0024265801e8033035c00c8c7314b231c463a812a803f002489b806b00ca025c00f825304b20974297802508e2075c197800d0a1e008c4b681df1f1611b416387370e7a04b40104025801244dc0358076803f007c2658008803f007c12e8009226e1284116401f84a6096412e8009003e11c4012807f005204fc011800a805301fc012850f001244dc04b9283001a094c12c825d081e011c16f896d03be071423682c705961a9c3eb8759046a1f04819813f001244dc0298d27025a3ee424d86ab1e1d009612e825904a6007c9418ccf001244dc0128029001a096403c80cf001500a624f802d012e094c12c804712da22ec23682c708620fe48cc4025893e0974474842d0811007e004913700d6025c37784f50016007c28791fd0e6600ac4b6846d058e126c28a81bc803f1bbc00484f5018600aa004c2590011006615e80d6801300240248019003e087c012922904fa156c782401f80320024024825d199e4a0c953800d23fa0094914827d0ae615642ad82dd1a5a08d4967836710ea1f1c38e87fb0e82007c24e90bd0811007e16f804904fa0b741ab80790016143c431801f26ba0462011c00d0a1e009c096804480130064012806f00fa0974004812905ba0304472821f0a2205ac42287c7100e1fec3e487a10a1e01e4043800d013211c424e8023050a09e40c88791197a02d4014819d028a229c198809b1b2e03f425b80a906320d842df8a49189e082403340a98152048c1b28e911fb63ab207ec57f108a1f048238101240a03f47e841019d3a422c74740a9870e0d7c054830d0b7e3082054ca7118fe019e0cc80668137035c0aa9157020631d41af830d0dce28da011c253010e030416e85110a1e008c46582ab116e21a442591dd07be09b40fd40238046067204cc06f010a021c00c802504ba2394288809b0eda4fc404c86550329026e00c850f004a01bc472807d05ba02a409480c10512026c136814c8137087c080819c80fb0064037807d050209dc1b3828306ae003404d80238046233a04dc00b00de021c012825d0032026c24e884b10d223948fe84710a2205ac28781030af202ac22c845b08024b14964853320b2150408b84bf01fa23240598f74820731cc06b815522ae307c09586730b7e296204dc21f0202236443493b711ca144428780d702aa16bc40988090016035c9db808522ae00ac0ca80eb0caa0f8c2008c35061a1b9c516407d843e02da037c0190a22097400c91fd023a0094682807d00de0b74006825d003247f4287809b0206163c72b9335025b2cbc0848b2d128a088a081c289192a237204dc177020501f6037825300320094667809b043a04b403e819c825b057c18287372691026e03782dd04ba006401291fd0a1e026c08ec4b50193009c005409b9a0a094c9418ccf033a3e2c04d80a9051246642f38d16815304b48ee8ca9003e175c2ed93c880df0034129825d0032009442291fd0f8e1fec03c835705060d9c1b882810192040c23883570a1e01bc15a8045001501be23883570a1e15042a184f90cca045c32c909110ea02a416f8119023a1b940378564823b04741898945116904763aa83110256001a08cc3150cda0e3c409880b101a1ecc3cd87fd1116214c5368a71147a05fc4ff41179e2a02ea081c4710a1e31cc06b805d00160c44638812b14b103260068253108a1f04819850f013610744978d171c8a02a416f8f8b0d56014c94184f9005633c420540a982f6011204dcd2700ba035c0058fcb107a0c44528849518e101f66e38d608013087c16e87670abe19ec2bc8dbd006233440ce80090b810116079807d0c8627743a786e1025602a2012c50d00330064012804904fa489c00c8485094224e400c8025245215cc11a87c12066012413e8d2d05ba041c1b9836706ae02ec2ad800b090a128412e8253001a01140b58727019101166678691057e0b7c021cfdf14723ca2012c019004a0dcc16e84a10085009608180250502489c13c81a90182011400c825d0eda32f49f8809b0c9600b429092c1237600a437886f282070064250825d004a08b48464025803212842428fcb005a23646934019804a10fc00c40f5965e2cb40998b2a801f09dc1b38721001e1f6a078c049093e01e46679283105222ec47480cf93ba263417780f28033009406780f501e2040c22380c10c960214043802d051215e466e825d108a1f04423802d0afe127c20792c10a32140469386d10ed2179439e801908de45ec29888d3078e135c13883bd0dba3a9470e87111d39040e07880f5010a033c12e8025093e0a0413b836706e60b242bc87ab10d2))) (q (q (ReplayFast.packedGroup 6 0xc16780151a0e0b340048e191b961f243c787c120660d5c12883270612001403e8e951e123dc46858247087e01dc06b805d04220e240b68371102606e40aa407d800a390a033c003059e005468382cd001238646e587c90f1e1d641ab832707b6024473b80e91b1e02746a4900b00fa049c003808d183e019a048c0051eed015e75b92610c7a052c0a3829e80ab000c16782cd04a2025c07d80551e5a223c7f640558006094416682cf012e03ec3f59033064e089431e927b24fe06041bf8099073224942bb90a501221734672805700aa039c31191210b3220ba04ccf23048e01dc13b8371012a3d1a04bceb71d1633bc755409590ea01fe14683ee80fb000c16780151a0e0b340048e191b961f243c7875906ae0c9c1ed903d01d2363c04e8d49024e001c046820700ce10cc7fb40678f8e21e43e087eb0c7a2f148ca814b09da078a029c0d700ba0844339808114ad0016001806700a60c6c00240518bf23f82002c07d000a341c00a82c50eb20b0c02881b7097a144425084851d5e35547fc4051800a014403e90350ab6341c1628cbd057e0cc4026808b086e09e400a8759046a1f1c43c87c1208e12f403f8f531e9a3d4464c8f3a80ff44d48458ff280fb112c002407781aa036405e406780a60ca4193831b00a208bc00284bd1a0e00541628067058600340288077012a01f428880ed00fd025628784a100ff1214150407d800a12f4006807d093a01fc2288005002a1d6411a87c710f21f0442380091eba26e469b90c11a2232647d6407d800a005403e407f894212742a0854308c2117c27c89b509b6179203ec0091a86226c02e8ebb18ea25142df870880ef001425e8015058a0b0c02880090a360eac28c81650752143403b82ad0556214423c82a080ef00240028015025a350a037c2ab01b5019e1618051000a005425e84331a9613e40588095054101969d3813f0441014e002805109961eb400240518582002c14082c1058e0b241b8837306ce014400280150012097c37b8009000a00547ae818b0daa386414b90c100a6005c44a827a80a700247ae90c10c7647dc14e89d304f5014625e8004809720cc017831101a1011e0b284a0808b1ccc022403f8c2e0c543ae870f10163f3c14a889d052207a44ff8241197d009678c90e91fa5007699491090e02272a002c003000a0c9c18d825b004a00742888554804b001412d831b064e21d400ec0051a0e00241618041058a0c24006801d09a248bc1988dcb0f8e201c0c78009265244244e590490e0208ec2389105111a0d8a002c003000a04fc012402b8596042c455855d16461d9c0e78273119100a64ee898d0efe03ca012c01d007a020c00486b9000a0a6c01482a7049600943de80ff005900a6004810e804b002400e8005053600f435c82fd0d060bec38e84f7018a1cfa008c11304e63c42002c003004a00143ea801d20e200fc0148011004a0014064802a807f00a400885b9000a003400589dd131a2674079402b8faa007469082b88053004401280050faa042c00e86ad115607442e18b23005211a48ea87670ef223242e0833104de190415d81a303e207e408a91410e2e002c015803f1fea08dc7f784191ce900fe0048cb304661f0482391128057349c06b815518260d7c7d14029804a00143ea8b23002200c4006802d007e09e46738029055a0aec3c38e5517e6103c0154029805a063c11a87c710f200740e886ad057200a431a86611f7900fe01280050faa00b40c782350f8e21e400885c3003a074445586ad001a0a240898a8504e60ae40148635156219846938fa6805711e436640118012097c087800580060014012801d01063b9c00680090056143c254854f0022208409688e680230024254850f001a04b4008804b1a8a103c9f88d9680230a2464a8010805700b40418ee708ea0034004802b009600fc014871503be339c850403f805a351420793f109421042015c02d1dce00341448c95002200a428c802d02ee128468b401195623512002c005099a0092002c00904be0934012810b001a007401584a9007e001497e90c90b2a004201fc01d1dce0024254850f0daa04b4994402b801a00b4083803f0006165436a800904be0bec125824d003a3b9c15484f7045209c414480ad018e027c023802b0e4606fa01fc02d0b2a002412f824d004a042c00e803f25fa0044864403f844200b42ca800904be0bec1258025003a13dc42488c30e7d009600e803d0106000c0128009021e1ae2014c0090051009600e803d01061a0400e803d0c96002435c818b004a0a94006803f192200240c5812d008f0024994403f80121284824402585f60934152801d00121f5c0658025018e0a2464a88e1089e150c110402b80122cb459781090f1a008a014cb2d02121dfc595401d803a007e1638002803b0a040048041003e0a0c014825b0afe40543e09047059209dc00e92170662272c4bf920f1309007600f871f00120b24014825b003a161c01587b5007e41243109016807f0be41a3874906ee14143e8402b80520bdc004801f04b60144164871f003a3eec32592990ed214441bb82af2092405c2a28838803b00a400f825b0c960b2400483230d92399c2039019003a366c80b4029803e002404186b9097e1bdc80b402585fa1c7200fc281003d008e06a80ef0eaa1dd200fc01f0582) (ReplayFast.packedGroup 6 0x30402d80090489016e003801500b60a04133405b802a3fea020c001007e0144004818b000a02ec32c80c10b7201042388055004a007202ac00706ae0004001800906e20d9c1b980df10ea00343be8a8115e62b1405c8753033d01460b9800a808300242dc8025209100fe01f80010012001405d86b904aa3aca01fc3d91d4200960008005099202ea00ec0010012001405d86b9006a01d44d4801d0d5a16040008009006a001405d86b904661f1484980c106ae0a0413b800d00ea271c6ee8983048205cc84d877d0ff100762c080010012000c00280bb0d7208cc3e290930f8e1fec3e4878f0f82411c11e80c106ae0a041b8827706e6003403a8ddd138e0f9c4c180770482483c909909b06760ce464987e3041200fc3a7805a800300040288d070012096c4e5400180fa00940018001059a002400e8de911aa1f0416882790082103c20b93f300a901f612d801d00a2341c0048041081e354c36080208083349c012c009003a01446f8401d800200740208025081e4fcc12d83d90359010612d801d00a20024012842312fd0096693801d84b6000c00082d1059a014400e8279000a00244c29109265203747b1401d8012341c0288025003a0104477901700cf116446e40418006007406b8309004a11c4193805d06520844066808114ae3f0c52c401d881e00940018035209e1f1484987c710f2000416882cd0b0201446838009085a4424994801d213241842a885cd1f8e1972012c25b00a23f2c1ed8fd280030144000825b004a0104693841700121b0410681ac8083014400491b0804b39f4000c003000a009416d800100a23e8c7b182791e7e0ccc25f8fd0804b0a04000c067001201fc033802504b600240288041209e1f243c7807d011a108c1ec8fb9038604840408000811b096c1ec8e7680fb50741ec8e2280cf019c02880091afa36540028dcd01f600946f481c31ae1019e002802504b600240288041209e1f04423903304a2019c03e8fa31fa63d8c0e1921107b61bec79f8fcb1f8a37fc1e984591f8101f60288e5e80cf001474c8e931c3a3a8c908807d07b6019c1e98e8f1b463a6c6888e9d08b237fa012c0511a0e096c0128fd32566349a012c051001200946f8807fa83a361a012c07f04a2096c00182cf00120144020904f0f921e3c3e087eb20660c9c683802504b600240288d07081e236436088dc804b001400483d91e323d8c72f8fd7004a34a403b863d24fe060413b8151012a3cfa03fc05100123a841ec8d9e80fb091c1ec8e8880cf00241834055800a00247018dd109b23702028c4cb00060144002818c80a30a04683801500060b3c3ac82cd06ae094400280091c32372c3e087c710f2014403e80550c9a019c6dc8e17076e18f436c85f10565019e00280090c9a01f4033841b1c2a210c3f58d9f24fe36dc2ce84bd1c16417c2fc81a080fb0024709405580a200540048e1100a2000c16780091c2a000c16682cf002a341c0048e191b9601443e087eb06ae0944193807d00fe18f493d8db700aa16742198ce51bf901fe00280091bad01f60048d9e80cf00246c3405581ae05e402e405180060b3c00a8d07059a002470c8dcb0f821fac8198759074a0154028900900060b341678251064e341c002900d1d6a3cc473c8f791aca0164694824701f649fc175827706e20f6c1d98f5110ea019c212405180aa000c16780151a0e0b340048e191b961d64128800500a239dc1db80b307623d743e08f2f0c7a1b642e782771e9d014602a8003059e005468382cd001238646e587c10fd640cc3e28251074a0c9c194800500fa108420d80b300a201fc7968f2707a60a1c790407f80b212f413b90071ea6023c1cd4051800a02cc20d842107a6014478f8f29050e3c92028c41b0842103c3f590330b3a34a4123827706e20dcc43a807f24fe0144046828709423d2429a828d05160fbc33686ff0c4a1acc3b0408d9e9612f42fc8ff880a33d0c25e805080ff3abc0be82871d4d01f600182cf1cf6000c166807d0012386412883270c7a388493d927f199238e4175859d048e0f6c13b837119ca38f443a842700cf0a2c19c827f1069015600a8d0700aa402402a8003059e005468382cd001238646e587c90f1e1f043f590330eb20944193900d001238640028eb51e6239e47bc80591a52091c07d927f076601dc7f9827708660dc41b98f5110ea31cc03f405580060b3c00a8055201601540338003059e005468382cd001238646e587c10fd61d641ab8251064e0ca41848225011a18f4048927b1e5e3fec21f82ed01ae01741088389047e20444db8c7104622204308903881230054759408d802a024202bc43f00b9015600182cf002a341c16680091c32372c3e0903306ae094419383290612015c02a80d700ba2c941c5808114b1015e00182cd059e005468380091c32372c3e087eb0f92019c04680990f1e0d5c193830900ae49fc02a80d700ba08441c4816d1026003403b81ef012d015600182cf002a341c16680091c32372c3e087eb011a019c04c8003059e00546838dcb0f8a424c3e4878f0f821d6421f843300a9015e00182cf002a341c6e587c10fd60b341ab8251064e0c2404e80d700ba08441c4880f0f4e015a04ec63d1d1a3abc2ce842b19ca3ab204cce7b000618f40c08e2124fe034c06b936f012f0dc40aa408d80ce)) (q (ReplayFast.packedGroup 6 0x3e003800f023e062c12e80ae801f001c13b828102e2053c0488283034e062c12e82530066015426490d7010a021c3b4808f0016003c02880d1005e0c34036400f80ae053c1408283094231bc0ed8501097e003a019c18b010e05ac05d80a3015a00d42ca803300ee02e403f80c3114900ce01980ba806b02ec0c5808702d6002c01982df00fe018c903831710d21d043fb816701c640cc23c8042806748bc0688047006a0134019893915e10246003821f11ca0a0413b818b19ba15e40c382650312020412e80ab01220006047840500020142048d0d50ab6164c04840079a0e096c00340c392f63c2c652405380a6007420b803e80071eb4001406f80de000a015c02b000500460088002801f003c00140a7814e000a05fc1a3000502f6078800281730ad4001400180020a3a05bc8ab000502d6000853a816700040a140898112000a058c0010a4902b600089068153227c00140a59c92000a051c0011e01027e7cf8002813b000488740999f9a000a04bc001132102564cc800281234b3c001408f80022652046c00111ad022e0f58002810302dc001407f8486000a03ec0bf000501de7ca800280e30004952406980024a42033c00124d5019633f800280bb0aa4001405b854a000a02cc2ab0005015e341800280ab0b24001405380023b8a026c0011d0100fe0008ef08077000477f403580023bca019c0011ded008e5978b2d00460422010c00111ae02ec14b8016800f09640008003000e0b4416682c31dfa3b2c76d8eff0066000477e8edb1dfe1c04765863d045636bc77d8f010512094475f859d07b6008477a842d1dbd00860008020806709e47af40219b0217cc7784007800e146c2888009890a12840284007800200840038efb1b5e111c1ed8050800f0084092800306520024003800100823bec6d78e831c56070c04089ff0b7e27f2003c28904c2003418d83290612001c02040098002000c70c802104a20b0416782771e02002475f8efb1dfa36bc7418ec31d963bfc07d808f0b9e18f419f86671de20e54771842b00750086128802104f2000482680011d7e3bec77e8daf1d064e3c113859d00b200cc4c89193009a3bfa010c0010042010401a8051090a143c01f8e2a806b00041448efb1c5600d42fd85d08043000c12882c1059e09dc029803b0041014e00080091e02386424e84511d7e3bf46d78e831d863b2c77f822700b2023c2e780fb0c7a20b46058ef108b23bb2003c51900020e04003805321f637243e18e2f0c4a185c8cb908315b22abc3f286fd0d1a0752029c00714f6465c540405180023bd2026c0011d86173c21b804d1de2022c1cc8d9105c101060008eda807f000401d8db31b6236b431384211d7500ee0008efb07b63bd201ac0011dfa3b6c7418d8103860552012c0d71d7605540b4835f14b500860008dae803b000477e4009800238aa002c4d10a860442000c02500020014004801d04be01d4020401d803a00040028052803b00d400e80050002014200ec001000a00d404180bb020a095400a85b90012007401f803b004211c4250849d0a1e043422c8d5306ae000c1b8805b0019008601d8001000a00d412a803f2082002400a808301760074005802100aa143c052805d0d9a028c185872480ab00d400a84850d9900ee286803f001a001400080350106041413b800306e60d9c1b88255208216a41ab80bb0012002c90a80690a0204c42608065008a34ec2fb803b123100fe01a801504aa002465980030106063c80a87c1206600fc0028001020a0d5c05d85b906e20dcc006805500ae11c4250810d00b64abc2118b6e80b721d4000800b000a028c02e80190ce60c2c1ce8c0e80af002400e80350106005412a8cb3031e40543e09033007e00846934055881e00d400a8255001232cc041818f202a1f048198d27007f0004004801d001600146da8dcd0a5a37aa01ac0350012405c012c4cb004900760008005003a00fc028c73b00e100fe000800904be001403a803f099201060049016807f0074000800500e1007601f8051003a0102028c001000a0414140803f00aa014420788d900ce127202ac01d001200fc957405381060a040824051807e00746938fd4806b0014000800900ea097a00ec01d0002001401a84cd020900d61408057000600741698357007e00d482787c90f1e1f044238581000a09dc00680510b72095402a8471027a014c02d84231a8202cc79f85cf1fae3c647e2863d0db215f47e0405b9cbe0f34732857d11b9015e01f840f06ae00d482787c90f1e09dc00680510b720154238805700b6507479f405b806a413c3e4878f00ee0e043e290930f8240cc8238581241e484c84d8c9304821b840cb861720721d3c073887b07723f3c3fe8295239e0fbc2d0917080af00d482787c9103a160484e8e5e80ab002402a8057283a3f2a02bd06f1821015673783d71cbd014600080050012097c03a9016807f132c00ec001000a02ec00e803f0083002404189ca807f000400e897d006a001411987c90f42005401f8f7d0aa63ae201fc0010012007400280bb0d720f4c03a8fe4803b0004004818b000a02ec32c80c1007e0144020805b08e2015400280010176002435c8255000200240c5803f00a2001406080bb0cb2010402d805708e2007202bc47100aa015a02dc0010012062c02880050176) (q (ReplayFast.packedGroup 5 0x9f428d805b02590016003800d001e000400980150a1e000c1ab81a702e20014027801f0012094c941800b03260112002c013002a143c00280b504be00bc004808d02a6022c14b80ad002d001600a869100ce4a9c9418ccf0a8613e40da88888003003c0068003000e0004002809700d201c40058083007a008400e8821240606c4070807308b2075c24c801924862372010c001000e000c006800f000a025c0418105007a01c400580690a1e1d9c2a7846900fa076415c802b036202fc22c92430082027460988a101ad00162878ccf04ba094c005808f00d60014846913700360104060805b1abe39cc0964001801e143c0068003000e0d5c14082770506069c0b88001012e01a4038800b00420114534845911ba0062010c469006201f40d8878708b20562000c25d04a60002002c76708750006047806b226e002c1ab850f00be01147c590411abe29a491d80eb00aa0174000800504050076690808308ea009c04c40198a1e11c424c80188037009c0ce401184be02d437b84c5098600f2007c011001e003400180070036007400a806104be02d401786f700b6027c020812d098a029200ec01b0022003c0068003000e025c0348071001602cc238849f08b211842e384510052001c001800d001e0044097802d0106063c082855500b611d4781801d008200ec01f816303be1c0465a81d700ca008a00dc011001e000c00381a702e2053c00d80150012015400f80ad0041006e00181710442053c0d383570022003c006800700363484041825500d201c4005849f08c201147e484752082335400f84f08037003c04b4013802a017a008c00f012600540388ce7001e0094049801500e212842078007010600f4082810b00d2127c22c800303fe170c05b802d051200dc72780110026006c90180a9007a0414085811b03a200b403d4025834e00b40128277000e00c4007802f002a020c0388b230942127c5f987870066007c26086568067128412a8083002a001c05380ba805f097c92580b4804b003c00381ff04be1b5405a809709861bda007c00f04a6000c12e800d000e002c025805109420094044808e804b128421580bc801f097404940038396000a004c25f00ea02d2001c00f0142001c007803d007200bc0018007001e00f404180c1001a010401281dd010a021c03c808f076200cc01a805910d2031c0044035820e03d2019c02d051201bc595810905de2cb2012c007001e00f4041802f008215e466e81dd010a000c060864b001a087c4a183e90102377c13680952026323438684710512148c063802500a6026a012c00d000e02c4012402f800e062a001c0070006) (ReplayFast.packedGroup 1 0x200540038005002200040028007001a003c0098003199e012400584cb00820184287803d0036)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32648 : (runProg 6 (evenMask 217) (s32648,get4 s32648 0) p32648).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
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
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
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
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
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
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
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
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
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
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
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
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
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
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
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
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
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
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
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
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3939 := (m.poolC true [37] [16, 32] 1 0 (by decide))
  have Z3943 := (m.poolC true [38] [16, 32] 1 0 (by decide))
  have Z3955 := (m.poolC true [44] [16, 32] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [16, 32] 1 0 (by decide))
  have Z3971 := (m.poolC true [61] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4133 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4325 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4357 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4417 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [30] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6009 := (m.poolC false [3, 43] [30] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 43] [30] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6251 := (m.poolC false [18, 29] [46] 0 0 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6429 := (m.poolC false [24, 43] [30] 0 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6451 := (m.poolC false [27, 29] [46] 0 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6473 := (m.poolC false [27, 43] [30] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6681 := (m.poolC false [43, 53] [30] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [18, 24, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [20, 40, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h26 h36 h44 h82 h84 h86 h88 h106 h108 h110
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u87 := (R u88 (R u86 (R u84 Z1209 84) 86) 88)
  have u96 := (R u88 (R u86 (R u84 Z1219 84) 86) 88)
  have u72 := (R u88 (R u86 (R u84 Z1220 84) 86) 88)
  have u120 := (R u88 (R u86 (R u84 Z1221 84) 86) 88)
  have u100 := (R u36 Z1818 36)
  have u42 := (R u106 Z2136 106)
  have u46 := (R u110 Z2348 110)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s32648 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3594,Z7830,(R u1 Z4 1)⟩,⟨(R u79 Z752 79),(R Z4767 u72 72),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1912,(R Z5600 u96 96),Z1912,Z1912⟩,⟨Z2787,Z6861,Z2787,Z2787⟩⟩,⟨⟨(R u36 Z159 36),Z3829,(R u36 Z159 36),(R u36 Z159 36)⟩,⟨(R u88 (R u86 Z1116 86) 88),(R Z4918 u120 120),(R u88 (R u86 Z1116 86) 88),(R u88 (R u86 Z1116 86) 88)⟩,⟨Z2039,(R Z5869 u120 120),Z2039,Z2039⟩,⟨(R u106 Z3010 106),(R Z7046 u82 82),(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨(R u1 Z423 1),Z4087,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1389,(R Z5097 u87 87),Z1389,Z1389⟩,⟨(R u110 (R u106 Z2379 106) 110),(R (R Z6330 u44 44) u108 108),(R u110 (R u106 Z2379 106) 110),(R u110 (R u106 Z2379 106) 110)⟩,⟨Z3195,(R Z7290 u82 82),Z3195,Z3195⟩⟩,⟨⟨Z603,(R Z4458 u120 120),Z603,Z603⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5458 u87 87) u96 96),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2548 49),Z6723,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3331,(R (R Z7638 u44 44) u108 108),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3642,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z810 u72 72) u96 96),(R (R Z4821 u26 26) u72 72),(R (R Z810 u72 72) u96 96),(R (R Z810 u72 72) u96 96)⟩,⟨Z1940,(R Z5651 u120 120),Z1940,Z1940⟩,⟨(R (R Z2855 u87 87) u120 120),(R (R Z6896 u44 44) u108 108),(R (R Z2855 u87 87) u120 120),(R (R Z2855 u87 87) u120 120)⟩⟩,⟨⟨(R u65 Z232 65),Z3874,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1260 u26 26),(R Z4971 u26 26),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R (R (R Z2082 u72 72) u100 100) u120 120),(R (R Z6010 u44 44) u108 108),(R (R (R Z2082 u72 72) u100 100) u120 120),(R (R (R Z2082 u72 72) u100 100) u120 120)⟩,⟨(R u127 Z3056 127),(R (R Z7132 u44 44) u108 108),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R Z480 u26 26),Z4154,(R Z480 u26 26),(R Z480 u26 26)⟩,⟨(R u84 Z1428 84),Z5118,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u110 Z2398 110),Z6494,(R u110 Z2398 110),(R u110 Z2398 110)⟩,⟨(R u110 Z3223 110),Z7369,(R u110 Z3223 110),(R u110 Z3223 110)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4530 u96 96),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5504 u87 87),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2609 49),Z6745,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3418,Z7690,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3688,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z935,(R (R Z4850 u72 72) u96 96),Z935,Z935⟩,⟨Z1962,(R Z5720 u96 96),Z1962,Z1962⟩,⟨(R u49 Z2930 49),Z6960,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R Z272 u22 22),Z3939,(R Z272 u22 22),(R Z272 u22 22)⟩,⟨Z1315,(R Z4991 u96 96),Z1315,Z1315⟩,⟨(R u110 (R u106 Z2169 106) 110),Z6071,(R u110 (R u106 Z2169 106) 110),(R u110 (R u106 Z2169 106) 110)⟩,⟨Z3099,(R Z7191 u82 82),Z3099,Z3099⟩⟩,⟨⟨(R u106 Z505 106),(R (R Z4327 u87 87) u96 96),(R u106 Z505 106),(R u106 Z505 106)⟩,⟨Z1471,Z5161,Z1471,Z1471⟩,⟨(R u110 Z2494 110),Z6590,(R u110 Z2494 110),(R u110 Z2494 110)⟩,⟨(R u127 Z3257 127),Z7450,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z685,Z4646,Z685,Z685⟩,⟨(R Z1812 u100 100),(R (R Z5529 u26 26) u120 120),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R Z2669 u20 20),Z6785,(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3488,(R (R Z7736 u44 44) u108 108),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3762,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1023,(R Z4890 u72 72),Z1023,Z1023⟩,⟨Z2010,Z5791,Z2010,Z2010⟩,⟨(R (R Z2989 u26 26) u42 42),Z6998,(R (R Z2989 u26 26) u42 42),(R (R Z2989 u26 26) u42 42)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4026 u72 72),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1343,Z5027,Z1343,Z1343⟩,⟨(R Z2238 u108 108),(R (R Z6151 u44 44) u108 108),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u63 Z3128 63),(R Z7250 u82 82),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4400 u26 26),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R (R Z1521 u22 22) u26 26),(R (R (R Z5428 u26 26) u87 87) u120 120),(R (R Z1521 u22 22) u26 26),(R (R Z1521 u22 22) u26 26)⟩,⟨(R u113 Z2530 113),(R (R Z6678 u44 44) u108 108),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3290,Z7588,Z3290,Z3290⟩⟩,⟨⟨Z718,(R (R Z4740 u72 72) u96 96),Z718,Z718⟩,⟨(R (R u36 Z1844 36) u44 44),(R (R Z5563 u26 26) u120 120),(R (R u36 Z1844 36) u44 44),(R (R u36 Z1844 36) u44 44)⟩,⟨(R u113 Z2739 113),Z6822,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3525,(R (R Z7782 u44 44) u108 108),Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3613,(R (R Z7846 u44 44) u108 108),(R u1 Z11 1)⟩,⟨(R u15 Z760 15),(R (R (R Z4802 u72 72) u87 87) u96 96),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1920,(R Z5606 u96 96),Z1920,Z1920⟩,⟨(R u86 Z2797 86),Z6868,(R u86 Z2797 86),(R u86 Z2797 86)⟩⟩,⟨⟨(R (R Z189 u72 72) u100 100),Z3842,(R (R Z189 u72 72) u100 100),(R (R Z189 u72 72) u100 100)⟩,⟨(R u86 (R Z1127 u82 82) 86),(R Z4953 u87 87),(R u86 (R Z1127 u82 82) 86),(R u86 (R Z1127 u82 82) 86)⟩,⟨(R u36 Z2043 36),Z5943,(R u36 Z2043 36),(R u36 Z2043 36)⟩,⟨(R u63 Z3023 63),Z7058,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4110 u120 120),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1394,(R Z5101 u87 87),Z1394,Z1394⟩,⟨(R u110 Z2383 110),Z6407,(R u110 Z2383 110),(R u110 Z2383 110)⟩,⟨(R Z3201 u46 46),(R (R Z7327 u44 44) u108 108),(R Z3201 u46 46),(R Z3201 u46 46)⟩⟩,⟨⟨(R Z614 u108 108),Z4482,(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R Z1627 u24 24),(R (R Z5462 u87 87) u96 96),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2568 113),Z6728,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3352,Z7649,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3660,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R Z4825 u26 26) u72 72),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1950 u46 46),(R Z5659 u96 96),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨Z2880,(R Z6910 u82 82),Z2880,Z2880⟩⟩,⟨⟨(R u65 Z239 65),Z3879,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1265,(R Z4977 u26 26),Z1265,Z1265⟩,⟨(R Z2105 u42 42),Z6026,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u127 Z3063 127),Z7142,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R (R Z485 u26 26) u42 42),Z4170,(R (R Z485 u26 26) u42 42),(R (R Z485 u26 26) u42 42)⟩,⟨(R u84 Z1435 84),Z5129,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6530,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3235 63),(R (R Z7378 u44 44) u108 108),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4546 u96 96),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u106 Z1755 106),(R Z5508 u87 87),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u113 Z2623 113),(R Z6754 u82 82),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3437,(R (R Z7700 u44 44) u108 108),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3703,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z941 u20 20),(R (R (R Z4856 u72 72) u96 96) u120 120),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u110 Z1967 110),(R Z5724 u96 96),(R u110 Z1967 110),(R u110 Z1967 110)⟩,⟨(R u113 Z2946 113),Z6975,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u86 Z290 86),Z3971,(R u86 Z290 86),(R u86 Z290 86)⟩,⟨Z1321,Z5001,Z1321,Z1321⟩,⟨(R u110 (R u106 Z2179 106) 110),(R (R Z6081 u44 44) u108 108),(R u110 (R u106 Z2179 106) 110),(R u110 (R u106 Z2179 106) 110)⟩,⟨Z3110,(R Z7219 u82 82),Z3110,Z3110⟩⟩,⟨⟨(R u15 Z517 15),(R (R Z4357 u87 87) u120 120),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1490,(R Z5180 u120 120),Z1490,Z1490⟩,⟨(R u49 Z2510 49),Z6618,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3263 127),(R (R Z7463 u44 44) u108 108),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R Z694 u46 46),Z4702,(R Z694 u46 46),(R Z694 u46 46)⟩,⟨(R u36 Z1819 36),(R (R Z5534 u26 26) u96 96),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨Z2700,Z6791,Z2700,Z2700⟩,⟨Z3495,Z7746,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3769,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1046 u22 22),(R (R Z4898 u72 72) u120 120),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2025,(R Z5808 u120 120),Z2025,Z2025⟩,⟨(R u106 Z2994 106),Z7009,(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨Z366,(R (R Z4039 u72 72) u120 120),Z366,Z366⟩,⟨Z1351,Z5045,Z1351,Z1351⟩,⟨(R Z2316 u46 46),(R Z6198 u82 82),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨(R u127 Z3152 127),(R Z7256 u82 82),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z562,(R (R Z4410 u26 26) u120 120),Z562,Z562⟩,⟨Z1532,(R Z5434 u87 87),Z1532,Z1532⟩,⟨(R u113 Z2534 113),(R (R Z6683 u44 44) u108 108),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R (R Z3316 u96 96) u120 120),Z7602,(R (R Z3316 u96 96) u120 120),(R (R Z3316 u96 96) u120 120)⟩⟩,⟨⟨(R u15 Z732 15),(R Z4747 u72 72),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1880,(R (R Z5578 u26 26) u120 120),Z1880,Z1880⟩,⟨Z2750,(R (R Z6834 u44 44) u108 108),Z2750,Z2750⟩,⟨Z3543,(R (R Z7798 u44 44) u108 108),Z3543,Z3543⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3617,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u15 Z764 15),(R (R (R Z4810 u72 72) u87 87) u120 120),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1925,Z5623,Z1925,Z1925⟩,⟨(R u63 Z2808 63),(R (R Z6875 u44 44) u108 108),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u1 Z201 1),Z3854,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z1151 u24 24),(R Z4962 u87 87),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R u36 Z2047 36),Z5959,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R u63 Z3031 63),(R (R Z7077 u44 44) u108 108),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4133 u26 26),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1413,(R Z5106 u26 26),Z1413,Z1413⟩,⟨(R u110 (R u106 Z2387 106) 110),Z6450,(R u110 (R u106 Z2387 106) 110),(R u110 (R u106 Z2387 106) 110)⟩,⟨(R u110 Z3213 110),Z7345,(R u110 Z3213 110),(R u110 Z3213 110)⟩⟩,⟨⟨Z618,(R Z4502 u120 120),Z618,Z618⟩,⟨(R Z1631 u24 24),(R Z5476 u87 87),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2573 113),Z6733,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3380,(R (R Z7662 u44 44) u108 108),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3668,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4834 u72 72),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1954,Z5676,Z1954,Z1954⟩,⟨(R Z2884 u24 24),Z6920,(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨Z251,Z3884,Z251,Z251⟩,⟨Z1274,Z4982,Z1274,Z1274⟩,⟨(R u106 Z2112 106),Z6042,(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨Z3080,Z7155,Z3080,Z3080⟩⟩,⟨⟨(R u106 Z495 106),Z4182,(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1447,(R Z5139 u96 96),Z1447,Z1447⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z6550 u44 44) u108 108),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3244 63),(R (R Z7390 u44 44) u108 108),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u79 Z659 79),Z4606,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1765,(R Z5516 u26 26),Z1765,Z1765⟩,⟨(R u113 Z2634 113),(R Z6761 u82 82),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3455,Z7711,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3735,(R Z87 u82 82),(R Z87 u82 82)⟩,⟨(R u88 (R u84 Z1001 84) 88),(R Z4870 u72 72),(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,⟨Z1977,(R Z5745 u96 96),Z1977,Z1977⟩,⟨(R u113 Z2955 113),Z6984,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z300,(R (R Z3994 u26 26) u72 72),Z300,Z300⟩,⟨Z1330,(R Z5007 u96 96),Z1330,Z1330⟩,⟨(R (R u106 Z2186 106) u108 108),Z6094,(R (R u106 Z2186 106) u108 108),(R (R u106 Z2186 106) u108 108)⟩,⟨Z3119,(R Z7230 u82 82),Z3119,Z3119⟩⟩,⟨⟨(R u15 Z529 15),(R Z4366 u87 87),(R u15 Z529 15),(R u15 Z529 15)⟩,⟨Z1496,(R Z5191 u120 120),Z1496,Z1496⟩,⟨(R u49 Z2518 49),(R (R Z6635 u44 44) u108 108),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3267 63),(R (R Z7481 u44 44) u108 108),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u110 Z706 110),Z4718,(R u110 Z706 110),(R u110 Z706 110)⟩,⟨(R u36 Z1825 36),(R (R Z5540 u26 26) u96 96),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u49 Z2713 49),Z6810,(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3501,(R (R Z7754 u44 44) u108 108),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3810,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u86 Z1059 86),(R Z4903 u72 72),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨Z2030,(R Z5814 u120 120),Z2030,Z2030⟩,⟨(R u106 Z3001 106),Z7019,(R u106 Z3001 106),(R u106 Z3001 106)⟩⟩,⟨⟨(R Z378 u24 24),Z4050,(R Z378 u24 24),(R Z378 u24 24)⟩,⟨Z1361,(R Z5054 u120 120),Z1361,Z1361⟩,⟨(R u110 Z2328 110),(R (R (R Z6214 u44 44) u82 82) u108 108),(R u110 Z2328 110),(R u110 Z2328 110)⟩,⟨(R u127 Z3164 127),(R (R (R Z7267 u44 44) u82 82) u108 108),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z573,(R Z4418 u26 26),Z573,Z573⟩,⟨(R u86 Z1543 86),(R Z5442 u87 87),(R u86 Z1543 86),(R u86 Z1543 86)⟩,⟨(R u113 Z2540 113),Z6706,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3321,(R (R Z7613 u44 44) u108 108),Z3321,Z3321⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4753 u72 72) u87 87),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1894,(R Z5583 u26 26),Z1894,Z1894⟩,⟨Z2761,(R (R Z6843 u44 44) u108 108),Z2761,Z2761⟩,⟨Z3559,(R (R Z7809 u44 44) u108 108),Z3559,Z3559⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3632,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u15 Z768 15),(R (R Z4814 u26 26) u72 72),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1931,Z5645,Z1931,Z1931⟩,⟨(R u63 Z2824 63),(R Z6884 u82 82),(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u65 Z221 65),Z3864,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1247,(R Z4966 u26 26),Z1247,Z1247⟩,⟨Z2058,Z5990,Z2058,Z2058⟩,⟨(R u127 Z3045 127),(R (R Z7123 u44 44) u108 108),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z455,Z4142,Z455,Z455⟩,⟨(R (R Z1420 u20 20) u26 26),(R (R Z5112 u26 26) u120 120),(R (R Z1420 u20 20) u26 26),(R (R Z1420 u20 20) u26 26)⟩,⟨(R u110 (R u106 Z2391 106) 110),(R (R Z6474 u44 44) u108 108),(R u110 (R u106 Z2391 106) 110),(R u110 (R u106 Z2391 106) 110)⟩,⟨(R u110 Z3219 110),(R (R Z7357 u44 44) u108 108),(R u110 Z3219 110),(R u110 Z3219 110)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4518 u96 96),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5480 u87 87),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2596 49),Z6740,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3395,(R (R Z7679 u44 44) u108 108),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3675,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z888 u20 20) u26 26),(R (R Z4838 u72 72) u96 96),(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨(R u110 Z1958 110),Z5704,(R u110 Z1958 110),(R u110 Z1958 110)⟩,⟨(R u49 Z2917 49),(R (R Z6927 u44 44) u108 108),(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨Z262,(R Z3895 u72 72),Z262,Z262⟩,⟨Z1283,Z4987,Z1283,Z1283⟩,⟨Z2121,Z6062,Z2121,Z2121⟩,⟨(R Z3094 u44 44),Z7170,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨Z499,(R Z4318 u87 87),Z499,Z499⟩,⟨Z1464,(R Z5146 u96 96),Z1464,Z1464⟩,⟨(R (R Z2476 u44 44) u46 46),Z6566,(R (R Z2476 u44 44) u46 46),(R (R Z2476 u44 44) u46 46)⟩,⟨(R u127 Z3250 127),Z7437,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z676,Z4618,Z676,Z676⟩,⟨Z1791,(R Z5520 u26 26),Z1791,Z1791⟩,⟨Z2647,Z6776,Z2647,Z2647⟩,⟨Z3463,(R (R Z7724 u44 44) u108 108),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3758,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u88 (R u84 Z1013 84) 88),(R Z4874 u72 72),(R u88 (R u84 Z1013 84) 88),(R u88 (R u84 Z1013 84) 88)⟩,⟨Z2004,(R (R Z5750 u96 96) u120 120),Z2004,Z2004⟩,⟨Z2965,Z6992,Z2965,Z2965⟩⟩,⟨⟨(R u15 Z314 15),(R (R Z4007 u72 72) u96 96),(R u15 Z314 15),(R u15 Z314 15)⟩,⟨(R Z1338 u82 82),(R Z5011 u96 96),(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨Z2230,Z6130,Z2230,Z2230⟩,⟨(R Z3123 u108 108),(R Z7241 u82 82),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u79 Z543 79),(R Z4386 u26 26),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1503,(R (R (R Z5420 u26 26) u87 87) u96 96),Z1503,Z1503⟩,⟨(R u113 Z2526 113),(R (R Z6654 u44 44) u108 108),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3271 63),Z7581,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u110 Z712 110),(R (R Z4736 u72 72) u87 87),(R u110 Z712 110),(R u110 Z712 110)⟩,⟨(R u36 Z1834 36),(R Z5555 u26 26),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u113 Z2731 113),Z6815,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3519,Z7766,Z3519,Z3519⟩⟩⟩,⟨⟨⟨Z141,Z3823,Z141,Z141⟩,⟨(R u88 (R u86 Z1105 86) 88),Z4909,(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨(R u36 Z2035 36),(R Z5857 u120 120),(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨(R u106 Z3005 106),(R (R Z7029 u44 44) u108 108),(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨(R u1 Z411 1),(R Z4078 u96 96),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1371,(R Z5089 u87 87),Z1371,Z1371⟩,⟨(R u110 (R u106 Z2375 106) 110),(R (R Z6274 u44 44) u108 108),(R u110 (R u106 Z2375 106) 110),(R u110 (R u106 Z2375 106) 110)⟩,⟨Z3177,(R (R (R Z7278 u44 44) u82 82) u108 108),Z3177,Z3177⟩⟩,⟨⟨(R Z590 u44 44),Z4434,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1553,(R (R Z5451 u87 87) u120 120),Z1553,Z1553⟩,⟨(R u49 Z2544 49),Z6718,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3325,(R (R Z7625 u44 44) u108 108),Z3325,Z3325⟩⟩,⟨⟨(R u79 Z747 79),(R Z4759 u72 72),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1900,(R Z5587 u96 96),Z1900,Z1900⟩,⟨(R Z2776 u22 22),Z6854,(R Z2776 u22 22),(R Z2776 u22 22)⟩,⟨Z3582,(R (R Z7818 u44 44) u108 108),Z3582,Z3582⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3595,Z7832,(R u1 Z5 1)⟩,⟨(R u79 Z754 79),(R (R (R Z4799 u26 26) u72 72) u87 87),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1913,(R Z5603 u96 96),Z1913,Z1913⟩,⟨(R u86 Z2788 86),Z6862,(R u86 Z2788 86),(R u86 Z2788 86)⟩⟩,⟨⟨(R Z162 u20 20),Z3830,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u88 (R u86 Z1117 86) 88),Z4919,(R u88 (R u86 Z1117 86) 88),(R u88 (R u86 Z1117 86) 88)⟩,⟨Z2040,(R Z5872 u120 120),Z2040,Z2040⟩,⟨(R u106 Z3011 106),(R (R (R Z7048 u44 44) u82 82) u108 108),(R u106 Z3011 106),(R u106 Z3011 106)⟩⟩,⟨⟨(R u1 Z424 1),Z4088,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1390,(R Z5098 u87 87),Z1390,Z1390⟩,⟨(R u110 (R u106 Z2380 106) 110),(R (R Z6331 u44 44) u108 108),(R u110 (R u106 Z2380 106) 110),(R u110 (R u106 Z2380 106) 110)⟩,⟨(R Z3198 u46 46),(R Z7291 u82 82),(R Z3198 u46 46),(R Z3198 u46 46)⟩⟩,⟨⟨Z605,Z4466,Z605,Z605⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5459 u87 87) u96 96),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2549 49),Z6724,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3335,Z7643,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3644,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z811,(R (R Z4822 u26 26) u72 72),Z811,Z811⟩,⟨Z1943,Z5652,Z1943,Z1943⟩,⟨Z2860,Z6898,Z2860,Z2860⟩⟩,⟨⟨(R u65 Z233 65),Z3875,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1261,(R Z4974 u26 26),Z1261,Z1261⟩,⟨Z2083,(R (R Z6011 u44 44) u108 108),Z2083,Z2083⟩,⟨(R u127 Z3057 127),Z7134,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R (R Z482 u26 26) u42 42),Z4155,(R (R Z482 u26 26) u42 42),(R (R Z482 u26 26) u42 42)⟩,⟨(R u84 Z1429 84),(R Z5124 u120 120),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2401,(R (R Z6514 u44 44) u108 108),Z2401,Z2401⟩,⟨Z3225,Z7370,Z3225,Z3225⟩⟩,⟨⟨(R u79 Z645 79),(R Z4534 u96 96),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5505 u87 87),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2610 49),Z6746,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3420,(R (R Z7692 u44 44) u108 108),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3697,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z936,(R (R Z4851 u72 72) u96 96),Z936,Z936⟩,⟨Z1963,(R Z5721 u96 96),Z1963,Z1963⟩,⟨(R u49 Z2932 49),(R (R Z6966 u44 44) u108 108),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R Z273 u22 22),Z3943,(R Z273 u22 22),(R Z273 u22 22)⟩,⟨Z1317,Z4993,Z1317,Z1317⟩,⟨(R u106 Z2170 106),Z6075,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨Z3101,(R (R (R Z7197 u44 44) u82 82) u108 108),Z3101,Z3101⟩⟩,⟨⟨Z506,(R Z4334 u87 87),Z506,Z506⟩,⟨Z1478,(R Z5162 u120 120),Z1478,Z1478⟩,⟨(R u110 Z2495 110),Z6603,(R u110 Z2495 110),(R u110 Z2495 110)⟩,⟨(R u127 Z3259 127),(R (R Z7456 u44 44) u108 108),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z688,Z4674,Z688,Z688⟩,⟨(R Z1813 u100 100),(R Z5530 u26 26),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u84 Z2682 84),Z6786,(R u84 Z2682 84),(R u84 Z2682 84)⟩,⟨Z3489,Z7741,Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z113,Z3763,Z113,Z113⟩,⟨Z1037,(R (R Z4891 u72 72) u120 120),Z1037,Z1037⟩,⟨Z2015,(R Z5793 u120 120),Z2015,Z2015⟩,⟨(R (R Z2990 u26 26) u42 42),Z6999,(R (R Z2990 u26 26) u42 42),(R (R Z2990 u26 26) u42 42)⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),(R Z4030 u72 72),(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨Z1344,Z5028,Z1344,Z1344⟩,⟨(R Z2240 u108 108),Z6163,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u63 Z3137 63),(R (R (R Z7252 u44 44) u82 82) u108 108),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4402 u26 26),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R (R Z1522 u22 22) u26 26),(R (R Z5429 u26 26) u87 87),(R (R Z1522 u22 22) u26 26),(R (R Z1522 u22 22) u26 26)⟩,⟨(R u113 Z2531 113),(R (R Z6679 u44 44) u108 108),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3291 127),(R (R Z7592 u44 44) u108 108),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u15 Z726 15),(R Z4742 u72 72),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1871,(R Z5564 u26 26),Z1871,Z1871⟩,⟨(R u113 Z2743 113),(R (R Z6824 u44 44) u108 108),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3536,(R (R Z7788 u44 44) u108 108),Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3614,(R (R Z7847 u44 44) u108 108),(R u1 Z12 1)⟩,⟨(R u15 Z761 15),(R (R Z4804 u72 72) u87 87),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1922,(R Z5607 u96 96),Z1922,Z1922⟩,⟨(R u86 Z2798 86),(R (R Z6869 u44 44) u108 108),(R u86 Z2798 86),(R u86 Z2798 86)⟩⟩,⟨⟨Z194,Z3847,Z194,Z194⟩,⟨Z1141,(R Z4954 u87 87),Z1141,Z1141⟩,⟨Z2044,Z5951,Z2044,Z2044⟩,⟨(R u63 Z3024 63),Z7061,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u65 Z440 65),Z4114,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1400,(R Z5102 u26 26),Z1400,Z1400⟩,⟨(R u110 Z2384 110),(R (R Z6429 u44 44) u108 108),(R u110 Z2384 110),(R u110 Z2384 110)⟩,⟨Z3208,Z7332,Z3208,Z3208⟩⟩,⟨⟨(R Z615 u108 108),Z4490,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R Z1628 u24 24),(R (R Z5463 u87 87) u96 96),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2569 113),Z6729,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3372,Z7650,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3661,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R Z4827 u72 72) u96 96),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1951,(R (R Z5660 u96 96) u120 120),Z1951,Z1951⟩,⟨(R Z2881 u24 24),(R (R (R Z6912 u44 44) u82 82) u108 108),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨Z244,Z3880,Z244,Z244⟩,⟨Z1267,(R Z4978 u26 26),Z1267,Z1267⟩,⟨(R Z2107 u42 42),Z6030,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z3068,Z7145,Z3068,Z3068⟩⟩,⟨⟨Z486,Z4174,Z486,Z486⟩,⟨Z1436,Z5134,Z1436,Z1436⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6534,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3238 63),Z7381,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4550 u96 96),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u106 Z1756 106),(R Z5509 u26 26),(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u113 Z2624 113),(R Z6755 u82 82),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3439,Z7705,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3706,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z951 84),(R (R Z4857 u72 72) u96 96),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨(R u110 Z1968 110),(R Z5730 u96 96),(R u110 Z1968 110),(R u110 Z1968 110)⟩,⟨(R u113 Z2947 113),(R (R Z6977 u44 44) u108 108),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u86 Z292 86),(R Z3974 u72 72),(R u86 Z292 86),(R u86 Z292 86)⟩,⟨Z1324,(R Z5003 u96 96),Z1324,Z1324⟩,⟨(R u110 (R u106 Z2180 106) 110),(R (R Z6082 u44 44) u108 108),(R u110 (R u106 Z2180 106) 110),(R u110 (R u106 Z2180 106) 110)⟩,⟨Z3112,(R (R (R Z7222 u44 44) u82 82) u108 108),Z3112,Z3112⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z4358 u87 87) u120 120),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1491,Z5183,Z1491,Z1491⟩,⟨(R u49 Z2511 49),Z6626,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3264,(R (R Z7469 u44 44) u108 108),Z3264,Z3264⟩⟩,⟨⟨(R Z695 u46 46),Z4706,(R Z695 u46 46),(R Z695 u46 46)⟩,⟨(R u36 Z1821 36),(R (R Z5537 u26 26) u96 96),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u49 Z2705 49),Z6807,(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3496,(R (R Z7749 u44 44) u108 108),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3773,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1048 u22 22),(R Z4899 u72 72),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2027,Z5809,Z2027,Z2027⟩,⟨Z2995,(R (R Z7011 u44 44) u108 108),Z2995,Z2995⟩⟩,⟨⟨(R Z374 u24 24),(R Z4042 u72 72),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1355,(R Z5051 u120 120),Z1355,Z1355⟩,⟨(R Z2318 u46 46),(R Z6203 u82 82),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R u127 Z3154 127),(R Z7258 u82 82),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z565,(R Z4413 u26 26),Z565,Z565⟩,⟨Z1533,(R Z5439 u87 87),Z1533,Z1533⟩,⟨(R u113 Z2536 113),(R (R Z6686 u44 44) u108 108),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3317,Z7604,Z3317,Z3317⟩⟩,⟨⟨(R u15 Z734 15),(R (R Z4748 u72 72) u120 120),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1891,(R Z5579 u26 26),Z1891,Z1891⟩,⟨Z2753,Z6839,Z2753,Z2753⟩,⟨Z3553,Z7801,Z3553,Z3553⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3618,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u15 Z765 15),(R (R Z4811 u72 72) u87 87),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1927,Z5624,Z1927,Z1927⟩,⟨(R u63 Z2811 63),(R (R Z6876 u44 44) u108 108),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u1 Z207 1),Z3860,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R Z1153 u24 24),(R (R Z4963 u87 87) u120 120),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u36 Z2048 36),(R Z5962 u82 82),(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨(R u63 Z3035 63),Z7097,(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4134 u26 26),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R (R Z1415 u20 20) u26 26),(R Z5109 u26 26),(R (R Z1415 u20 20) u26 26),(R (R Z1415 u20 20) u26 26)⟩,⟨(R u110 Z2388 110),Z6451,(R u110 Z2388 110),(R u110 Z2388 110)⟩,⟨Z3214,Z7346,Z3214,Z3214⟩⟩,⟨⟨(R u15 Z619 15),Z4506,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1659,(R Z5477 u87 87),Z1659,Z1659⟩,⟨(R u113 Z2575 113),Z6735,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3392,(R (R Z7668 u44 44) u108 108),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3670,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R (R Z885 u20 20) u22 22) u26 26),(R (R Z4835 u72 72) u120 120),(R (R (R Z885 u20 20) u22 22) u26 26),(R (R (R Z885 u20 20) u22 22) u26 26)⟩,⟨(R u110 Z1955 110),(R Z5677 u120 120),(R u110 Z1955 110),(R u110 Z1955 110)⟩,⟨(R Z2885 u24 24),Z6921,(R Z2885 u24 24),(R Z2885 u24 24)⟩⟩,⟨⟨Z256,Z3885,Z256,Z256⟩,⟨Z1277,Z4983,Z1277,Z1277⟩,⟨(R u106 Z2113 106),Z6050,(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨Z3082,(R (R Z7164 u44 44) u108 108),Z3082,Z3082⟩⟩,⟨⟨Z496,Z4186,Z496,Z496⟩,⟨Z1452,(R Z5142 u96 96),Z1452,Z1452⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z6551 u44 44) u108 108),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3247 63),(R (R Z7391 u44 44) u108 108),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4610 u120 120),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u36 Z1773 36),(R Z5517 u26 26),(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R u113 Z2635 113),(R Z6762 u82 82),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3456,(R (R Z7713 u44 44) u108 108),Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z88,Z3739,Z88,Z88⟩,⟨(R u88 (R u84 Z1002 84) 88),(R Z4871 u72 72),(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,⟨Z1978,(R (R Z5747 u96 96) u120 120),Z1978,Z1978⟩,⟨(R u113 Z2956 113),Z6985,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u15 Z305 15),(R Z3998 u72 72),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1333,(R Z5008 u96 96),Z1333,Z1333⟩,⟨Z2189,Z6095,Z2189,Z2189⟩,⟨(R Z3120 u108 108),(R Z7231 u82 82),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u15 Z530 15),(R Z4370 u26 26),(R u15 Z530 15),(R u15 Z530 15)⟩,⟨Z1497,Z5192,Z1497,Z1497⟩,⟨(R u49 Z2522 49),(R (R Z6636 u44 44) u108 108),(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨(R u63 Z3268 63),(R (R Z7482 u44 44) u108 108),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u110 Z707 110),(R Z4726 u120 120),(R u110 Z707 110),(R u110 Z707 110)⟩,⟨(R u36 Z1828 36),(R (R Z5541 u26 26) u96 96),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u49 Z2718 49),Z6811,(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3505,(R (R Z7760 u44 44) u108 108),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3813,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1069,(R Z4906 u87 87),Z1069,Z1069⟩,⟨(R u36 Z2031 36),(R Z5815 u120 120),(R u36 Z2031 36),(R u36 Z2031 36)⟩,⟨Z3002,Z7020,Z3002,Z3002⟩⟩,⟨⟨(R Z379 u24 24),(R Z4062 u87 87),(R Z379 u24 24),(R Z379 u24 24)⟩,⟨Z1364,(R Z5055 u120 120),Z1364,Z1364⟩,⟨(R u110 Z2329 110),(R (R (R Z6215 u44 44) u82 82) u108 108),(R u110 Z2329 110),(R u110 Z2329 110)⟩,⟨(R u127 Z3165 127),(R Z7272 u82 82),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z579,(R Z4419 u26 26),Z579,Z579⟩,⟨(R u86 Z1544 86),(R (R Z5443 u87 87) u96 96),(R u86 Z1544 86),(R u86 Z1544 86)⟩,⟨Z2541,Z6710,Z2541,Z2541⟩,⟨Z3322,(R (R Z7618 u44 44) u108 108),Z3322,Z3322⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4754 u26 26) u72 72),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1896,(R (R Z5584 u26 26) u120 120),Z1896,Z1896⟩,⟨Z2764,Z6846,Z2764,Z2764⟩,⟨Z3561,(R (R Z7810 u44 44) u108 108),Z3561,Z3561⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3637,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u79 Z785 79),(R (R (R Z4815 u26 26) u72 72) u96 96),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1934,(R Z5647 u120 120),Z1934,Z1934⟩,⟨(R u63 Z2826 63),Z6889,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u65 Z225 65),Z3866,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1248,(R Z4967 u26 26),Z1248,Z1248⟩,⟨(R (R Z2078 u72 72) u100 100),Z5994,(R (R Z2078 u72 72) u100 100),(R (R Z2078 u72 72) u100 100)⟩,⟨(R u127 Z3049 127),Z7128,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z459,(R Z4146 u96 96),Z459,Z459⟩,⟨(R u84 Z1422 84),(R Z5113 u26 26),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u110 (R u106 Z2392 106) 110),(R (R Z6475 u44 44) u108 108),(R u110 (R u106 Z2392 106) 110),(R u110 (R u106 Z2392 106) 110)⟩,⟨(R u110 Z3220 110),Z7360,(R u110 Z3220 110),(R u110 Z3220 110)⟩⟩,⟨⟨(R u15 Z630 15),(R Z4519 u96 96),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5487 u87 87),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2597 49),Z6741,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3397,(R (R Z7680 u44 44) u108 108),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3680,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z889 u22 22) u26 26),(R Z4840 u72 72),(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨(R u110 Z1959 110),(R Z5706 u120 120),(R u110 Z1959 110),(R u110 Z1959 110)⟩,⟨(R u49 Z2920 49),Z6930,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R Z268 u22 22),Z3903,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1285,(R Z4988 u120 120),Z1285,Z1285⟩,⟨Z2135,Z6063,Z2135,Z2135⟩,⟨(R Z3095 u44 44),(R Z7175 u82 82),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u106 Z500 106),(R Z4322 u87 87),(R u106 Z500 106),(R u106 Z500 106)⟩,⟨Z1465,(R Z5147 u96 96),Z1465,Z1465⟩,⟨(R (R Z2477 u44 44) u46 46),Z6574,(R (R Z2477 u44 44) u46 46),(R (R Z2477 u44 44) u46 46)⟩,⟨(R u127 Z3252 127),(R (R Z7439 u44 44) u108 108),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z677,Z4630,Z677,Z677⟩,⟨Z1808,(R (R Z5521 u26 26) u96 96),Z1808,Z1808⟩,⟨Z2652,Z6782,Z2652,Z2652⟩,⟨Z3464,(R (R Z7725 u44 44) u108 108),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3759,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u88 (R u84 Z1014 84) 88),(R Z4875 u72 72),(R u88 (R u84 Z1014 84) 88),(R u88 (R u84 Z1014 84) 88)⟩,⟨Z2006,(R (R Z5751 u96 96) u120 120),Z2006,Z2006⟩,⟨Z2976,Z6993,Z2976,Z2976⟩⟩,⟨⟨(R u15 Z317 15),(R Z4014 u72 72),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨(R Z1339 u82 82),Z5024,(R Z1339 u82 82),(R Z1339 u82 82)⟩,⟨Z2235,Z6139,Z2235,Z2235⟩,⟨Z3124,(R (R (R Z7243 u44 44) u82 82) u108 108),Z3124,Z3124⟩⟩,⟨⟨(R u79 Z544 79),(R Z4387 u26 26),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1504,(R (R Z5422 u26 26) u87 87),Z1504,Z1504⟩,⟨(R u113 Z2527 113),(R (R Z6655 u44 44) u108 108),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3272 63),(R (R Z7583 u44 44) u108 108),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u110 Z715 110),(R (R Z4737 u26 26) u72 72),(R u110 Z715 110),(R u110 Z715 110)⟩,⟨(R u36 Z1837 36),(R (R Z5556 u26 26) u120 120),(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R u113 Z2732 113),Z6816,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3521,Z7768,Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z146,Z3826,Z146,Z146⟩,⟨(R u88 (R u86 Z1106 86) 88),(R Z4910 u96 96),(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,⟨(R u36 Z2036 36),(R Z5863 u120 120),(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨Z3006,(R (R Z7030 u44 44) u108 108),Z3006,Z3006⟩⟩,⟨⟨(R u1 Z414 1),(R Z4079 u96 96),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1381,(R Z5090 u87 87),Z1381,Z1381⟩,⟨(R u110 Z2376 110),(R (R Z6275 u44 44) u108 108),(R u110 Z2376 110),(R u110 Z2376 110)⟩,⟨Z3182,(R (R (R Z7284 u44 44) u82 82) u108 108),Z3182,Z3182⟩⟩,⟨⟨Z593,Z4436,Z593,Z593⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5452 u87 87),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2545 49),Z6719,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3326,(R (R Z7626 u44 44) u108 108),Z3326,Z3326⟩⟩,⟨⟨(R u79 Z748 79),(R Z4764 u72 72),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1901,Z5589,Z1901,Z1901⟩,⟨(R Z2777 u22 22),Z6857,(R Z2777 u22 22),(R Z2777 u22 22)⟩,⟨Z3585,(R (R Z7824 u44 44) u108 108),Z3585,Z3585⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3596,(R (R Z7834 u44 44) u108 108),(R u1 Z6 1)⟩,⟨(R u79 Z757 79),(R (R Z4800 u72 72) u87 87),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1918,(R Z5604 u96 96),Z1918,Z1918⟩,⟨(R u86 Z2789 86),(R (R Z6864 u44 44) u108 108),(R u86 Z2789 86),(R u86 Z2789 86)⟩⟩,⟨⟨(R u84 Z175 84),Z3831,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨(R u88 (R u86 Z1118 86) 88),Z4920,(R u88 (R u86 Z1118 86) 88),(R u88 (R u86 Z1118 86) 88)⟩,⟨(R u36 Z2041 36),Z5879,(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨Z3013,(R Z7050 u82 82),Z3013,Z3013⟩⟩,⟨⟨(R u1 Z426 1),Z4102,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1392,(R (R Z5099 u87 87) u120 120),Z1392,Z1392⟩,⟨(R u110 (R u106 Z2381 106) 110),Z6338,(R u110 (R u106 Z2381 106) 110),(R u110 (R u106 Z2381 106) 110)⟩,⟨Z3199,(R Z7292 u82 82),Z3199,Z3199⟩⟩,⟨⟨Z612,(R Z4470 u96 96),Z612,Z612⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5460 u87 87) u96 96),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2550 49),Z6725,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3341,Z7645,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3654,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u49 (R u1 Z821 1) 49),(R (R (R Z4823 u26 26) u72 72) u120 120),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z1945 u46 46),(R Z5654 u96 96),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨Z2870,(R Z6905 u82 82),Z2870,Z2870⟩⟩,⟨⟨(R u65 Z237 65),Z3876,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1262,(R Z4975 u26 26),Z1262,Z1262⟩,⟨Z2096,Z6018,Z2096,Z2096⟩,⟨(R u127 Z3061 127),Z7135,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R (R Z483 u26 26) u42 42),Z4158,(R (R Z483 u26 26) u42 42),(R (R Z483 u26 26) u42 42)⟩,⟨Z1430,Z5125,Z1430,Z1430⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z6515 u44 44) u108 108),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3233 63),(R (R Z7372 u44 44) u108 108),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4538 u96 96),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1712,(R (R Z5506 u87 87) u120 120),Z1712,Z1712⟩,⟨(R u113 Z2621 113),(R Z6749 u82 82),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3433,Z7695,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3699,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z937,(R (R Z4853 u72 72) u96 96),Z937,Z937⟩,⟨(R u110 Z1964 110),(R (R Z5722 u96 96) u120 120),(R u110 Z1964 110),(R u110 Z1964 110)⟩,⟨(R u113 Z2940 113),Z6972,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u86 Z281 86),Z3955,(R u86 Z281 86),(R u86 Z281 86)⟩,⟨Z1318,(R Z4999 u120 120),Z1318,Z1318⟩,⟨(R u106 Z2171 106),Z6078,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z3106,(R Z7216 u82 82),Z3106,Z3106⟩⟩,⟨⟨Z512,(R Z4350 u87 87),Z512,Z512⟩,⟨Z1479,Z5163,Z1479,Z1479⟩,⟨Z2500,(R (R Z6610 u44 44) u108 108),Z2500,Z2500⟩,⟨(R u127 Z3260 127),Z7458,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z692,(R Z4682 u120 120),Z692,Z692⟩,⟨(R Z1814 u100 100),(R Z5531 u26 26),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u84 Z2688 84),(R (R Z6788 u44 44) u108 108),(R u84 Z2688 84),(R u84 Z2688 84)⟩,⟨Z3491,(R (R Z7743 u44 44) u108 108),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3764,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1038,(R Z4894 u72 72),Z1038,Z1038⟩,⟨Z2016,Z5803,Z2016,Z2016⟩,⟨(R (R Z2991 u26 26) u42 42),(R (R Z7004 u44 44) u108 108),(R (R Z2991 u26 26) u42 42),(R (R Z2991 u26 26) u42 42)⟩⟩,⟨⟨Z354,(R Z4034 u72 72),Z354,Z354⟩,⟨Z1349,(R Z5033 u120 120),Z1349,Z1349⟩,⟨Z2241,Z6166,Z2241,Z2241⟩,⟨(R u63 Z3140 63),(R Z7254 u82 82),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4404 u26 26),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R (R Z1525 u22 22) u26 26),(R (R Z5430 u26 26) u87 87),(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨(R u113 Z2532 113),(R (R Z6681 u44 44) u108 108),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3293 127),Z7594,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u15 Z728 15),(R Z4743 u72 72),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1873,(R (R Z5574 u26 26) u120 120),Z1873,Z1873⟩,⟨(R u113 Z2744 113),Z6826,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3540,(R (R Z7789 u44 44) u108 108),Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3615,(R (R Z7848 u44 44) u108 108),(R u1 Z16 1)⟩,⟨(R u15 Z762 15),(R (R Z4808 u72 72) u87 87),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1923,Z5621,Z1923,Z1923⟩,⟨(R u86 Z2799 86),Z6872,(R u86 Z2799 86),(R u86 Z2799 86)⟩⟩,⟨⟨(R u1 Z195 1),Z3848,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1142,(R (R Z4955 u87 87) u96 96),Z1142,Z1142⟩,⟨Z2045,Z5954,Z2045,Z2045⟩,⟨(R u63 Z3025 63),(R (R Z7063 u44 44) u108 108),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u65 Z441 65),Z4118,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1401,(R Z5103 u26 26),Z1401,Z1401⟩,⟨(R u110 (R u106 Z2385 106) 110),(R (R Z6430 u44 44) u108 108),(R u110 (R u106 Z2385 106) 110),(R u110 (R u106 Z2385 106) 110)⟩,⟨(R u110 Z3209 110),(R (R Z7338 u44 44) u108 108),(R u110 Z3209 110),(R u110 Z3209 110)⟩⟩,⟨⟨(R Z616 u108 108),Z4494,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨Z1629,(R Z5473 u87 87),Z1629,Z1629⟩,⟨(R u113 Z2570 113),Z6730,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3375,(R (R Z7655 u44 44) u108 108),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3665,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4829 u72 72),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u110 Z1952 110),(R Z5661 u96 96),(R u110 Z1952 110),(R u110 Z1952 110)⟩,⟨(R Z2882 u24 24),(R Z6914 u82 82),(R Z2882 u24 24),(R Z2882 u24 24)⟩⟩,⟨⟨Z247,Z3881,Z247,Z247⟩,⟨Z1268,Z4979,Z1268,Z1268⟩,⟨(R Z2108 u42 42),Z6031,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨Z3071,(R (R Z7147 u44 44) u108 108),Z3071,Z3071⟩⟩,⟨⟨Z488,(R Z4178 u120 120),Z488,Z488⟩,⟨(R u84 Z1440 84),(R Z5135 u120 120),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6538,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3239 63),Z7382,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z657 79),Z4590,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u106 Z1758 106),(R (R Z5510 u26 26) u96 96),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u113 Z2632 113),(R Z6757 u82 82),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3451,(R (R Z7707 u44 44) u108 108),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3719,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z952 84),(R (R Z4858 u72 72) u96 96),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1969,(R Z5731 u96 96),Z1969,Z1969⟩,⟨(R u113 Z2952 113),Z6980,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u86 Z293 86),(R Z3978 u72 72),(R u86 Z293 86),(R u86 Z293 86)⟩,⟨Z1326,(R Z5004 u96 96),Z1326,Z1326⟩,⟨(R u110 (R u106 Z2181 106) 110),(R (R Z6083 u44 44) u108 108),(R u110 (R u106 Z2181 106) 110),(R u110 (R u106 Z2181 106) 110)⟩,⟨Z3115,(R Z7227 u82 82),Z3115,Z3115⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z4359 u87 87) u120 120),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1494,Z5189,Z1494,Z1494⟩,⟨(R u49 Z2515 49),Z6631,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3265 63),(R (R Z7474 u44 44) u108 108),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z702,(R Z4710 u120 120),Z702,Z702⟩,⟨(R u36 Z1822 36),(R (R Z5538 u26 26) u96 96),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u49 Z2706 49),Z6808,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3498,Z7751,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3774,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u86 Z1057 86),(R (R Z4901 u72 72) u120 120),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2028,Z5810,Z2028,Z2028⟩,⟨(R u106 Z2997 106),Z7014,(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R Z376 u24 24),(R Z4046 u72 72),(R Z376 u24 24),(R Z376 u24 24)⟩,⟨Z1356,Z5052,Z1356,Z1356⟩,⟨(R Z2319 u46 46),(R Z6206 u82 82),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R u127 Z3162 127),(R (R (R Z7260 u44 44) u82 82) u108 108),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z567,(R Z4415 u26 26),Z567,Z567⟩,⟨(R u86 Z1534 86),(R (R Z5440 u87 87) u120 120),(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u113 Z2537 113),(R (R Z6687 u44 44) u108 108),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3318,(R (R Z7607 u44 44) u108 108),Z3318,Z3318⟩⟩,⟨⟨(R u15 Z735 15),(R Z4749 u72 72),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1892,(R (R Z5581 u26 26) u120 120),Z1892,Z1892⟩,⟨Z2755,Z6840,Z2755,Z2755⟩,⟨Z3555,Z7802,Z3555,Z3555⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3619,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u15 Z766 15),(R (R Z4812 u72 72) u87 87),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1928,Z5630,Z1928,Z1928⟩,⟨(R u63 Z2814 63),(R (R Z6877 u44 44) u108 108),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u1 Z211 1),Z3861,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R Z1154 u24 24),(R Z4964 u87 87),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u36 Z2049 36),Z5970,(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨(R u63 Z3036 63),(R (R Z7102 u44 44) u108 108),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4135 u26 26),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R (R Z1416 u20 20) u26 26),(R Z5110 u26 26),(R (R Z1416 u20 20) u26 26),(R (R Z1416 u20 20) u26 26)⟩,⟨(R u110 Z2389 110),Z6470,(R u110 Z2389 110),(R u110 Z2389 110)⟩,⟨(R u110 Z3215 110),Z7351,(R u110 Z3215 110),(R u110 Z3215 110)⟩⟩,⟨⟨(R u15 Z620 15),Z4510,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5478 u87 87) u120 120),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2593 u82 82),Z6738,(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨Z3393,Z7671,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3671,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R (R Z886 u20 20) u22 22) u26 26),(R Z4836 u72 72),(R (R (R Z886 u20 20) u22 22) u26 26),(R (R (R Z886 u20 20) u22 22) u26 26)⟩,⟨Z1956,Z5678,Z1956,Z1956⟩,⟨Z2912,Z6922,Z2912,Z2912⟩⟩,⟨⟨Z258,Z3886,Z258,Z258⟩,⟨Z1280,Z4985,Z1280,Z1280⟩,⟨(R u106 Z2116 106),Z6054,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨Z3086,(R (R Z7165 u44 44) u108 108),Z3086,Z3086⟩⟩,⟨⟨Z497,Z4187,Z497,Z497⟩,⟨Z1455,(R Z5144 u96 96),Z1455,Z1455⟩,⟨Z2454,Z6558,Z2454,Z2454⟩,⟨(R u127 Z3248 127),Z7423,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z669,Z4614,Z669,Z669⟩,⟨(R u36 Z1774 36),(R (R Z5518 u26 26) u120 120),(R u36 Z1774 36),(R u36 Z1774 36)⟩,⟨(R u113 Z2636 113),Z6769,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3458,Z7716,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3741,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u88 (R u84 Z1003 84) 88),(R Z4872 u72 72),(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨Z2001,(R Z5748 u96 96),Z2001,Z2001⟩,⟨(R u113 Z2958 113),(R (R Z6987 u44 44) u108 108),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4002 u72 72),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R Z1335 u82 82),(R (R Z5009 u96 96) u120 120),(R Z1335 u82 82),(R Z1335 u82 82)⟩,⟨(R Z2214 u44 44),Z6098,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R Z3121 u108 108),(R (R (R Z7233 u44 44) u82 82) u108 108),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4374 u26 26),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1499,(R (R Z5418 u26 26) u87 87),Z1499,Z1499⟩,⟨(R u49 Z2524 49),Z6642,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3269 63),Z7567,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z708,Z4730,Z708,Z708⟩,⟨(R u36 Z1830 36),(R Z5551 u26 26),(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R u49 Z2719 49),Z6812,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3506,(R (R Z7761 u44 44) u108 108),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3814,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1075 u87 87),(R Z4907 u26 26),(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨Z2033,Z5816,Z2033,Z2033⟩,⟨(R u106 Z3003 106),(R (R Z7022 u44 44) u108 108),(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨Z406,Z4074,Z406,Z406⟩,⟨Z1366,Z5056,Z1366,Z1366⟩,⟨(R u110 Z2330 110),(R Z6222 u82 82),(R u110 Z2330 110),(R u110 Z2330 110)⟩,⟨(R u127 Z3166 127),(R (R (R Z7273 u44 44) u82 82) u108 108),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R Z587 u44 44),Z4422,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R u86 Z1546 86),(R Z5445 u87 87),(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u49 Z2542 49),Z6713,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3323,Z7621,Z3323,Z3323⟩⟩,⟨⟨(R u79 Z744 79),(R Z4756 u72 72),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1897,(R (R Z5585 u26 26) u120 120),Z1897,Z1897⟩,⟨Z2767,Z6848,Z2767,Z2767⟩,⟨Z3575,(R (R Z7811 u44 44) u108 108),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3639,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u79 Z788 79),(R (R Z4817 u26 26) u72 72),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1936,Z5648,Z1936,Z1936⟩,⟨(R u127 Z2846 127),Z6891,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u65 Z226 65),Z3868,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1257 u26 26),(R (R Z4968 u26 26) u96 96),(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨(R (R (R Z2079 u72 72) u100 100) u120 120),Z6002,(R (R (R Z2079 u72 72) u100 100) u120 120),(R (R (R Z2079 u72 72) u100 100) u120 120)⟩,⟨(R u127 Z3050 127),Z7129,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z460,(R Z4147 u96 96),Z460,Z460⟩,⟨Z1423,(R Z5114 u26 26),Z1423,Z1423⟩,⟨(R u110 (R u106 Z2393 106) 110),(R (R Z6476 u44 44) u108 108),(R u110 (R u106 Z2393 106) 110),(R u110 (R u106 Z2393 106) 110)⟩,⟨Z3221,Z7363,Z3221,Z3221⟩⟩,⟨⟨(R u15 Z631 15),(R Z4520 u96 96),(R u15 Z631 15),(R u15 Z631 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5502 u87 87),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2598 49),Z6742,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3399,(R (R Z7681 u44 44) u108 108),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3684,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z917,(R Z4847 u72 72),Z917,Z917⟩,⟨Z1960,Z5707,Z1960,Z1960⟩,⟨(R u49 Z2921 49),(R (R Z6941 u44 44) u108 108),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R Z270 u22 22),(R Z3915 u87 87),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1286,Z4989,Z1286,Z1286⟩,⟨(R u110 (R u106 Z2167 106) 110),Z6066,(R u110 (R u106 Z2167 106) 110),(R u110 (R u106 Z2167 106) 110)⟩,⟨(R Z3096 u44 44),(R Z7177 u82 82),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u106 Z501 106),(R (R Z4325 u87 87) u96 96),(R u106 Z501 106),(R u106 Z501 106)⟩,⟨Z1467,Z5159,Z1467,Z1467⟩,⟨(R Z2478 u46 46),(R (R Z6582 u44 44) u108 108),(R Z2478 u46 46),(R Z2478 u46 46)⟩,⟨(R u127 Z3253 127),Z7444,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z682,Z4634,Z682,Z682⟩,⟨Z1809,(R Z5523 u26 26),Z1809,Z1809⟩,⟨Z2658,Z6783,Z2658,Z2658⟩,⟨Z3465,(R (R Z7726 u44 44) u108 108),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3760,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u88 (R u84 Z1015 84) 88),(R Z4879 u72 72),(R u88 (R u84 Z1015 84) 88),(R u88 (R u84 Z1015 84) 88)⟩,⟨Z2007,(R Z5752 u96 96),Z2007,Z2007⟩,⟨(R Z2987 u26 26),Z6994,(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4016 u72 72),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R Z1340 u82 82),Z5025,(R Z1340 u82 82),(R Z1340 u82 82)⟩,⟨(R Z2236 u108 108),Z6143,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u63 Z3125 63),(R Z7245 u82 82),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u79 Z545 79),(R Z4390 u26 26),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1510,(R (R Z5426 u26 26) u87 87),Z1510,Z1510⟩,⟨(R u113 Z2528 113),Z6662,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3273 63),Z7585,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u110 Z716 110),(R Z4738 u72 72),(R u110 Z716 110),(R u110 Z716 110)⟩,⟨(R (R u36 Z1839 36) u44 44),(R Z5557 u26 26),(R (R u36 Z1839 36) u44 44),(R (R u36 Z1839 36) u44 44)⟩,⟨(R u113 Z2733 113),Z6819,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3522,(R (R Z7771 u44 44) u108 108),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u36 Z148 36),Z3827,(R u36 Z148 36),(R u36 Z148 36)⟩,⟨(R u86 Z1111 86),Z4912,(R u86 Z1111 86),(R u86 Z1111 86)⟩,⟨(R u36 Z2037 36),Z5865,(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨(R u106 Z3007 106),Z7034,(R u106 Z3007 106),(R u106 Z3007 106)⟩⟩,⟨⟨(R u1 Z415 1),Z4085,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1382,(R (R Z5091 u87 87) u96 96),Z1382,Z1382⟩,⟨(R u110 Z2377 110),Z6310,(R u110 Z2377 110),(R u110 Z2377 110)⟩,⟨Z3186,(R (R (R Z7285 u44 44) u82 82) u108 108),Z3186,Z3186⟩⟩,⟨⟨Z594,Z4438,Z594,Z594⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5453 u87 87),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2546 49),Z6721,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3327,Z7630,Z3327,Z3327⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z4765 u72 72) u120 120),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1906,Z5596,Z1906,Z1906⟩,⟨(R Z2778 u22 22),(R (R Z6858 u44 44) u108 108),(R Z2778 u22 22),(R Z2778 u22 22)⟩,⟨Z3589,(R (R Z7825 u44 44) u108 108),Z3589,Z3589⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3602,(R (R Z7836 u44 44) u108 108),(R u1 Z8 1)⟩,⟨(R u15 Z759 15),(R (R Z4801 u72 72) u87 87),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1919,(R (R Z5605 u96 96) u120 120),Z1919,Z1919⟩,⟨Z2796,Z6867,Z2796,Z2796⟩⟩,⟨⟨(R u84 Z181 84),Z3832,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u86 Z1122 86),(R (R Z4952 u26 26) u87 87),(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨(R u36 Z2042 36),(R (R Z5935 u44 44) u108 108),(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨Z3018,(R Z7051 u82 82),Z3018,Z3018⟩⟩,⟨⟨(R u65 Z434 65),Z4106,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1393,(R Z5100 u87 87),Z1393,Z1393⟩,⟨(R u110 Z2382 110),Z6346,(R u110 Z2382 110),(R u110 Z2382 110)⟩,⟨(R Z3200 u46 46),Z7321,(R Z3200 u46 46),(R Z3200 u46 46)⟩⟩,⟨⟨(R Z613 u108 108),Z4478,(R Z613 u108 108),(R Z613 u108 108)⟩,⟨Z1618,(R (R (R Z5461 u87 87) u96 96) u120 120),Z1618,Z1618⟩,⟨(R u49 Z2551 49),(R (R Z6726 u44 44) u108 108),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3345,(R (R Z7647 u44 44) u108 108),Z3345,Z3345⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3656,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R Z4824 u26 26) u72 72),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1946 u46 46),(R Z5658 u96 96),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨Z2871,(R Z6907 u82 82),Z2871,Z2871⟩⟩,⟨⟨(R u65 Z238 65),Z3878,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1264,(R (R Z4976 u26 26) u120 120),Z1264,Z1264⟩,⟨(R Z2104 u42 42),Z6022,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u127 Z3062 127),(R (R Z7140 u44 44) u108 108),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R (R Z484 u26 26) u42 42),Z4166,(R (R Z484 u26 26) u42 42),(R (R Z484 u26 26) u42 42)⟩,⟨(R u84 Z1434 84),Z5126,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6522,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3234 63),Z7376,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4542 u96 96) u120 120),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z1737 u42 42),(R (R Z5507 u87 87) u120 120),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u113 Z2622 113),(R Z6753 u82 82),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3434,Z7696,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3701,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z940 u20 20),(R (R Z4855 u72 72) u96 96),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u110 Z1965 110),(R Z5723 u96 96),(R u110 Z1965 110),(R u110 Z1965 110)⟩,⟨(R u113 Z2943 113),Z6973,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u86 Z283 86),(R Z3963 u120 120),(R u86 Z283 86),(R u86 Z283 86)⟩,⟨Z1320,Z5000,Z1320,Z1320⟩,⟨(R u106 Z2172 106),Z6079,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨Z3108,(R Z7218 u82 82),Z3108,Z3108⟩⟩,⟨⟨(R u15 Z513 15),(R Z4354 u87 87),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1480,Z5164,Z1480,Z1480⟩,⟨(R Z2505 u108 108),(R (R Z6611 u44 44) u108 108),(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨(R u127 Z3261 127),Z7461,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R Z693 u46 46),(R Z4698 u120 120),(R Z693 u46 46),(R Z693 u46 46)⟩,⟨(R Z1815 u100 100),(R (R Z5533 u26 26) u96 96),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R (R Z2694 u100 100) u120 120),Z6790,(R (R Z2694 u100 100) u120 120),(R (R Z2694 u100 100) u120 120)⟩,⟨Z3493,Z7745,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3765,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1044 u22 22),(R (R Z4895 u72 72) u120 120),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z2024,Z5807,Z2024,Z2024⟩,⟨Z2992,Z7006,Z2992,Z2992⟩⟩,⟨⟨Z364,(R (R Z4038 u72 72) u120 120),Z364,Z364⟩,⟨Z1350,Z5034,Z1350,Z1350⟩,⟨Z2295,(R Z6194 u82 82),Z2295,Z2295⟩,⟨(R u127 Z3151 127),(R Z7255 u82 82),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4406 u26 26),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u86 Z1531 86),(R (R Z5432 u87 87) u96 96),(R u86 Z1531 86),(R u86 Z1531 86)⟩,⟨(R u113 Z2533 113),(R (R Z6682 u44 44) u108 108),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3296 127),(R (R Z7600 u44 44) u108 108),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u15 Z731 15),(R Z4746 u72 72),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1879,(R Z5576 u26 26),Z1879,Z1879⟩,⟨(R u113 Z2745 113),Z6833,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3542,(R (R Z7790 u44 44) u108 108),Z3542,Z3542⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3616,Z7852,(R u1 Z18 1)⟩,⟨(R u15 Z763 15),(R (R Z4809 u72 72) u87 87),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1924,(R Z5622 u120 120),Z1924,Z1924⟩,⟨(R Z2800 u120 120),Z6873,(R Z2800 u120 120),(R Z2800 u120 120)⟩⟩,⟨⟨(R u1 Z200 1),Z3849,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1145,(R Z4957 u87 87),Z1145,Z1145⟩,⟨Z2046,Z5957,Z2046,Z2046⟩,⟨(R u63 Z3030 63),Z7072,(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4130 u87 87),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1404,(R (R Z5104 u26 26) u96 96),Z1404,Z1404⟩,⟨(R u110 (R u106 Z2386 106) 110),(R (R Z6431 u44 44) u108 108),(R u110 (R u106 Z2386 106) 110),(R u110 (R u106 Z2386 106) 110)⟩,⟨(R u110 Z3211 110),Z7343,(R u110 Z3211 110),(R u110 Z3211 110)⟩⟩,⟨⟨(R Z617 u108 108),Z4498,(R Z617 u108 108),(R Z617 u108 108)⟩,⟨(R Z1630 u24 24),(R Z5475 u87 87),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2572 113),(R Z6731 u82 82),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3378,Z7657,Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z35,Z3666,Z35,Z35⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4830 u72 72),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1953,(R Z5662 u96 96),Z1953,Z1953⟩,⟨(R Z2883 u24 24),(R Z6915 u82 82),(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨Z249,Z3882,Z249,Z249⟩,⟨Z1273,(R Z4980 u96 96),Z1273,Z1273⟩,⟨(R u106 Z2110 106),(R Z6035 u82 82),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨Z3073,(R (R Z7153 u44 44) u108 108),Z3073,Z3073⟩⟩,⟨⟨(R u106 Z489 106),(R Z4179 u120 120),(R u106 Z489 106),(R u106 Z489 106)⟩,⟨(R Z1443 u96 96),Z5136,(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6546,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3241 63),(R (R Z7389 u44 44) u108 108),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z658 79),Z4598,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z1761 u100 100),(R Z5512 u26 26),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u113 Z2633 113),(R (R (R Z6759 u44 44) u82 82) u108 108),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3452,Z7710,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3733,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z969 u87 87),(R Z4868 u72 72),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z1973,(R (R Z5744 u96 96) u120 120),Z1973,Z1973⟩,⟨(R u113 Z2953 113),Z6982,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R Z295 u72 72),(R (R Z3990 u72 72) u87 87),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1327,(R Z5006 u96 96),Z1327,Z1327⟩,⟨(R u106 Z2182 106),Z6090,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R Z3118 u108 108),(R Z7228 u82 82),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u15 Z524 15),(R Z4362 u87 87),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1495,(R Z5190 u120 120),Z1495,Z1495⟩,⟨(R u49 Z2516 49),(R (R Z6634 u44 44) u108 108),(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨(R u63 Z3266 63),(R (R Z7480 u44 44) u108 108),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u110 Z704 110),Z4714,(R u110 Z704 110),(R u110 Z704 110)⟩,⟨(R u36 Z1824 36),(R (R (R Z5539 u26 26) u96 96) u120 120),(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R u49 Z2707 49),Z6809,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3500,Z7752,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3794,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u86 Z1058 86),(R (R Z4902 u72 72) u120 120),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2029,(R Z5811 u120 120),Z2029,Z2029⟩,⟨Z2998,(R (R Z7017 u44 44) u108 108),Z2998,Z2998⟩⟩,⟨⟨(R Z377 u24 24),(R Z4047 u72 72),(R Z377 u24 24),(R Z377 u24 24)⟩,⟨Z1357,Z5053,Z1357,Z1357⟩,⟨(R u110 Z2326 110),(R Z6207 u82 82),(R u110 Z2326 110),(R u110 Z2326 110)⟩,⟨(R u127 Z3163 127),(R Z7262 u82 82),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z568,(R Z4417 u26 26),Z568,Z568⟩,⟨(R u86 Z1535 86),(R Z5441 u87 87),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u113 Z2538 113),Z6702,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3320,Z7611,Z3320,Z3320⟩⟩,⟨⟨(R u15 Z741 15),(R Z4750 u72 72),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1893,(R Z5582 u26 26),Z1893,Z1893⟩,⟨Z2756,Z6841,Z2756,Z2756⟩,⟨Z3557,(R (R Z7803 u44 44) u108 108),Z3557,Z3557⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3620,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u15 Z767 15),(R (R Z4813 u26 26) u72 72),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1930,(R Z5640 u120 120),Z1930,Z1930⟩,⟨(R u63 Z2815 63),Z6882,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u1 Z213 1),Z3863,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1235,(R Z4965 u87 87),Z1235,Z1235⟩,⟨Z2050,Z5978,Z2050,Z2050⟩,⟨(R u63 Z3037 63),(R (R Z7113 u44 44) u108 108),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u65 Z452 65),Z4138,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R (R Z1418 u20 20) u26 26),(R Z5111 u26 26),(R (R Z1418 u20 20) u26 26),(R (R Z1418 u20 20) u26 26)⟩,⟨(R u110 Z2390 110),(R (R Z6473 u44 44) u108 108),(R u110 Z2390 110),(R u110 Z2390 110)⟩,⟨(R u110 Z3217 110),Z7355,(R u110 Z3217 110),(R u110 Z3217 110)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4517 u96 96),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5479 u87 87),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2594,Z6739,Z2594,Z2594⟩,⟨Z3394,(R (R Z7673 u44 44) u108 108),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3672,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z887 u20 20) u22 22),(R Z4837 u72 72),(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨Z1957,Z5679,Z1957,Z1957⟩,⟨(R u49 Z2914 49),Z6925,(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨Z260,Z3889,Z260,Z260⟩,⟨Z1282,Z4986,Z1282,Z1282⟩,⟨(R u106 Z2119 106),Z6058,(R u106 Z2119 106),(R u106 Z2119 106)⟩,⟨(R Z3092 u44 44),(R (R Z7166 u44 44) u108 108),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u106 Z498 106),(R (R Z4314 u26 26) u87 87),(R u106 Z498 106),(R u106 Z498 106)⟩,⟨Z1456,(R (R Z5145 u96 96) u120 120),Z1456,Z1456⟩,⟨(R (R Z2475 u44 44) u46 46),Z6562,(R (R Z2475 u44 44) u46 46),(R (R Z2475 u44 44) u46 46)⟩,⟨(R u127 Z3249 127),(R (R Z7429 u44 44) u108 108),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z671,Z4615,Z671,Z671⟩,⟨Z1785,(R Z5519 u26 26),Z1785,Z1785⟩,⟨Z2645,(R (R Z6774 u44 44) u108 108),Z2645,Z2645⟩,⟨Z3460,Z7717,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3756,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u84 Z1006 84),(R (R Z4873 u72 72) u120 120),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z2002,(R Z5749 u96 96),Z2002,Z2002⟩,⟨Z2961,Z6990,Z2961,Z2961⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z4006 u72 72) u96 96),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R Z1336 u82 82),(R Z5010 u96 96),(R Z1336 u82 82),(R Z1336 u82 82)⟩,⟨Z2229,(R Z6103 u82 82),Z2229,Z2229⟩,⟨(R Z3122 u108 108),(R Z7236 u82 82),(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R u79 Z539 79),(R (R Z4378 u26 26) u96 96),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1500,(R (R Z5419 u26 26) u87 87),Z1500,Z1500⟩,⟨(R u113 Z2525 113),Z6647,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3270 63),(R (R Z7573 u44 44) u108 108),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u110 Z710 110),(R Z4733 u72 72),(R u110 Z710 110),(R u110 Z710 110)⟩,⟨(R u36 Z1831 36),(R Z5554 u26 26),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u113 Z2727 113),(R (R Z6813 u44 44) u108 108),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3517,(R (R Z7762 u44 44) u108 108),Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z139,Z3817,Z139,Z139⟩,⟨(R u88 (R u86 Z1104 86) 88),Z4908,(R u88 (R u86 Z1104 86) 88),(R u88 (R u86 Z1104 86) 88)⟩,⟨Z2034,(R Z5832 u120 120),Z2034,Z2034⟩,⟨Z3004,(R (R Z7028 u44 44) u108 108),Z3004,Z3004⟩⟩,⟨⟨(R u1 Z408 1),(R Z4077 u96 96),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1370,(R (R Z5088 u26 26) u87 87),Z1370,Z1370⟩,⟨Z2347,Z6251,Z2347,Z2347⟩,⟨Z3175,(R Z7277 u82 82),Z3175,Z3175⟩⟩,⟨⟨(R Z588 u44 44),(R Z4426 u96 96),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R Z1549 u96 96),(R Z5450 u87 87),(R Z1549 u96 96),(R Z1549 u96 96)⟩,⟨(R u49 Z2543 49),(R Z6714 u82 82),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3324,(R (R Z7624 u44 44) u108 108),Z3324,Z3324⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z4757 u72 72) u96 96),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1899,(R Z5586 u26 26),Z1899,Z1899⟩,⟨(R Z2775 u22 22),(R (R Z6851 u44 44) u108 108),(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3581,Z7816,Z3581,Z3581⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3641,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u79 Z791 79),(R (R Z4818 u26 26) u72 72),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1937,(R Z5650 u120 120),Z1937,Z1937⟩,⟨(R u127 Z2849 127),Z6894,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u65 Z227 65),Z3873,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1259 u26 26),(R Z4970 u26 26),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R (R (R Z2081 u72 72) u100 100) u120 120),(R (R Z6009 u44 44) u108 108),(R (R (R Z2081 u72 72) u100 100) u120 120),(R (R (R Z2081 u72 72) u100 100) u120 120)⟩,⟨(R u127 Z3051 127),Z7130,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z470,Z4153,Z470,Z470⟩,⟨Z1424,(R Z5116 u96 96),Z1424,Z1424⟩,⟨(R u110 Z2394 110),Z6482,(R u110 Z2394 110),(R u110 Z2394 110)⟩,⟨(R u110 Z3222 110),(R (R Z7365 u44 44) u108 108),(R u110 Z3222 110),(R u110 Z3222 110)⟩⟩,⟨⟨(R u15 Z632 15),(R Z4522 u96 96),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5503 u87 87) u120 120),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2608 49),(R (R Z6743 u44 44) u108 108),(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3417,Z7689,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3686,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z934,(R Z4848 u72 72),Z934,Z934⟩,⟨(R u110 Z1961 110),(R Z5719 u96 96),(R u110 Z1961 110),(R u110 Z1961 110)⟩,⟨(R u49 Z2927 49),Z6959,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R Z271 u22 22),(R Z3931 u96 96),(R Z271 u22 22),(R Z271 u22 22)⟩,⟨Z1287,Z4990,Z1287,Z1287⟩,⟨(R u110 (R u106 Z2168 106) 110),Z6070,(R u110 (R u106 Z2168 106) 110),(R u110 (R u106 Z2168 106) 110)⟩,⟨(R Z3097 u44 44),(R (R (R Z7183 u44 44) u82 82) u108 108),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u106 Z504 106),(R (R Z4326 u87 87) u96 96),(R u106 Z504 106),(R u106 Z504 106)⟩,⟨Z1470,Z5160,Z1470,Z1470⟩,⟨(R Z2479 u44 44),(R (R Z6583 u44 44) u108 108),(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨(R u127 Z3254 127),(R (R Z7448 u44 44) u108 108),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z683,(R Z4638 u120 120),Z683,Z683⟩,⟨Z1810,(R Z5528 u26 26),Z1810,Z1810⟩,⟨(R u36 Z2664 36),Z6784,(R u36 Z2664 36),(R u36 Z2664 36)⟩,⟨Z3467,Z7732,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3761,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u84 (R Z1020 u82 82) 84),(R (R Z4880 u72 72) u120 120),(R u84 (R Z1020 u82 82) 84),(R u84 (R Z1020 u82 82) 84)⟩,⟨Z2009,Z5790,Z2009,Z2009⟩,⟨(R (R Z2988 u26 26) u42 42),(R (R Z6996 u44 44) u108 108),(R (R Z2988 u26 26) u42 42),(R (R Z2988 u26 26) u42 42)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4018 u72 72),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1341,(R Z5026 u120 120),Z1341,Z1341⟩,⟨(R Z2237 u108 108),(R (R Z6150 u44 44) u108 108),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u63 Z3127 63),(R Z7248 u82 82),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4398 u26 26),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1516,(R (R Z5427 u26 26) u87 87),Z1516,Z1516⟩,⟨(R u113 Z2529 113),Z6670,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3274 63),Z7586,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u110 Z717 110),(R Z4739 u72 72),(R u110 Z717 110),(R u110 Z717 110)⟩,⟨(R (R u36 Z1843 36) u44 44),(R Z5558 u26 26),(R (R u36 Z1843 36) u44 44),(R (R u36 Z1843 36) u44 44)⟩,⟨(R u113 Z2738 113),Z6820,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3524,(R (R Z7777 u44 44) u108 108),Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z152,Z3828,Z152,Z152⟩,⟨(R u86 Z1112 86),Z4917,(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨Z2038,Z5868,Z2038,Z2038⟩,⟨Z3009,(R Z7043 u82 82),Z3009,Z3009⟩⟩,⟨⟨(R u1 Z420 1),Z4086,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1388,(R Z5093 u87 87),Z1388,Z1388⟩,⟨(R u110 Z2378 110),Z6326,(R u110 Z2378 110),(R u110 Z2378 110)⟩,⟨Z3188,(R (R (R Z7286 u44 44) u82 82) u108 108),Z3188,Z3188⟩⟩,⟨⟨Z602,Z4450,Z602,Z602⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5455 u87 87) u96 96),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2547 49),Z6722,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3328,Z7633,Z3328,Z3328⟩⟩,⟨⟨(R u79 Z751 79),(R Z4766 u72 72),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1911,(R Z5599 u96 96),Z1911,Z1911⟩,⟨(R Z2779 u22 22),Z6860,(R Z2779 u22 22),(R Z2779 u22 22)⟩,⟨Z3591,(R (R Z7826 u44 44) u108 108),Z3591,Z3591⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32648 ok32648)
