import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1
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
private def s31896 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375457) (lf 76969035333644) (lf 57349)) (node (lf 6510092321) (lf 9298140877041540218896) (lf 6510092321) (lf 6510092321)) (node (lf 133604958691475) (lf 1117024657037197356) (lf 133604958691475) (lf 133604958691475)) (node (lf 140753663541480) (lf 122610311200788) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 9731907719) (lf 864780748316999696) (lf 7785021460) (lf 9731907719)) (node (lf 1433647) (lf 8855392002071987912728) (lf 1433647) (lf 1433647)) (node (lf 138003407855819) (lf 8855446063959214129210) (lf 138003407855819) (lf 138003407855819)) (node (lf 68727732084845) (lf 1004410480452206634) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 82208726765350394861289480) (lf 138549404860460) (lf 990883183661023270) (lf 82208726765350394861289480)) (node (lf 12550758555) (lf 8265069172313467502620) (lf 12550758555) (lf 12550758555)) (node (lf 1925351) (lf 8265105228598277226574) (lf 1925351) (lf 1925351)) (node (lf 3318163) (lf 107759924928580) (lf 3318163) (lf 3318163))) (node (node (lf 10537361547) (lf 756690508969115664) (lf 115456506216496) (lf 10537361547)) (node (lf 1908935) (lf 1080980470076670036) (lf 1908935) (lf 1908935)) (node (lf 7181262891) (lf 990866691188293640) (lf 7181262891) (lf 7181262891)) (node (lf 3424567) (lf 8117197971152999383048) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1597575) (lf 3309929) (lf 8707628891700623392780) (lf 1597575)) (node (lf 1315106069726666786) (lf 783718704340123672) (lf 1315106069726666786) (lf 1315106069726666786)) (node (lf 51132995510293) (lf 131953073193006) (lf 51132995510293) (lf 51132995510293)) (node (lf 68727597867093) (lf 14965686308) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 5033517067) (lf 927848735823216664) (lf 1044956066809085972) (lf 5033517067)) (node (lf 8781505959233624260750) (lf 1008898685977493532) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 68725987057693) (lf 8855392024062220468288) (lf 68725987057693) (lf 68725987057693)) (node (lf 1056863) (lf 12818448432) (lf 1056863) (lf 1056863))) (node (node (lf 14161207443) (lf 12483584058) (lf 1062942977795948586) (lf 14161207443)) (node (lf 516155) (lf 864786797241565230) (lf 516155) (lf 516155)) (node (lf 7315693637) (lf 9298140915524447191126) (lf 7315693637) (lf 7315693637)) (node (lf 3293461) (lf 1062958370959122502) (lf 3293461) (lf 3293461))) (node (node (lf 10477894764999764770828) (lf 783705503087034384) (lf 909834884653596740) (lf 10477894764999764770828)) (node (lf 99740291233317385788735498) (lf 954858784151683116) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 13429788191944845590572) (lf 122604942032908) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3547567) (lf 891787497707962376) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4630683653) (lf 3342709) (lf 882782500563746828) (lf 4630683653)) (node (lf 8486285992611741450374) (lf 1134990677302935576) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 16577650899) (lf 7822284278442500816950) (lf 16577650899) (lf 16577650899)) (node (lf 16577650871) (lf 127556167467044) (lf 16577650871) (lf 16577650871))) (node (node (lf 86321394720907) (lf 11274649635) (lf 111055640854564) (lf 86321394720907)) (node (lf 1499191) (lf 1134992876326191132) (lf 1499191) (lf 1499191)) (node (lf 1135028616763703452) (lf 119860592590926) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 2023615) (lf 122608834625586) (lf 2023615) (lf 2023615))) (node (node (lf 5838675991) (lf 14362894422) (lf 120952453480496) (lf 5838675991)) (node (lf 565315) (lf 1135007172930797622) (lf 565315) (lf 565315)) (node (lf 16577798375) (lf 860264503768612872) (lf 16577798375) (lf 16577798375)) (node (lf 3522847) (lf 127556167467088) (lf 3522847) (lf 3522847))) (node (node (lf 221207) (lf 8264961079325340647440) (lf 945864781184254022) (lf 221207)) (node (lf 100949364644900102929465358) (lf 1116994970222805036) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7449731119) (lf 1044912086343999500) (lf 7449731119) (lf 7449731119)) (node (lf 3260747) (lf 765686711228645384) (lf 3260747) (lf 3260747)))) (node (node (node (lf 11208302727) (lf 3359103) (lf 7784923156) (lf 11208302727)) (node (lf 1053944578863022218) (lf 7600923333064909127704) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 2039961) (lf 9298122883533751631926) (lf 2039961) (lf 2039961)) (node (lf 8389615731) (lf 891817740720455718) (lf 8389615731) (lf 8389615731))) (node (node (lf 9731956871) (lf 107214061027372) (lf 1062960569982205988) (lf 9731956871)) (node (lf 12282306713) (lf 105563585773596) (lf 12282306713) (lf 12282306713)) (node (lf 17248821469) (lf 123159932829786) (lf 17248821469) (lf 17248821469)) (node (lf 17249050865) (lf 909834889686761540) (lf 17249050865) (lf 17249050865))) (node (node (lf 1261025489527685128) (lf 1008922875703066708) (lf 1062958370958917680) (lf 1261025489527685128)) (node (lf 15369543813) (lf 1116998271979421760) (lf 15369543813) (lf 15369543813)) (node (lf 15638257833) (lf 882810539452432392) (lf 15638257833) (lf 15638257833)) (node (lf 3457325) (lf 120959097798748) (lf 3457325) (lf 3457325))) (node (node (lf 1826971) (lf 123154966773776) (lf 1062964968565866578) (lf 1826971)) (node (lf 1513271053890756624) (lf 16643981356) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 62129856913457) (lf 107764957872148) (lf 62129856913457) (lf 62129856913457)) (node (lf 3293523) (lf 891787500795248648) (lf 3293523) (lf 3293523))))) (node (node (node (node (lf 90119) (lf 3490145) (lf 76973598736396) (lf 90119)) (node (lf 15100813465) (lf 9298239956233342550032) (lf 15100813465) (lf 15100813465)) (node (lf 8043744303020015894674) (lf 8264961095818015064110) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 7852679251) (lf 129749620613140) (lf 7852679251) (lf 7852679251))) (node (node (lf 92919001391241) (lf 13087408144) (lf 1044942872669356052) (lf 92919001391241)) (node (lf 61026049777679) (lf 8855419023669752184856) (lf 61026049777679) (lf 61026049777679)) (node (lf 9224371956933029675162) (lf 117660629778496) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 14020102025499227619436) (lf 1004423674591936554) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 88520417976457) (lf 13087653934) (lf 7748515307749944885286) (lf 88520417976457)) (node (lf 12953542813) (lf 9150666010240467468316) (lf 12953542813) (lf 12953542813)) (node (lf 1990891) (lf 9298167932724164952142) (lf 1990891) (lf 1990891)) (node (lf 3227913) (lf 108864469598278) (lf 3227913) (lf 3227913))) (node (node (lf 14698111123) (lf 92368640770064) (lf 1062977062656868400) (lf 14698111123)) (node (lf 1613961) (lf 1008926174573494362) (lf 1613961) (lf 1613961)) (node (lf 15906726059) (lf 1044957718224109576) (lf 15906726059) (lf 15906726059)) (node (lf 3391803) (lf 74770012078088) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1335443) (lf 3244397) (lf 891789696731316236) (lf 1335443)) (node (lf 1368103) (lf 954855490180513816) (lf 1368103) (lf 1368103)) (node (lf 14295916741) (lf 8043735274921919152174) (lf 14295916741) (lf 14295916741)) (node (lf 13724936103172250566740) (lf 108864469516324) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 13624254603) (lf 107212853051420) (lf 93461709930532) (lf 13624254603)) (node (lf 35737416622097) (lf 783712100156801052) (lf 35737416622097) (lf 35737416622097)) (node (lf 139103322218715) (lf 8855401031261475225664) (lf 139103322218715) (lf 139103322218715)) (node (lf 909407) (lf 120952655151152) (lf 909407) (lf 909407))) (node (node (lf 46730922074131) (lf 13087801408) (lf 8117450191423830261802) (lf 46730922074131)) (node (lf 1564859) (lf 963865989043896366) (lf 1564859) (lf 1564859)) (node (lf 6778560549) (lf 9298167939321234718810) (lf 6778560549) (lf 6778560549)) (node (lf 3490073) (lf 111063492853834) (lf 3490073) (lf 3490073))) (node (node (lf 10478164980977407000588) (lf 927820693310373904) (lf 8117513256112264724548) (lf 10478164980977407000588)) (node (lf 1053955576127045770) (lf 1135002771930857516) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1135039063399416036) (lf 105012756103180) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3260741) (lf 1044909887320260616) (lf 3260741) (lf 3260741)))) (node (node (node (lf 13221601413) (lf 3424633) (lf 76973599227916) (lf 13221601413)) (node (lf 15637749927) (lf 95667712540696) (lf 15637749927) (lf 15637749927)) (node (lf 9076798001593970114710) (lf 8855301946572114755638) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 70926621122665) (lf 129749620613156) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 79174300680324) (lf 102265857007674) (lf 129749620228132) (lf 79174300680324)) (node (lf 11437512784544503480342) (lf 9297942725255005323292) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 778331) (lf 138552290541646) (lf 778331) (lf 778331)) (node (lf 2105473) (lf 115461539381298) (lf 2105473) (lf 2105473))) (node (node (lf 10268893331) (lf 15033983072) (lf 891820483057057840) (lf 10268893331)) (node (lf 1614019) (lf 981886984623177786) (lf 1614019) (lf 1614019)) (node (lf 16577781927) (lf 122604673466376) (lf 16577781927) (lf 16577781927)) (node (lf 3260709) (lf 990907373118521426) (lf 3260709) (lf 3260709))) (node (node (lf 516119) (lf 8264979093723850162192) (lf 111058459689034) (lf 516119)) (node (lf 999912930287337614) (lf 963875879145439276) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16175194319) (lf 105012756643852) (lf 16175194319) (lf 16175194319)) (node (lf 3457359) (lf 909801896485978120) (lf 3457359) (lf 3457359)))) (node (node (node (lf 11208417415) (lf 3506559) (lf 91267250044948) (lf 11208417415)) (node (lf 59926672416811) (lf 9150449835259330035736) (lf 59926672416811) (lf 59926672416811)) (node (lf 67626206978131) (lf 7822284280641524072506) (lf 67626206978131) (lf 67626206978131)) (node (lf 8255135803) (lf 1004418176765280294) (lf 8255135803) (lf 8255135803))) (node (node (lf 13892706443) (lf 107214866432044) (lf 7785283620) (lf 13892706443)) (node (lf 2040001) (lf 8855301932278463594524) (lf 2040001) (lf 2040001)) (node (lf 843877) (lf 131956428636256) (lf 843877) (lf 843877)) (node (lf 17248952545) (lf 945863680263340100) (lf 17248952545) (lf 17248952545))) (node (node (lf 10805780617) (lf 1080981571400237142) (lf 990902974870536240) (lf 10805780617)) (node (lf 12027664488512300269574) (lf 14362673238) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 15638241449) (lf 891787499385962504) (lf 15638241449) (lf 15638241449)) (node (lf 3522863) (lf 1062977070374420584) (lf 3522863) (lf 3522863))) (node (node (lf 1826959) (lf 7822347307946563190800) (lf 1826959) (lf 1826959)) (node (lf 63228026216531) (lf 1080977167783411756) (lf 63228026216531) (lf 63228026216531)) (node (lf 70926084153425) (lf 108858027065364) (lf 70926084153425) (lf 70926084153425)) (node (lf 3424599) (lf 1044909887320621064) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 1106053) (lf 3195235) (lf 76971182948364) (lf 1106053)) (node (lf 8265006124671490523280) (lf 6715317487938654404632) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 1744981) (lf 9297996778346138517550) (lf 1744981) (lf 1744981)) (node (lf 8255332435) (lf 105014500835364) (lf 8255332435) (lf 8255332435))) (node (node (lf 6198790635083801870468) (lf 1080953530431176720) (lf 108859436351508) (lf 6198790635083801870468)) (node (lf 96218744414351) (lf 783718704608559132) (lf 96218744414351) (lf 96218744414351)) (node (lf 53332555817045) (lf 136352327729216) (lf 53332555817045) (lf 53332555817045)) (node (lf 16980599021) (lf 105014769909802) (lf 16980599021) (lf 16980599021))) (node (node (lf 87970662170764) (lf 864791194952532022) (lf 93461844197418) (lf 87970662170764)) (node (lf 16980074653) (lf 105564391079980) (lf 16980074653) (lf 16980074653)) (node (lf 1990819) (lf 9298140914424935563348) (lf 1990819) (lf 1990819)) (node (lf 3260685) (lf 1004418178912763974) (lf 3260685) (lf 3260685))) (node (node (lf 8043618171440365453450) (lf 864783497096069136) (lf 1044942872669356082) (lf 8043618171440365453450)) (node (lf 1663051) (lf 1135030262674980960) (lf 1663051) (lf 1663051)) (node (lf 16846250155) (lf 105012488208392) (lf 16846250155) (lf 16846250155)) (node (lf 3522875) (lf 945830694041583624) (lf 3522875) (lf 3522875)))) (node (node (node (lf 872488965) (lf 3375473) (lf 1044912086343614476) (lf 872488965)) (node (lf 10847144907794593103878) (lf 1134999475275661336) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1761367) (lf 8265105211006091182126) (lf 1761367) (lf 1761367)) (node (lf 8121147447) (lf 111057050353700) (lf 8121147447) (lf 8121147447))) (node (node (lf 13624369291) (lf 864776894657355804) (lf 909820588183601188) (lf 13624369291)) (node (lf 62126769446957) (lf 10469343260) (lf 62126769446957) (lf 62126769446957)) (node (lf 139103053766813) (lf 8855419045659984740416) (lf 139103053766813) (lf 139103053766813)) (node (lf 2105583) (lf 127558314950704) (lf 2105583) (lf 2105583))) (node (node (lf 83418980732527781374738436) (lf 1080969474624847936) (lf 990885382684540970) (lf 83418980732527781374738436)) (node (lf 1441187619047604256) (lf 1135002774884286510) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 129757943210180) (lf 14965792788) (lf 129757943210180) (lf 129757943210180)) (node (lf 3440925) (lf 1044957722653294666) (lf 3440925) (lf 3440925))) (node (node (lf 10805813389) (lf 1080943082922672144) (lf 8707854102468317904964) (lf 10805813389)) (node (lf 44535523139655) (lf 954863182198259756) (lf 44535523139655) (lf 44535523139655)) (node (lf 138554371817700) (lf 891817738975625228) (lf 138554371817700) (lf 138554371817700)) (node (lf 3211591) (lf 7231871349203642138632) (lf 3211591) (lf 3211591)))) (node (node (node (lf 2617319431) (lf 3187075) (lf 1062926485658894348) (lf 2617319431)) (node (lf 1400875) (lf 8855220865286147522584) (lf 1400875) (lf 1400875)) (node (lf 2040023) (lf 116560447045686) (lf 2040023) (lf 2040023)) (node (lf 1693423836756623464) (lf 14966226980) (lf 1693423836756623464) (lf 1693423836756623464))) (node (node (lf 1171471) (lf 1597608) (lf 129749620244516) (lf 1171471)) (node (lf 1107989974220062870) (lf 7896026204447548293148) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1827035) (lf 131955623329876) (lf 1827035) (lf 1827035)) (node (lf 8658067521) (lf 127558314950706) (lf 8658067521) (lf 8658067521))) (node (node (lf 12282159239) (lf 16644595832) (lf 990899676335603760) (lf 12282159239)) (node (lf 1613893) (lf 1135009371954053178) (lf 1613893) (lf 1613893)) (node (lf 66528037642341) (lf 860278797419986952) (lf 66528037642341) (lf 66528037642341)) (node (lf 3211559) (lf 1062964968028889170) (lf 3211559) (lf 3211559))) (node (node (lf 1319067) (lf 8265006115321614434320) (lf 1062960570519355466) (lf 1319067)) (node (lf 62128917192783) (lf 1116998268757737516) (lf 62128917192783) (lf 62128917192783)) (node (lf 16040911055) (lf 105014500835348) (lf 16040911055) (lf 16040911055)) (node (lf 3244369) (lf 1044909887320358920) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1122313) (lf 1597475) (lf 107756703318036) (lf 1122313)) (node (lf 26941055082509) (lf 119856968712216) (lf 26941055082509) (lf 26941055082509)) (node (lf 67626072629275) (lf 117660227125306) (lf 67626072629275) (lf 67626072629275)) (node (lf 16980598971) (lf 1044957720237375526) (lf 16980598971) (lf 16980598971))) (node (node (lf 7600842263877932630150) (lf 1597484) (lf 127551134302244) (lf 7600842263877932630150)) (node (lf 16711491737) (lf 116558702215196) (lf 16711491737) (lf 16711491737)) (node (lf 942187) (lf 138554572243056) (lf 942187) (lf 942187)) (node (lf 3162371) (lf 1004423676336767044) (lf 3162371) (lf 3162371))) (node (node (lf 1269787) (lf 5756068777307456864272) (lf 115454224498736) (lf 1269787)) (node (lf 15503843527) (lf 16644374648) (lf 15503843527) (lf 15503843527)) (node (lf 16712016041) (lf 1004413776705437704) (lf 16712016041) (lf 16712016041)) (node (lf 3309873) (lf 129755190820972) (lf 3309873) (lf 3309873))) (node (node (lf 2214830097) (lf 8043735258429244735504) (lf 2214830097) (lf 2214830097)) (node (lf 102158438002440724053245970) (lf 1008922871206674476) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 111225898279995991998988336) (lf 122609103093780) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (node (lf 3359067) (lf 945830696323792904) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1597573) (lf 3342691) (lf 747674507178983436) (lf 1597573)) (node (lf 417827) (lf 7895909108658213191704) (lf 417827) (lf 417827)) (node (lf 64327135158341) (lf 116559910174766) (lf 64327135158341) (lf 64327135158341)) (node (lf 16846315731) (lf 12818186276) (lf 16846315731) (lf 16846315731))) (node (node (lf 5033271307) (lf 878297595049787416) (lf 7785283604) (lf 5033271307)) (node (lf 855780147877691534) (lf 11275567132) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 51133398294557) (lf 8855365002464456196160) (lf 51133398294557) (lf 51133398294557)) (node (lf 16980484317) (lf 108858027065392) (lf 16980484317) (lf 16980484317))) (node (node (lf 1812111379) (lf 963877534855512118) (lf 93463857463338) (lf 1812111379)) (node (lf 2072733) (lf 123156577386540) (lf 2072733) (lf 2072733)) (node (lf 7852597349) (lf 9150666041026793046100) (lf 7852597349) (lf 7852597349)) (node (lf 3490065) (lf 1044943978019749958) (lf 3490065) (lf 3490065))) (node (node (lf 18143888187405) (lf 1008898685172187152) (lf 8117459212916736180292) (lf 18143888187405)) (node (lf 12175328519692063694914) (lf 819750793317302316) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 13429788193594314408036) (lf 76972189450252) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3440961) (lf 74774575480840) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1409392645) (lf 3539313) (lf 882782498147827724) (lf 1409392645)) (node (lf 127005338443943) (lf 927825091356885016) (lf 127005338443943) (lf 127005338443943)) (node (lf 12617996332616565440534) (lf 9298167915131978907694) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 16577880279) (lf 115455096930340) (lf 16577880279) (lf 16577880279))) (node (node (lf 9887580933094851559428) (lf 927848736091652124) (lf 93466273333284) (lf 9887580933094851559428)) (node (lf 11216124835161333678096) (lf 981870486713892892) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 1135030266232520916) (lf 9150666030031676768320) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 2056431) (lf 7785406512) (lf 2056431) (lf 2056431))) (node (node (lf 1237015) (lf 13826023502) (lf 990885384295252010) (lf 1237015)) (node (lf 11806492703664705503264) (lf 963870387090407478) (lf 11806492703664705503264) (lf 11806492703664705503264)) (node (lf 7047274567) (lf 122608834625599) (lf 7047274567) (lf 7047274567)) (node (lf 3408159) (lf 115461539381328) (lf 3408159) (lf 3408159))) (node (node (lf 270363) (lf 95667175669776) (lf 1062957271984472132) (lf 270363)) (node (lf 61028197556295) (lf 1116992771199516716) (lf 61028197556295) (lf 61028197556295)) (node (lf 7584210991) (lf 1004413776973873164) (lf 7584210991) (lf 7584210991)) (node (lf 3342663) (lf 765686706665242632) (lf 3342663) (lf 3342663)))) (node (node (node (lf 2617434119) (lf 3416479) (lf 5369004052) (lf 2617434119)) (node (lf 129205167055019) (lf 8264961083723387158552) (lf 129205167055019) (lf 129205167055019)) (node (lf 1745049) (lf 8043735279319965663286) (lf 1745049) (lf 1745049)) (node (lf 17249018089) (lf 105014500933670) (lf 17249018089) (lf 17249018089))) (node (node (lf 5301723147) (lf 131954482937968) (lf 1044942872669356068) (lf 5301723147)) (node (lf 2039991) (lf 102265050841116) (lf 2039991) (lf 2039991)) (node (lf 12986944728738600452128) (lf 123159664394326) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 8657969249) (lf 14966226994) (lf 8657969249) (lf 8657969249))) (node (node (lf 13745439023113) (lf 1008919577168183374) (lf 108857020432432) (lf 13745439023113)) (node (lf 11953940565910645915652) (lf 963875884648546368) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1621361844068098150) (lf 105012487651336) (lf 1621361844068098150) (lf 1621361844068098150)) (node (lf 3195179) (lf 1044956066809110620) (lf 3195179) (lf 3195179))) (node (node (lf 1826977) (lf 113259361976336) (lf 1062977062656868432) (lf 1826977)) (node (lf 1513271053890756686) (lf 14362001452) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 1974385) (lf 12818186260) (lf 1974385) (lf 1974385)) (node (lf 3162451) (lf 882780299124572168) (lf 3162451) (lf 3162451)))) (node (node (node (lf 1188959098322862084) (lf 89619861700624) (lf 115454224236564) (lf 1188959098322862084)) (node (lf 11068262641749675245580) (lf 138548666662936) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 121510733439179) (lf 136351925076026) (lf 121510733439179) (lf 121510733439179)) (node (lf 16846250171) (lf 105014769352746) (lf 16846250171) (lf 16846250171))) (node (node (lf 44531361882121) (lf 123151745122339) (lf 891803990382477350) (lf 44531361882121)) (node (lf 67623924949035) (lf 131951865233436) (lf 67623924949035) (lf 67623924949035)) (node (lf 1925349) (lf 8855392031758801862734) (lf 1925349) (lf 1925349)) (node (lf 3227907) (lf 1062957277017636932) (lf 3227907) (lf 3227907))) (node (node (lf 3959644171) (lf 83572547584016) (lf 7785283632) (lf 3959644171)) (node (lf 8486466157489704943750) (lf 1080977171541786702) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7315742795) (lf 945830694914506760) (lf 7315742795) (lf 7315742795)) (node (lf 3277107) (lf 6272523563778688778248) (lf 3277107) (lf 3277107))) (node (node (lf 4362346521) (lf 8265105194513416765456) (lf 4362346521) (lf 4362346521)) (node (lf 133605092925651) (lf 1117012562409111596) (lf 133605092925651) (lf 133605092925651)) (node (lf 1153054011731837160) (lf 115455096930324) (lf 1153054011731837160) (lf 1153054011731837160)) (node (lf 3539291) (lf 8707908112678497615880) (lf 3539291) (lf 3539291)))))) (node (node (node (node (node (lf 90117) (lf 3408225) (lf 882782497342128140) (lf 90117)) (node (lf 10805813393) (lf 8855446040869469945872) (lf 10805813393) (lf 10805813393)) (node (lf 133605361377491) (lf 1135039055815114796) (lf 133605361377491) (lf 133605361377491)) (node (lf 140753663525096) (lf 127556167467028) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 11342520455) (lf 864770297789153296) (lf 107756703334420) (lf 11342520455)) (node (lf 26941189349415) (lf 8043744270026546003992) (lf 26941189349415) (lf 26941189349415)) (node (lf 138003407855771) (lf 9150593969139103825978) (lf 138003407855771) (lf 138003407855771)) (node (lf 70926889558125) (lf 891817740988891178) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 82209907429036952849072140) (lf 878301994572759086) (lf 1044926379994775590) (lf 82209907429036952849072140)) (node (lf 16845856939) (lf 8043744272225569259548) (lf 16845856939) (lf 16845856939)) (node (lf 1990887) (lf 8265123242996786741326) (lf 1990887) (lf 1990887)) (node (lf 3326211) (lf 122608700784708) (lf 3326211) (lf 3326211))) (node (node (lf 12550643867) (lf 702640709660016656) (lf 1044956066809086000) (lf 12550643867)) (node (lf 1630345) (lf 1117009267095699540) (lf 1630345) (lf 1630345)) (node (lf 16040960235) (lf 1004423672310235144) (lf 16040960235) (lf 16040960235)) (node (lf 3506487) (lf 8707493781512778776584) (lf 3506487) (lf 3506487)))) (node (node (node (lf 1204363) (lf 3342697) (lf 765688910251900940) (lf 1204363)) (node (lf 10773348923200854310916) (lf 837761899868667928) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 64327672045589) (lf 136351119769646) (lf 64327672045589) (lf 64327672045589)) (node (lf 66528306045013) (lf 107764957872164) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 9597722763) (lf 92369916755996) (lf 120954064437268) (lf 9597722763)) (node (lf 35737416622125) (lf 1080956280015552540) (lf 35737416622125) (lf 35737416622125)) (node (lf 68725718556701) (lf 9150539929242110165056) (lf 68725718556701) (lf 68725718556701)) (node (lf 1007735) (lf 6375997488) (lf 1007735) (lf 1007735))) (node (node (lf 14161240211) (lf 13087752250) (lf 93466273382442) (lf 14161240211)) (node (lf 516151) (lf 11678318638) (lf 516151) (lf 516151)) (node (lf 7315693605) (lf 8855446079352376918102) (lf 7315693605) (lf 7315693605)) (node (lf 3326229) (lf 108864469893190) (lf 3326229) (lf 3326229))) (node (node (lf 85837127537679366701088780) (lf 819734300642869264) (lf 1044942872669454404) (lf 85837127537679366701088780)) (node (lf 129207314800843) (lf 1008901980485435436) (lf 129207314800843) (lf 129207314800843)) (node (lf 13429788193594314358828) (lf 860278797688422412) (lf 13429788193594314358828) (lf 13429788193594314358828)) (node (lf 3178821) (lf 909801896485879816) (lf 3178821) (lf 3178821)))) (node (node (node (lf 4630814725) (lf 3252619) (lf 8707754992490189996044) (lf 4630814725)) (node (lf 8486322021408760414342) (lf 6715398552731947221016) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 14430134423) (lf 7896071254737473241142) (lf 14430134423) (lf 14430134423)) (node (lf 9150697582724241866934) (lf 127550328922148) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 86321394720901) (lf 11275624492) (lf 5369102372) (lf 86321394720901)) (node (lf 30239992635415) (lf 7084333436405832597532) (lf 30239992635415) (lf 30239992635415)) (node (lf 1135030266232471708) (lf 123159127523406) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 1958111) (lf 111063492804658) (lf 1958111) (lf 1958111))) (node (node (lf 3691175955) (lf 14631067738) (lf 127550328553520) (lf 3691175955)) (node (lf 581699) (lf 864793394311331898) (lf 581699) (lf 581699)) (node (lf 15638257831) (lf 630578720997998600) (lf 15638257831) (lf 15638257831)) (node (lf 3178789) (lf 127558314950736) (lf 3178789) (lf 3178789))) (node (node (lf 221199) (lf 8855256889685120040976) (lf 990900777458040902) (lf 221199)) (node (lf 100949364644900102929432590) (lf 12885426220) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 110620845065368920025317422) (lf 1044957718492545036) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 3293515) (lf 74770146525192) (lf 3293515) (lf 3293515)))) (node (node (node (lf 13355786375) (lf 3383707) (lf 91262686642196) (lf 13355786375)) (node (lf 8633913991695749628042) (lf 7822284261949826400280) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1117015867253227672) (lf 8855446061760190873654) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 8389615723) (lf 1004411579695415334) (lf 8389615723) (lf 8389615723))) (node (node (lf 11745239183) (lf 100066497314860) (lf 120952453726244) (lf 11745239183)) (node (lf 16711606441) (lf 7600923335263932383260) (lf 16711606441) (lf 16711606441)) (node (lf 15101304993) (lf 131956025983066) (lf 15101304993) (lf 15101304993)) (node (lf 17249050849) (lf 909834883244310596) (lf 17249050849) (lf 17249050849))) (node (node (lf 10268893321) (lf 1008922877850550356) (lf 108859436351536) (lf 10268893321)) (node (lf 1026937276495052932) (lf 1135012670488936512) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16175145189) (lf 882780300131205128) (lf 16175145189) (lf 16175145189)) (node (lf 3359023) (lf 122610311397468) (lf 3359023) (lf 3359023))) (node (node (lf 1237135) (lf 131951059927056) (lf 1062970466124005468) (lf 1237135)) (node (lf 1728595) (lf 16912449580) (lf 1728595) (lf 1728595)) (node (lf 62129722695761) (lf 107758515421204) (lf 62129722695761) (lf 62129722695761)) (node (lf 3342675) (lf 909801896888844296) (lf 3342675) (lf 3342675))))) (node (node (node (node (lf 155655) (lf 3514795) (lf 765688905285795852) (lf 155655)) (node (lf 12953329809) (lf 756690509505986584) (lf 12953329809) (lf 12953329809)) (node (lf 8929188018558074372242) (lf 102266258800686) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 7852679219) (lf 129757338238996) (lf 7852679219) (lf 7852679219))) (node (node (lf 10268844169) (lf 927820693310300176) (lf 1062957271447273492) (lf 10268844169)) (node (lf 91277957943850287122169870) (lf 8855446045267516456984) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 9224371956933029609626) (lf 119859653066816) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 14020102025499227619420) (lf 1044940128319766570) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 720655664502898824) (lf 981891932828155950) (lf 882796794214907942) (lf 720655664502898824)) (node (lf 16980123835) (lf 95668786282540) (lf 16980123835) (lf 16980123835)) (node (lf 1925315) (lf 8043744303011894837332) (lf 1925315) (lf 1925315)) (node (lf 3293449) (lf 122608834707526) (lf 3293449) (lf 3293449))) (node (node (lf 12550627467) (lf 783718703803252752) (lf 127551134302256) (lf 12550627467)) (node (lf 15637979273) (lf 1135026964140097626) (lf 15637979273) (lf 15637979273)) (node (lf 16040943819) (lf 1062954524547579912) (lf 16040943819) (lf 16040943819)) (node (lf 3440955) (lf 882780298318872584) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1597587) (lf 3342701) (lf 909804095509233676) (lf 1597587)) (node (lf 30239724199943) (lf 1008898685709058072) (lf 30239724199943) (lf 30239724199943)) (node (lf 121510330785989) (lf 8265096203806836424750) (lf 121510330785989) (lf 121510330785989)) (node (lf 2023543) (lf 108858027065380) (lf 2023543) (lf 2023543))) (node (node (lf 11476787339) (lf 878297595318222876) (lf 93461844148260) (lf 11476787339)) (node (lf 62126769446959) (lf 819740897712635932) (lf 62126769446959) (lf 62126769446959)) (node (lf 123709890977949) (lf 9150548936441364922432) (lf 123709890977949) (lf 123709890977949)) (node (lf 115457138689183988937637950) (lf 122610311200816) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 15944596496389) (lf 981890282822516800) (lf 8707746001783609655338) (lf 15944596496389)) (node (lf 1564855) (lf 1008901985317683246) (lf 1564855) (lf 1564855)) (node (lf 15906709733) (lf 9150666044325327929434) (lf 15906709733) (lf 15906709733)) (node (lf 3522841) (lf 1004423676739420234) (lf 3522841) (lf 3522841))) (node (node (lf 10478164982626875768844) (lf 954842291477250064) (lf 8560235113882099269700) (lf 10478164982626875768844)) (node (lf 1053962173196812426) (lf 864791188308672556) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 1135039063399416036) (lf 882810539720867852) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3293509) (lf 1062924286098178056) (lf 3293509) (lf 3293509)))) (node (node (node (lf 107761535877253) (lf 3449251) (lf 8117513225325939146764) (lf 107761535877253)) (node (lf 128104447402121) (lf 7600842268271616311320) (lf 128104447402121) (lf 128104447402121)) (node (lf 1761493) (lf 9150449851752004452406) (lf 1761493) (lf 1761493)) (node (lf 13872528070710259515496) (lf 129757338239012) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 85771571798154) (lf 107214867333178) (lf 7785021476) (lf 85771571798154)) (node (lf 12282290327) (lf 7084369465202851627036) (lf 12282290327) (lf 12282290327)) (node (lf 778327) (lf 117661971955796) (lf 778327) (lf 778327)) (node (lf 8658067577) (lf 122610311200818) (lf 8658067577) (lf 8658067577))) (node (node (lf 10268893319) (lf 16107462768) (lf 909834881834975280) (lf 10268893319)) (node (lf 1630403) (lf 1008908582387449914) (lf 1630403) (lf 1630403)) (node (lf 15503777959) (lf 105012487553032) (lf 15503777959) (lf 15503777959)) (node (lf 3309861) (lf 1004423677276291154) (lf 3309861) (lf 3309861))) (node (node (lf 778263) (lf 105562780467216) (lf 8117513259410799607882) (lf 778263)) (node (lf 1071978770998050958) (lf 981890277923356716) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16175194287) (lf 12818087956) (lf 16175194287) (lf 16175194287)) (node (lf 3490127) (lf 74772159791112) (lf 3490127) (lf 3490127)))) (node (node (node (lf 13355901063) (lf 3539327) (lf 93461709930516) (lf 13355901063)) (node (lf 24741897609229) (lf 113259898847256) (lf 24741897609229) (lf 24741897609229)) (node (lf 51133398278171) (lf 8855301948771138011194) (lf 51133398278171) (lf 51133398278171)) (node (lf 16980599027) (lf 990896932522786854) (lf 16980599027) (lf 16980599027))) (node (node (lf 11745222791) (lf 105564055535660) (lf 990907372917112868) (lf 11745222791)) (node (lf 1384601) (lf 9150449837458353291292) (lf 1384601) (lf 1384601)) (node (lf 876645) (lf 136354475212896) (lf 876645) (lf 876645)) (node (lf 17248952513) (lf 1004418178778546244) (lf 17248952513) (lf 17248952513))) (node (node (lf 10805780617) (lf 1080983770423492698) (lf 1044946171204288560) (lf 10805780617)) (node (lf 12027736546106338197510) (lf 14631108698) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16712081641) (lf 1004411577682149384) (lf 16712081641) (lf 16712081641)) (node (lf 3178801) (lf 127556167565416) (lf 3178801) (lf 3178801))) (node (node (lf 8191210140627507527822) (lf 7896134284241535614992) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 50033618214931) (lf 1117005965339246636) (lf 50033618214931) (lf 50033618214931)) (node (lf 62129454063665) (lf 122608834625556) (lf 62129454063665) (lf 62129454063665)) (node (lf 3473751) (lf 1062924286098538504) (lf 3473751) (lf 3473751))))) (node (node (node (node (lf 1138821) (lf 3228003) (lf 1044912086343516172) (lf 1138821)) (node (lf 303139) (lf 6862891440528599253016) (lf 303139) (lf 303139)) (node (lf 51132995625029) (lf 105564793733166) (lf 51132995625029) (lf 51132995625029)) (node (lf 8255332403) (lf 122606686879780) (lf 8255332403) (lf 8255332403))) (node (node (lf 1138699) (lf 1080971122617221136) (lf 945866977925742612) (lf 1138699)) (node (lf 131403384971431) (lf 819747501627588636) (lf 131403384971431) (lf 131403384971431)) (node (lf 68725987057755) (lf 138551351017536) (lf 68725987057755) (lf 68725987057755)) (node (lf 16980599005) (lf 107764957872176) (lf 16980599005) (lf 16980599005))) (node (node (lf 87970662170760) (lf 12215148598) (lf 882798990016774186) (lf 87970662170760)) (node (lf 1581213) (lf 1376300) (lf 1581213) (lf 1581213)) (node (lf 8929278100447367282850) (lf 8855446078252865290324) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3293453) (lf 990900782491205702) (lf 3293453) (lf 3293453))) (node (node (lf 1286173) (lf 11275468816) (lf 1062957271447273522) (lf 1286173)) (node (lf 58829979639883) (lf 1117024660258488432) (lf 58829979639883) (lf 58829979639883)) (node (lf 15772246187) (lf 74774576095240) (lf 15772246187) (lf 15772246187)) (node (lf 3350935) (lf 990866690986377224) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1409359877) (lf 3457393) (lf 1062926485121531916) (lf 1409359877)) (node (lf 10847144912192639614982) (lf 783709901133545496) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 65426781003847) (lf 9298122879135705120814) (lf 65426781003847) (lf 65426781003847)) (node (lf 7986896983) (lf 122609103093796) (lf 7986896983) (lf 7986896983))) (node (node (lf 13624500363) (lf 864776894858919964) (lf 93463857414180) (lf 13624500363)) (node (lf 62125695672337) (lf 927827290380140572) (lf 62125695672337) (lf 62125695672337)) (node (lf 139103322218709) (lf 8855446067257749012544) (lf 139103322218709) (lf 139103322218709)) (node (lf 2105567) (lf 129749620613168) (lf 2105567) (lf 2105567))) (node (node (lf 10182981044251920580612) (lf 1080971125838446656) (lf 1044928579018293290) (lf 10182981044251920580612)) (node (lf 1441222253865320496) (lf 864791195288076342) (lf 1441222253865320496) (lf 1441222253865320496)) (node (lf 1892455) (lf 14965792804) (lf 1892455) (lf 1892455)) (node (lf 3490077) (lf 1062960575552520266) (lf 3490077) (lf 3490077))) (node (node (lf 14832378013) (lf 1116971880478507024) (lf 990899677946413124) (lf 14832378013)) (node (lf 61028331806795) (lf 963870381587218476) (lf 61028331806795) (lf 61028331806795)) (node (lf 138554573168868) (lf 891789698409218060) (lf 138554573168868) (lf 138554573168868)) (node (lf 3227975) (lf 7305658325498614562824) (lf 3227975) (lf 3227975)))) (node (node (node (lf 4764803079) (lf 3219847) (lf 93461307228180) (lf 4764803079)) (node (lf 32438747504683) (lf 9297942723055982067736) (lf 32438747504683) (lf 32438747504683)) (node (lf 1761433) (lf 117659958689846) (lf 1761433) (lf 1761433)) (node (lf 1693423836756607080) (lf 860280998456541222) (lf 1693423836756607080) (lf 1693423836756607080))) (node (node (lf 1140973579) (lf 117659019796566) (lf 107757508788260) (lf 1140973579)) (node (lf 1581239) (lf 8043600157037493141532) (lf 1581239) (lf 1581239)) (node (lf 1827031) (lf 136353669906516) (lf 1827031) (lf 1827031)) (node (lf 8658034801) (lf 129755190755378) (lf 8658034801) (lf 8658034801))) (node (node (lf 14429905047) (lf 16913031292) (lf 1044942872669356080) (lf 14429905047)) (node (lf 1459221260487139394) (lf 12886278208) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 13282196226605860044900) (lf 1004393985495842824) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3260711) (lf 115456506216511) (lf 3260711) (lf 3260711))) (node (node (lf 1319063) (lf 8855301925681393827856) (lf 115456506216528) (lf 1319063)) (node (lf 53331750412305) (lf 1135012667535654956) (lf 53331750412305) (lf 53331750412305)) (node (lf 16040911023) (lf 122606686879764) (lf 16040911023) (lf 16040911023)) (node (lf 3260753) (lf 1062924286098276360) (lf 3260753) (lf 3260753)))) (node (node (node (lf 13745036271621) (lf 878287698908119056) (lf 108856349163540) (lf 13745036271621)) (node (lf 59926672416805) (lf 123155503644696) (lf 59926672416805) (lf 59926672416805)) (node (lf 104576584825608357357961242) (lf 119859250413626) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16846315739) (lf 1062954526560845862) (lf 16846315739) (lf 16846315739))) (node (node (lf 1187857) (lf 116559171977260) (lf 129750157590564) (lf 1187857)) (node (lf 1116998272919339160) (lf 117658213859356) (lf 1116998272919339160) (lf 1116998272919339160)) (node (lf 876579) (lf 138555109113976) (lf 876579) (lf 876579)) (node (lf 3187075) (lf 1044942878508122180) (lf 3187075) (lf 3187075))) (node (node (lf 1946378259) (lf 756688309945827344) (lf 120952453726256) (lf 1946378259)) (node (lf 13893165191) (lf 16912810108) (lf 13893165191) (lf 13893165191)) (node (lf 9150666052579048063144) (lf 105012487913480) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3326257) (lf 129757338304620) (lf 3326257) (lf 3326257))) (node (node (lf 4362346525) (lf 8265096187314162008080) (lf 4362346525) (lf 4362346525)) (node (lf 102158438020455122562727954) (lf 1080980466318344236) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 111225898279995991730552880) (lf 12818448404) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (node (lf 3391835) (lf 8560280116893024223240) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1138823) (lf 3178857) (lf 8707610877302113878028) (lf 1138823)) (node (lf 1368227) (lf 8264843990133075312664) (lf 1368227) (lf 1368227)) (node (lf 46734814781461) (lf 117659421818926) (lf 46734814781461) (lf 46734814781461)) (node (lf 137455464243410) (lf 6375735332) (lf 137455464243410) (lf 137455464243410))) (node (node (lf 2885804043) (lf 864780748853870616) (lf 990907372917112852) (lf 2885804043)) (node (lf 1071961176664260774) (lf 927833892684677148) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 68725718605853) (lf 9150512907644345892928) (lf 68725718605853) (lf 68725718605853)) (node (lf 1153060609606910172) (lf 122608834625584) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 3422724115) (lf 1008906383028650038) (lf 945849385739485226) (lf 3422724115)) (node (lf 138551351525532) (lf 131952670539820) (lf 138551351525532) (lf 138551351525532)) (node (lf 7047258181) (lf 9298239993616737894484) (lf 7047258181) (lf 7047258181)) (node (lf 3522833) (lf 1044943972181205062) (lf 3522833) (lf 3522833))) (node (node (lf 51129505521685) (lf 1080956279210246160) (lf 891820486144081988) (lf 51129505521685)) (node (lf 12175256455500754599946) (lf 864786790262095916) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 110016824881924623630630956) (lf 122604941901836) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3473729) (lf 765686706262540296) (lf 3473729) (lf 3473729)))) (node (node (node (lf 2483134469) (lf 3178869) (lf 7748515293456293724172) (lf 2483134469)) (node (lf 127005875364007) (lf 954846689523761176) (lf 127005875364007) (lf 127005875364007)) (node (lf 12618104422856248672278) (lf 102266795671606) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16577880247) (lf 122609640030244) (lf 16577880247) (lf 16577880247))) (node (node (lf 9887652990688889487364) (lf 954870333855924252) (lf 3355836452) (lf 9887652990688889487364)) (node (lf 63225878470707) (lf 1008892084880769052) (lf 63225878470707) (lf 63225878470707)) (node (lf 1008927827197329564) (lf 9298239982621621616704) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 2056415) (lf 107764957872178) (lf 2056415) (lf 2056415))) (node (node (lf 1677910035) (lf 14228414548) (lf 8707908131370195288106) (lf 1677910035)) (node (lf 1581217) (lf 1008906383364194358) (lf 1581217) (lf 1581217)) (node (lf 7047274535) (lf 14965932095) (lf 7047274535) (lf 7047274535)) (node (lf 3440927) (lf 122609640030288) (lf 3440927) (lf 3440927))) (node (node (lf 270359) (lf 8855220860888101011472) (lf 990900775847329862) (lf 270359)) (node (lf 43435743043599) (lf 864793387331960876) (lf 43435743043599) (lf 43435743043599)) (node (lf 7449960527) (lf 1004418175020449804) (lf 7449960527) (lf 7449960527)) (node (lf 3162443) (lf 7453250292487068925960) (lf 3162443) (lf 3162443)))) (node (node (node (lf 4764917767) (lf 3441021) (lf 115454224138260) (lf 4764917767)) (node (lf 837765199679471754) (lf 102264782405656) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 16711852185) (lf 8265096208204882935862) (lf 16711852185) (lf 16711852185)) (node (lf 2105593) (lf 122606686978086) (lf 2105593) (lf 2105593))) (node (node (lf 5301723143) (lf 138549740724348) (lf 1062957271447273508) (lf 5301723143)) (node (lf 12953510057) (lf 7822257242551085383708) (lf 12953510057) (lf 12953510057)) (node (lf 12987084341976450695200) (lf 131955757547606) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 8657969217) (lf 891820484734795844) (lf 8657969217) (lf 8657969217))) (node (node (lf 18143619751945) (lf 1008919579315667022) (lf 945864778902454320) (lf 18143619751945)) (node (lf 11953940565910645915652) (lf 981890283158061120) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1621361844068098148) (lf 74773166424072) (lf 1621361844068098148) (lf 1621361844068098148)) (node (lf 3375405) (lf 1044957723861254236) (lf 3375405) (lf 3375405))) (node (node (lf 1269911) (lf 116557896908816) (lf 129750157590608) (lf 1269911)) (node (lf 1513262256791076880) (lf 14630469676) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 62129856946281) (lf 14965669908) (lf 62129856946281) (lf 62129856946281)) (node (lf 3195219) (lf 7748515291257270468616) (lf 3195219) (lf 3195219)))) (node (node (node (lf 1188963496369373188) (lf 79169333854224) (lf 120952453464084) (lf 1188963496369373188)) (node (lf 11068532859376786292748) (lf 7822347312344609701912) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 138003542139091) (lf 138550948364346) (lf 138003542139091) (lf 138003542139091)) (node (lf 16846119099) (lf 105014769369130) (lf 16846119099) (lf 16846119099))) (node (node (lf 44533509398541) (lf 123156241842220) (lf 909818389160394790) (lf 44533509398541)) (node (lf 67623924949019) (lf 136349911810076) (lf 67623924949019) (lf 67623924949019)) (node (lf 1990885) (lf 9150539936938691559502) (lf 1990885) (lf 1990885)) (node (lf 3260675) (lf 1062957271447494724) (lf 3260675) (lf 3260675))) (node (node (lf 6107389979) (lf 7895891089861657165840) (lf 990907372917112880) (lf 6107389979)) (node (lf 1630405) (lf 1117005968560816206) (lf 1630405) (lf 1630405)) (node (lf 7315742763) (lf 1004418174752014344) (lf 7315742763) (lf 7315742763)) (node (lf 3309875) (lf 630578717843881992) (lf 3309875) (lf 3309875))) (node (node (lf 6509830169) (lf 8855401004873196158992) (lf 6509830169) (lf 6509830169)) (node (lf 118211795902611) (lf 1080987063388209196) (lf 118211795902611) (lf 118211795902611)) (node (lf 1153054011731837160) (lf 122609640030228) (lf 1153054011731837160) (lf 1153054011731837160)) (node (lf 3244381) (lf 1044909888126124040) (lf 3244381) (lf 3244381)))))) (node (node (node (node (node (lf 155653) (lf 3440993) (lf 945832893064839180) (lf 155653)) (node (lf 15100813469) (lf 9150593946049359642640) (lf 15100813469) (lf 15100813469)) (node (lf 120410953375891) (lf 1135043453861691436) (lf 120410953375891) (lf 120410953375891)) (node (lf 1990771) (lf 127550328922132) (lf 1990771) (lf 1990771))) (node (node (lf 9731907717) (lf 878307490117713936) (lf 945863679390810132) (lf 9731907717)) (node (lf 26941189316623) (lf 8265105198911463276568) (lf 26941189316623) (lf 26941189316623)) (node (lf 9224371956933029675210) (lf 113262583201856) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 68727329366109) (lf 909832139498405930) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 82209907429036952849072136) (lf 878304193596047406) (lf 1062940778772693030) (lf 82209907429036952849072136)) (node (lf 1126004372998013082) (lf 8855446047466539712540) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1892547) (lf 8855446074954330406990) (lf 1892547) (lf 1892547)) (node (lf 3178761) (lf 909835989198389318) (lf 3178761) (lf 3178761))) (node (node (lf 14698127515) (lf 7084252365015470014480) (lf 1062970465587003440) (lf 14698127515)) (node (lf 15637995657) (lf 1135023665605214292) (lf 15637995657) (lf 15637995657)) (node (lf 16846266603) (lf 1044940126038065160) (lf 16846266603) (lf 16846266603)) (node (lf 3522871) (lf 74769206771720) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1335435) (lf 3178861) (lf 76969169780748) (lf 1335435)) (node (lf 1315106069256880132) (lf 864783497632940056) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 64327135043605) (lf 8265069182209072152622) (lf 64327135043605) (lf 64327135043605)) (node (lf 13724918087124272316500) (lf 107758515421220) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 10403029131) (lf 107213659275292) (lf 127551134302228) (lf 10403029131)) (node (lf 26941189365777) (lf 1116985077034582044) (lf 26941189365777) (lf 26941189365777)) (node (lf 12839492374438441861204) (lf 9298113881832055013440) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 1007727) (lf 115455096930352) (lf 1007727) (lf 1007727))) (node (node (lf 115459056910483) (lf 1008908582051905594) (lf 93463857479722) (lf 115459056910483)) (node (lf 516143) (lf 927837192024866862) (lf 516143) (lf 516143)) (node (lf 7852564549) (lf 8855446081551400173658) (lf 7852564549) (lf 7852564549)) (node (lf 3375385) (lf 108859436556358) (lf 3375385) (lf 3375385))) (node (node (lf 10478164982626875818004) (lf 864770297587662864) (lf 1062957271447371844) (lf 10478164982626875818004)) (node (lf 1053962173398212802) (lf 1080959575597105196) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 139104396091627) (lf 860280996711710732) (lf 139104396091627) (lf 139104396091627)) (node (lf 3195205) (lf 74772159692808) (lf 3195205) (lf 3195205)))) (node (node (node (lf 9463472261) (lf 3375481) (lf 990868890010124300) (lf 9463472261)) (node (lf 8486322024707295297670) (lf 6862972505321892069400) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 16577650887) (lf 8043645207327418089526) (lf 16577650887) (lf 16577650887)) (node (lf 2039929) (lf 127558314950692) (lf 2039929) (lf 2039929))) (node (node (lf 702640716170477700) (lf 11274838060) (lf 120952453464100) (lf 702640716170477700)) (node (lf 65424633258023) (lf 95667980976156) (lf 65424633258023) (lf 65424633258023)) (node (lf 1826911) (lf 131955220676686) (lf 1826911) (lf 1826911)) (node (lf 1958079) (lf 12818448434) (lf 1958079) (lf 1958079))) (node (node (lf 5838659591) (lf 14631329882) (lf 129749620244528) (lf 5838659591)) (node (lf 614467) (lf 12483625018) (lf 614467) (lf 614467)) (node (lf 16040911047) (lf 1004379691844468744) (lf 16040911047) (lf 16040911047)) (node (lf 3195173) (lf 7785283647) (lf 3195173) (lf 3195173))) (node (node (lf 516123) (lf 9150404794865009737744) (lf 1044946171204337738) (lf 516123)) (node (lf 131405532717255) (lf 927847081589604396) (lf 131405532717255) (lf 131405532717255)) (node (lf 16175194347) (lf 1062926485121654796) (lf 16175194347) (lf 16175194347)) (node (lf 3342667) (lf 882780298319101960) (lf 3342667) (lf 3342667)))) (node (node (node (lf 11208351879) (lf 3408255) (lf 882796790993436692) (lf 11208351879)) (node (lf 26941055131685) (lf 8265006119719660945432) (lf 26941055131685) (lf 26941055131685)) (node (lf 1794139) (lf 9150666024534118629430) (lf 1794139) (lf 1794139)) (node (lf 8389615707) (lf 909832139229970470) (lf 8389615707) (lf 8389615707))) (node (node (lf 13892722831) (lf 107214597963820) (lf 127550328799268) (lf 13892722831)) (node (lf 1581225) (lf 7822284264148849655836) (lf 1581225) (lf 1581225)) (node (lf 17248821409) (lf 136354072559706) (lf 17248821409) (lf 17248821409)) (node (lf 17249050817) (lf 1004413780731969604) (lf 17249050817) (lf 17249050817))) (node (node (lf 10268893321) (lf 1080980471888609364) (lf 111056043720752) (lf 10268893321)) (node (lf 1630279) (lf 13825802318) (lf 1630279) (lf 1630279)) (node (lf 132506789388457) (lf 1004410478170505224) (lf 132506789388457) (lf 132506789388457)) (node (lf 3408175) (lf 1062977068226936936) (lf 3408175) (lf 3408175))) (node (node (lf 1564823) (lf 136349106503696) (lf 1564823) (lf 1564823)) (node (lf 50033618231379) (lf 954876376337989676) (lf 50033618231379) (lf 50033618231379)) (node (lf 62129722695729) (lf 122608700391444) (lf 62129722695729) (lf 62129722695729)) (node (lf 3359063) (lf 8707773004689676255240) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 286739) (lf 3539297) (lf 76969035464716) (lf 286739)) (node (lf 15100813457) (lf 702645107706527768) (lf 15100813457) (lf 15100813457)) (node (lf 8929206032956583854226) (lf 7822257252446690033710) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 7986896979) (lf 12818743316) (lf 7986896979) (lf 7986896979))) (node (node (lf 11342585993) (lf 927831143100301328) (lf 107759924707348) (lf 11342585993)) (node (lf 91277957943850287122137102) (lf 9150666008041444212760) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 9224371956382669815962) (lf 123158187999296) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 14020102025499227553884) (lf 1044957720505810986) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 720655664502898824) (lf 1008901984982138926) (lf 891803991053746214) (lf 720655664502898824)) (node (lf 1532061) (lf 100066832859180) (lf 1532061) (lf 1532061)) (node (lf 1925283) (lf 8265123246295321624660) (lf 1925283) (lf 1925283)) (node (lf 3326217) (lf 945864786217418822) (lf 3326217) (lf 3326217))) (node (node (lf 14698111115) (lf 819747500822282256) (lf 129750157590576) (lf 14698111115)) (node (lf 1908873) (lf 1080987067146436704) (lf 1908873) (lf 1908873)) (node (lf 16040943787) (lf 1062924286098661384) (lf 16040943787) (lf 16040943787)) (node (lf 3473723) (lf 891787497707831304) (lf 3473723) (lf 3473723)))) (node (node (node (lf 7158066364012550996100) (lf 3211631) (lf 76971183046668) (lf 7158066364012550996100)) (node (lf 56628540203047) (lf 1080956279747117080) (lf 56628540203047) (lf 56628540203047)) (node (lf 14832804037) (lf 9150539919346505515054) (lf 14832804037) (lf 14832804037)) (node (lf 8121147495) (lf 122608834625572) (lf 8121147495) (lf 8121147495))) (node (node (lf 13624270987) (lf 878301993364799516) (lf 882798990016725028) (lf 13624270987)) (node (lf 62125695688721) (lf 837755296490553372) (lf 62125695688721) (lf 62125695688721)) (node (lf 139103053766869) (lf 9298122889031309770816) (lf 139103053766869) (lf 139103053766869)) (node (lf 2105595) (lf 127556167467056) (lf 2105595) (lf 2105595))) (node (node (lf 46731190542357) (lf 981891934036115520) (lf 882798993238163498) (lf 46731190542357)) (node (lf 1564847) (lf 1080959579355742254) (lf 1564847) (lf 1564847)) (node (lf 15638241477) (lf 9150666047623862812768) (lf 15638241477) (lf 15638241477)) (node (lf 3195163) (lf 1044946177043005514) (lf 3195163) (lf 3195163))) (node (node (lf 10537361549) (lf 963849490866208784) (lf 8707809066472044118084) (lf 10537361549)) (node (lf 8634058124478159274122) (lf 12214255660) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 131957302051044) (lf 882782499154460684) (lf 131957302051044) (lf 131957302051044)) (node (lf 3342661) (lf 74774575611912) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1105927) (lf 3506553) (lf 945832895347048460) (lf 1105927)) (node (lf 15637749897) (lf 7822203197156533583896) (lf 15637749897) (lf 15637749897)) (node (lf 1843415) (lf 9298023804341949300790) (lf 1843415) (lf 1843415)) (node (lf 1693423836756623476) (lf 12818743332) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 85771370446980) (lf 105564391891008) (lf 107756703334436) (lf 85771370446980)) (node (lf 16577388711) (lf 100066027552796) (lf 16577388711) (lf 16577388711)) (node (lf 778319) (lf 119860995244116) (lf 778319) (lf 778319)) (node (lf 8658067569) (lf 127556167467058) (lf 8658067569) (lf 8658067569))) (node (node (lf 12282175639) (lf 16107724912) (lf 107757508788272) (lf 12282175639)) (node (lf 1663171) (lf 1080966176425508922) (lf 1663171) (lf 1663171)) (node (lf 1908841) (lf 74773166325768) (lf 1908841) (lf 1908841)) (node (lf 3326245) (lf 1044950569250971730) (lf 3326245) (lf 3326245))) (node (node (lf 778255) (lf 7600923328666862616592) (lf 945866980207509578) (lf 778255)) (node (lf 1071978770998018190) (lf 1008911876090232876) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16040943823) (lf 6375637012) (lf 16040943823) (lf 16040943823)) (node (lf 3178833) (lf 945830694041813000) (lf 3178833) (lf 3178833)))) (node (node (node (lf 13356032135) (lf 107212047671312) (lf 1062942977795899412) (lf 13356032135)) (node (lf 59926403964965) (lf 116558433779736) (lf 59926403964965) (lf 59926403964965)) (node (lf 67626206978123) (lf 113262180548666) (lf 67626206978123) (lf 67626206978123)) (node (lf 16980599019) (lf 1004423674323501094) (lf 16980599019) (lf 16980599019))) (node (node (lf 13892706439) (lf 107215269134380) (lf 115456506216484) (lf 13892706439)) (node (lf 2039977) (lf 9298023790048298139676) (lf 2039977) (lf 2039977)) (node (lf 876647) (lf 138553498501216) (lf 876647) (lf 876647)) (node (lf 17248821441) (lf 990899682979577924) (lf 17248821441) (lf 17248821441))) (node (node (lf 1319065) (lf 1080987066810892384) (lf 1062960569982206000) (lf 1319065)) (node (lf 12027736550504384708614) (lf 15033761888) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 136905372803241) (lf 909832137216704520) (lf 136905372803241) (lf 136905372803241)) (node (lf 3211569) (lf 127551134302303) (lf 3211569) (lf 3211569))) (node (node (lf 1318945) (lf 8043708236831480463376) (lf 1318945) (lf 1318945)) (node (lf 63227757748243) (lf 963886874261880876) (lf 63227757748243) (lf 63227757748243)) (node (lf 111225898279995991999184976) (lf 111063492804628) (lf 111225898279995991999184976) (lf 111225898279995991999184976)) (node (lf 3490135) (lf 74774575972360) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 1204357) (lf 3260771) (lf 1062926485121433612) (lf 1204357)) (node (lf 319523) (lf 7084252369413516525592) (lf 319523) (lf 319523)) (node (lf 64327672045651) (lf 8855301942174068244526) (lf 64327672045651) (lf 64327672045651)) (node (lf 7718199347) (lf 122606955348004) (lf 7718199347) (lf 7718199347))) (node (node (lf 1006739467) (lf 92369916723224) (lf 115454224498708) (lf 1006739467)) (node (lf 131403384971407) (lf 837761900137103388) (lf 131403384971407) (lf 131403384971407)) (node (lf 53332555816989) (lf 7822347334334842257472) (lf 53332555816989) (lf 53332555816989)) (node (lf 17249050861) (lf 107758515421232) (lf 17249050861) (lf 17249050861))) (node (node (lf 87970662154376) (lf 13087719478) (lf 891806189405732906) (lf 87970662154376)) (node (lf 2072769) (lf 113260972589100) (lf 2072769) (lf 2072769)) (node (lf 1876069) (lf 9150593983432754987092) (lf 1876069) (lf 1876069)) (node (lf 3326221) (lf 990900776048754758) (lf 3326221) (lf 3326221))) (node (node (lf 15944730714125) (lf 927833891879370768) (lf 107759924707378) (lf 15944730714125)) (node (lf 50033081278475) (lf 1135039058768003184) (lf 50033081278475) (lf 50033081278475)) (node (lf 1941613) (lf 122604674252808) (lf 1941613) (lf 1941613)) (node (lf 3375425) (lf 1044909887320129544) (lf 3375425) (lf 3375425)))) (node (node (node (lf 2483101701) (lf 3482023) (lf 76973598965772) (lf 2483101701)) (node (lf 100617059377319) (lf 864774695634173976) (lf 100617059377319) (lf 100617059377319)) (node (lf 47834326425623) (lf 8265123225404600696878) (lf 47834326425623) (lf 47834326425623)) (node (lf 7986798647) (lf 12818448420) (lf 7986798647) (lf 7986798647))) (node (node (lf 1155085) (lf 10940022812) (lf 990885382684229668) (lf 1155085)) (node (lf 62126769446929) (lf 954848888547016732) (lf 62126769446929) (lf 62126769446929)) (node (lf 139103322218653) (lf 9150593972437638709312) (lf 139103322218653) (lf 139103322218653)) (node (lf 2105535) (lf 129757338239024) (lf 2105535) (lf 2105535))) (node (node (lf 10182981046450943836164) (lf 1116998271643877440) (lf 1062942977796210730) (lf 10182981046450943836164)) (node (lf 1441222253865320480) (lf 12215189558) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 7449944167) (lf 122606687084582) (lf 7449944167) (lf 7449944167)) (node (lf 3522845) (lf 111063493148746) (lf 3522845) (lf 3522845))) (node (node (lf 14832345229) (lf 1134986279256424464) (lf 8707908145663846449220) (lf 14832345229)) (node (lf 61028331806791) (lf 1008906378532012076) (lf 61028331806791) (lf 61028331806791)) (node (lf 1957999) (lf 909832137485139980) (lf 1957999) (lf 1957999)) (node (lf 3260743) (lf 7453232278088559411208) (lf 3260743) (lf 3260743)))) (node (node (node (lf 2617368583) (lf 3375485) (lf 3221520404) (lf 2617368583)) (node (lf 90068884478223274941366282) (lf 7084369463003828371480) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1843413) (lf 119858981978166) (lf 1843413) (lf 1843413)) (node (lf 16712130793) (lf 105014500917286) (lf 16712130793) (lf 16712130793))) (node (node (lf 3154255887) (lf 123156577935456) (lf 945863679390810148) (lf 3154255887)) (node (lf 1499305) (lf 8264961085922410414108) (lf 1499305) (lf 1499305)) (node (lf 1827023) (lf 138552693194836) (lf 1827023) (lf 1827023)) (node (lf 8658034785) (lf 129749620613170) (lf 8658034785) (lf 8658034785))) (node (node (lf 7896026202252887867526) (lf 963883583041880142) (lf 1062957271447273520) (lf 7896026202252887867526)) (node (lf 1459212463387459588) (lf 927847087629516864) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 1621357445551800420) (lf 860280996443275272) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3309863) (lf 115461539659858) (lf 3309863) (lf 3309863))) (node (node (lf 1319055) (lf 9150449830861283524624) (lf 1044956066809086032) (lf 1319055)) (node (lf 62127843434513) (lf 13825065004) (lf 62127843434513) (lf 62127843434513)) (node (lf 16040714415) (lf 105014769303572) (lf 16040714415) (lf 16040714415)) (node (lf 3293521) (lf 74774575710216) (lf 3293521) (lf 3293521)))) (node (node (node (lf 9739988966106397196292) (lf 92369916657680) (lf 111055640854548) (lf 9739988966106397196292)) (node (lf 59926672416781) (lf 131951596797976) (lf 59926672416781) (lf 59926672416781)) (node (lf 104576584825608357357895706) (lf 123157785346106) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16846315707) (lf 105014501474342) (lf 16846315707) (lf 16846315707))) (node (node (lf 18143082815497) (lf 116561319460908) (lf 765703199339659302) (lf 18143082815497)) (node (lf 1531963) (lf 119857237147676) (lf 1531963) (lf 1531963)) (node (lf 106994141370981130044981282) (lf 8043735292514105196622) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3195139) (lf 1044942872669577284) (lf 3195139) (lf 3195139))) (node (node (lf 3959660571) (lf 684626311150501904) (lf 127550328799280) (lf 3959660571)) (node (lf 15503909063) (lf 954876381975183438) (lf 15503909063) (lf 15503909063)) (node (lf 1925227) (lf 122604673957896) (lf 1925227) (lf 1925227)) (node (lf 3162419) (lf 630578715964833800) (lf 3162419) (lf 3162419))) (node (node (lf 6509830173) (lf 8855391997673941401616) (lf 6509830173) (lf 6509830173)) (node (lf 102158438020456222074355730) (lf 1117009263874179116) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 132507192107241) (lf 14965932052) (lf 132507192107241) (lf 132507192107241)) (node (lf 3440987) (lf 8707854069482969071624) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 1204359) (lf 3211625) (lf 765688905688498188) (lf 1204359)) (node (lf 1400995) (lf 8855139800492854706200) (lf 1400995) (lf 1400995)) (node (lf 64327135158293) (lf 119858445107246) (lf 64327135158293) (lf 64327135158293)) (node (lf 68727597867123) (lf 14965669924) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 2885902347) (lf 10939990040) (lf 1044950569250865172) (lf 2885902347)) (node (lf 1071961176664260750) (lf 954855490448949276) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 68725987057749) (lf 8043735284817523802176) (lf 68725987057749) (lf 68725987057749)) (node (lf 1056891) (lf 111063492804656) (lf 1056891) (lf 1056891))) (node (node (lf 5570207763) (lf 864793393975787578) (lf 990885382684278826) (lf 5570207763)) (node (lf 1564735) (lf 136350717116460) (lf 1564735) (lf 1564735)) (node (lf 7047258149) (lf 8265123247394833252438) (lf 7047258149) (lf 7047258149)) (node (lf 3178773) (lf 1044957722384859206) (lf 3178773) (lf 3178773))) (node (node (lf 51129505521677) (lf 1116985076229275664) (lf 8117477227315245695044) (lf 51129505521677)) (node (lf 12175328513094792527882) (lf 11677319212) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 13429734148749317144620) (lf 105012755988492) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3506497) (lf 74770012209160) (lf 3506497) (lf 3506497)))) (node (node (node (lf 4630618117) (lf 3277173) (lf 8117450174931155845132) (lf 4630618117)) (node (lf 6715398561535624495238) (lf 1008889885857513496) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 12618104422856248573974) (lf 8043618185729653817398) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16577781975) (lf 120952655151140) (lf 16577781975) (lf 16577781975))) (node (node (lf 9887652997285959254020) (lf 963877533110681628) (lf 107756703318052) (lf 9887652997285959254020)) (node (lf 11289920813158002606098) (lf 1080949679992438812) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 9298167940976811344028) (lf 116562057658446) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 2056383) (lf 122608700391474) (lf 2056383) (lf 2056383))) (node (node (lf 1677910023) (lf 14228676692) (lf 107756703334448) (lf 1677910023)) (node (lf 2105537) (lf 1080963977402253366) (lf 2105537) (lf 2105537)) (node (lf 6912794663) (lf 122610311200831) (lf 6912794663) (lf 6912794663)) (node (lf 3473695) (lf 120959097602128) (lf 3473695) (lf 3473695))) (node (node (lf 270351) (lf 7084369458605781860368) (lf 108859436433478) (lf 270351)) (node (lf 61028197556239) (lf 1008908577555300396) (lf 61028197556239) (lf 61028197556239)) (node (lf 7449960495) (lf 1004423672578670604) (lf 7449960495) (lf 7449960495)) (node (lf 3195211) (lf 8117333079141820743688) (lf 3195211) (lf 3195211)))) (node (node (node (lf 4765048839) (lf 3506557) (lf 120952453365780) (lf 4765048839)) (node (lf 1053944579064422562) (lf 8264979098121896673304) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 2040033) (lf 8265105215404137693238) (lf 2040033) (lf 2040033)) (node (lf 2040041) (lf 882810541465698342) (lf 2040041) (lf 2040041))) (node (node (lf 5301985295) (lf 138551552704636) (lf 107759924707364) (lf 5301985295)) (node (lf 12953510041) (lf 7896044218846057807900) (lf 12953510041) (lf 12953510041)) (node (lf 106390194929471084095471648) (lf 136353804124246) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 8657838145) (lf 1004411581708681284) (lf 8657838145) (lf 8657838145))) (node (node (lf 10330320810210796666888) (lf 1080977171206242382) (lf 990900775847247920) (lf 10330320810210796666888)) (node (lf 15369674949) (lf 1008911880922333248) (lf 15369674949) (lf 15369674949)) (node (lf 136905372803303) (lf 122604673695752) (lf 136905372803303) (lf 136905372803303)) (node (lf 3391789) (lf 1062970465587028060) (lf 3391789) (lf 3391789))) (node (node (lf 1269903) (lf 117657408552976) (lf 990907374527807570) (lf 1269903)) (node (lf 1513271052884099088) (lf 15033172012) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 62129856946257) (lf 12818202644) (lf 62129856946257) (lf 62129856946257)) (node (lf 3227987) (lf 882780301540491272) (lf 3227987) (lf 3227987)))) (node (node (node (lf 1188963496839159814) (lf 107212047745040) (lf 127550328537108) (lf 1188963496839159814)) (node (lf 11068532857727317475340) (lf 8265069170114444247064) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 121510733439131) (lf 8265123232001670463546) (lf 121510733439131) (lf 121510733439131)) (node (lf 9298289549712696230074) (lf 882810541734133802) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 44532435656713) (lf 123151745310764) (lf 91264834207782) (lf 44532435656713)) (node (lf 11585104751532957909018) (lf 138548935098396) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1876163) (lf 9298113889528636407886) (lf 1876163) (lf 1876163)) (node (lf 3285391) (lf 1062972120760156228) (lf 3285391) (lf 3285391))) (node (node (lf 85232590957988797898440714) (lf 8264825971336519286800) (lf 1044950569250865200) (lf 85232590957988797898440714)) (node (lf 15637995717) (lf 1135020367070330958) (lf 15637995717) (lf 15637995717)) (node (lf 7449960523) (lf 990866690986729480) (lf 7449960523) (lf 7449960523)) (node (lf 3326259) (lf 7231754255613330292744) (lf 3326259) (lf 3326259))) (node (node (lf 4362346513) (lf 9150548910053085855760) (lf 4362346513) (lf 4362346513)) (node (lf 133605361361107) (lf 1117015860944044076) (lf 133605361361107) (lf 133605361361107)) (node (lf 132507124990184) (lf 120959097602068) (lf 132507124990184) (lf 132507124990184)) (node (lf 3277149) (lf 1062924286635638792) (lf 3277149) (lf 3277149)))))) (node (node (node (node (node (lf 286725) (lf 3473761) (lf 1062926485121302540) (lf 286725)) (node (lf 10805780625) (lf 9150666003643397701648) (lf 10805780625) (lf 10805780625)) (node (lf 8929206034056162730178) (lf 7822239238048180518958) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 8255348851) (lf 127558314950676) (lf 8255348851) (lf 8255348851))) (node (node (lf 11342520453) (lf 10939924496) (lf 990899676335603732) (lf 11342520453)) (node (lf 61026184060943) (lf 9298122867041077215256) (lf 61026184060943) (lf 61026184060943)) (node (lf 8191345281055680184474) (lf 116561118134336) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 114852675792889672658419804) (lf 105014769614890) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 79724190736521) (lf 11678277678) (lf 91267250126886) (lf 79724190736521)) (node (lf 1581243) (lf 9150593952646429409308) (lf 1581243) (lf 1581243)) (node (lf 1892515) (lf 9150593980134220103758) (lf 1892515) (lf 1892515)) (node (lf 3211529) (lf 909835982755938374) (lf 3211529) (lf 3211529))) (node (node (lf 12550627475) (lf 85771570872336) (lf 120954064437296) (lf 12550627475)) (node (lf 1908933) (lf 1080981569588297814) (lf 1908933) (lf 1908933)) (node (lf 15906726091) (lf 1044909887320743944) (lf 15906726091) (lf 15906726091)) (node (lf 3359035) (lf 765686706262409224) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1597579) (lf 3195245) (lf 882782497342357516) (lf 1597579)) (node (lf 10773348923200854310916) (lf 11275534360) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 14832804051) (lf 7896161322331974303790) (lf 14832804051) (lf 14832804051)) (node (lf 13724936101522781798484) (lf 122608700391460) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 11476770955) (lf 89620667007004) (lf 91262686642212) (lf 11476770955)) (node (lf 62125695688749) (lf 1134999475544096796) (lf 62125695688749) (lf 62125695688749)) (node (lf 12839492372788973043740) (lf 8043744292016778559552) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 974943) (lf 120952453586992) (lf 974943) (lf 974943))) (node (node (lf 15944596496403) (lf 12886237248) (lf 882798990822244394) (lf 15944596496403)) (node (lf 1581247) (lf 954858789789138990) (lf 1581247) (lf 1581247)) (node (lf 7852564517) (lf 9150593986731289870426) (lf 7852564517) (lf 7852564517)) (node (lf 3424537) (lf 122608835002438) (lf 3424537) (lf 3424537))) (node (node (lf 10478164982626875817996) (lf 9664036880) (lf 107759924805700) (lf 10478164982626875817996)) (node (lf 981897982089117834) (lf 1116988373152940076) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 139104396091621) (lf 105012756086796) (lf 139104396091621) (lf 139104396091621)) (node (lf 3227973) (lf 990866690986508296) (lf 3227973) (lf 3227973)))) (node (node (node (lf 13221568645) (lf 3408249) (lf 1062926485121794060) (lf 13221568645)) (node (lf 11342766217) (lf 7084333434206809341976) (lf 11342766217) (lf 11342766217)) (node (lf 14430036119) (lf 8265006136212335362102) (lf 14430036119) (lf 14430036119)) (node (lf 66528440393833) (lf 129755190755364) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 702640716170477700) (lf 95668787241006) (lf 127550328537124) (lf 702640716170477700)) (node (lf 11437512784544503578646) (lf 7822203199355556839452) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 794719) (lf 136353267253326) (lf 794719) (lf 794719)) (node (lf 9445859000902036996286) (lf 14965932082) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 5838921751) (lf 15033720928) (lf 7785037872) (lf 5838921751)) (node (lf 680003) (lf 954865386858905658) (lf 680003) (lf 680003)) (node (lf 16040911015) (lf 74773166194696) (lf 16040911015) (lf 16040911015)) (node (lf 3227941) (lf 14966227024) (lf 3227941) (lf 3227941))) (node (node (lf 188431) (lf 102264245534736) (lf 1062960569982255178) (lf 188431)) (node (lf 1071978770998051014) (lf 954868679756480556) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16175194343) (lf 1062926485121916940) (lf 16175194343) (lf 16175194343)) (node (lf 3359055) (lf 891787497708060680) (lf 3359055) (lf 3359055)))) (node (node (node (lf 13355835527) (lf 3441023) (lf 945847186716147732) (lf 13355835527)) (node (lf 26941055131661) (lf 8855301930079440338968) (lf 26941055131661) (lf 26941055131661)) (node (lf 51133398278219) (lf 105565599039546) (lf 51133398278219) (lf 51133398278219)) (node (lf 8389615675) (lf 105014501179430) (lf 8389615675) (lf 8389615675))) (node (node (lf 11745222795) (lf 102265520603180) (lf 129749620490276) (lf 11745222795)) (node (lf 1581209) (lf 8265006121918684200988) (lf 1581209) (lf 1581209)) (node (lf 1153045214564941984) (lf 138553095848026) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 17249018097) (lf 122608700489796) (lf 17249018097) (lf 17249018097))) (node (node (lf 1253527) (lf 981902379597906006) (lf 945866977925742640) (lf 1253527)) (node (lf 12027736550504854511682) (lf 14228455508) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16712016101) (lf 891817738707189768) (lf 16712016101) (lf 16712016101)) (node (lf 3457327) (lf 1062977062656868447) (lf 3457327) (lf 3457327))) (node (node (lf 1564815) (lf 138548129792016) (lf 1564815) (lf 1564815)) (node (lf 63228026200147) (lf 1008919572671741996) (lf 63228026200147) (lf 63228026200147)) (node (lf 62129722499121) (lf 108864469516308) (lf 62129722499121) (lf 62129722499121)) (node (lf 3408215) (lf 990866690986868744) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162467) (lf 882782497342259212) (lf 77978150488493595035746308)) (node (lf 15101075617) (lf 6420169582758764707864) (lf 15101075617) (lf 15101075617)) (node (lf 8929206034056095482002) (lf 8264979110216524578862) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 7986896947) (lf 14966226964) (lf 7986896947) (lf 7986896947))) (node (node (lf 11342651529) (lf 1008895936393117712) (lf 945864778902454292) (lf 11342651529)) (node (lf 91277957943849737030778894) (lf 92369446076444) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1810525) (lf 131954281152576) (lf 1810525) (lf 1810525)) (node (lf 14020102025498824900700) (lf 1062954526829281322) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 79724123619464) (lf 1008913530592428078) (lf 945847188998209574) (lf 79724123619464)) (node (lf 2072763) (lf 102265856147500) (lf 2072763) (lf 2072763)) (node (lf 1990851) (lf 8855419056655101018196) (lf 1990851) (lf 1990851)) (node (lf 3244301) (lf 945864779774967878) (lf 3244301) (lf 3244301))) (node (node (lf 14698373275) (lf 837761899331797008) (lf 945863679390810162) (lf 14698373275)) (node (lf 127556637982856) (lf 1117015864165466208) (lf 127556637982856) (lf 127556637982856)) (node (lf 16846250187) (lf 1062972116733624328) (lf 16846250187) (lf 16846250187)) (node (lf 3506491) (lf 74772159561736) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1089541) (lf 3285391) (lf 990868890009862156) (lf 1089541)) (node (lf 56628540137479) (lf 1116985076766146584) (lf 56628540137479) (lf 56628540137479)) (node (lf 120960574963908) (lf 8043744282121173909550) (lf 120960574963908) (lf 120960574963908)) (node (lf 8121147479) (lf 111063492804644) (lf 8121147479) (lf 8121147479))) (node (node (lf 11476885643) (lf 878304192388087836) (lf 891806189405683748) (lf 11476885643)) (node (lf 35737416605713) (lf 864776894657429532) (lf 35737416605713) (lf 35737416605713)) (node (lf 121510733455517) (lf 8265123235300205346880) (lf 121510733455517) (lf 121510733455517)) (node (lf 2105591) (lf 127550328922160) (lf 2105591) (lf 2105591))) (node (node (lf 46730922074117) (lf 1008911880586788928) (lf 8707755008982864412714) (lf 46730922074117)) (node (lf 1581121) (lf 1116988376374771758) (lf 1581121) (lf 1581121)) (node (lf 15906676933) (lf 9298240000213807661152) (lf 15906676933) (lf 15906676933)) (node (lf 3391773) (lf 1044946171204460618) (lf 3391773) (lf 3391773))) (node (node (lf 14832345243) (lf 1008885487811002384) (lf 945863681672626244) (lf 14832345243)) (node (lf 1695823) (lf 927841584031383596) (lf 1695823) (lf 1695823)) (node (lf 138554573168874) (lf 1004410478438940684) (lf 138554573168874) (lf 138554573168874)) (node (lf 3162439) (lf 747672308155727880) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1006706695) (lf 3539321) (lf 8707908114877520871436) (lf 1006706695)) (node (lf 127554691580040) (lf 7895990173451506008088) (lf 127554691580040) (lf 127554691580040)) (node (lf 15101255833) (lf 113261912113206) (lf 15101255833) (lf 15101255833)) (node (lf 1693419988264583272) (lf 7785406500) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 85771571798148) (lf 107215269986368) (lf 5369118756) (lf 85771571798148)) (node (lf 16577388695) (lf 7822239228152575868956) (lf 16577388695) (lf 16577388695)) (node (lf 1843423) (lf 123159530176596) (lf 1843423) (lf 1843423)) (node (lf 8658067553) (lf 127550328922162) (lf 8658067553) (lf 8658067553))) (node (node (lf 12282159251) (lf 16644333688) (lf 945863679390810160) (lf 12282159251)) (node (lf 1728707) (lf 1116994973444538426) (lf 1728707) (lf 1728707)) (node (lf 66528037642343) (lf 122604673597448) (lf 66528037642343) (lf 66528037642343)) (node (lf 3162407) (lf 1044957723190165586) (lf 3162407) (lf 3162407))) (node (node (lf 86441664369572614215221262) (lf 7822284257551779889168) (lf 990902976481296458) (lf 86441664369572614215221262)) (node (lf 8781650092016033906830) (lf 1080969471201902636) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16040943791) (lf 14965571604) (lf 16040943791) (lf 16040943791)) (node (lf 3211601) (lf 990866690986606600) (lf 3211601) (lf 3211601)))) (node (node (node (lf 7305658333200028598407) (lf 107212852977692) (lf 93466273333268) (lf 7305658333200028598407)) (node (lf 59926403964941) (lf 117657945423896) (lf 59926403964941) (lf 59926403964941)) (node (lf 67626072694811) (lf 116560715481146) (lf 67626072694811) (lf 67626072694811)) (node (lf 16980599003) (lf 1044940128051331110) (lf 16980599003) (lf 16980599003))) (node (node (lf 13892968591) (lf 1335340) (lf 1062977062656868388) (lf 13892968591)) (node (lf 16711688361) (lf 113260167282716) (lf 16711688361) (lf 16711688361)) (node (lf 942183) (lf 136355548954736) (lf 942183) (lf 942183)) (node (lf 9482761497348356702400) (lf 990899676537126980) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 1253513) (lf 1080987068958376032) (lf 111058459639856) (lf 1253513)) (node (lf 14430101703) (lf 16107503728) (lf 14430101703) (lf 14430101703)) (node (lf 16175145129) (lf 909801897895477256) (lf 16175145129) (lf 16175145129)) (node (lf 3244337) (lf 127558315049064) (lf 3244337) (lf 3244337))) (node (node (lf 2214830105) (lf 8855364976076177129488) (lf 2214830105) (lf 2214830105)) (node (lf 102158438020456222141603906) (lf 981901273039798316) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 111225898279995991999184944) (lf 111057050353684) (lf 111225898279995991999184944) (lf 111225898279995991999184944)) (node (lf 3539287) (lf 8117513223126915891208) (lf 3539287) (lf 3539287))))) (node (node (node (node (lf 1335429) (lf 3309923) (lf 76973598867468) (lf 1335429)) (node (lf 352291) (lf 85772107743256) (lf 352291) (lf 352291)) (node (lf 51132995624981) (lf 113261375242286) (lf 51132995624981) (lf 51132995624981)) (node (lf 16577880275) (lf 4228251684) (lf 16577880275) (lf 16577880275))) (node (node (lf 2885787659) (lf 783715955561054232) (lf 129749620490260) (lf 2885787659)) (node (lf 131403384938639) (lf 864783497901375516) (lf 131403384938639) (lf 131403384938639)) (node (lf 68725718605909) (lf 8043708263219759530048) (lf 68725718605909) (lf 68725718605909)) (node (lf 17249050845) (lf 122608700391472) (lf 17249050845) (lf 17249050845))) (node (node (lf 1204243) (lf 927848737836482614) (lf 909820588183650346) (lf 1204243)) (node (lf 16980123805) (lf 116559507521580) (lf 16980123805) (lf 16980123805)) (node (lf 7315726437) (lf 9298167936022699835476) (lf 7315726437) (lf 7315726437)) (node (lf 3457297) (lf 1004423676470984774) (lf 3457297) (lf 3457297))) (node (node (lf 51129237069845) (lf 954855489643642896) (lf 129750157590578) (lf 51129237069845)) (node (lf 58829174300683) (lf 1135043456814514296) (lf 58829174300683) (lf 58829174300683)) (node (lf 68727060930605) (lf 105012755857420) (lf 68727060930605) (lf 68727060930605)) (node (lf 3408193) (lf 1062924286098046984) (lf 3408193) (lf 3408193)))) (node (node (node (lf 4630585349) (lf 3506545) (lf 1062926485121548300) (lf 4630585349)) (node (lf 96218610196615) (lf 10200907800) (lf 96218610196615) (lf 96218610196615)) (node (lf 12618104422856248672326) (lf 8855446057362144362542) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 7986667575) (lf 14965932068) (lf 7986667575) (lf 7986667575))) (node (node (lf 24740957921293) (lf 13087506460) (lf 1062942977795899428) (lf 24740957921293)) (node (lf 11215908654132681342992) (lf 963856087935975452) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 139103053717661) (lf 9298167925027583557696) (lf 139103053717661) (lf 139103053717661)) (node (lf 2056439) (lf 12818743344) (lf 2056439) (lf 2056439))) (node (node (lf 10182981046451145187332) (lf 13825761358) (lf 93466273644586) (lf 10182981046451145187332)) (node (lf 11806492703664705503264) (lf 954863187835650102) (lf 11806492703664705503264) (lf 11806492703664705503264)) (node (lf 7986815079) (lf 107764958093380) (lf 7986815079) (lf 7986815079)) (node (lf 3359007) (lf 122609103437898) (lf 3359007) (lf 3359007))) (node (node (lf 990879889489084556) (lf 7084333429808762830864) (lf 1044942873474957380) (lf 990879889489084556)) (node (lf 44535523106831) (lf 1080963973643681836) (lf 44535523106831) (lf 44535523106831)) (node (lf 7584211023) (lf 909804096918732812) (lf 7584211023) (lf 7584211023)) (node (lf 3293511) (lf 8707610875103090622472) (lf 3293511) (lf 3293511)))) (node (node (node (lf 4764852231) (lf 3391869) (lf 107756703219732) (lf 4764852231)) (node (lf 102816082649227) (lf 100065759117336) (lf 102816082649227) (lf 102816082649227)) (node (lf 2040021) (lf 131953610063926) (lf 2040021) (lf 2040021)) (node (lf 2040055) (lf 122606686961702) (lf 2040055) (lf 2040055))) (node (node (lf 5301739535) (lf 131952670957680) (lf 990899676335603748) (lf 5301739535)) (node (lf 1499289) (lf 9297978754052024352796) (lf 1499289) (lf 1499289)) (node (lf 1843297) (lf 119861129461846) (lf 1843297) (lf 1843297)) (node (lf 8658034753) (lf 12818743346) (lf 8658034753) (lf 8658034753))) (node (node (lf 1253401) (lf 981897981551394894) (lf 107759924707376) (lf 1253401)) (node (lf 1459221259480481796) (lf 954868685393788992) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 1621361843598311524) (lf 74771018940424) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3162411) (lf 122609640308818) (lf 3162411) (lf 3162411))) (node (node (lf 1564833) (lf 9298023783451228373008) (lf 1062970465587003472) (lf 1564833)) (node (lf 62128917192721) (lf 14227767340) (lf 62128917192721) (lf 62128917192721)) (node (lf 8855513644349823500462) (lf 122606955347988) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3342673) (lf 882780298319118344) (lf 3342673) (lf 3342673)))) (node (node (node (lf 9739988966106397196292) (lf 107213659176976) (lf 5369102356) (lf 9739988966106397196292)) (node (lf 59926403915789) (lf 136349643374616) (lf 59926403915789) (lf 59926403915789)) (node (lf 104576584825607806998102042) (lf 131953878499386) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 16846250203) (lf 122606687518758) (lf 16846250203) (lf 16846250203))) (node (node (lf 26939175837705) (lf 117660831105068) (lf 882796790993518630) (lf 26939175837705)) (node (lf 32439015923739) (lf 123155772080156) (lf 32439015923739) (lf 32439015923739)) (node (lf 1892581) (lf 8265096221399022469198) (lf 1892581) (lf 1892581)) (node (lf 3219847) (lf 1044957722250641476) (lf 3219847) (lf 3219847))) (node (node (lf 6107144219) (lf 7084234350616960499728) (lf 129749620490288) (lf 6107144219)) (node (lf 127008023109831) (lf 1008919577503727694) (lf 127008023109831) (lf 127008023109831)) (node (lf 7449976939) (lf 945860934235734024) (lf 7449976939) (lf 7449976939)) (node (lf 3195187) (lf 630578717038575624) (lf 3195187) (lf 3195187))) (node (node (lf 2214797329) (lf 9298113855443775946768) (lf 2214797329) (lf 2214797329)) (node (lf 120410953392339) (lf 981902372551442476) (lf 120410953392339) (lf 120410953392339)) (node (lf 141303419347177) (lf 115461539381268) (lf 141303419347177) (lf 141303419347177)) (node (lf 3490139) (lf 990866692597579784) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 1335431) (lf 3228009) (lf 765688907835981836) (lf 1335431)) (node (lf 1315075282931302404) (lf 92369177640984) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 64327672045637) (lf 123156980039726) (lf 64327672045637) (lf 64327672045637)) (node (lf 68727597867109) (lf 12818202660) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 5033385995) (lf 13087473688) (lf 115456506216468) (lf 5033385995)) (node (lf 1071961176664227982) (lf 963862689703706652) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 53332555767837) (lf 8265096213702441074752) (lf 53332555767837) (lf 53332555767837)) (node (lf 1056887) (lf 5369225264) (lf 1056887) (lf 1056887))) (node (node (lf 5570453523) (lf 878307492936286266) (lf 1044928579018031146) (lf 5570453523)) (node (lf 532543) (lf 138549740404780) (lf 532543) (lf 532543)) (node (lf 7852630117) (lf 9150566962934502342742) (lf 7852630117) (lf 7852630117)) (node (lf 3277077) (lf 1062958376529264710) (lf 3277077) (lf 3277077))) (node (node (lf 51129237020685) (lf 1134999474738790416) (lf 8707773037675025088580) (lf 51129237020685)) (node (lf 12175328519691862294538) (lf 927837185984806956) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 13429788193594314407980) (lf 76972189581324) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3522881) (lf 882780298319003656) (lf 3522881) (lf 3522881)))) (node (node (node (lf 2483200005) (lf 3309941) (lf 8707745985290935238668) (lf 2483200005)) (node (lf 8486322024707362447522) (lf 1080947480969183256) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 14430134471) (lf 7600923349557583544374) (lf 14430134471) (lf 14430134471)) (node (lf 16577781943) (lf 122610311200804) (lf 16577781943) (lf 16577781943))) (node (node (lf 9887652997286160605188) (lf 1008913529384468508) (lf 108856349163556) (lf 9887652997286160605188)) (node (lf 11289920815357025861650) (lf 1116978477548273692) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 1135030266232520860) (lf 117661569302606) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 2023663) (lf 108864469516338) (lf 2023663) (lf 2023663))) (node (node (lf 3691192343) (lf 14362632278) (lf 5369118768) (lf 3691192343)) (node (lf 1597507) (lf 1116992774421282870) (lf 1597507) (lf 1597507)) (node (lf 16040927463) (lf 127558314950719) (lf 16040927463) (lf 16040927463)) (node (lf 3490079) (lf 122610311200848) (lf 3490079) (lf 3490079))) (node (node (lf 778273) (lf 100065222246416) (lf 8117513257211776352326) (lf 778273)) (node (lf 100949364644900102929465414) (lf 1080966172666970156) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7449927727) (lf 1044940126306500620) (lf 7449927727) (lf 7449927727)) (node (lf 3244363) (lf 8707628889501600137224) (lf 3244363) (lf 3244363)))) (node (node (node (lf 10134560903) (lf 3539325) (lf 129749620129812) (lf 10134560903)) (node (lf 1053937981793255562) (lf 105563317338136) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 1843353) (lf 8855401025763917086774) (lf 1843353) (lf 1843353)) (node (lf 2056315) (lf 1004410480183771174) (lf 2056315) (lf 2056315))) (node (node (lf 9731956875) (lf 95668450738220) (lf 1062958370958917668) (lf 9731956875)) (node (lf 16711688375) (lf 8043618171436002656284) (lf 16711688375) (lf 16711688375)) (node (lf 12987084341976450596896) (lf 138552827412566) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 17249050873) (lf 909834881834975295) (lf 17249050873) (lf 17249050873))) (node (node (lf 1261025489527685140) (lf 1135020368882270286) (lf 1044943972181000240) (lf 1261025489527685140)) (node (lf 14295801989) (lf 1080969474960392256) (lf 14295801989) (lf 14295801989)) (node (lf 16175145191) (lf 105012487667720) (lf 16175145191) (lf 16175145191)) (node (lf 3440941) (lf 1062972122370768988) (lf 3440941) (lf 3440941))) (node (node (lf 1564827) (lf 119856431841296) (lf 1044950570056351826) (lf 1564827)) (node (lf 12396716473473078771728) (lf 16107044908) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 62129856913489) (lf 14965686292) (lf 62129856913489) (lf 62129856913489)) (node (lf 3277139) (lf 8117459179931387346952) (lf 3277139) (lf 3277139)))) (node (node (node (lf 1188963496839159812) (lf 864770297587589136) (lf 129749620228116) (lf 1188963496839159812)) (node (lf 11068532859376786243596) (lf 8265096191712208519192) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 138003542139035) (lf 9150566947541339553850) (lf 138003542139035) (lf 138003542139035)) (node (lf 2072701) (lf 882798991828877354) (lf 2072701) (lf 2072701))) (node (node (lf 44533509398537) (lf 123158389325868) (lf 945847186716229670) (lf 44533509398537)) (node (lf 11585104751532957843482) (lf 7896134290838605381660) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1876131) (lf 8043744299713359953998) (lf 1876131) (lf 1876131)) (node (lf 3293443) (lf 107764958265412) (lf 3293443) (lf 3293443))) (node (node (lf 10537361555) (lf 8855121781696298680336) (lf 1062964968028782640) (lf 10537361555)) (node (lf 13356277897) (lf 1008922876038611028) (lf 13356277897) (lf 13356277897)) (node (lf 8255266891) (lf 990896930509520904) (lf 8255266891) (lf 8255266891)) (node (lf 3359031) (lf 7453115184498247565320) (lf 3359031) (lf 3359031))) (node (node (lf 6509830161) (lf 8265123208911926280208) (lf 6509830161) (lf 6509830161)) (node (lf 120410819158163) (lf 1135030259721961516) (lf 120410819158163) (lf 120410819158163)) (node (lf 140753663541484) (lf 120952655151124) (lf 140753663541484) (lf 140753663541484)) (node (lf 3318163) (lf 76968230027276) (lf 3318163) (lf 3318163)))))))
set_option maxRecDepth 524288 in
private def p31896 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xf3e26a83ce84b7087412d425f843a097a12ec21d04b912162688484a6130d241b143ad869a0eb21d3c34d074d0e961a683a4879313541e443c789aa0f1a1e6c4d507990b4619582d0880f0d3c203430586520c12121c21b048508fe10d823e848b086c1224261843a0982207c34f081d10261a78408847b086c11e444989a61122131c21d04c50de61a5837887530d341d443ab869a0eaa206c34f08191236268848c89131344244448789a2121a245c4d10915139e26784e6a5c70d2c97152b7869e4ada956c21d2559168e10d85a2a60f172c300530582264c0e0328240a603057c97fc8050e4f212c393429d847a090c2a3829c8e731ce40e752fd80820d6297dc13525f34a741ac52f78f061fb640587ec8f03212c3c052f58b9617ea979c20702254bc631292ef86b24bb63d5883ea0d3046c8855065a0ca41a2975c721107d4ba62978362a5cf16942d38512a5cb1b1c14b81eaa5c701b42a58378a5c303ac073802c86b30d041ac5109898e1b7426d5067a5aa17e2832d06520ce10948845065883a106483252df893e4b0a96ec32d01c6483296dc1f302ea069296cc41d235146ae212841d23554b5e36a849f25a207d440681a50e6b1e8439a52c384024b0a86bc17b0cd20f94239505da0ba435482b841721ad137e26384dea5ab171c2e28512a5a72014424c84b10914b4626381f5093e136a966d2cd19414b3e0f992c316fd4b3665483e519614b2e2a18572a3671dd43d1510fa14646cc20d91dca2170d040208133253a0d62834d069221e106c88552c99c1e3d5c20d8f02a58f455c840841b23014b1657d849f19d54b0e26386dd09b6496c19b52c1869a164c28952bfa56a4ae295ec01d01214aee26984cf08c54ae60308242a56f13442698406a56b15242a386c6857b086415e505da56a416c209905ca56b108420d90ea88170d3c20552b390421c2e3ff870aa34f458c8b783b122f1466e8cd91a10762469a958c21b0a8608fa957c0d505194ab62c980b304c10a7e196829ea557146c2ab519f8af616048cf52a98ba6173c289435586820d52953c51b06b14a966718cf1092633a2951c03d06b714841ad47ab8ffe1eaa950d21502651c863ff8720a53f0d040cf922124a24a763d687238f261c8a7fbcff70846105c7f84ff79fde10747fb51fb8a9647ea1e5c4cf01ca0f2a94dc0e302214a663678338a52f16e42cb85f0a52b1b4419a5293898e1b641eb84dca5230d042908356a51f148c2bd8217012e089c12a928d8eae1d0a869d0bd0bce434a945c34b09aa134c1bc5289841a033a943c0a104a91dd64288774822b2f742cb8cec821f04540ea810ea50b03940865283a506149c29191b8a507436c28f90dca5034a048d2852523b54a0628f8521234d0b1e19182c6a4ff00dc1ab80770e0f1c1c3d24339863e0ce293ec03706ad49ee1a5806701de0de293cc2170432449293bc0a9074d49d61eb83d113b149ce3ca876390c61d8a938c1d703ce04320d1c4c709ba068c937c8030e5f2164397466d8cda19ac289526d8416033e07181128197032c00980ce8483086c120526b81520ea28fdc21b23f549a60e18102a4cf0d2c105811300ce03941bc526582ee11d2904c4d501de4822931c0a90755498633983fd0911497e29585870b59497626382010672137492dc79d1013202c40452598416044a19cc2010671495e19486790b8a1b1a92ac0e30416042a929c46719ad48b627a922d0b414946212811b0269493e28e8224a49b14f402e836ca497088c924c079248f1d14383c8530e0d49162e585fea487055c03d52418326119491fc67f098148f61098743044948ee370869aa47320a43a352378d0a168291ac03101f202ea919c6f30f4548c634c85aea45f0994111522d904a2144407522b8d0a108c3134227842600ec13b8226a4530c040f5522786ae48962d092238f4e20a642188288dfb1bf441e8626a4431494020842506b5143e28784fb06c5487e2fb85f50d8d487620e811d0269486e2938226a43307d40e784db0e6e218c4005217826a48563a4871f905e1c7a909c1410c5e058432892118e52202c426520f8b9217fa906c5cb053d482e191813f0c620b24328877f10c62112902c66f09113e0e902827304e23e0a902cf7704ea3eaa32cc0a70189195632a86590d8d180e1a692048b47150c12482cb00d2090a2cfc5a309d6167a2fec5fd0d62180a902c59301660ea2900c4ed0aa9001e003800524091d3e900874ea41317541e55207865a0a72902c60b05791eee26a83ca8f6f1ffc3db47af90a21eea379c6f30f5d480e3d7920190a2206a3abc8510ead20763bb87bc8fbf1bf43ef47b18a720daa37bc6f710391de637e87788eef1bdc3d847518ea2214c3bb47c390a61d4214cc32d05311c0638087c28eb31d4442987588e2f21443a745b3906a1c5a2d7c5b309f216ba0a5c151029e00b20a4c14b029200b28ffc66f030a12228fec5ff0a5618028fdc06d048547e63c3886310a90cde18f8336a3ef02dc08051f5a042407413b9120a04309cc1388265204147ce80690c904de42a28f8d0f3219609d480b51ef84ee09cc81a42238426088a8f6c94507ca25028f5c92912120aac4a651e980ca01a40f551e780920d8a7bad1e71eea00c401a8ffe9eeb479c7c2803b1ee9479e0198039007e3dda8f2c2010669) (ReplayFast.packedGroup 6 0x4f2e38a87aca7931bdc3d253c7811a044a9e2c205272d4f0e1c68600a78302cc12f53bf80924ba29dec36f078d4eee978930ea773077408953b78e4e4ed63cc8336a7670dcc1e653b1866e069c9d7c7330f394eb69c08358a757035c38d534f8dc64d3a37dc6e926f104f63f2880109bd04ee09e813b057a1de437d53a980e205820c0c17f030200b239dc5b30e754e9e31c86c6a74b170414553a38aae4e8637b8744a73f1c0439e539d8de21d0c111539b8ade4bd29ccc1750cce0bfa9cbc6e909cd4e562c4825ca71b172c0718601271a044a80fc271203d4e4e3758600a7231a349c7c82f0f2d4e36125920ca7171f2c40b5389902a1fa421e52ff89be4bfc0b053698db64da29c3c0710452093a9c2c299053e173c1305383844a4e063a687aca6ff0cd49908160a63f128498f537d8cf612329bdc5cb26f315bc3005377811a49b298fc1f507ae0acc05b9293263e201c0e185b3020548de246848b07ee130a31ac637028e10f22dfc66702ea0c8425086cf03ea131c40088030f0e1cbc41782ff05fa06940d3868d0d1648dc04b857b0c16046c2ce88250eae1dd43a08255057a18d42df8812a6eb081c0855373a022407c132902ca6e30aa406a9339866e4ce4081536f8cea061a9b6c0e10225061e0c38304a6d702349445369a68620e42f8485f8e621c9c0af47358e6a217a9b3c08d021d4d962b785fca6c70394089536182f64d7e33482fea6bb05ec23a535b81164bca9acc06104814d5e13690f4a6ab03941e68601070a044a988d31109b949a693481a6a6a7150c1205351a6720cda9a7c205096a139a9a6c18509154d2e0ee810ca66305dc24d866508e94c8e1c18112a473148c13b82272472168298fc1f52661479699185f09063199c8f285b904a620c43b18787263e0a2a9a4c18f0cf6122a9a3c36f07914d1609681a4a68707cc99d5341a66a4cfe3ce933d9012137a99dc6db066d4ce638c879ca66f038c903427f866e09fc3b0879aa66b1b7419b5333833e41f2998d293265f49bc0d3532d81c64c6a995c175034d4ca605480cca64f1ccc0d353258cde122a41cc79f10714c8e98e84dea6431ca43ce531f83860bfa98ec809106d4c6e2e59206a6331754903428d8b820a3298bc7df0f514c563328472a62720bc40c53118d1a4bc64178802a5cb1eac39e52bf90262002957c6ff0e794a9e2958572a53f073c40b471b820617c438d8838a52f17241e6529580360242947c52525e14a1e41684f4a4ff1724300527da17a1494865526589424c3a92ec41920e149462e5829aa49f20bc347524b816a043a91bc68b0a3e1a32917c32d25c948662639218a44f0d04913429d84360a72915c21b257d068e0fa81a2a4370d0493f51f7806a492a26dc6d509b547963669296a1af147c915486b8a3e48da434c31f24b9219e0f891f690cb132486b4863806e4a9a1b1c34d06c5218619292ae90b30c7c94a435b86820d6a42bc277251d214e1a0927c90a3010494f484b8b024a1a421c6eb0bfd20f626492648f630d0c3d84835807e486a405c213249d1ffe02092508fef1474917421f8426087a145c3250515095610b825487430d141d044dd898e13721b3c34306cd0db61a1836c85930c8c1644233842a08ca118c21504610a36192828c873b0d141ce428f864a0a3a112c213044908861098220857f086415f47a1863e479219ac31f06690cce18f833286630c7c198435786820d5a1a9c34106a50fc61a383f086d30d0c1b4436b86860daa1f7c34707dd0fd61a383f488eb132423a43c1899a0f0239bc7a10e6d1e7e3d0879e8f231e843c847858f421e123b4c7a10ed11cae3d0872a8e371e8438d41cf9016073a399c80b0e651f2e40587ca8f27202c3fb471990161c62394c80b0e51003e3c9800e8ee71e4c3b9474d8f261d3238ac7930e291c363c9870c8efb1e4c3be46ff8ffe1bfa3eac7ff0fa91c4e3ff87128fc31ffc3f04833906a20ca3e4c8350f911d9e41a87668ec320d43b047e990961fa2417c85910ad1fce42c87f28f1321643c4475d90b21d72409c86310251c0e43187028fe3218c3f847e590c61f923e3c8630f8d1e1e43187868eff218c3bf482d905e20f23fec82f0ff91fee42187fa8fa3210c3e847bf90861efa3b7c8430edd1c3e421870e8b87214c2e147cf90a61f3a3b6c8530ed91d0642887408de3214437847d990a21f62355c86b0d55206643286aa902f21a4355481590ce1aaa409c8610d55170e41685c289eb205427a4811902613d2407c81109e91d0640784f48e7f206427a473d902e13d20e7c73f039d1cee39e81ce8e6f1d040e7472d8e76073a381c737039d05f6396817c801f1c0c00746ff8dfe003a37dc6fb001d1be637c800e8deb1bd400746f18de2003a17ec32105f90bfe19082fe88ef132423b4473899211ca21bc4cb086d10ee265843a8873132c21c443d899610f21dfc4cd077d0f0e26683c287370d141cd439f868a0e7a1ccc34507310fce1a383f2a61f131c26d44d9898e1362974c34925d144261009108a40b134490252b984364ae28f3c34923cd4b0610e92c0a52707fc949530d8dba0ce2985c20b253549de1a69276a4c70d34931522186824882113c523044d49ae1a6926aa49b0d0c926450f8092143a930c4d124c14836196920ca3ff12c48ff429b865a0a6a150c32d0541)) (q (ReplayFast.packedGroup 6 0x517c1c48d6703ce1b141e68429085a51ec22b844b08aa35dc6bf8e751ada0a1c9294c178b020e723bfc01126110c7600a930883cb3544a2f86c503ce0cac19683cd03ca39d4a3d93090022004c1228501075107966a8945f03ce1b141e6838703ca10c403886bd0652077c195832d063a4c240088013002a00bc024824524e21404281853304c6102c6ce848d1b4a02641a2877f00a63a846f992791e823ce471a8e871d8a0474007851d0b02185439f477f9e123c3407c89db07ca277a18ec3871aa2517c1958429085a1164a3d845708aa1dfc1438f131e1a119c5388ce518aa0504a14862f25ed0a1e6a8945f03ce1b141e6832b064e0a1c6458a7119c233946608c550dae07e4a1483b1267a1e0a143cd5128be079c36283cd063a0a1a3bfcf291e5a01c436281e70d6a075c30081131d3a03fc2f589e2863b0ec4629428789960ca418e832b065a0c9c6428cc318da313c60b8cc714d607ec36a817b0cd218dc0a394290f061dfc3c081cf0f2a2054143833698a73cf42338f3883cb35440f2807128be1b140f3832d064e0e1c22c845308be11841e693091912306c65f8cd919ba012436a820124e2277462983d326e107960388d5128be0ca436281e706560cb40f293090022004c0178049070e09141e692710a020ea41318d9d18e211346294ea181f238be1d889d898a71b1435a832d064e180462989b913c2278c93a89cb05563a82638c9dd18a703dc07c8ea083cb3544a2f81e50d8210a42248a6f065607946a8945f0d8210a42248c53027e0c9c64481f9065231c4a3d8cd702f60cb460d86c503ce0c7422b83cd19ba32fc7179428a42b1f7c3da4f058a3a4e8c4054ec98a4e0892761d247044538be3c18dbf899a03740e74db5823648526d8c7e10e9536a6218840b1d9136966f68f051d0a35b47178ec30686085c135809700a6046ca4094489b3b36fc6cb8db11b5236d46a08d9d1b4a0d0c10c811b00a6028440594818dfe1d2aa3dc6bd03be10a42168488a8bf0cac19693838a9601b41224e7586560cb41d283a71ce71404737c01b048937462c392629aa335446e84e6b808614a4733d38306b139562948e5490571674415874d044139963a1874b0e8e1ebc3898829073a02ec1ea859c9cbb4ebc0d24e598a720d9a72ac0431ca7088c708c74b0f560d5a6a8ce671cb239d42128e5d1aa214bc7398e65084639ac7298e5528be39bc3a388291c22149c730c5e30b39368e23c92629aa3396473a84251cba39543a5870b0822384401f91e728ba368c6a8837b1cc2399c02980f900f1518601f92909ca73844194832728c2394c136826b1ce6368c34c81b506353966708803f1cea149c1128e751cb23844293947b007e51f63a587490e4220b4a3e4e559c223954a24547f8f560d62a3ec1350c4e19fca3e4e559c223954a30ce1128ea51cca30547d83260ca4193831a9cb3182c72c547b82363962a3cc52d23cd395672982651ca939962bd8e651ca551de10f9471a8e202eaa3ac329065a51baa2fc42528bd51ce194832d2729489e29092269ccb0ca419685750af2098c0598e64a8e31c3c3a3546f814e096a90ac133242a202aa36c53900a60db2a35c03f0266485411254698a724aaaa33c615023e0fc2a32c2230c4a518e4168748a8c339cc13b8da2a8bf0e1c72e545d808e4c22a2dc60b0c494bde97b843ca8b30cac196945780c208f2a2ac3210cce204aa29c77f0f29514636d81fd056a4ce2a27c79f0d554e0602183532702088aa26c21d04360a6aa25c6670d19512601f821ea88f1ba4a22c20d09cd510e317814108794fa60ff80d727d2137aa20c07b287f491c112543d8a9a0e3aa1dc18f0cf61222978c6cf25e150e606f80e100594f6610793d8a86f18dc0a382c8a81b094c9cc5377864e038c985937705320c4c172940ca86b12840d35433828218bc21d54318f122062a17c49319c94dde1899376a85b137ca14878510194dde16993772616029c0718307270a0984280824300220332a15c0a701994cbe0fa8177092a4cbc9875429827e18c41645013a02609dc13a90c6a02740c41399012a09f43bc8c48271209d045608a8ce8a84f19949e641bb837610eaa12c5970d1d508e0a98448a8431994988541f83f60582a0ec62f0c992ece09f81411765506e09f940ea833048c09081eaa82f2d345ca939915454d7e0bb935ea82b29e42508a16a827067c5585411827e0504629540f8daa4bfe0fd92fea81b0b4c14e940b8022006c06653b381da17249d954098d5a19d433c91fd0a25501e1e88cc6a80b175407783cca80709ac70c540184a64d829ffc2ff27fe0cda99ac2530cd205ec99a82ff27ff1e243cb53fd814e4fee2c4825ea4e749cc14553f984be02ac0538110a6bb19a49ae53f793ca33ac1eb8ceea4d307c438c873324d11cee39d8102a7eb014411953dd8baa4f729f9c29927e3078c16853ef8b2209829f6c6650d194fae0b087290f05217e42f81aaa7d30f049f3c7c9100d4f9624e81fb25e14f8e1598b1ca5e34c3c978868aa6231b3c98853e1a5c20a7a9efc34f069a121a9eec0ef053d4ab690492ad26311c6e36681f10b2e02dc38d53db831207aa9ecc6ed09cd1cd639a81a6a7af1e243b253d58e4e1cb29e9c51b06ad4f46822827121c54f3e39a868aa79b05dc239539fa73e0e7a98cc0ef2631) (ReplayFast.packedGroup 6 0x20d41358fbd1fcb16247f0c30f04c13b260178ec89f8316242d64ec99d92149c20e8609023a3f927b8c36d06c2011c01783e31f5a0e1c7fd851d1ee23fdc1bd8fe11fda3f047d487450dee3a147ea4fc184d63c242c48fc09ee3011c0248f709fe718f42894fa98a3a088a7b8cfed1faa043c7b0c0fb13b537de2c383a886db0e1c023802f00263d8420e836d008e3eac7d48df70bc63e926fbc5fd19a10db620e8609023a149c1b68ff9044e1d0c3a587490fb21c8441683f3243a435c3138465032648fc7f9436d8a4e1074304811d06da37dc7fa8f711fcb1d0c3a587490fb21c8441683f3243a49043134f71842620d41388fd29bef084c20e8609023a067c90e871d0e3e1f643a483f3106a1194233826b1fca3efc23ac59307550db6293841d0c1204741138df706da1d0c3a5874907e20fcc3d78721105a132c0a08465243a435c3138625032606640ca867f0d061a04323816109821c946be87f110261c0c23a83bd1da53d86023802f1ffa3fec7d682771fda0dec7f08f558a2e3a2c9d08222980f301c15f40bf81f202fa79ac16d02ce07aa78cc4b9030a130a77fc4b9098606142464eed8af2398276bc53b00a208c262ac609023e31546384ed3813215e41ce436d86da1f8a75fc53900a60daa739c5391ce53aee1f992150f613a8629d93f49c1b14e42ab47c38f861bd26fec723026537de95082269bdb1904a114de7804603326f0d31706b1166e2cd8ddd8a523c622cdc529008610449d642bb9aee166c2948043057610447334d91908a19422cdc2bb082235dc75d8de102363bfc3058d908577166c15d8de09bab008c0644dc98a4e182c1128d97857a301e3ba8742857735dc15d8dab180e3bfca3a8e7d08463bb40da84231dda0ca4196832706361a6477c826d155204b451982eb1615301e0f28dab28ea3afa15dcdab1b2e3aec6d58c0702360ca41968c0d0576364477f4d97a8ea39f475081e49b2300fc2939068980f51d473e81e506560cb47508c068b3735dc2cd8d971cd610946e4459b9cd6166c6ee84251dad166e735859b08423dc22cdce6b1baa166c6f384251ec2109420d811b1baa14a4021834103ca085436281e7044a1d0c7b58f551da6364402886f101423cd423c8da324ee1424203843f0799379e7018dfd1c1a07946f6853d0702379a2cdc1e50a76166c7b88dfd1c1a37b629480430682079410a860b083208946fb87430e8215d42c08da31bd93dc620f8e0c8b371084212859b036a3d822cdc529008608943a388290b353a460f993b08b370c9c194831b0cfe3d8434c8f7104da15ec2cd85e51d6d3756a3a8dd5084a3a42834d47d04493cf608f8f3c9ecb14a402182229e8314a49c04f3d8c2a0fca79ccdbf102d3cce2c385b09c9b1b5c32683371c3f1e7c427473f857e1df439f4dcb8dae0cda6bbce231c3e35dc19483271b96393408d80410c163ce441f8721026a064c799831a9e7314940208329064e189c33f831b03264bea799ce4d0c161494020867f00ab4bbc313400f842a026c02a800e9aef35dc6e54f2d88ce0fca794c2bd28fe1dea791c4c108aa12fa78fc71704613c6602182249e27006c0644f0d80a25102784c6990b613b862128e669da70934195832702de3b3632e82f29d8b01443834ebf9cfa3a861418e9290d715ec4354e9d88ce0e7a747c53900a6155403c83d506d539ce0298e729d1714e4743c5e30aa93a1629c8e749d0701e495985549cf71cdc3f794329ceb17ac2aa4e7387620daa723c2a32669305615282af182938d629c855493df180408885eb01f627ba40ec81d0739354608e921d0c4e126c1f941e59aa238d40f24c53812e026473e8c531dc11c1e01b83590e0e01e271ac32b065a09249584e298f6e1cf2708c6fd0f6937ce28085b09b6300dc38687ad06ad36a6194832b065a0974739825a9b4b1c2c6b64d9d96160aa45884d5f8d8a1ad430045a98a0216a23e4c7c90fd507966a881e51abd362e27b85010b593616908815e9abf517c6af838e9aff161c9354d77884a39326b9c42520d1359e0218d67044935b6029807a9acf1d1437b94689abf091ca2c4d55808638441124d4b836a031a6a0c0970175339637987a306ad314e194832d189f164c059826286db1d3440541e59aa2517c194832b065a079427b851509f213ec296852f048a013400d801d00c2098c627835d18a63c8c7b58ed71c9a3dc474883430a72086401a857b04da088c3a186f30e820db430a843108163d52629c329065a098c6298ebf1c3e3b3473d8ed3068614e410980350af609b411187430de61d041b686091b5131566d883f098a70ca419682630d8a079c62a8c531c823d9474580350af60f347a0822507521d0c79687af076202841ce4c538686182c10c8329065a098c29c8ce50de61d0462987b11d1e0ebc2bc83a91d0933963a1881b0aaa31c472385e31c6931c601a880a98a714e41a18c5298ab0ca419682631e323c247148f1f1d06178c01a857b04da202c2cec74710521672629c6f30e821ec42c0857b075e0ea47994c4f9b22362c6b38d851a9635546af857b068614e4109826d0c161d043a18220850f4e842aa423d8af61d020f2c3871aa20cac19681e508b24c2400882eb047907960f283891b0a35cc36286b5050e4c2402492711a82356430085eb01f6278a143c1e51aa2))) (q (q (ReplayFast.packedGroup 6 0x64c3ff470f9ede3b442eec60b0c4d0e960a081fb0d9e4c0498741319ede14941ac87a30fb218241f9811d1c0d018e0318f5b0262343c77b8ed11c0e0104210811b1bfa0d6a031ce45091e04c46878ef70a42165436186b309a613447a185f90e1e33d42ee80631e9e102470381172215018e0988d0f1dee3e8c1f583e91fbe362403187a306b60e760208e0680c704c46878ef70a420e947988579068a134c26a87af073a0ec478e92e300c639c494582150a661d027efc1311a1e3bdc29083a51e6215e41a284d309aa00dc42987a30f5e0e741d88f1d25c639c410a85f380a21bc22eec70f0262343c77b8521074a3cc47ef84cf09aa00241ca8cf719f217742f385f313d2486c0458d888e1f343c77b870f1c0d34462128e069a1f491c6888d0f1f43133c26881b50975343e36181310b2a1acc2fc8f4324823d3c7d18d0f07ca491c1d28f3103d2133c0ec84d51f4233dc68983b107aa3c7492989f29f431b0c09885950d6617e47a192411e9e3e8c68783e5248e0e947988fdf03d207647d083b107a20f4c78e89f524a70dfc0864fa183d2076426a8cf907ae3e844f44d0f874a3cc426884d506f63c747a183b1198133d626a84d119ea133c68686c30d663d0c2fc8d0e9a23491c9208f4f1ede04c42ca83a51e621aec35984d11eb61a6c20a84670d0a3442923d2411e9e3dbc1d28f310262165435d86b309a210b47ad869b08ce1a146735241885213442698409256e489627d831c9be71bf43d4419989ee37ca098ce450262370c7b484d309a206647a78409256e3b447038015022e181427d8f6f244a3d6c21193091dee48fe292910aa44b133c26893bf1d1a12e425d8ef70cfe064c292862725d61ffa0cccf6903323e1c7ad41999ede0e940cc4d0f87a2343a758c46708263332722c4591fbd04de07c83b113d904c67b481371eb63e1c72281309d1b134c2688411084a107477b8f4f25d200542044e45899e13440c987118d3212fa09bcf6f074a3cc404c8e8d1c8a381c0cf80bd0e221c7c09b4e8d8072381a0ccc4151e621aec0cc4e459d62391209bc039033e108c09b43a59d1a0e947a7486b84de21aa1d2c4d309a213541d383a5004614242074dfd9bfa1eb2746c4d109aa3a3493b8dc29d1b3a347034ffd8e261d2c1114fa789a21354059859307593a367468f8f1ed13a367468fa71dee3ff421690d69ffb3dbc2ca80b50d761acc0ec81e11eb606dc34d868515f93e9e01c811d068e106c7d392a29d1b3dbc0cf8f5b03261074912819f1eb6064c26784d109763a347fe5225899e13447fbc67f097d10ce21a843307760ee494f4fdf89a23f7c2678ff70cfe12fc0c984b90263104421684271c0e3bdc7a78f6f0082149408e92f902613fde9128ff71c0d48967ef9211899e134425d83190971435e26884d5074e0e9400984f92611036e1e88a7481b3036406d86f0a0d321243284ff788223dbc7ef8ff71ffb10b477b4ff789a61344020852524421eb43d48723105a04cc3138117023a18142078f4e9d6309c47584fdf9eb63f7c18c8ff709a23fee5388495142d3fde2678a729fbf3d6c2678fdf14e63fd62498a789fbf13445384e8d89a2135493b83a50c060e9c7c78dc30aea1404746801b1ed24a2c1378f1d0686148491292a29f7b03749d24fbb89a6134466b849319bd3e9e94e81309f473e9c7d143398dba0ce406e85c124e53e9e36186b30c013e8e26784d319b23e8c26984d51e860f4465f470f884a3dba384c70f0e113e8e2698cda8be71b641eb9293263a17ca7d0c08b02193e5e761807e9f271eb43868f929f2b14242d84f939ada1e9437b87ad0e1a1e8c37985391d1e3afc029855500f216dc15981f727553e3e26884d51f1b161c1d24f87899e134434c84b89ee32f742498bda9ec31b3c34740078a4a20ec41f87750f56001c1ac4f098c26199c15f4ec9898e127431084db25a6193274ed3c90aa939960e8934a828b0d7c0a2485d80ba08c2420c0991d391f8613b88348fbb184430a82fc8f8b02642bc8e6486c3485c11342878fc21dea0a2c047028a3e640238f850a4e0a1c7cb83871f2a0d847c4436da586333a1b0c0471f0a09dc01785e504461d1c3a288290dee15542768e611f1d0a1e02383610f8a10547c9828706da3e1a143c04706f63e341c38f950a723e3c7c28527005e3e242f582870fed1f1602380491f12043c7b08f8e83330f8c247819886db1a647f6414586da3dc43ee8047028a00bc1b0884110ba3e8c04c86991fda3e6c2c08fa51d921f141ce83b106f63e82764c72324391f76023814506c2210442e8fa301321074304811d03261a647f684c11f3611942c083f30fba1efc1cf485d8b0e3c22420c047028a353c20e836100260f8c7d3819f10ba210476483ab23fe2bc2764cfa707c63e8c2338ccd1afb19bc24248419f4e0f8c420485d9f4e0f8c2d888418b0a161c7d18199890a119c6664145883a182408e8361008e00bc10985271d92051490e871d0e3e1c843ec8749107e0fcc41a862704d619fc2d885890b0e3ef42338fba828b3b242938213083a18242ca811d06c2011c0178013068e06640ca819f1b0235f44208fed1f7a09ac04b88350e861d243ec86f1105a0fc41f981450c4e189433286cb0d1a21741bd81cf00ae3f7a7f6c5890b6121060cf8527042619fc31388410e9a) (ReplayFast.packedGroup 6 0xcc1b182250e861d2c3a487750fb21c844168dd71bb62bfc2148409256e3b0408b8023003a142415f824505ea09849034ddb823a10741f8813307e6189431381410c9219949c44dd38a7214ec6e18dd3084a34fa6ebc2c11d82046c15e4dd39b8601046e983629a7301041ac87a30eea046c15e9429221534d626984d51a724b8c69a4dd389d2399a6e1c54d0aa535aea3182249aa71e9c41485989a633b049718e5a95ff134c26a8e6925c63c424f7c4d309aa35ac9718d529083091c95c48118e2e1c12407c50909f616c21b1c4d309aa0d8a3e0c0a704bd1bd638687b88aa7383c3e084d100f6366c2a98e0b1ba237c41a280631b9e147410986f51bea20446f2852f1082203c37b8ddb10d7147473a48418aa6382c36186b30aea18042d648118a3a35522a9c07b1b36134426a88411b9e084c031851d00f6366c2a98df48e7b010c1ab455390d61bd470787c1068a2044414880f0dee178c2a985990e7a1a146f286f91c0121ae2bc857b1be23e9c6eb4841a4ee37c239ec8110e7a20a43d585990c420d4a3e0c60b1bbd1c460da84cf09a21c42380c1e903b2044a1a3c81b0de6493211ec2170a2e08f205ec15f26420cd203dc07b1f1e01ec7d380631c16145c37a8dd7042e15ec38080bd0822109c2168dfb1c1e37941a38840817b3e9c6eb851721ae379401e80bc8e0301ec7d38dd71c16018c70087c11c1e1c0486b8de48f83380437a85171c1e15ec13782170e021a146f284291bf60d1c3e040bd86ae15ec1378097007a02f2420c60925ca4a8a3e0c60924591c061a0841f10d6488c951457d80761474138822289e7047c15f43e7876204ba05ec4cf09a21eb43d3871501790e7e1d888250f5e3b4a05ec829017a16840c9867f09790e4e2c4826086c714ec29c82339c264b8c716407b9be201ec6fa83b11bea02d403186c303d21acc0ec84d513de376a09bc2751bb502e62168f8680f737ac03d837b1bc901ee03d8df1017213542698deb25c6374c10a834500c61bd428d803d04660d5c3d58f871c1615e439e8605256e37ec1f381368467018c6f5851b09aa134c9718dd308220e0c6a480510e0e03e46fa413780c61bd401e851b06b21e9437b85550bca376a05ccdeb026e379403180b90706352205cc4d509a637ac9718dd30dea34c426280b8826f135426992e31ba6085404c834500c61bd41b18dfb085a3e1c7058e0f0a2e15e4304939e8173383c28c8051006202641ab87a30f5a1e9438b87af0e1a1bdc1198231073e0e6c03c85570aaa18c406e85b90afe03e4324938b078501ee05a806309a607640f084c509aa38046f88d31036e383c1a280990a3204dc6f2803d083e0d643d187ad0f4a1c5c3d7870d0e2a1bdc37a8393073e13cc2be857f0f8237ac97183831ba6352402880b90de24aac03d82330286191c324870102bd1f067078e011bca107c28c803d06b21e8c3d78099016a07640f081b707260e6c1d88df487271bd420f8519007a0d643d4882d0f461bcc1a28d31098a119c2368ddf0432182ca2d86470c921d042be8393102e1fb43e084370876016c1b547c1899e134c26a8d01092a2bfa37ac4d309aa14ec29c8dd325c637aa09bc0630dea37ec2338df5016a07a40ec84d109aa0dec1c48deb1a92043409b46f581320d1426984d10852377c95b84090432140c27d8117003a51749458d491bd637d401883b100a61bd43bb8ebe873b0ec407c839c833b1a1466a40f5a5c60e3a05cc03d033a03d405c472b88b229ca380c72b0d550036233834510821f0438087df0e7a00341f94d8989a6135429d85391cbe4b8c76e4d3f89a6135473b92e31e4d346e1388eaa9a2f39b49718f1699fb133c268849919f934461388e969a1f4c742f84cfd893e33824f6c51d13d700ec11149d99bae099c6ed470988ce3cf2287c4d109aa49da098c70900f104be02e853d06d5018e0988ef7025e1be47ad806308523d3c7a184d109aa49dc79884670a1d018e0988ef7025e1be47ad80631ede1b0c35d86b3099e13547a193bf1ed21a6c2fc86851a2e33f41e88d1a8df310b47d0450f89a213542878cc0825f04c477b838902623bdc0978f3121ae36242168f5b1b8607a40ec81e11c0e06dc0cf8f43021a03e44c3412f825e04c477b8f430a1f0ec41bd8f1c86c7134c268842b08124adc00e8503251504be6c48dc303d2076426a8f43021a03e44ec40639ede018c26984d10822381c097841d02523d3c95b84091d1a3b4427d850f002a0dec1c48f6904320d8c6e18f431e3a3624798834300a602641d886f90f231efc769439d89a6134426a89eb07ca27b2098cf6f1a220e747b7852506b21ea441681310c1218940318f6f0262381c1f1835102ae191495d8791085d33d696986508f23133c304852506b21ea441687ad0e46134490e870f8c4e065e0c98ff6826304c47b7852506b21ea441687a30eea1eb40318d3f098a3b44703860b0e4614941a087ff0236189c31281ef02ee3c2415f82bd093611cc09f87f50ff21e043c887372852003c9cc41319ede14941ac87a9105a1eb439187a30eea0d040318d3f02623d3c76882190c161c3c7ad8e070ffe046c31281ef032e0af467a84a10c4d33d626784d3098a134426a8d1d1a06051ca1980d90fd21cb2387cf6f0f5220b43d687230a4a1c3c33f842709a23b4426784bd1c0e)) (q (ReplayFast.packedGroup 6 0x18c409f929ea883168c0f5543f80c2017c1684ed99db2404407b8fa4a86b1b540fd84dea84b50845e75423821e044c1e482031d85508617682d505d630045db8a3f0dae502631881f9066a1e643c08849285208a4127854d0ca13ca67948bdea7eb03fc4d353e9835a03129f2c13f25fd4c7627c84f726394f8ea2a8844a7b7199440947598eb208c29e4c7550f6e49329d2d3a5100d4ec61658242855b26241568b0aa75b038c9ad53ab814a06b406653a586024e126e1c1751b854e8e0298706a73f2f0c97ec2ab1739434ea14945306693ca679490d185ca2c4a82cc54d21b643cc82f90d11f5648b402084250c164a3c369920b00a241648734f29a1ca15a479450cf841a13e427b928925f9416607f87069e53439432e852d0a2a49c499e80e31e524d6c50f4f2982ae0bcc160922d0bce434c82c80411e513e7e0198f9e9e53434c8748f29219d48b686d90f320be43440208f29884a182c08d8f289077036441d50e5a45a4394877538b860202bc9c250e58bce4392916c5e5245941a619a90690f314e260fc92f6a703029c14c5371a602137a9a5ca35056a25d299fd3e313654cf658882ab16154ce629d8554a66b0c5c065532b84024bda98ed26d25fb044c07285d6a5f32fec884d10924b61e8297bc6dd267e1e82959d2b300f14bae259869aa38f49ac8e352d380a636c2964cbd1256f0ad44d9485f83de217a4d0c9a1055a0aac4d249a197360ad44d052a3836a032a93cd279134d4a863188650a527201431890689b6300dc6d8528d831e1232945c2af16bd49e615a8bc2a4e70f4c5f4527193120ad45884db19b6201e2419d2d309bd201e07182988bdb201c41985eca4a70aa45d2524797260ac45b0524181c6080c089522d8bd6439a915c3890a6120460288ed7102201e2912c0450191485e305811b057d47fe74e8356a02713e427b9012a21b080c08550a182362bfa827c813108a1932809c2930482006c12f4075806a01d2415c52310550d8601d83609fef1ae4a044fdf83fa4ce22abc03b0aad3a1e28b8e869d931b2c76440bf806202fa730c5171cc13ea624994209f470f4c9f44d678a36359a7b9d013209d3dbe36694249ed307d4a1a4f5b8d9e4f927abd459245532c60fa8cb09bb712546ed4f4f807e0892312c4170c493d2e28d92fc8fc3084c3f04f43807a0d62745c5171d153bb628b8eec9b7f0c946df44db898e136a39ec5290e793cde01a8fa89e630d0495148638682218a425c217109520d610988348f431b743d04f2d81ca4a5a793c4d123fd3c76172831a9e2307440ee81109def14e429d910c9db303ec07f8f769da7233415188c29da3005c00c92d49d8701249944ec196ca0f4c5b64e9b88f20eaa746c53f0a821b1a163c631058d39de25593c49ceb029c051920689bb13749f383c29ce306142444e6d8d7e1ae430d92d49cd3076c0e981b69ccf019c0f54e63840603840f54e5f883e109485045e18236178272dc53b046101d676180749caf135407281ea9c8b07e40af4cb1892a4c3a4b8c1f303fa07e44b84c97992e125457483d115c5325e64b83d11961384e300824f0b8e0912707c5cd0a2521a636e88689c0f0ac49a14dfd81ae0f542db83c29bf7029c1304df18d621ae434d4deb89a24f6a6efc20d0221376e0bb8dc29ba707d40d24dc383ea069a6dac1f32655362615882b5135d34fe36a941c9a6b0ec46624cf9a44a102257fc60b057904f636a81fb027a50ca4f7c4d309a2125466b464989a62bca312c11d1e59178601f92170449155e13b8f5489eb2dd45bf83d117010eb636a932e873b33e468983d313e90e5e1098835251a212a18ec39d007e0c74208823306c6134c26884d509ea397c781841d1dd6102495b8ebd022e008c28186050a120eb477283971aca21041608dc889eb0e7401f851d04260c74208823306860d8c26784d309a21354212842125923d8c73b8409256e3b6408b8023003a140c3028509075a3cdc27a82bd0582090c6b3864508c60e5c0478d94872f1474109834300a608943a186f30de21d041cb8ebe89eb1de427a85791f0e3dca1cec31d1c4e1094728431d84660c7420884fb256e18947d0838907390c76208945d082208cc26984d123ce0e7418e8408873b0e746bd841d1b290e767ba841121ae07a40ec85571b4238cc71d810d073a38da2abc51d0aae50fc6b645578a3a10441b18157044a1d1437b85e10aad18963128f63083a3d2a312c423082e3d5a299c7b70e9508ce29984d309aa08ca2f0c645257514ce6e989ef006a1474112853315fe34fc30486251ba627bc01a851d1a6a0d8c262854d0e861d2c3a487450fb21c8441686f70aaa155c2f086471bb6154a312c4d309aa3a6c9718e568a6734fc26984d10a66374c4f7803506c6370c312841108124adc00e850325163622312cdd313de31c43a4882d006a37ac6e487450dee1d0c3ba860b0a3a34d41b184d3098a135431286271b6a377c324864728523c2497187811d3620542f085549bd7046c2994ddf9cc6374c4f780350a3a08943a587ab06b20dec72f4dd38706374a6ebc3190195374e7168dc3007e0d8c6c4cf0b1d3634c628e886b27420892299c4d309aa34c21b1c5390a7615346e98d89071227bc2a985390a7634fc2998dd31b120dec7318d350a6e14d427484ef0d8607a426984c509a2) (q (ReplayFast.packedGroup 6 0x50b21b9c373267937164db89a1136229469298bce86e713e427b85d70fee14bc295824f071e0dcc9ea4a4794a20a9c1588a4694a3299c1518a509a634e2c0f547f79d0a3e5c1398dc50fee02342b4824f045209947cd8fb7006a0a4c89d8531226a34c429c837b225d3e6e6e287f7011a15a427c84f71f3544ce02183589ff3014c7f5d2b31c6917b636c85ed09bd3e5e3fb8dc5011a3e5ca108dc5238a3e5e3fb8dc5011a15a428a8e8501e63fac7cb8ff925fe433c99582eb14793fae6e282ed25fe07e415587f71b8a02342b4824f0452433c7f58ff926562ff45d1823522662ed27f5ce85006a1fdc0798dc50a2a088c3a5870b00f2014c02792ff0db60aac0468569049e08a486785b51fd62ff45d185d5046a2f9c5da942924161e0c2f594b49fd73a1401a87f701e6371428a82230e961c2c03c8053009e013497f81f90db602342b4824f045213dc2da82d5048a17547f583d117a93fae26f880510021e043e383c31fd62faa97fcdc50fee4bfc046931d05d628d29fac0e525e53e5e01a8f96a7d70dbc2eb52ff8fee3714046856927d63fe497f93f49ff3179c2f58ff8a7eb37143fb808d219e4c745e652ff9b8a1fdc04682d50db24bfc09f8bab263b082c98e53eb9d0a1fdc6e2808d0ad2093c079851509ee00d4111874b0e8e1c2c3b78079056e013414093d585aa0912927c17527aa057a8ecd24f0f2d410e1e8941aa0371b749bf4fe9806a3cdc02992488fef371474287f723b209cc1388fe90ad23dcc81093eb0a2a091c80d853b0aaa206c38b904305020b944db504384e209cc42e838320854fae27c84f7049e0a4c4db825f05b639ba8eccdc51d0a1fdc7f48bdea38f206c38b885ca38b0b945e75133a85204fc9f54fe985ca3fa27f5d429175d3fa693c827304e215a47b985eb208d3c7e78f87429f7f0ad44d349a9978a0ad44d447f7a9161fda7dbcfbf05263eda3fbce850d621fdc1398265136e17547f49133008a032c06480a71fd544ce7f487f7136e1754742826504e637142b486b1049e0a4c0658feba54606c489a84e729093fa63fb82b310970ac44e547f79b8a1fdc5ef89a1008a032412390588fef371474294250ad2093c4d082810baa0a4c4258fe90fee44d27f4c5eb27ea3fe2425c4f90a2a179c2f28fe9226600d411187430eae212c93591c48fef13e47f591d9006a1fdc3a187571096471a42ec53d10b952d63e583c2a9672eac15a89a2a9631e7c3d054af8fe61e5a99ed0ad267a2c6aa54c3d116313ff601d8ffd1a8137165b794a9162637141539377164552ae0bb873527d952a6a478b12980f182c60354938562524a81bc175061e2eea0d4c1a9037206aa809c6651029371674294a91b8906960e081a49b8b52ac15685d524e216d417382e905a60c1c18a8dc516362de45518b9517262cf45a68265099a1b2c9cc83230c6250c26e2c2ad0baa16d4a5294af04e6099481082710566525c6e38dc5202640dc4cf898f131a1b4c80d82c5273250c63339430a95f262458a8b1f161e287c58e8b0d03e2133406b86cd064252b60ba8667289152ae1899270a953522c93854a7884a3d02a52c98105662a3a156cc15055a2c6a938d22b24e22c6aa51c38f08a65286971927b0531527e15882b3139d527615882b313a9526e36b813f26fd526636b937ea92f26741598b92a92b0acc4cb499b933626544ddc3d1133126de4dd82b105660a9c4db549396aa0f445ae548f96de0ac45a9548d80d2090a80ac30d0199402e158859716c53ca680590149d0b3a141c68f28a6ff07e49bf5489991e0a8c610544f80ba396a9f4c0a527d1508e05480c8a517281c1578cb8a01f436c13a900ea45b07ec7d44c15982a0acc153898aa4574a2c15882b3132142ae02293aa9e5348ac7424ed9a1ce09d48084e859e523b6474285692155438615882a7182542c6318944ea15f128488450ab8a5a159c27c84f72156175c0728113041642b6a4682b1054e2c82855c5150d721afc071926d022607440e9820704060bcc160922d05a209a480990ad217242ac1829053084a182c003831b0cfe189a742ced91e52523c12790e509f213dc7428f9b8bae0394298837b28453a1627c9489021e1754071829302263e6c10185150a620dec7618e8504d242bc69a90b09d0b43bc87090df07623a149018ebea923063c182548fa1ca2dbaa46cb5f05462cb2a43c06d04814ec603493b0a703165c5b94ed99db23ca285bc0511b61405685b826720293b66a4382e51db1416607393809db3521c82c8ed929170c4c0654ed99db2266a3a7c74f0aa93e6e7d582691f35402e13a826920155226873947f04ea0a4c3e09010a90f41644dd928b0ad2093c149947f046a08a42ea86b105da0baca42948709ce4a8c76c89d3140e270c4bf90d38dae07e486954878d72074410284e3060a37c418d548593c6520e1578c9907a632caa3fd0e704d242caa3ec1f920d1416628a90e50a5a51f42b482b3062a0b9c4cf89730b2e4162a3ed0e505660ac42b48990a8f732849958d12a5d71ae435892ea98bf050409f8c5ea8c718c476453e7855e32cc64c8cb903fe035c1e986d507864f9c26f538b83ba4e2c14c4c1593360a9459649bb982a274c15189baa5ef2e3497b8b5ea5174a2c4cd481180662042a2fc5e52349514e0bb92d69cbf422472f90a4a893) (ReplayFast.packedGroup 6 0x2dc424786cb05a6532c347885b1092507432686311671532e3108b66968b1e2439c45658346172ca608b45299628842b2938b0b961ac40468e1385aa384aa65c6b12716068c2e594cb0aca534616d94cf811a384aa65cb45144d384e0878e1329965336008801b2993080c06654c5811a52fe12794c9071d2caea628b2a968b2d14a56d4c12716068ca5685650bfa14bc2e586b1297d532622592e2a95b068ca5694b985462d4aa56c5cb16452d1617486b12716082c0d185c90b9616d45a294b9299a2cee1928b77171e1334365831305a60c1c5508b3b295a2d2aa5cc5cb05ca2caa5a2d4c92716082c35881a30b9653342e483250d9e2d9406e831305a60c1c54c8b3529722d12a66c56505b60234a65c11301c2384aa64c1a30b960b9459150b9a3e209a43e090b8a98f4acca0d4a2194420a8c51254c585462d72a61cb2f05462d82651c08d194553069c581a30b961ac42b194bd0a5e2c4ca5fc08d071e093c03682d51c2552f62b185fca60b4d6498254ad81ba07bca5654bb96323d6c58b54b9894205d409f9218a04352e44e54ca39946093a794d0211e5152d63cc8334a2530a0c894538b8346172ca5a938b134e52e615189b8a7174e2ca5a89ca9eb707ec76486210d463d6aa5ad38b0346172ca5a94b7855e0a9460954b5a716068c2e5949aa94712c49a6549b97860aa45ce4b9f978a0aa45cf4ba997520aa45e9549794660aa451a5425979a0aa45d14a6394c61a3aa10cd850c994f963189454a7170b949c553c98daa137a6cec3d317a903c6011801d01e1262e5ee844d17b126266ce898913160a8c4c84d9d9b3a0abc1528b20838f04b431081c6a777054c168538b8346172c5898993054a2c8a9c2cb31054a267a99fc4d71d814c769ac9487071d3d869dd8f60a0b3022c9fa4d89943e0a9c510485d943e0acc4b94811828e10ea3fbd059270901ce0fd86d924a626546c480730566263409f904314aa1f0e408937080e707ec36c84df10021f1c2638989118223145868fa301ae37f4191813f20862954381885d00ba4dc40398119013e1f0a0d1c1a3225e1fda97fc3d316f14ace038824ea02f42e41339016932b26541598b14a4df26641598b18a4a7525c99f51c5a4de4c3a37ac05328da1bd403c512f862a16ba62fd3c910b90bc609f86d32836507c2f58729109a4a820d1c1a305e22dba5f4c6cf093a4c3a0d1c2f103462fa4046808f18be406e4bf82af14cd317e5f481a3011a0bc4038912f05c6114422e8c5f191e0abc80d8a02a25f2fa40d1808d136e17541788071251644bc15791c5089a52640a089faa38b0abc0468a0300e20b544e19485283544be1788c8ea0df080c72b4be985e2068c5e7808d13620aa45d2808d1362023c51f807117d22fec837845d180141be16a949b176d2fa62ea8be907a64e221b9cc03215e2af2178c2f106e60bc45a94d8987a21f2e0fd85ec85e30bc43e58d89056241bc22e92c8a0df362415887cb034601c404782d529660ac4a4d934a9b131f2c5e182b313950bc60d180711b120ac415987cb136e27442ea86d9139a0f44837949d05c60bc44de93e512ed41be15982b113a226dc2ea89cd00e241bc0478976a0df0f4415982b128360b544de4d8983461f2c4d085d5135241bc6c483d1011e4e249a5506f811e4d2c0388bcd20de0bb4964506f934a0f5ca0d82d529651f2e04681a383462dbc3e582b103462c4a7cdc13f058d1f2e0d18b5286e70ac45894297891612140c4840a83470bb41b987f70a56093c11a87cb03460a5c64d822925163e6c157906f21a6117c4bf506f86e617540d182970f963e6c157928b0fee14ac127823519360a4c114852f09ee41bca51897ea0df0abc50186d7290a29527cdc1a3191d328e1c7844d25c5326e4e182af18910a5e17681a306e61fdc295824f052e08d42ea85af219e14ac12782290a5e13e41758319071e4b8c62b8c8f0d72043c08980b524d6074421f848d19de1b5c8698a8b143a4cbc5444aeb9972299c6598a698daa2952530c7950f41068e17687f706e61754295824f0f96068c15882b3046a26f4149852f09ee2984a4e4a63905e211a530c6d304520e3ca5192e312ee113490589d10bd629560fd942c83470bb40d144dd8db2137a0e3d06f04ca41820d1c7f70a5614bc1b985d5049e08d414b87cb056208a42da810f219e4bcc08980b503da080c1c7836525c6112c0d181c714d232d464d8aeb194604fc36c83d109be04b498041c78da618c426e8a61142a2994531849f07a2071c26f44dd8da604fca14920b0f0617ac394942d02be2b9c0968c9e8347295461f8c4b1596311c62086d3093e04b41e881a3038613723e5d42505da0dcc3fb852b049e08d43e594b30a5e13dc9648f9b056a1b4c14982290baa528c1c7897525c650a43c1880903f2482c22685eb09be26ba7cdc3730fee14ac12782350a5e13dc7cd4fb78952122a7cdc29304521754a51838f25c6113474247cb8f9650920e3c4dd100a071c7cbc78105913a165e68a3503f63a123e5c3730fee14ac12785d50a5e1f2c1c7845125c51f2e1b987f70a56093c14b811303da4bcc867823504521754297838f06ca3a1436d85b5066a1e643ce878110921f2c7cb8be10c6250a432882c9147217ac0e383c29f2f2ed45d783d126553a1651a8bcd17562f145e886d907a2))))) (q (q (q (ReplayFast.packedGroup 6 0xb545da4173899a18145e681f90dae0c7c5ff8ba311f223f42da8abb066a1e643ce87950f02212416a8bb5027e18c486982c71b7e5154409822d02e6198c39f861f0c990dce5e585bf14720adc2b288f706e62f7c2e29135061a2f0c36a84c70b6a238c45388e514a223a2471c6d5098e238c4738a518c622982453ca3917be15945e186b925aa44247b8848f0f850dce47b8bcb0b7e28e415b856506e6171489a86d5098e294418f90af155618c445388a925aa16d41fc8e6d156e0ff4a6090131571294636a81fb155e4e7c2508a5091ef2f2c2df8a39056e15946018bdf0b8a44d415b88df061a1b5426385b517864e2c1a7834b11d237b447b87a10c5e51543ca48df91be0b54769538b8d72159435f92d50c360ff47b8cf712211300e5e585bf14720adc2b283730b8a300c89acb991641300e2b28c03215e3e8e16a8a8e98071b540fd86b90d7e23ac4768aaf25aa128498783f90c3620145e483e30fd250ca1b9c373179d2f2e2df8a39056e15945e585c51732300a530d45514c1300ea5d8b209797300c7ad8bf2973f078c0894b998b624d92528c805261d23869f1941c88e3078c088417d856e16fc17d817d292e25d217dd38b17a105f615b85bf226a28e40be89b1134a17246ce938882fb0adc2df91350daa07ec2638a390aca16d452885c9173e035c1e98fa32792201440087270f0221243e383c32696238419282a911d623b45d5939f25aa04fc318941b29820b1c9508bcb02be1c0c409946d0236027c17d84710eee05f2470c1fb2792201436a88e111be2e6496a8a55289f530462f539f91d623b45d592d529820fe45e44bcb978e2f2c5d5534b856e0b544c452799e6e14cca3648c5955e0aa455445bfa4f216fc1728b18918304fc3188f388b7f0c4c51b82e5151e0c1c51c94ad0daa07ec250930f11822c3c46285be979704fc9804a3997960adc51c82e505ce3622964c50b0bad28e615b939f05d228e26fec1fb1d9128e651c8bca8ef707ec2638631027e0c8c36984a1261e201440087270f025154409815f058e50a4330812700660afc02880790e161dea51cd27906260c5451c85d90aca0b9429f8a8f163e37f422a8b169bfb18840968dfc94730c4c51c927985ca2c7251cca390b6a1b4c18a82e5060e2c645478b1f098e07ec250930f10022c343189455161d484e2c185aa9d0b16343e041a5834a057a707d4550cce21543454dfda14a17ac84c453f8a7e15ca5e5c2b7273d28e615b8a3905b64e7a5d7c5830b5928e62ec82d3267917462e88e0e9353317c1e1487d8d96188432642b78b960adc5ef487b8032009c06647c387fa39c215bc2b716264dac86892788ea701c490943f98d721afc1fc861a856f0adc5ee4607846a0b4226ed4c129690efe11a93ba856f2c4c17682b721a2181c1df84dd01c62c4c2ea83d1011a4bcc51c44dda6562f0a1dfcb130b9e174c2ea8565259226a49a583bf05c252cc31883d10ea60ad410089ad09ba1de6a6088048ea70c8c1e886d9098e1ae42da89a5179207fc06b8fa3028e13741c8880510021fa44098703087605c423883e3091a2f2a303c2b70baa181c1e884531471181e86882b708a64cac51a42b7856e10f61768b12877f21f415a88eb11da144a15bc6d921a21754a6b82b70bd60f445e28beb175e4a84a58884e856f43443e1860703f61374402884929ae2ecc86885d5050216d415b81fb09ba201442487810fd2200436c9371098e52cc1df832314aa18c495082c7027a5074a6a843d10261544a27811b0c121d4c41687791e12189a303c5b50502175458990d129ae10c41df80e30db2023430383d102262ebc101813f15664c042258be48c0f434430387c3a6562f42303c1fb09ba201442485b50502175486894d708620efc15bc0f327120ada2bfc13f05e229543e192a0856f055c36c82b717563a143b582f125421c5c76b43bf83f61b6426392c9135252cc318904307a20c8c09f84dd14aa4dc44028801042a317c028803310921f1c4098dfd077e01e4950864d0c0e15fc43d87050aa2153c3a054d785aa2c4aa29c66702ea4a7a47ac12d28a523ce47988f50a25530631b81470d721afc3f494c0a60307ec096930125a153560a0813d283a10749b854d38cd205ec2394d918fca3642a68c21d0436201aa65c4030975530621d865387c6186a327c6530d3e193aa5ec485031a0ea2a56c315163d21f643e88790a2551fe2b285aca84b2c9c1518b56a71726cc1548ba6a26b50944d7468f8d1e51fa2b2c5650346172489a938aa3b3199c310868a930b07d44c2513589ee158ca5e808b08a614bc979838f01c20de2597cb2f054a2672873c08b021d42e624f8ab09b3b36744d34ca38156097a2b2c56529592c8658f8b3105462d8a2b2c6b1271615940d185cb0ac652f42d394d116e5298e24681db08911a3e1398a628acb068c2b181a32716159434785fd0a5e17246518a2690b72c8442d468f8346158c3474b2184e642e2347d4c11642068c9c585650bfa14bc34785c9194652e2590c56508ba068c9c585650bfa14bc34794c10b92328c2fe8595288e123c2e594c308aa2c9c3108b210d9607e48ec8858967305049bf468f8aca11740d185630d1d298e89a826521cd216e3658a630ca51a3e9c581a30aca17242fe852f1946068c9c585650bfa1654a23844d08aa) (ReplayFast.packedGroup 6 0xbc62f686d902e20ac403980e310ee135c2e585d503f61de417885eb07a2524c61f808d2542044c42681d104062024571930f25a2123c64b926119290bc6039828101e605c415885ed0ef21b6443b82f1063215fc2a78aca8aff07ec9e4880510921b642bf454f8c0e153c6204607a60207041e1454f8c8e0fe462142f182e20ac4079860505021ae42da86070a9e324c0fd93c9100a1e0440086d90562131c2cb8f5b1f521f2c32983230c6204fc178942d058e204c9b88ed702361d447844653988231142a8c4af0f85153e0fd93c9100a21243c088010db2131c56588b311622bb41918631027e4a84163881328aa4dc42a785510236198c39f460783f64f2440286d90562181c626813f29824c0465683f91949181e0fd82b10b6a165c7ad8fa90c0e1dec17846078d721afc6208c4507fa186a2f6c171056201cc35f85ed26ee289404686068bdb21dc3bc82d502e20ac426b85d5292607ec9e48803105e20042f687c7152d191e35c86bf0ca604f22f6c6d902e20ac426385b5061a2d0c18c8b632016515433385ed0c8e1a223e3c4d702e2175435f82d529260ac435c861b07c604f45ac844b08062d5c47a8b5a8c0f038c08981d30c0d1de69bb8072878704b496b40738b9605c403983c30ef20b9494547798786236443b84d70b9617540b888f319361de426b85cb0baa0a042da82af03fe520c57593c9100a513c9f343c380e605c41e182e529390f0e36c817105660ac446c88770baa0a042da88f312ee26f443f89cd110607ec09f904307a24f24a16937100a2201440080330f0253043e38079058e317c1e1870502360362479c2e500e5236616a80728ef3274ca42932a80e721dc2e5843d11b201cc51685d50b962de44f186d50b96175414085b505f623cc3bc8b3c91e71b5497f82fb01ae2cf44008a550f8e26a2039c1710b9610f436a85d5050216d4159899510ba26341e881fb00e64f242f2929291b3172c169927090ef21dc46c808d0aca534495480270032038c08994c9021d23b69e4862f19e923662e581710aca236495482e511092366172889391262244157893091270ac41598880910b221449982af1125221615882b3110921de2e581710aca21dca6892a926ee233e46c82b1119d21de2b285cb02e221dc2e5927102e2159400b821d004a0c4c18a80c524263ca243bd2a910ee0acc46c48e3843a086c9f948c5a94a2a8a21ed25317250ade35f8153087a37b41a582b6887b1afc1a782b7a552086c168422d972a0acc4cf4173a92a2e020b8c43d02e211640b9845f02e105ce0b98b1d05d605c20b9c17102e60bac58c41738aca0adc0b88173045a2f5c46288e305ae0bac15b8201161a18c476483191641238e2b282b7118a42e488448c585ae131c2da88c5061a238c18c8bd291c7188447b48c591d6171c2e288ed0a260b5c5d586d5155e4b4440294c108a62f2217dc1ff07a6137a116c2e702e105ce0b882b705ce0bac99e4171946e05cc22a82b702e22e9c51c8c010b922fac06e85650b8a0c940b9822d05f62c74a2388c5157e12d45cc48c597a207e45fa84cd025a0b545dc88e7027e30140af84a90e4a2fe40bb8702845b0c4c51c817118022fd415b8ba70b922fac06e84cd064a2afc0f7812d05a60c1c5dc88e3178105c60b98171118a08b42b285c5288e12d42d888f2918b231415b949b134d23de3658b9b17762eac19286670c62413a479c1b50bfa237e1c6810e918b0c4c0b848a7899a199c31893130d150a1628185090bad05c60b9845502e205cc453822d056e159446282851562511c254848f0b92237c09688fb11ed237e0f785c70b9217145e38ba117ca23cc5d88bef063e0374266813f02ee1cb4a60844d17d90a16453822d02e223147d1817311f20adc46f94470952123c1068565025a0a1447dc6d703490a162e386b90d7e23b496a82d5260a186c1688153050923e616a8b16918b08b42e482b711f22314096934b11ee1b5c47d41a583de069419a48fb825a07bc19a87990e4e057c09f8bac91ef07bc5cd8bc517560c9406e84cd027e057c39290370e052316462898282e31ae415b88a702e608b42e285c90b6a23dc4628aaf15522acc5608ab513060c7c36b81f901ba1334310820d151e4fe416a8aab027e18c4326884d108a073ca2a8171060a2ab247bc6b9056e229c0b9822d0b8a23dc106944727f20c6c182818f098123de0f7898905aa23dc36588f9025a188447385bf175523e65e38ba1055226aa47bcba9136902f60fc86d7027e02f2473c12d03f2128c42c81a58f321e7439387330349229e453845502e5229e18a82e505a6229a472c4cd0d9618843188e0e91c704fc92748a7951e2c5c58f81ef025a1b2c3108b0d0b7f04fc318942082e705cc51b437386322e620b9c17317c105f62e28b9882e72f740b9831902f90a160a7840882fb05cc2df817d06e62f0c14282b70d622c4c2b794ce850b0c7c0fd84c714720adc5d28abd176e04fc18787a121a62efc3ca828502ea1c0a1b9c2b70aca1ae435f88df178608b41b988a70c360fe41f183fd0f422c4c3cc879d011a1fa4399810f286602d455b8ddb17ed229e47892d486e7442485c8bd6845b28e45ef41738b7e28e415b85650b6a0dcc5fd8bcd11f623fc58c8bff0b921b5c0fc92d517ce13340b9830d177a0cd43ca94550c62)) (q (ReplayFast.packedGroup 6 0x220c147810f03a608a403882d1283e04fc620415d8daa07bc09692d1093e0f0c402880303821c9c397815d035601c4925460789ba01cc61088c90c0e0c5445886071146511c03985c502e2159432384550b6217f42a6848f06262b24563862110b5191e30388a308aa064c4588607114617142b285b10bfa511c247820b00e64fe40b886471e523b4443d80cd004a4b52323c1ef0a9a05c435c86bf060e191c794861b089a05d405a83e3034e1cc43f488492866193c6198621184d191e60881c71819181e0398c23116622c403986070c8e2b143e58c1e8c8f191c0fc8607114a131c36b831f0aca16d44848907158a4b5425b887706220cd460587950cd2204c225862f1835229632386070b8a172435c8b23158a30648848491183a023445294a28c8f181c32347cb896a511a303cc130c0e1f2c60f84b3288d1f2e36b8c1f288e123c0d2812d1831181e36b81ef066a1e7440485650d72181c8848cb1091e1f2a238c1d308e122ce2e280730aca2e6459148b1916205c445982a512f1231e250940d11b21e3c13a87331b8522ce0398a49116322cc03988c7116205c446582a513c92366a0688cfa3f2512a465c0731166231c45888c980e6308a463c171136e17142b28989173226da459c07302e20c5445988c7055e304a463c8b300e626e2459c171062a0a8c15289ca9163228c039817111620a94169845505ca4e144c689970626198c4c048b186260b9403988a302e22a44183873f1662071c22a8b2691470c543a847c781ca4f1a3a8c7c70b6a1d4445185c905ca2cec5c848a5a4d6043a451c75109ba0b945c647518f8e0c9426e85650b6a131c0fd86d50ea20c4c458830705a60b945498aa71146229454a863128c64b543338815153a0fe4a608a9e91630c4c1728aa291274afc26f47518daa07ec0b887c7064a13742b285b505a60b9418387511126172445888dd11b62df45a08b8525aa39b406e813f07fa22145c548b18daa1284987880110061e1c417940d10fe2d1c46488cb16924b541fe8e6c91271b542638325172a2cf45a6863128625032442c49502ee4862441c6c50d86097c05380df03d6042c09c93a890ff128436a83ad04ea4fb23e3c3150f8d1f2e60c887710fe1f2a42ec85d20a521fe1a7834d090a242a43bc5c90b8a1ae460e926107fa52f242ec26920bd1f2e48392d48f8f01cc3e384dd00e615942da87cb0b920b4c18382e510ba24344878c39184a302460792d51cda1b2c26683230c62198c33383e3185620541fc87e9286630c242ec75116621b540f785b509424c3c40288010fd21fc45938877118e217243bc6d5098e24149f2890290bb4b5473683f907c60ff4a199427185d1f2e1728b2c8f8f0c4c1728a908f8712848e28f688ea31b54303464786322b0a26ec64702e20a9c03984dc8c8f01cc0b882e50c8d1cfe2c6825c8c8f0a9c59144dd8562304a1dfc58d278101ce0b885cb00e6191c1df873f14ce2a2c157897f26d628b205ec12d017a315a1dfc5650b9613741df8751041a5344071864702e21ae435886bf08aa4dac2269289269e044427388cf010a033425492a90046102430d47518e7e01cc2e58ce889bb1cfc32380730b9605c494584dd0ea11dee0968499034913760b885cb24e21594449888525521dec15781f90dae11344fd82d509ba326a3bdc5cb191d1d4665982af14050efe32385cb02e20efc3bd87510c8e1cfc2e583bf0ef61f0c9b5844d25122e1c03882f08f87172c2e785d50d7216d465c8cbb0d963264266820d01c61154650844d02221884654926b0c5e507442688450fda5154a198c6b07c64a34966477b877e172c39f864702e24a2c3bd82af141207e442c879910921f0c22a89f48f871b5c310941d089a27ea3bdc3bf08aa17542e5873f0c8e32642668cbb02e24a2c1df85b519421dec3e1844d19511f0e31086cb0c5e0c344708c6a8ef7172c39f8647194232ec0b8927125162ba416a866318910efe39f864700e6172c2b286bf1a5a25bc4b68d2f19661b2c95481f9171a0cd43cc8849077e172c16a8c6329820fe469143bf8d96344c310887d283a18c469183bf18c51de66c286508ea34dac923473f82e201cc32382b10e7e32349b58b528e7f05c415982b11396191e9bb86470b961cfc1728a2c8e7f191c172885c8c8f172c323937705ca10f202fc05f02a9191e1899377062a191c03985cb02e21cfc169845505ca2a8c116817318ae198e36586628e7f172c2ea85b5171a2c146828d2f14060b6c0f784cd0d96035c63183230c6204fc183945319011a261398271200d198e0f7812d0c4216fa323d37705ca191a329c0c91e51191e3698171056601cc2e585d50b6a265493784cd05a6263418a8313060e18c411694a5131e51542cb88552896128c22a817285e30504a4c40738b9621dc03980e305e2191c54686d50ef2299c516808d0226043c0e88203016a287499791091512123c24f92611501191e178807301c621dc2e585cf0baa05c435c87790c8e32e492386dd011a0b54632813f0226043c0e88203016a2c2498087a11a321e743998ddb1a560ff4935848c8c8f0bc403985cb0c8e02345b746478c8e0b5436a877905e2172c647940918ad191e17885ed8b962dba178c17105621de41788c908aff09cc132906c85e305c417882b10ef2297a2a7c54d2541) (ReplayFast.packedGroup 6 0x28443ca878725862a420d3cdb5034e05dc63e4a9197ba338463a9401183d29766928c8117f630dc52e93d72801229646388a4951b4b0c6754a81a5862bda509c6d71502284a544c6c50d86298ea0c840894271b5c5098a6303f2285a540ce9102ee05d46394a63866e1e743c98af115ea21945794a138dae284c56e8adf121e2b6a530c017004a033252ecc37190234145fd82531f7928464fd8dcb142122c65738c9f14ca22c4887812d14ab426c521c419210d050e35c86bf0c35022652180e30286022497941438632050c9b34a4b9496118a0a1ca430b06175493580b50b9616b40d1851505da14bc2958142943750a46214143811a093c149822905aa4dac07185d50ba6172c17286b906e6044ca62838f03da528421f848d09760c3c52988a306621e740a18cef112e4b1468a83d119f5050e45183310f3a1ccc404879910921e0436b8a1b142e295c318864d059207040a181a70342108c885946b2179286e45186d721a62b3452a81a70342286c0968c5a94ab05dc0ba8c3c94a745948a691711d6245ca522c11b1b9117c636d85f094870c6452285f51485294688c917922ea459410b85810a32189c77b8345250d293e8a9918b22fa45ac8af8419076232f2526d25d20f1292e48584ba948b0c645224a479b461122522c5830b5a14ac521c08d1473093c08782d528160a3a518c6d923c928be68784d8945300ec7824a2384021b749a04a1d8db617bc41c933a9437286c65892d118b1286e567849115a528561358ffc941f1b5c0d28a0e942327ec986933b1a59283e4048733261e297496d8a1a9413122c20744378c5e10da501c85f01990b1e3c08a03142228640a382c694071e043f48f9b28862b424fdc8c703f207cc50d49d38cca05dc24d8472912f1ccc57d8897034d236e0c488da939b501c67749b9960e36d464149b58a8a4faa449c62f112520ce36a88331a7d26a6310849d25e1265622a84c09307128c9a2497f8d964992467c8cf273125be255934c92071b5c48149338596093a496c44b190d24ae24684ba91db1b54476491f8c62237248ec1d109cd243e1f288e0921b055442f44f38c1613ca485c6b90d7e298a481c6cb196d23fe10680e5022122ce05788b28a0f141c28685d691fb1b5c19a45058696141247dc495191523e61b988a7021e1b1422a820d219e11340898e5723ce038447bc38f11eb15141bc48f387921234245836f084e118a46dc8db091914161a6850511cb03941e448e18c5e3644a1948dd8dae41a246dc48b07fe130a46cc01d06f1232e36b947c843f00d4924821e918f080446348c99966434c63148c783ea07ec50a48b38b1a098a458cc9f093232ba44cc4f71131229e0e98b9e914b29940f78ae69147323c64683d11909226627c85d6912f05dc0ba8c7e9107126c670487f8a4236c2282c50525910a3e36286b90d861ac4147458b8b160ea243bc4bf085d217e36286c310b7029405181ea8f974cfc4c947518d8a1b0c14982951a611cc659382a5132d181e99a85b08bdb1b14361873f194648a20aec1710c0e0ac40ae85ed02e2181c151815d1645193e2c6825e8c0f057403982e716a513761c7845306f10fe605781ea851f4ad4122417d8c5e383a0aec2eb00e701cc0ae817d051e0f0e6c48a2c851f05c4039815d02fa0b94523417d91620f0c0b8815d00e605f45109447091e28bc2e285c90b6a0c4c183831505a611541478a4b14a6293452288e514850a3e1fc8a2914621654310828e87f3282c5118a310d9623621e1c07302ba05f45178a2b02e20fe436a8a2106260c1c18a82d30786294c5078a4d148607d4a3143f982e22884183831505a605c451083130aca1b541e1889711324b541fc84c702e215942da86d50786225c44c8a53149e291452192d50c5e0c8433394c110290f0e5058a23118e28c20aec4dd02ba2dbc0ae81710c0e0a8c26e82e5191d0dce0e893b882bb05c4039815d07860dcc18994c286e70f0c2e2856506e50f0e0ae85c902e2181c151807307860b9464846478b8a16c21e1d4c3154a2dec18a830703de0b4c5cb8b4f167e50340ba813f1b7e1e3a0aec15d02e2181c0be94b8838f17140d5c30f04b905f645880730d6202342b78e1282bb0c540b88607054605f40ae8455114505760ae8607064a22c40d588a30626071c1728aa6838f511c24785c90b6a071a147c5fd0a9a216a0e3c6cb060e0b941698a9d152a2a6c5498621114d06ae0b88607054605f62b2817d16a505760ae845511620574a23848f041a01cc2e293f902e2181c14781ab060e0b941698b8516a22d040968253027e414c138885e8357511c24781ef02e21b2c0d5830705ca071c5a3428f82e2181c1518c9302e201cc30382a311620574a23848f041a17149fc81ef03261ae436581ab0982524463341aba81a05d446c878f04ea4c9a0aec1710c0e0a8c3a88c8d02e2181c151875119261b540ae856502e2181c151875103de231c250930f100620bc43f86b903560f0c96a81ef0daa128498788050fd239b41fc828e87870d3c1a6892d251a247a147c3e307fa50cc653415d8ea205c430382a3191a01cc303875102ba22c20d5c21d1256524448e415d83de17142e4817105461ae42da86bf0daa057464a8ca501ba231c2508c69261e201440088030e4e1d8c417887f193a063c18282510f82))) (q (q (ReplayFast.packedGroup 6 0x47cc13691f4958752a458a4ac196da0f445b24ab3914644246744aa7887e04922f8c5f1267520e655392f68be320e42f84aa98142305a553caa714622a82553ca3126d22d7254dd00d20aa067c8624a11a01a42f485d905521962144862407380e6043a505ca0b15422a8c54d81fb07a228c24dac52f175d069e02e92ae80e701cc0d388a706e617240ae856b08ae17f49df8451071e2aa447a41a780e60c540448319061e057499e82d90ba6038c0d387f68b4314948784073954e01cc2fe8387156601cc55385fd0ad6022445383150b963a142e485c501e649ac33f86bf112e0b44179838102ae28445648ac315821684212860b136a4514136911095933e74523921a942328447e24ab3811201cc45383730b962aa429f45a18b422b0c56084250c4e20b43d4873c8b43444c838915522ae467c13685a110692a9e03985cb01121afc18a8373114e2aa4553853f277e0b44556c45708b20bca553c8a7062a17d42e585c90b8e022435f931d071e0b4455388f508a20bca554c6c50d86398ca054aa7a5e6038426e4a81823a106c88549b5936a3d047e249b59e82284244cc5272319069ea05824280e72a0403986b90d62069c0248ab3261121ee290851b21dd151628e85230a5246d229fc5470481069e29f845d0d721ac4540831506321a6c22b864500e60224a05887b091e03cc32e8aa7112e22640d38faf1f3a26d47e241a7912e284455481a70bc64634212907e8a7f0224039853f0632502c43d8315155a0e3c2a293f509b92ab635f82f3114e0b4243dc0890a8e090412185d5052621ec16c853f071d2a060398bae942342f454890f6936b010c47cc53b1e0923ce01b928e91333f448638a912205225e93e85270a52455a43dc54704361ae435f834b29424aa421f861a8deb1bd47c58f9108323e6237ac6f5084a106c7f846f59fba10747ed43c5883643b20d3ca9d259e2d5a039c4ff034e012427e83c506322aaca1c93ab1d860d7429684f90d621ae434d831509f613dc05a80f306f6239447c92f30bae1bd4205845100e5159e86490c7218242fc43d90c2872f014443f41a7936a0f1429885670d621ae434d831909f20dcc4538aad03da07541068207034e226447280a9075612b444b41a789f20c3c6fd86b10d721a6c2478319062a145405a867f050217549358397095a109c47988a314224b0c3ce8733034e2a021cbc397218642fc82a90bd2182432c1d88425192a4b0c67b4397872e010c5618ee11583010c83f907520d615e45604ac380864634891857b158309b491349b5878a0e042984397a2aa452c8ab9113072e41c21e2c0890a5e14ac4da83c494a742fc9d190bc936b13e42ea926b0d720dcc1c78aad2512080ca0588f5089610fc37a848714a626d427a86258c4a4b1a4dad07520f641c475890788c4b1074212914e878b14ac297808909f613e427b80f30d72226407293f502260dcc1c7931d041a080c4da83c50d32122c3128aab081e10ba555c0151bcd189627d851508c6101c3228aab0c4a3e7485390bd20ba3b12312c625008600d47e24625844a3c143a184ef0a761f6487d90632202189487f4abf8c12189a55ed0d520ae107486e4abb85462c9255ccfd31f3a09b47dc4ab7a2ee09b488c4ab3885a1a6a557c0a501992ab645383730d8a044c72b80e311312aae8b5915323063ac48be4aa9971a4b0c5af4a97a7760bca2e6c5cd24c6239254ac4b309cd2a460288a58835716340d54a8d8526193a52cc03524920892525c041084a4a3a523c05300a243e22d0c74b0e8e1eac414873d0b4209b48894a39812e09aca3b4a0f807e3e2a4dcc523044902f62909282811302f40449364817b0bac04680bc92573b64139904704e23b6247bd0c304ee40b243dc5e31a6902f617680bc8deb4a241b9892a817b0c6405e439784da0e5a05ec6b105ca28e405e94d10baa173c04480f30d721afc0878373016a21eca05926b0dea15a41c092a90d3623dc213861a91ef118ca658a4a8deb17546f88073089610b447b4073891e229403985d50d72118c21884bb091a10fc18786f511462844961879d0e66283c4dc46f59f96430c8ac9175006a1bd251cd36b0179284e863911f04da462205ec08d017927ee889826d2179243e85f826d222923ce8bb914d223245e4861917104da10647a040bd85da02f2452c9fb114902f618c80bc912f173435c86bf08c612ec1b78a4711e502f616a810f28160a3c04480bd061e225c05a815d0d620b9407986b90d36123c51c854d070e2a9c45189fb25862a445468af7095a247c54b8c5b025a296244bc505021e29842e680e501121ae435886bf0d3628e42b483810ba20f246d1861a817b043c05a88a706e60b540ae86b105ca0224362820d25d6139c0898e57091e12a4068844d11f2153418780bd1922323c3698a5f1912321c4878c8a817b02f436d83330f3a2a540f98a13112d2a9e8a68fcb250242dc87e4aa58ec63ef254fc495199929769618a5d150207cc9a193af034d2a5e0d4872f0f2e4d0c9868d2d19021b5c0ba8e90952b0c7c5778ad915ea285c5798a95099a05ec0fc814116892a5654a8ab0817b334457c8a75017a33ba54acad915ea50045624a93861e0c644528c8d1922323c369930f10021e1c5e18c1315c2319c645825326bd283e9618a8114e6333c0968a0e9523) (ReplayFast.packedGroup 6 0x3fc9da410583fa4d440824adf856a4cea56ec5c915b71ba43004ad3828218bc36b83370f321c9c3f488491c8a50cc20e864c95671b645594ac986de5012559c1ff07ae137a237c5c1064a13243cc879d0f2a1fa46df881308de10ea3fdc5c90dc2080c9aa407f8dd6172407291fd0bfe3ccc3dd407d80fe000403e44a7884648843fd84a69543038c6ef400d8c12003254ad44d005a4b84030829e952718a48d58e5e94bb086c1504a5183fa0cda503c49707ca4772080c1fd26a204024d5c9ab14a20ad41578bf2935726ac4e749f5940e0abc60049ab93ea0ac44d54a51978e527c65046298c5246da527cbd1293a32e2521c85f22a2461c212907a9457199c0de45a989ee16a2504c3d528a125ae24b8621221d25a60f880b72955259635c86ad0bf5243635c86ad0bfd1d9624784da837b0a8c12986db0b721d9414581bd03864ffa3b2c7650ec61e243ca82ff03724cea481c56d0dce180247fc0530bca145c7f5487b823a046c8c7483fa66640c2418c29314991fde135911e8c4b08047234567854e20c20c8cf2903211546294887a8a0f1b8c54a40bd8b2a02f2282c6d5120513d63378fb689b319cc2a8447d8cde528a219c54b290d071e2668432827704fc09d4089808a4d3c06640738b32488c1a940078112001c03981ab871a17f2044c07307060e2404480070bea022c2e5831500e21a6418c9447114a06ac322845708a20b640e384f502e250945958a2108fa127c54c447d965644245ac8a2b02821c9439387e5100a4c3c570869f025a10ec52190a2838f0214040808b02120334555890c8357001c34c9447063201cc1c183890b96071c04480850bea022c52683150b9201c433f86b90d7e057456982f3152e1044168813903b6053c238932914121814528847d0356331a23ec897234e189c41f87ab06a645241d8914a835729aca4c8c84832347cc56491f504d640ca049c47d0321001e039838900e60e3404480930baa001c18a933d063206ac0398a4d010a022c6f8848f0cfe0e0c472932911fe11c455086451526136456d85e315924be45e742b797aa2f741e88bde834b25a44b583e512c9024e18a80071be206942548455089a189414284070356141c282808900e60204042820d06320adc22e815d07060e341c4808b05e62a840a581e30222024c0548567042615143fb8a4f14224532527ca4f02a6280e2f18cd08fef41fc8c4914522aa44848b0910522da45fc020811b068214e402e85810c2a4aba312c08900e6020404281a5041a0c6415b80e3061e1fdc08842b78a8e4ec45018624834b0c640038073071a0e242988df1011219fc15b864505d2114422b82d9061e29740d2933d15262b6c24785e315652a4e8c59153034641f20d2c08b091e173c549821d04c2009c9548ac103492a4e35c86b10d862b7252ec007056e02240398645071219fc5608a5c8fef038c3fb4a5da3b646940d1909689b341fc8aa81a323190ade039808b056e0c540448073149a05740038df1091e2a84187847109b202d42568a5d15250ade0038073011602249bb82f30ba6173c1c683890a620e0c6f882b7084e050ca6888d10a25058e0b181ea95bb3d5c4034adba2f245340d19076958714ac2d64ab582c24c841984a4d80c214fa3fdc7fb0f4d001e18a8006942314a46aa4a0b95862c6a41cc41d2075001e003820d0d622b72314d1df08364292312d29b0a7d0f1631283c520c1189620c842520b5068e2928041084a4bbc31441538c4a293496340078346001c22b864500e6054c1c1838d0712022499e84f5912e19fc187869906321cfc5718a1110be282c02183590f5a1ea43a6882d1eca18a455a41a382a60224071811103da080c2ea85950b6a2ebc0d18838800f001c039815308e205bc0448aa0800f01cc0a984711e2202041c480890d721b0c35886bf1eae14fc16082d9052648bc1018006856f118c56d84bb08060ada003c69902ba19fc44b8a1109ea217c56f9027204a40d430580070c4d2b7e42f803b15be0d5c7a087ad04d61c8c83591112246067c3ff4adfa22641c41359412907320e4560cac116dd282e5059070956b448c13590349417444c813826b033e2ad242fc85f2102107c838485f884610848ab44f5a28240bc8c3915120f6046c57f803b23660d5a0a9c07302121ac456e808900e6041c0848315071202041c18adf071a01140b785950d7216d40a9864508a2115c16c885f03b60554090830f0d320c643fb848926524cf447284f490bf01cc084810702a6115c228864501120c541c4838315be0e34022816f0b2a1ae42da885f267a1a6418c932911ca0a1414b84f595c62294505883909ea127c24c8b8895c7460c862915d1ace454242fc0730212217c36281070d864e940f54153811201cc0838109062a0e241c18adf02de0bcc1878aa103b6053c0a98463063201cc08380450d721fdc99488e5050a282634c8a09085d2b7e02286c50d86151c9d893ab03d52b7634c84e695432a84179459f8f9e209c2cf4aa18d7e0b42517c20d250908fe2a3823e9457058409f81411885289636c8a2e89b31afc56941a5914a0694515932b1449069626c8b5d15422dfc0d28b8c89b31364402932b166653045ac41a58db6069256dc2f31bda118a569c2f32776118a567c42926112b2e28e805314b1069609681a49593)) (q (ReplayFast.packedGroup 6 0x16642768e8697230734296851517ce08841c48d5a8443178c26684c7071208846a680ff17ca0f7a110c5e304e62e4411087430de62ea45f5c37b1ad12e4626684c701fe2e4479b4be78a5e2f4626684c71c923acc2f5838917a236325eac52f099a131c5ea8e490bc60f645f2c7cd0de62ea41bd8e2a97ab14bc5ea8dc70712350c01a89b90e861bcc5d4837b1b652f562978ba51d662eee26684c70bc60f643eb874d044d14b60e6852d0a5e3d9c2fe8eaf098e179c2658cdb089a33a25d2c4cd098e17ac2be80fb17211f8607f8e948b3f1f841ef41cd8b3e07345c58ba51775262e26584c713152e9634c8e250a563bd426684c7174a3b8c2d785d907b21f343eb87d90e9a2f546d6857d1d292f5627c8bd4974b38942958ba51de92eee2cf81cd171613342638efb17762f943e68bb907b12f9627c87af0fb22e847718bd59b462ef65de8ee8977707346d681cd1df613342638bbb07b61f5c3a682271c492eee0e68bba8b3f07345c58bd51dea14ac77d8e251dde1a1474a84cd098e179c139859f07b12f560e683ef87de2e2a5e8c0ff07be1f5c354c74d18e10fbe77784cd0992132c26386a91dd2182420a83ef0fb61f3c1ec87e18bd63a52354ceef0fc23bec71286a917a22f546d68bc1087e3a5476d857d0a6714cc5d44bd5898e37445e083f717a711346674bd19c4a3b8c5d2ce95099a132426385eb07b21f343ea87af10420e64276886a8d531aa477747e1899a131c2f183d90fa61ff425286a98846378a0e6cb8b039a1aa43f04ba38f461e9437987cf17522c9c7ae8f511e42107c21f8bc0964f133426385e307b11f8628a8b070f461bcc5d487e0960f1cf41a9841f1c791f863f08e2b160e17ac74c47e18a2a2f443f08ba3164e2e9471c4ba380862c1c5e585eb1d491f8628a84fb099a131c3f0843f10a61eb43d2874d0f9e0f6c0798bd317462d242054bd398e2367a5e0c4cb17812f4628a84cd098e00f45e583570f4a1f3c1ed80f901f61f847524bc19746332a3f0c43f17461f825dfc4551a392e8e26584c708aa33623f0c43f09960e0c665841f1b011aa60e68b8b09f614543f08ba3007a2f2c1ab87a30de61ebc5d486a91c7238ac7188479087e109c2034ba3971614545d18419174b2f143ef87a906a52e8e5c581cd0fc2367c27c8515099a132471c8da31c62109c5d18e2b17521ecc37987bf0f460e6c00183569747132c21f8dcd084a332a5cbc3831af120de9108d988fc307342a68531160e176491846a9899a13245d241cd971613e40e686a90a562efc3d187ad172e1ebc3a688371b1a35345d08043174635bc6bc8da31a861f846a348378f4a1f3c3d187af09f2145426684c7006e2f2c41b8ba107b603e45088d9f1c72368c7184bbf8a2a214c6c68d4d00864a425cbc7a90ffa2e5c6c68d81083e12925cbcb97083e10946ff4b978f521ff428a8837094a2efc07f8ea8906f2f045cb80ff1d651aa628a8d870d523d6420f8bbf01fe3aba354c515006e2f2c7a684b11c0a109421385ee8963133426484c708f23cbc42987a30f4a1ebc3e78ba107360f6c1ec8f67013203cc2ec8dc1019612c42d741cd839a2e2a2f7c4c90996131c685844d1a1907360e684cd098e28446e692210f4a1f3c1ec85e71c35129626484c70949073603886a9039a1a845e08b970e7a2c1c3d687230e9a2f442958e09106a0acc2f788370e32219c3ff8ed497a32f0439e87ad0e9a1c8c0388e050d5207343508835056617bc41b871910ce1ffc7674bcb88322f2a5e0cbc11c852f2e1ac9317178b1324265860907dd2f062958e48977f133426383db0c220d4a5dec6090992132c1fa811d1bc52eee07d8e949773179c74a4ba38992132c20c860917460d6a252c68509492eae2128de897474c5c1f74b9f814602a43dd4b8b973e2e2a5d0c4cd099215e41cc4b8b97162e847b64b9f97163db43e686f317523c945cf837b1e012e6603c870d0fad2e2e5d18d93099a131c5cc87b30fa22e2c1ed4b999746364c5cf8f01099a132c5cc4ba3973e3c045d1838b1ed92e8e5d187cd0de62e7c7808ba906fe3c925d4c4cd099639625d1cba1071a3db25d0c4c7099a2e8a5cfcb9f0e7a393a5cfc4cd0996131c3d187a50de61f3c1ec8ba11eda0e041c68b9e974b02641cd4b9986fa2e625d1c3d9174317ac75c4b9f9b262e66792805306d12e5e26684c70e7a18441ed4b9187be1f443a34b07899a131c5834b8b81fe3ae215ec61505792e1e39f8b7d989e1eea5bdc4a927b12a8610587c681131ba49968aa1248a47f49448e7501123fb223ac0b308e92d7e37485c909ce07541e64b518aca47f25a7d01704e209948114b49802a37525a3c017004a03225a2d1e904892d0e18193ee9613172c9068b0905352d062939464967f51049064b3b8536481c07582429667186430b86c6966318e4363861908912c9e20f841921d52c966fb860301ce481a584c0e704c12c1e39e861107b12c162a1824295db07bc0f8897895d747e417f4ae98d96199c9cc91f90d1518463e887a689bf07f41578336851b037414644698dba080419b8799109218bc328879d1012137c569814115d218bc36e8201098e0c7c1e885eb0bbe4b0c19b87990f2a1c9c3f488131c8a510ca19861108d204740298eba95d31b74100940f283e17ac9db4ae38dba07fc0af93710e4e) (q (ReplayFast.packedGroup 6 0x4e4419a400380062e2c26684c90996131c002837706ce06fc68e8d03241230d41ec843f078e172469284511a4e18841158d29062a32ba1ecc00506ee133426484c7037e340c2658d1d0bde07361e383c90d7e078c22441bf800a000c5c581bf039a0f641e383c90d72077424641cd837e00141ef83c7037e0d3c1bb81cd098e0f6c20189470ba10f7e1b3800317160e041bd83831dea361c292841f09623d621edc4cb098e33621e5c66f091906fe1b383771716133426584c71a0206fc684862108a2341a1cdc7c5044d0e660c7937c837f0ddc001800506ce131c266847d1602132c68084530996131c2668d0114fa04b422881bf1a0d0d9e1bb8005039a2f0426684c9098e112c67b89611a1a258c1b783671216100c2e8437788ba11340018b8b0992132c22f83771a3e0e6454186211a424d3c581812d037d0dde22a844d000a2e2c265837706d31b8c1b4437799ba337c3108cca86d312a448e84f486cf0f1c3dd843f06ee077424682218ce619dc28941cb8b921eea002c367089a0d9c00280031716131c0e58f5904423bd420f839a8443001400181cb1eb22e2c26382211e9a10a466784231c09088626380050006072c7ac8367171610541cd41cb870e0d9c2638005171608840e583688737112c66741cb898e13246708367000a2e2c1fb8ccf0396107c6ff43698896333c20c841f1e9108865c5834d000a0d9c26684c71986132467083a31dde088477d868519da19bc34d86e1177233a2110cd37099a131c66184c919c2251c0e684c504410d9e26584c719b200140018b8b0996117422f8bc119ba29bc0df842303960e1c7ac41cb884a108c77741bf8d4e06fc0e586a10ef108ae35381bf0d420aac3288e1f2675002e07283cc800b2e2c001822b08f20f2c1c6838707b2133426580051dd235e47878525006e014c6728368800b2e2c001822b08f20f641e5838d070e1324265860907360d9c3dc87b50e1a1f7c5e283f5083200140058d630fc201e21cdcedb073635a21b3c4cd09960d9c1b484e90002014c5e58d6287970f6426684cb1e363d341e583891dea149420c8bcb178a00041ed43cb9e9a0f6478d84cd09960e3c6c383cb00a62f141edd21506d10f661bd83830702361c77a8f4d073700dc2928bca845708ac26484cb19ad08ae1cd844d08962e2c115847907b2109420c8df887b3131c66743a1836a130a115cb8b000611e411583a107970e1c7a6841d1c090e865c583ef1dd108ae23c844d0896114426684c719ee000c0e68b8b037e072c3508d1508a60dbc53f8ded280a316c615920b254208ac426872902c20e848f383871c86370429380f914b10e862658ee91db62f1490a924c8737113426484c719c1000e1ed83d907962e2c00183a107be3b8c59387cd0fb20e6c5de43ef883a378a1cdc43f07350f7e2f18ba087b70dec1e543d987960dec5c5800307420fba1e5c0030bc60f2c5c584cd098e0f643e687d30de61ff45d48f15094a108c6f443cb9716000c1d081cd07b63b6c21683cb177638aa1edc0030bc613342638ba90f661f441ec43cba8ba479c1e543a18bc614645938ba10f9a1f3c37987a5175248846f783530832214c5d58b97087e2c1c1cdc4c9099611e466b43998992132c2638bbf1a15000e0018399039a0e6c20893bf28ba0dec1d083cb9a8636cc6cf853318e10e861cd841106f60734a2e84cd098e0e846a68e2b01f22ea41ed87d10f650e861cd8411039a517426684c707422ea45f58c7101f21d2c3ea83da87432e943dc874d18e2356a1cdc1cd0996131c1cd930908aa112c66c439b86be0e6a1cccbd100070e840018b8b0a320e6420c8bcb178a00dc3ed8d8d0eee2ea41c18f2087333d441cc8f5d084e0e6c2128e088737131c5e98bc087331464247841f17460d4a001c1cd1716133426584c713160f2c00183db07b203cc2ec85ad175e15d42c3839b01960e6405b8aef277a2bca1cdc4c9098e4d3c23e8ce0873313342648db707321ebc3d188368007146426684c90f9a1f3c37987af0f4a2ea41ab8853244200bc001803d07360f7c2d68def0a5a4ca4054926b0ff60322296cdb30706350a1efc5871bdd0f2e5c581cd099a132426385b10b5e15d42c385d907b21f343e787af0f4a0e649108dee87433bec1d08dad1d2a2e9471243a18a9a07341e5852d0b5a16c437083a124fe133426484c724d611f468143a18bb2153426684c7019603cc1ef87cd0fae1ebc3a6930727fa39fc1d08ee3265201146b18c711c490e8626684c9014216041d0452d899a132426385750b0e16247718e7f01420e843de87770f9e2ea476d852d019603cc2cf452d8bde11f429645ef899a132426584c71a3a0dbc681452d899a131c2d785d907b10f2e0e68b8b099a1324265852d0aea14042c285830b0e16247718e7f01420e843de877717523b6c1e5934f12de11542f7844d08ba34843108d1e8797032ca0583cb089a0de2296c4cd0992132c2d685b1269e032ca23844d095233fc6e885c9079508862d685b10b921b8433786c70c723fca0e6c1cd0a2a2e2c2968be704422e4470d851517ce08844138c7117ce178c5d08bd50092133426387430e961bcc3ea8ba907be03cc5f6837b1e0d2fb60548d4a904f209c7544ba1899a131c5d083d917cb1f3c3de48278bc61334263868507b21f3c3ea88271042) (ReplayFast.packedGroup 6 0x13c11881350e421d525d0c44b12cd2466225891894ff0d2c1a7862f0c6229fa5cdc5c11e711a762db869c879f03941e74b0381ae03545814b979cba29425c8c02b0042009c00c82bc97171994368868a970f14a47a14b7b855e02dc7484b4183c21b1a384c0430a52378438443539be60d4a227cadf089e47b2593c213007602649ce4b07873213023e1c6cf0f8516e62dc85b71607242452e893896030d2c1a688e487970d341a783ca95ff0d2c1a68a4e8113172c0444adf89521c6a27ec4fd26ee167e0158021004e00642cf4929862624a2569c2cd04852ace18a8928950737b448a44fd911224a418984fd125129fe4568ded11791c6e1a6834f1af9142e2db8a3089fb234438d8a7f09fa142c18a85b094ff2534375939a8e371c6c18a89528e3729744788939116e0acc06b83d50b6e1c6a4b1ca7f094612844b14a7f9176127445f4a7d895628ca52ec5d506960d3407783ce949f17241e34a33830a4f7a2aec4f70a0615748334a158c32101a4d8c9b116d9249e493899894131b1c24089f48c2318441ee49f5966610324d8ca99215e2dca4d0c6e10331262e3488198930712840fa93108b231a442d742638b220c0c13149618b061614363490b92164cf24a3c13f283d249e1578b5c923b12745b9490ba4e205743bc48ff8b961ee244fd2a90a261624903486b855e2d8242bc181040607ac08880c1029520de18785ae9057160c2c49336904f2c645888a8f215e2c7a3fec9b124e62fea2a8d3dd0b1615423fdcb43067a1b1a3f9cb7907a62e322a8c603053515162a2855121b6145c86c47e78fce17aca2f47e7a346179c8da47e1949e27d4a4e92b68fbf00f41ab457d90d64e842be47db8dce06323e9c8db097d1f462b2921284bb162412e47cd81ca037c1d447c98c160afa3e2c51b0a7647fa3dec5fd02ba16c43dcc6e10c011ed673a80cc8f5f1abc35f860084bb0e4c12e80ab053d1e0e2e488f48ef3038c14f477781ca072a3acc5891bf51d5e373856b260d0f06317814107aa16dc06b83c10f9210ea0a6c14d29191cd632093ba8e530dbc005405b8062016a37fc2432562019490346a79b4a1d2a350c479081908be12d80e9170d08563ba82150c16046c3a086f1045e2bfa34fc4d3274d1a7615a83d50be119de191813f0e6d19ce53980db81b629aa31cc0d7141117be31d82d08bcb16a4953428b8b6a0574145423f847e4ac430045a181c6201c90381eb0ba652321fcc25b01560fe223dc47b080d0e6e291839a8b3f24a4493802c857b227c44e802c823f047c15e459d8b0e0eaa296c1f915a513d628684ff0b6113ae10e819111dd11f628d85a0873700ec13b839a8653140427c85728557087452e4283865a1ba42e586c684ab148c2ce822680b30ca474980591df20954a3a8dab050613ac155832d04ba09d423e44eb9d26016477c825528ea36ac13a81e703ae0cb41938b1109d617944d08ef3049a042a275ce9300b23be412a94751b5609d4194832d04ba11f62ba882b1c450a0e74980591df20954a3a8dab04ea0cb45ce425580b23a4c73e82831df2388c42b82ba80b33a4ca398e7d00b2099471140599d26079402c8d6100a251cc1418e7d1c4600d423e82ba80b301c415d8e9328e60a0c19683271cfa099c5cd8c5309d60794711803b04aa016417582ed146652645d344eb9d2651cc1418e7d065a388c1328b0a84ab39f40f28255050707941418e7c863b07e40fe897c834f2bc466a84a1199d04c610b80970de100060008e3e817708540d3405b81ee23fa000c05b00c614740008f3f0bd63aaa02dc0bb070e3bc2000c05b01763bc42878f2b0a5a0d8c2aa881b10461bcc3a682231e6e00046c1837f1e2e1ec41d88f3e817714a4021852d1ca5016e05d8d831b7a04c4778837f1e2e016c7958f8f1ebe089c3a286f70716018c7458f3e80b7016c2938f6280b736f404c80bb1b0604c4778837f1e2e0d0c01d852d0426088c3a584eb09ea1bfc02e831d00b63d8a18ec31d0716018a275c38b00f5016e275852d0076088c3a5872101320d0c1098d3d098a13d437f946b026a2d0402e805b00ae07bc0ca81cf0f0650a46e48eca826336f401d852d0a52088c3a587ab1e863d8c2128e00817736f401d852d1d5603dc2f78f2b013202ec2cf81308bdf134426a8fa71d1228542918f8d1ebd167e26984d500a2014c68b452d8a5a3a241328eaa8a5b14b468d8dbc8a5b3d8c70084f509d6029c765859f0eea0afc17a852c8b3f00fc293923c8a5b0e4c29645338a4e35ac55f452d9ebe09cc75544f582363b2a275c60b1d9512d63678f608963047420e84a58c120fca23ec09704ab11f427584e90eb2095223ec22308fa1d0c276875704a911f678f822288071bac2fd43f79566496c56f43f5892e21921f7c49927990f7e1ef8b6d0daa2dc41f7845716cd0fbe1fb8b5307be2db43678b7307ea0c5c54c43df87de2da41fb8b5308ba11545b893d916ce1b2c1ef8b73096a2a621fbc6dd0dae2db422e8b7087eb0fbc1ef8b6887df11345b686d508a22dc21efc3df16d60fbc5b6845d16e22dec3658b7287df1b3c18a8b7287bf04e424c81770d3e1a741f2843b08e60f6e3f987e687b30cb42e986c6831b4b543004189831a06221bbc7350d150d9e9c783368457088428983a3091506fe25193cf130506260c4802c800b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xf2e1cc8922865f0d241a6834f233a472c20c91ce85170d348e442318c6219320dfc0dd061e23a20dcc0070bfd03764a881bf0d96199c0af832106960d3c0dc80dd14fa24f44a286210992125c1188ded128218bc50383f50fea1fc43c984e11092215430688170c961a1c4a685b50a9a16542fc423182be24f40df81b901ba254453e8945122a18c424b86cb10fa211c41791d881bb037445b41b9851603744a881bf117e057c45d862112c61b2c333823113521a2c0dc8aea846303744a881bf117e057c45d823109fa22ac12988a88517057c4a881bf127a252449482318cce08044d441d1895a0f6c1fa417d899a2e6a06ec19302be03744a88349069e05f426081bf128a25ac49e41bf81ba254a0bec0dd02fa199c4a9417d8516064c0138019069a0d3c0e8817d0d6e12340df80cd1e2107461a6834f0d5a1384242417d85160374190895102be0d2c1a6834f03a24f7c246848f0d7206fc1188953127a24e43658621099a2ba43458251105e4cdc48485c102fa20646f6846a837f05d40af80dd12a200ac01080270032254c49e88890d9618840f881bf08be0af20e8c34b069e076c22481df09a20744247847f0d8e16d40bec0dd12a2057c4a9893d12821b2c31084cb02f907460e884e7051703740af83e90cbe057c06e8951129224f40fa89a912a5037606e834f1e4e009c00c80cd0516037478883ca85170a2c1a780dd1e4e21cc56f88bf03fe254436a871b091e4c3c406879f0daa0c542cf84df11510a2e06e8adf12a20fbc4a488890daa4b44406879f062a167c26f88f0841311344a040dd928a12dc371934f01ba4f64273859f0412254436b815f005600840138019127a22dc3bd82bc81bb12dc4a2817b0cd21b8c4a8848f065e253457f8939089e242406e869911e2094c17f878d0ece0a2c2ff444fa69e22dc27e80890dae22245bd88f087df057c49e432f82be24f425b934f116e12dc4a28951065e13f4369848f02f619a4264832100560084013801906960d341a785b9121218343c9886507de25042278ded039a0af448a893903de2302306c6d306960d3c2dc88170be718bc3188a8312810cbe4a886d3096e25140bd8669065e07cc247802b0042009c00c8889056a29445cb879d025a1e4c15e844f07dd0cbe19785d9091e12dc4a2866912a200ac0108027003208342f980b50c1a4d0c3ce87330f264b6c1f7812d089e0af2306d29b23d517ce0f98db50e5e1e5c47e44b7928a2524559815f221212ce248893c895b0f94408446b8c6224521f5c38d02250fa61a6834f091a3c6424243cf86960d341a79093212a0ec4847415f92a2112c0af433f8a363d2c29c92e482bf250422c815e84630d2c1a683ce82bf057c5c841798daa32c20afc17902be12b44a2415f82be05e41a4834f085e12cc4a4415f828212dc317834906960d3c36a81fb02be2c0411881fb0daa050426587250e4e1f9440294332886136ca1a8cb108d60fa445c83b70e59057e25b817903f61b540a084cb06920d3c217848f09b620143f4944307d6057c19f834b069a03441db83c912710fae400887307d20fac38180d701aa22e452e88aa87d705ec18788ae87d30c7c19284fd1155057e0fd8349069e10bc24784db100a1fa4a1983eb07d21b540a0815f067f221418f8321064a13f42cf83071209057e0fd8349069e10bc24784db100a1fa4a21867f160621b402b81fb0282104419f815f106623b409585190b7a20ec31345bd8a3238443d844ad895a1c6a25bc179096e0d241a7842e82bf0d241a781fb02be1c9c21788050ec916ee05b83ac874b1b3c26f925b05f505e622c8178872b132c264896682f305e422a894883931ba42ff417992a605e425086cf03ea4c3c4008787069a0d3c0e490af09fa24244a283991246503447841c98326135c1a4834f08ca21da0e2c34b069e245c6f6895482f300ac010802700320af44a881fb12a61b3c1a4834f02f21c9c402930f091e10ba0bcc95308220d241a5834f02f237b42de842f091e12bc0e2862f128107161a5834f1bda21c436781fb261e2014424864d0c3e187432887e9067e07140e4941f02be0e54a198940872b00cc29a811d243a1c7437987d90e820fc42dd8ebf288507260a08940838b1b3c0fd930f100a2124328864d10021fc43f48809098e07141d2839502c207240a085f2874b07ec367930f1002131c0af83a5039217ce9ed8966838b50cc4b38665262a071440b43958066187440287e910120cfc1a4834d023a487438e871f0de61f643d484a507e2218c3329443102e014c75f8edf072a1bc22dec1fb0d9e0d241a5834f14fe22f40a08231a83e01c4217848f261e2014424943d0ca105e60fd86cf06920d3c217848f261e20144248179128e24520bcc1fb0d9e131c19f8349069e1e040bc8231122a04fc3188f9b254250a40af864d0432046c28c853b00a200cc90e842f0e3a123c38b87750e824c3c72d85f3100216f4a2a42318c1a187432641798f021fa40fd943302f2057c09f891882f307ec36784c708220d241a78033085e123c9878801101a08c408c81350e3a1dd40bc8ba102f624642f9c6311f361f243264179867e0d341a78399095e22bc43788ad02f217cca1442318fe2123c0198411069a0d3c98a8ba1073212bc4578a7f115a51543288f9b0cee50a414485350236) (ReplayFast.packedGroup 6 0x314152801f043a009a152c01f054a0aa426688ea8d3b19fc275c4f5168e13aa345c1fd123d1a1e2e493788cdb01ac733465f893625a22f8c2b10be1193605b82af1fbd18de0c081b68b2702cc2c9825e8c3f03b4016461d83fe26a230cc30503d60a44981460d87aa26ea2fcc2731ca9156e714836a8ab304741f944e9a4d60e62010c6650926204c400802087cb156c2748558837718bc24883e50376136a00cc0190fb517ce00c889e8bdb006442b455d803215722e8c01927c108ae00c822a844300641104189803206220c6c0190319173600c8a94830300640c045bf803217422dcc0191cd916d600c94388b5700647fb459f80324b9a2a7c01925a9144e00c866c829700640a5414980320522016c0190059144600c851284cf099c132901e84cf42cc133901089db13b48f844fd84e209cc81f44ed84e209cc82844df8236182c6cb44cd862a2402265c1f9156912de3e783dc89671ae430041df83be2d02256c1f50f850b160fe82c488ff104c38443f784020fda1dcc751077111ee30c847a88fb14a423e446b8dd6491218ec20106390a0e2678282889f3b4c00f43f5814e2d0a1f7c0031d450fa600c8281003e4b821edc42f11610f3e19194488277086409d403b807628e21e5c5cd00150ee62c685ec872b07bc4bf434fa63252821a6cab721850d2e7cb879885f30e347dc42f781ca1eea162c2a9066d0b0e27381d305a10af6a408c70853315bc12740298f7e2aa200fc907003e0a64a6882bd00520f4c1a588908533007c483829904360874a68944d24a221d42da889105ca0874440820110f20ac488c90c304da17c214cc29901e6241c10d821d24a20b0c46684ff004a143410e801706260c5406288c30b560642161c9070532513435f88e305860b9448842c3920e007c14c821d0436494417289310db2086c17582ed113624d4a0d943500e2201412788490a9d0a66995801e805300a410d821d24a2257200fc01f120e00a44ac88d5069625b42db84cd04360874a68944d0532223c15e86bf0d7203440ee88e3060a246c49282c305ca24ba161c3230436087415a86db03fa44fc88c90fd05ee0be416182c5253d0d2e10d821d24a10d268eb90e304da44c2197c6d109bd041606b8104857b007c4838029065e0af4447432f803e241c01483d707aa256215ec3d111190aae0fe869c805303bc2ea82aa803f241c014801f004a086c10e801729a251349ee925105321afc2da86b901a207744718305065e0d244b7845f08ba24dc49088871296244c4a182bd129e1334190866902f607dc36994488693086c0128550865f241c10d80250aa2241ca26821b043a0a640ea86b109ce241ca68944d04364f7410e829901a21afc471845503ba1ae4247832e83a318dc0e8432f843a0c1449b88b51242221c48984cd02ea07c4197844d127d0cbe10e830512420c8449d8511005210c40a3840b0e6e12343fc886512850a2e4e68cea84a714a454842098a86092c95c41cd89da354a0e2c5290a36431a0dfc3d7134d06962e481798dce197430040bb8a7a02ea0afc48d090e19bc26140dd96fe2a745ab90af1709031e4b88330805714941ac401980320bb4468402784a64072010c6cf261d006600c828b116d006606e892302be00640ab8193004207ec4a886d5039a0d241a5834d069e0e6449e84bb025a127c84d908708c610646f685bf122900860e68948803307340d280dd02be00ac010802700320d341a789231292082415e83990966114c0e2817911120a2c45b84bb018e412c05b81be82f305e4145c0dd12460c440d24179804200640158027057a022c079895108a6250431781c502be07344a4820909661b541a7834d01ba248c1cc8349069622dc25d8179237e46a47f7880500a6486c42485250a36192a0e6c44d034a4d3c0e281cd1272117c45b815f127a00ac010802700320af409683ce839b0694104934f116e05dc0e2894115be0e544a8802b0042009c00c834b069a297447283c912122224068832503e2117c15e81411cf507160af81c5127906964a981a507de125c10441a5865e06941f789510c423d1414581cd07960ee436584cd06960d3c34588550be6204a1e5c34b23790cbe332820981ba0d341a78923073225120e6c34b069a0d3c10481cd127108261f7895107d20fbc0d2834f23a607161ed91ec834b057c49e81a5065e0f2c1a4834f038a0824209910e84130d3c8ee8421213d07161a7841f0832109484d41a5879608241a5834d069e113c1fa81a5040a139c35883c712720ec48e08413238506964a4844f12a60fd4519820902be25441a5834d069e12748e191dd0762071457f88e5039a06941eb8888838b07141f28956889f0f6c22741c592be256c0e289550892114c450444f8412000c0af895106960d341a789530972251436586210cca113c1f289411bda073448a8939064618c41d9904e889f000c4a8834b069a0d3c8e08f53076224e457f81cd08be25344a08b910c1a1fb4a1943cb81ba0d341a783cb12a20fa41a4834b069a0d3c8cd91af128a0f9449c81cd12810cbe06e815f069a0d3c5838922841325441a4834d04120fa48d0420981ba0d341a783cb069e0d341fa91cd065e25141f28208865f057c1a683f5069e473420984b9065d11263188dfc87eb25441f4c62112a50f6e06e834d069e)) (q (ReplayFast.packedGroup 6 0x87c2928e5080ab068c6a780271b42065c03183811c5a014c6e78341006234cc085800103d2076426a8411084e394471d8525046600ac08e8a8114961e8c3d687a90262056c3ec8723105a385402a83f3243a2afc7d381770cca1b2c7198e37021a02640e380f911161bc20cbcdcf06a200c43248157032d068e50881a2843f4aec0ab821f0be237d210fc0f92435068e0d18553070e37920d1c1a3006a084c013810b0002134426a821f1f1a02e46d78ee5068a02641b084271e063bac293811d0872018c39682bc887313542688f8d1dca0d141c08edd00a634445934361804e10e410f40b9821602e4000421f8216000426784d1043e104421684271b5e3bf478192831dd6089c38b811d0e920d84416870e843f042c90880008347009c08580011a8a068c6b2842d21ae35c421c8d8f073635d20d1cd49004e351410f8b870f5a1d347b282711ab9009e0d1810b0002166c2138d7b1b2a182437c8d651a9e009c0858001099e134433f81b5097d166e0858fa10001087e2128d948347087c08580010df2166c03183630e5a3b9c71b804318e239ac782874b0822191438592432575065e0858001099e1344713851b0346104421388631ca238ec3d687a904660474391882d0c4e065c09a41a38216000426784d309a2118c25c86450cfe068c72846499c4e39441f58e208b3738dc08580010df23b9c32e8df50be2055c2cd92ba8be33d1c1f58ec6843f087c2878e330216000437c850f14223b9210fc10b00021be436186b3099e134c26a821f0c020e3c971824f1581087e08580010df20e042f88d651c4e3b740298e970216000407f821f04e61c4477e45f18be228446a745f18e0217c407f8a111c3917c61c084d5142238bc71645738e8a1bdc71a44eb89f615ca23bc0351e0911be2128e6a88cf00d4786443982163e1c00043eb8a4a35ca1dec34106863b721aac2771ca90c5e0208135253a0d52119c60b1c4107862758cf6837b0f4c64a419b807e3c120bdc9f1093a2802085c4cf09a2042c0de8bdd19c208cc1f1817b061e0c6418a81e118ea2bdc64684cf033633ac26782ed16d9066e0f984cf09a23384334832109aa330c2698cd9098a18bc36b88fd0f3a1e543c98787102611dca0082ff07660ef460f82510c9a4cb44f0417b837a133c0cd823307c6134467087db19da0c4c1868c8d18ea05ec395831f099e1344670866509aa330c2698cd9098a05040fc88590f321e743f48793039e10e41dd847683371c2418c819a84670c5c247810b063208cc38443178216123c0cd82338d861acc38e842e83c305dc0bd8af7062231d20dec1bd0c9213440f08ffb02821f6c3aa81e903b20c5411986dd26fe4cac03883d3062e044c4ef4317837a1d543ed84d1062a08cc32481e11ff64cac1e986dd02824dfc03881e903b212540898986846723ec57041bd837a0c64268846708ae066a0dec23305ca078408586c30d66134418c8fbb022a116c31781fb037a2372119c4d303c21b5408584d109aa2dac5b28b69144e08cc317814103f60c5c5a9932b0f421f2c23783eb1645125e4f3849313bd0fae0f486b303b20fac98341e188b213440f0870888db06641214467a85e33ca22dcc8b0926324a119cb7309262daa0f0c319026d06f62a686008337133c268813719c233b424b8cce826f04dc24e849119cd04de66a8493199904567fa8a708217123c36186bb03d21acc0ec81e109a204540db87550fb606f43bd813715622be42db869b0b2a066c50b81fb14620acc153898715322b1408582470ef1066e35d87db0d66123c3aa85b70db21a6c2ca84d115ea192438484c5033617c4570830b15b20c84334845b11262bea0cdc7db04020c545704137891e07840ec8115036e1d5426881bd092a338c2db8bdb026e066c3bd87db0d761acc34d85950be20c5464541bd891e07840ec8115036e1f6c09b87550d8607a426784d309a213545ee8ce119d22bdc2db819b033e1efc2ca8f8d0eca36e4233846d1b76103c0118315061e32341c98c75056206f42f88a1d183e0ec4150822904651efe24781e103b204540db87bf0fb7133c26887bb8f1a33b4670849b15ed1e363e18afd09262bd209bc48f03c2076408a81b70eaa13443c681151b36154c2678bdd026e14ac2d6858913b104de09b8e0a8f1b1dec6fa41158f1a134424784cf0f7e4a943dd811519da2f74670849b15ee0c4c64682b11d691eee26784d1091e1e343df92a509a21eec26887c309aa1fd42498cc115ea0f4418987db19151fd626a8cc915fa0f441898c930fb70ac451147c3892a128467347bf8d761acc34d47bb97b6124c5f1478d8b5e0c64384848f155613442698765081e10bc1c4870101951dee1e88af9092a338a384c4d10e121d9e3b3849f153d1d9e57a849115e11d9628484fb0b591d5626784d109aa3304661849515dd1d4629785ac8e5b014402982328d531aa4411471d870e180238dc0111e251c5e3058ebc8e13133c57b84cf19fa333a324c9ef0c911a760fc90d3123e04fc114854d256652620b4c4a92889058e009801b015e02440b4816289d70f4c1ea8d12899b4c14a66824086b70c9c3758b32854b06c432c4055823a106c1f840278a52010c20c8054804b149420f86851be60d6a00bc88709d60c6445a88ef09d60c3c49080b70d3a13ac18c8025002e) (ReplayFast.packedGroup 6 0x1442143c2e5050d06260c4848a8aff15fc42e44fd969203240aa8362850f1dec046828689e713f4807447f8a12190a143d3770fba0a1c08744458ce2204a13ac6891ffe09d482f42879cea0a1c02487908563439450887e6850f0ac429882eb05da39d41278237046a08e4140801f26d61df40168287071d0ff62a290ef21be3eac3fd90da850f030c017933707ea14c42a29337045203cc196828106e611141d78729255a0bdc23182f5258211d4208860508ca49841fe848f050e09cc1128e6b0e86422c8dc887b23261dd43e44287a1ca0a1c87990e91f5a1efc86e428788fe433486a8f3d050e13ca23fd28f00561eb43b982b9221223245454445a5c6180c2258445087e1f8c08c86ef0cfe1fd4139847f104a39ac29991ac904b208c209447fa3c246e48e8919708fe478a411c425084646c23fad05d21ca33423bec38f266e0dcc4538125087e4b8c23182f708024b02396c6430231164612e829a856316441584725865a0a4405783930216195e0118154856305741588247053620dc12e4565884640f2158c6570aca0bb41278235045205743be82e505d61f843fa85af0d2a1a643929319240e0754158826709ce228a158c2af05621cb2392c52f1f81195e17287248b230cb432b865b09a21644a3f8118902f0cb490383f9015f0c040578392901b0c0408547258aca012c1278239071e1c941f4c1dd03c60fa4553927a8e4b0e3c176815d05d61c94127823504720cb490388170eca203422692e3106e4ab2406c211071e208c3488695101a0462411c6ef1e3a0c04181810b0232111c3214817863216ba392c10f0acb1594392881690231a4434a81188acb159440888179bae16ba409c6570cb60462408ce75266e20dc1c94149865a052408f480d888a190a0f3c1d703ce044a335c5b10cd61442223c447071d12b60ba84ac8ef71dec15782b3191d02c60588df690072abc732433f884a182c19f47ff8c8613423fdcf9310c51fe62a48ad28feb1fd4158901a8feb25dc1598a668fe352dc81047e3889610fc0af84ba8fbb0bb40ae4181848606040a5810a8fb700742e647bf8a42184442947b18092172c73a879181924904066477d90561d423bdc84b13c51d564f289db0c42279a3a6c2b921a60f9239cc5ad11fe16c2397c15502151cb686989c2896f1e941d884b68e5714bc2d84725905616b2354c6a91c691c8e02480c88e3b4384a444717931215bc6e24711936e0234856470f848e4d62384c4f70a02140c00c87bc8a37146c8ff47018a363a743ef46f98416044236cc0510a763a0a0b5c52b1f8105960b2816b02151b1e55d8b548d8708cc12246bb86c60322359c6e10bfd1a3686591ef231919b649588f722ed19a60c484888cab1a44137464983ae079c08842218442121230cc6af0d7e17fa2f8c27304d242d22f6c90f22c1136e862911d04da4612241c5271e9d0d36347834c84cf4dcc05a8267218609ac88c41df8906077a239c22109150bf615e940a829f053c092413b8dce15b497a412ba86a496c986411f840e038c085400f8cd207d426d88010fe220f41a2817708e6200c3978787100a1e0419086d51bb6374c17f82fd0fba026409581270276519c90c87e3001e1df4a14811e8b4314bc2f942bf8a5244ca098c06900ca042a02bc525007a182c1a1811b084a48841f5859b0f461ea40f7928f032a1dd441690a1057e189c09f86670d961a34467882f0262015c39c459b884a1ffc94e802a8afb14ec2be44138b36104c84f841f2109104e20984152119166e52a90a28aa703bc94b450f8d2216c226ac327059a0b2c21c80af02150e9e1d483a70b1e1222000c0010c310d6e000835a89a7000433641638002058a268c00112c1133e0008a08898b00044fa443980021fea21ac0010bd90fe60008f3487e700041fc43f1800216821ecc00107b10ef60008a6287770004598437780022cfa1b1c00110b50d860008b3286a300045a242bd8002398a137c0011d19092e0009418847b0004917423380024ad210fc0011ead07ae0008654832f000490f41618002495a08cc0010d8d042e00081ea817305d4333837680f70ec40298b9907b9015608c8195026900060008055017201ea02ac001021601546cd410b843e00046e74063a4660f9a000c1970082000405c93d300c5000605c87a50dee042c000819700c60d8c28d85550bd63872085ca11032d009e9e59220800300043228027071a018c1c18f0b032e359c71b4001832e009c1c680630a360e0c7858d3b00e2042c00084cf09a613146fa80410be2055c2318411084e0d647a38f3b0f461eb43d48609023a1bcc3ec8723105a0fc42528135157e10d40bb81ef02c21c943f887032662015c1dd87b0843f39ac0cb41e980c2092c9a941d9998e27941e98cea832f065c1c48026838f51c44f641a387ae2dda0cbcee7004e0e0c76e81971dca0ec40d18e9709aa009c66285eb071a018a0d1c0270d861acc9e141979dce009c1c183bd1e061c5c7d38f8f0a1e3a0477e8daf04de15ec1c6806306c608f44128e60821b480c1f340b9871a009a02dc3e707621e443d940558822166a013c1a300aa389c1c3806306f638b40138da11a9e02e4725805b1c39015601381a31b42353c02a86450cba01ec7288233084a23ca02ac027034636846a7819700c60e04716805300aa))) (q (q (ReplayFast.packedGroup 6 0x1f411686cb024e0acc134827284af0cb40718807041649540c1c29d07e200440d6880280d301a403e922b0b962b6c0939319055d01a6093807d065a038c99b8807053a1ae400880690306095c15e81ad2219095e003831a83070c140c18802824f049c173865e847708ec140801f065a095c180814b0001049e09383130cbd058e19685cf052a058c130430380360c0a093c65f05d2197c03e81270d461cbc0ae8403062a0944248472f8d464c2c32f46a38d46032a248c43d045a0acc22a81730c4213b21cac20f089a1cba159c421092208b4462839510021e1c1839399282e0acc4c7474d867613523a3c0c3030118f631e838e8e4b0c1c6fd46a3a6ee197a331c31b098612fc21383988cbf196409385fc82930a0400f81ad0186052232cc07d291d18f622888f48be70b6416586ef041a042a210c973056628b2093c58900fa049c18786950d220c541c9801b084217cc93844218502007c19685cb0b4e108458445f3861e0e4c00d8691062a1a542c48281003e0cb4003825d023208cc121863b0b4e523a093c5af0b964e4c09342af924e1f2c5a982af271225ca093c1270be301f42b2cb53055e264a274d0111cd640e2093c0e3024e0ae618682030eb20442093c5af05720e0c796860325ba01842e586010d5a022418d825700fa0a0400f8085005a236c5b6812716a50ae62d785cb0c021b9c04485890b6214542ec85650b2a0ae225ac7291afe48da15cc10f24821ed401780e325e603cc03e8b7306360bd4452828116da2a6425090af096a2d8415c862109d116ee11982428aa312944938981215e2642252cb63055e267a248c99905662e32210c119046618ec12143fd84220bcc165810a80fb0b9403e42878842109489c407d850e01f42fe42739e5202d41fe82651cd644aa0bdc17b084610848dc827321b905ee2f8882323c501f6143807d24a208d411c884102f50cd62108412858f104c212910e82f70a1c47f828700fa05ec17682eb24a208d4114932d04ce0cd407d80ff1eee09947bc417b850e01f498d80e7265a4c643918d7f0aa20c6c0da82870b962b6c176807d26360bac9288235047207749968601071e124436486ad087e0fa4225848b005e0b1c18d819320ba1bd4209826502f603fc89291270b3644da0bdc4a5063a05ea2a8c28700fa494411c931b03ba0a0400f85ab0609101618283fb8b0a19d4288407d80fa23fc143430380221f6a112c69f0c7a144203ec2870b964e4c14385fd00fa023404385f305aa02bc2ca82870b962b6c047808300e20a0400f824705da4f74906825d0ba2078c186812506060fec1ff8199097e08943648405055e154465b8ae70cbe32ba2a8c2af0cc510164e5812712fa2ce44fc4303815e0a1c03e8247241a078c140801f010e172c2e8812504ba0c0c18680e705da02342f982d50b122b6c20285b10aa2236c27d8406880b0a0400f8087050e172c2e8808f011a10142e58adb27ba19644ed8cd3055e2b9464e85bb193d196632c82af024e278232cc4bd094a1964331c78d0c3a4f4232cca65196e2b9c6238663196918761e98c848c3707fc30e86a31d9117ce3ac830d0cb10cd64f289791396434c4df407d850e17f403e8319066a15962978fec866b01f41868759015e093c14882e505da0bac1c98013066a112c248c38f07b74ab49714335a5d20f6a0bdc4a5066a1e543c3817b13fe4d844e4417ba21205ec248849313ed12964e889cf137a27544bb844913ad0f6e1ed8286880307ec4bb43db8b962b6c886832d071e118c21f8447021606cc13882c793b60abc6434271a0ba104c138841b0aca410203ec2870bfa01f4297858905da1ef4143407d850e172c56d80af065a093c14882eb05ca01f4108810b07b6104420082c71eea08dc11a844b0e4a055417a824b085e123c17282eb114a0bb41278235047208a414385cb0bb20a0400f8601071e1b2435783650c3617cc28a84e9094a0abc52f82af0e9a1fa43a38cab0c6a312a3a6c2af100a4c3c64647478fd21e04a218a1a894b0ae4884897d140a1a744e043db80fa0bac17682e5049e0a4414385cb15b608441ed44018d220c0c78e43db815e0cb4085844708c50b1e065807d850e4d9403e810e84fb0d8421742258502007c1968257060600b408c812507f61004321407d8b1209443ac807d07b5049e3c6910880fb104418782f5050e1ec405a859505ca0bac04488a501e60bb412782350b961764140930708960e3c3de87b50d920d949718515005e1ddc6e8846509d20ae419a87990f2e1fa43ae827d1cd608943a1874b0e921d143ec870b105a1bdc3a687471e7a46547eb9083058e1294093807c8e8f10dc3a38a19150e42bc542474d87ca46dca2d91908e8f1a74a198c5d18c242bc56844e98ed61dc43b687750f561d141ac822521ba433490b905687b71d642c4830f050e1ec405a82e505d6022407982ed049e08d411485d905020e3c261846306de10fc274874719a629b426183db0f1a442464e83ad15c90f6e62d90d307b51d1e82e84130dea2a4c638874b0e8e1d14385876f0dee01f43a683e5025a2b5c7ad8ad48cf319e428847c9a6de0c1433d840688ff140423f479193d20f444f9441b88361094826477d8496102a3b9d0032012106480246978d2e0462344c1b309c60842338c301035a0c6a31dc63f0c76) (ReplayFast.packedGroup 6 0x14ac2f292cb0d2a242c193817a804301a41c68021021d05ee13485e4804300841738021040e01a4236817b215a1974196815d0652242c99b8dfb0a86168c1fa8301000105ee01080690ad64eb4034817b0a5611b422780210a9a530c0c081b5035a4f14595855f20b2116436a84531afe509415184730c5e1944426884f10121fb43cf81bb0f422d6a0c0c46d298605ec9fe80690bea17dc227802102ae060434c8aab28164d4c2af808b26b6167c0f385b506c2012422c942520ca1bd482e841308ce09941438623225906060bd93fd00d214ac236844f0636157c1fd84c682f70084103806902f60cb4071932d06ee19c4370924482f701a42b5815d0d6611b40108069030206d406184030afe11641c3817b28490606236815d0392113c034831b0302157c2d584c78ae20c120c0caab08da2c8459594c300421f04201850900921164261942508a61274310840b221d0086034846d0042131c0c0865d02ba0ca499b8e751fc1131e010937703020084034846d0cba038c196815d12160bcc99b82cd07ea19c42f98118830311b4010832d01c6534496e932d014e01a42a185a303020fd42e5940b098e1fe437081188303080c0d680c3057a0602263c02100d2172c99692dd0a860224071846d2816090c3a682a793622d4a134c655254d095e040936c830f4d4c0168257030d008623682a700d215ac2638269018206d40d680c300d24f1410185f70a5611b41898319089e288417994c316562c842d8814b065616142c384d11cae4d3431580210d8d09a6034838d04d20c54034846d098e17dc193820b033214ac2d8850905a61344321844d0bea16142b884b508624ac49fe88a7096601241c08441089612fc5b6878d16ce419416385bb18be46622ddd065058e44a2134c069098e17dc9fe852b08da113c179832b0ae2502c9a9855f0b760b3c13445bb85a217bc35b859f0c79131e03484c7108619740ae44c7921a16ec23680690b82057426385ff0a864d6498286e106e6173e101863c8b83197403444c788da28840ae81c90bfe2cac36486af03f6131a2ddc46d00d20fd4a3a87c128de3a140f585010392210c2ff8b2b0d921abc18688c7099a131e2368a2129860bcc034854d152e0b441518753114d0a8e59482a316b1008636a81fb098e01a42a688cb18260c942e0802116b515c685583728abb1b4c328450f8daa1b2c697446d85ca11b205ec5250a5202f487944fd860a19d433c446d80d215c4034846d02ba09243bc446d86421c72201c0a7202a51ba1e1c2bb04950c862b7806884d3065c268850e83b720341f9407d8cf65242034c06900fa076c13485fd055909a60ed85fd04d1076e0ed831500fa17c2139c1b109f9076e2d7840300fa01a42d7815d27261fc203ec07d03b617f42ae807d00d21c44174807d00d21c44139847104160c9c0ed8191060e0fca139c07d00d21c44046808b03b601f40ae8383001601a4189830705a60c840538272864301a418382d304b609ce139868f00060f0c5c98b95169a2cb459e8aa316f21b2c19081750cce04fc31881ef1735076e0ed869508da076c03e855d80d20c5438841db83b616bc201c6e70b75076e0ae81db00fa023434a8315080512ce1b180cc880701a430090ac83b705740ed93930b5d076e0ae807d011a0214040808b00d242b422782f308421804357812705a21c249ac41278656076c0f18471086a4ff431e407d880601a4259807d0dce173c00b855d0bf61ae42e28653024e0ba44c44127849e049c12246538022006c12f8652880701a4259807d0b9e057420187f084e3130c13846578036195a2f3c4d306f1173e03e85e7062a173a323c361081518f6182831a8be301a43f845e780d212cc3f845d388ae4efc31e44b380fa17f408784b3063201f42e985bb8b7618022e9c4b301860c6427a8203022616d403481ad0332174c26681e7114e0bf403e831326c61abc37385e706f20e3c9df84290249179e2298a968ba7093c11482d503ca0d422e7c6eb272616ee5a88646896701f42fe810f00fa12cc174815d272512ce03e849100d24ff403e831b08420dcc18244918dc211b60038600887b06649ea44218d5a12ca1f8c44108c50a9e59182a716dd01f61f8807d021d0fc60348269182901f603e83f084e70d3487285e70bd6099489d407d80fa082c18982730092298455585b502250fc6a45807c875b30ac5638c2d075a30a2159c01127d204c2139c07d062a16bc13482b116dd09a6172807c84af1adc168422d84660d42093c22903ca0b34171815d0231039e3498696818b36a40ea8ca30a020d4203ec71d00d301a42e59393024e0314034c659062a196403482e902b901a609380690cb216bc90380e700fa4894794407da66e201c0ae85d305be2102034c06905a601f200fc5cb0502007c19685a50dc2169c34881838c76046203ec12700fa031699685f080fb01a4093807d24e24cdc16c815c80d301a417380c480cb08b4372869100c90316034812700fa159419680e3100e081c0c1937480d301a417480c480cb0cb414d920700ca16ea116c5a90fa22cea062c07d024e01a40ae829b240e019418a8243045a16a40628f28845b11b420140c580d20c4c093815d240e039c03e806904ae0a6c0328243062a16a42bf843d084247ec06288c5005e0124096817308aa)) (q (ReplayFast.packedGroup 6 0x321c6678ccd075a1894637423b81d60bca10ec8df00022984075810726b60e2c05a85f50bee157c17982bb0305007e00080eb0eb24ff4188801f25ba502c582421785a20bca0f4c021204e42f41359112839341d4839800320d5000600085fc823f14ec3a78ea0813b1474548407b80424d5c853406380861f12026c51d006a3fe2012c2170af60cfa000c56b07020002001c3b107ba2f945544001804200048b08f2d070e008400090c922ee176407991550e7a1e943e783dd076245b400180250c064cb2012c021000203ac864852901e607a49a98fd3009a36c2001c021000245dc07985d921921cf43d287cf07ba0ec48b687ad0e1a010c96e91050b26017403c82f880030e04001855f01d6237c03180010716237c0248003014e0092000cf2d0c06000401090c30bb203cc03d838d1f390006001855f01d6237c0008063a65a1332000c00300c60002039c11f2609018e46f80a70716237c02480258abe03ac0fd80cc80033cb4301800300c60e3446f80a7151a210c29182131e5a08a40f2821b0ac6157c2a680eb00421764079890d114e0dcc2ff81c90dc2027401a81fb06360004103821d00224d4c33182590a221814039914b22d200948b740738af208ec8ae914900e6458a11dc34500a60ec416e8cc70c5a156a10ec003071a03ac46f855f285607ee92084cc813b3f247e383211f89018e00185230abe03cc0318021229a3f2c969915880c7237c0538a8d108608a40f2821b01d60114084810703d20824181890d0bfe08ec3a386e10635000e1c3830b0566018c10e85d901e6008485481ed214e385c2bd8521006e1efc42980510f461e943d3921b0f9e20a41f085990d9e07ec1c086f303da0d0410b8003004217b429e83b7076a49343a081410c66198494f8815013a1fa437883ed08750c2e03182f9871a0a92159c06301e60c2c010806304da0be2031c063043a0e341ad838125ba164c01085d901e601ee85e90bf05664302031c21d00c60e0496e859300421764079803506ee0e5c8a4807b22950dde87b90f9056643ea031c21d071a0e0496e85930042176407983771f8a3f247e3804300c64a421bbcfb11f663ed402184b7252108761a688df25ba1f042ba821d004203cc7e5837700a221fc8a64377804243f210ec0a7043a02d401080450212041c1c280812186453487e9159005a084c39e8523068214f41e187a30e8244fc30a917086b700847ce40a18b02028219cc07d063501ce290841f0d0a01ca050c0a1076220741f343218762184439e430b84da008487a839703db00840f642df90a2015a05dc34301750b766428cc7119629aa159c3b10f7d0abe5a98b6d16ca0ce459142ad96a6289c4658b7083db07b48aa42a580422ae20b9d47302e5060e2d285a70a26060a143c6910b0a16c2075c0eb0dce15b49b3808d049e0b8c11481e506e6229c983842105fa1b0a075c08d26ce03ac996856f049e0dcc45385fd092209c611481e505fa10f20f6c02113f506ee0da86990c7906e637081b882f71b842d3818c82e7008473c94031b4d05ae11481e5048a262c36140eb804209449b2859528e602bc9b380b527fa09ec07192dd0ebe1d843f4879b011a09241fc92dd0f620224071802124da23fc089924103da0cc41c78365015702ac6bf8ac914be3244a218c88815700843bb866325c6290c496406980824152032c52311310086034802102e614ac05581bb182a48ac0bd80eb05be2ebc03240eb82e601a40b580ab81560a94193817300d217dc295832104e24c6c92880eb0ff22c14268801f0b6109c619080ab050e01a42b582a500422cbc156831504e211545a787310c424e12156c2d3054909c6034832102e60a94295831506263e5403483870abe15ac1528327050e05cc2fb852b0042005c28884d10c86110422582710e6102ae0b98069054a14ac19382af015e0cec1bb80ab055a0e4a157c173054a01a42959395055b0c2c7f642a5804201a42b78564854714ac2d8428782e601a42fa852b00420acc73a87230546100c2b78287054a0b7440b80eb160a164418480ca854b0e042b792a327b217dc152832d0bea14ac00b844f263649440ee81e301d611cc58287f9003e10140cb84d106b619f2152c5410a860a92151c02100d20acc1908439055e0a8c98d925101d60fea151c02102e601a42fa82b3064210e4157865d08b20a8c73a83931bae0c341564439a54610e2157c021056601a419083810aa60aba227c58907ea0f66288869f04fa118a152c2a507b110e69e280ca85670acc010948a86b70d6c1dd846286b70d6c21742b380421fc2152c3f524a10a1e19382a505be0a1c1598b048807161c30343fb85ae2c12156c021094a249c06e861b0aa10a8e010886b133909d619684390026006c0118b050ba105ce20181bb004201a4151838709e60ab422a817304ea109427642ad8806008403481bb071a3e0c151892b01fe0ab41c0940513350a8e151846b055b06ec0108069055a15ac1fd440380d2197420142a583aa4c6c90682df054a0044582440380d206ec010815d05460c9c1fd833b08060a6c15982d31609100e15183fb00d206ec23583290e490fee01081bb02ba0ab442182a3804206ec2b24287865a07ac1fa829a83770b940dd42698c760b42132c0b7095906ee19080210ef50606212923e82f7) (q (ReplayFast.packedGroup 6 0xb8418e92c319da001463a42e19396187464642c785e60cac000839305220c3418083fc8567000413881ab1bee0e342e486010dc2066415982f30f5e0e0c9f89296856700041c685c915b60bcc19581ab0e1e154c56480ef069e4ab418680af07f90ab63e58b6c833714ec0cd421d93263b0410e41c9a17e429c0e490c084eb32446498621190d09c6009929484af42f48aa8277204d08fe010905520fe09dc8004233a17a452c8aa839b204d08b60228f13012108966678cbd07a6276a0fdd0bf2182429c86181c9814242a20dcc417066a46ba0beca7302fa3232031d18b2196441c0319156800b199c002417d99da2bdc4738cce800b1b4400240f5a21e0b1c96c84128113135c0d3849d093e2bf2007c495001d0216407818c80ff089408c400180fe08a40f28001040e0214156824704920b8497983730bfa108407186c313420d42042c22903ca01840fd400180fe08a40f280010dd6082c12b8085048e092416d938d06e61084116408584161bac03f821b010a1fe499685cb01c64c1c26a8274800301fc044800101ea092424840f580fe0224000821b092206e47664089841a02243748455089a095c042824704924d943e3810f277e03d2042c22903ca4c149a984210465000603f8001047e021412382d504e24904185817d00020722138c07f048e229c1b9810f04e24d92042c07f047e08a40f2821b00020bcc413820304ae0acc0719241010a10d2159c07f26a64c140cc85fc847f1b9c16c82ed0eae08fa03fc07f05d60ab20dcc32b000e1b842af8183037101fe00094d705664b742b7807e86170c2c51e407f80022c2c32e807e85670acc00094d68567124415992dd021e0dcc2fe842127fa0c4410585ce86234b74159824f022603849b185fd021e0004585807f0dce174c300430b946a29048578a0c85730cac088843509650ace04682ac82fb2f345fe869d176901fe00082f302fa0c5403f8b1482fb000450f8b0d027e0c9458e82f30c620c1c18a8313161e2c7c54786670d9607bc0ba817c855b0004589407384520794103837300e5053e213814e84f70304061802c83932f0c5f190af156106ee320846282c31404284864302c1050626f8222815728dc5ec8141146e132c5e1401f804637da000c00105d202aa00cd06321ee292c883400183920004159880f09ea02ac373801f00424c1c21085710c0200649fe845d0376172422b852f148635fc2458ccf026e049a0e4c10f00020acc00f80ab0dce4c1c40784f50bb210843d7860102e60064268852f08ba1144042845707063c4427a802101e609ec13381e90c7a064c10181110f9a16d40e48117055909ee788880f077e328c9fd82b90046198c1858a430476049e1b68c868157007c09380ab00020acc0cc810f20b2081c000827b071e1374070932284f711649df423b8ece3384667849915ed03ae54c849f16cd02ae11d8127003e03ac093823b065602ac0448001288e1a640cc801f089a11541c7833f27fa06d4a0584c106f201fc19c41fb80220c4409840ab8476049c00f80ab01d70cac08787af06e6229c3d882fd05a20004075853f099a268430040ab84760b4c11d8127003e0e3c1b280010b2a03ac01087af021e229c05a82d10866152c0fd88ff265a2294128827b0ebe1d843f4879b066202aa11dc127003e08ec0008321033203ac375880f09ea00840c6852f071e499c21f835b88960d4e0a98b66867f08347328a2f0bcd0c8618a823a86234eac732430b89161234213840a827304e41ef8b5326fe289a181c47d06a50be60a084ca85bb172c52642ad862e109481a90cb04d6448a0b2c3ef205a453474f917922b241dc02b913e824f0ab40838571024e0b7415681070ae2049c00f86010d6a059216ec6c502c9049e1c482ad010215c400f8421020e0424022800105ba1b142e5810b05f20acc27a82d3024d0be600082dd055a17246bf82b3021215c408386c50216020400f8421004208ec1838313155605541ca8431246e112c221815314da31bc6668af1034e333c0078cd285bb0ab40408571003e10840838109008a000407593930c021ad4370810b09ea0bcc0a58e75024d0ab68738389055a11c42e580eb149a1afc1688001055a17142e58085056616c428a84f50d72165401085d901e608ec37c85b519461f34189826703d20e0c1f781c900820d5c3d287cf07ba0f848d384d711b61f4c3c68ea7228240bc02b915c8567007c24842ad800203ac00f87af08e24e4c30086e121ce0214040819909ea1ba40b9823b05a24d640718435054d094e816914d22f241dc89f885122e508765b88a27166a506c5b6401f8ad6087418988df0002007c10e838d114e082c19384b3009214ac2d88509050e065c075819902260384936935306e617d401080f305a6190c22684b5097e094c521844b034d087600f80010a56087404581e7050e16c40cc8453032e142416b864284a745447e790c504a64402137ca592179087600085f50bee14ac2a680eb050e08740f381190c560ab210ec8df043a030400f800109ea030c1018257005a06b405a810707160f0c0a7823a843b000400f838d06e614ac1438fed0c79007e18a831911be007c99680010d32511c2b88691016a17d42fb802114c20c3c10e88a703ce09bc08c81830b3e185c244823b040e12cc02484591486) (ReplayFast.packedGroup 6 0xc4c06684b30cae110c1ad4111800216ba040c1b901020bcc00280450212041c1168735065608740008071019a12cc05382cf02222c4c1488233069a07b42f18a11219108ce6778c8f14ea0bc466d422d84360b2c15c421d80e20014022810703260004179832b086a086c39a840d0786235c44a88d3119a17a459c4209a4e248344c441c7a29a39ac86141b9845a001207ac0f50826108c0dc41bf9d361424350417f8656052c6f5810b02fe12fa0b1c53b21f100ee0b1803a83372dfc5c083d7132d02ee09c9337267900e605d803882e720442d44163a4ea278c1e98cc4825f0ca4561412792f229d41eb8a72812f025c2c94111870a16ba05dc04307f502ae8648a1122a9025ea028602800b0ddc002405782321de4131403b93c2330c1ea8ce8804f178c18040258d72001c31e4005804a11740024019a31241fc864819b220900161c4838d000a009417482d90c8a04bc01d802707060062013c6491e2247eca2b92b9053a038ca0285030a8e115c228881302222d0c10180230816054c0934005804a04bc0028271072a0b643228027070600ec1c68018807b2f7c0df8bdc807719b41fe4019838e225c01d801910421eac39e87df2019006600c92aa804f516410492b90a06151c22b84510816204c0a98b430322099c0138bf107ae2fca01dd155217a409c2ab9148804f06440134025871204bc0128021000a0e341588b1a804b00f40978897004a0c9c16983070676515c04b80f3071a0e0c23883ef07e60644135803b0806009c42f8056812f00f40128307025e09c412d825c80af395402b900d217642a482a90bf214e182c08d80970af602ea012c03d025e0bcc16080ab071a0e0c0e3802504a2164c4728b130cda08fc19a8233084a2d9c22a82ae8283164c0c840ab84e20bcc160803d025e01c41c68383038e009412f864f0b2614041e3870f02e61cd40554025832209ac20181410682395485490bb2192415401290be8283225c8ab90bd227a0504838403d807a04bc0028383280a038c6ef8b13158219b201ec377007a0c1c19e82d304e20cb4097821d089a09745a1816304c211fc08c425d83222c4a10ed2ad00e208720e3cf73072500f617981c7008e00f20e3c39504e202442e686bf287d00f61c1812f280a01c401e8173089a02ae22a80ab0c0619b411f8335046610945b341a38a0613aa0b9cb13055a19b201ed405000a01c40c8826707da11340554027872e009c8139113012e071a013cf41201a432c8549055007a009c6a04127824e180c0af823a82cb05cc408412f871a04ba01dd027217a00ec889412f82ca068c22e812e834704e400282d905d249c499e877925720b7c2d4412f82ca0f7c16c82df025e192400381a3088a09720d1c1650c8a16541c481a2825f0f7c1388fe502ca0f7c16c82df07120594322812e85bf1b7ca2c80610ff24ae4a2b84d109ee1ce20d1c38305bd04be0028267083e068c1d7838306a242fc85390bd025e480ca34426ba196448c81a915704d6395220fd031218e1fdc1c9426784ce0ff2206d1532286462c188907c8347266c3f9899b0c1a068a202c5bf0799100e2018039a04e00e483844039caa0fea1fed0c31caa45321fdc03d20190fb63fe860d16290f465b7899307ae2db20b2c165000a44ba1dacaf915de0f4457b430195f2323c67490af19e105961bb800505e60fb439a816500e216bc05580070d320c3c12e838906020ed486243ed82ca0bcc19582cd070a0f7e00285ae838f409c83890bd0072071a1e1d14d227e45e4188907682cb00149388164877f07ec72a9149229643dc8a680a122250ede18890ba87371cd42314393a2a63954863416587360bcc1c1838904e2001403885af07de165434c830f0e6a0e4c0558165076b0c0403181e92196403442890ba87370014938839b089a11541c48395000a01c43b2840b02a60eb66438cd314da0bc466540579caa385c865900d20aa42ec02b90be873700141cd8d8b0e1d0e6e00285af05e60b341958383280a2c4c1cd883110210e6e5608266853b5164030945701c60a721cbd1531e82431a1cac01525790e16003881086ef0084589401989de14ec00c42df86a2403470d90bd1c2e42ec85f905505be432a1a8c3512292454c813853914510db60008139272626221a8c3011ca90cfe12a85a0866b13b434643258042136a190c0210bd90a460108a12829303040a440c585220312188c0410b35015601c805484631b5c118430580424b7a16ec02110cd09e60108278858f1b4c28741698dc605a2159c6d525a10956a688016839311e421584f90756008c27d840c8357008494c417184ee09520b2d02f22a245048c3915d1d4e0b7c83d4063a0aa41ac1359000800b0004138922507120e340008271000a4e4c2e485cb0c9e018c22e82b2827300840b84063800209c41c68005272617242c585cb0c9e0b740d585950bb2057416393d908aa0e0c247869900c605940e48139060328440f442c7800209c41c68005272617242e5864f05672c4c1568266800b0004138838d000a1b9c30085c90b16172c4c4864f05ba0e0c589826703d228440e4413997c22f8c3108bd6800b00141c687af00e204e410b400585660e3421081ab000209c42ca82dd15b6180437081990e1e4824163931b03ba07541828b130042099c31e81b7091e))))) (q (q (q (ReplayFast.packedGroup 6 0xe0403e855f019a0b4c19580930bea17dc295854d0546203c7f682870b0e134492883c70c560b3c38b806f03260f0c08584551cee101c1a9410b85c20b7c0ec406f802e0c6c31e80cb03ba062c025806f029503362fb82f30546203c06640938bea17dc04982a281bb14ac11493b10126079428883810775033619382d30ffd024e11481e50b121344166826a80fb01f406e93c501260e3c085846306de10fc07a93c50b2a108473880cd199e2f5c66a89db074a32f2085c07d0896104406e819301260bcc160838f03320c34085871b0eb21e0c1bc8b9f019200bc0a7829d06da063c1a78316831f0e5c8ab417f89d2461a0a7c32b059610cc93d819a82170bcc734810b0f5e0b42085c44b04ba0e3a06ec10b00fa024c06e839b0dd21ebc16140dd8126042c03e838f00da1014231843f01ea0372085c09308aa0a9a03ec09305e60cac1c786892546012c03e81af061a134c085840505e60cac1c7846307360dd4223843307d2017a085c32b071e134c247801708961154257814f03320de407481cb02160e441658209078a0e6203ec68905e60e3c03e84c31e460c6c195818f09a6101203ed2a300961a24179838f002e115418d832b033201f47918663076e0fa40c780b302fe0cf2066cca5019a327c2228c9c878b4b0c5a9433b8b7210fc3c14093871e0b4c8fd832727260c4c2e4813901960cec18383c5055a115420293d901260fec5b343b7867212fa031c06304590e5e838913d148a42f21a7ce6b076e415203ec07d06350b8e275834f071d00e601c839705c612d429c8701217a14742b982228a17091c147877f0919137e4c68997133226444cf899d0c62080476444d589aa50a4a1b897a89ab27f4a1b89c4892f125c4f0417d811205f207bc0f7098f137c263434f869e1232202cadb089a1e0a161c2f305860e6a1b8c3710809018e010806284af008412b41838656060a17ec2fd0e350c063e184d4852b12bc18040c583ba03120c3c58d0529052e0a58186829b11343f14073829a01ca0c1c6e1030509fe010827e82f705ec2fe44f58002375a1cec1230f9107861ce81e10f2113ce53d8cf7025633ea276cc951942142c64f44eb8ac20e3c2a5824e89d3454483d831122811236246824e83c30f5c0f04317a102451c08d9081062e455a248d05d1422124226fc0ff01f63e0221ccbc31f7e2f7a1fec1390b2237121e2c3c507f906ce0d984390de90f161e2902c883f2fc45d88a6917e90a5614a8ca280ff1abc03f41a7883e069a26dc1ff130913564418cec87ab33c41ea8cc88213042464744cf8c1616f220dc9db19a2106c64340a1a246441c8b180a122dd13361c4824e89973ee480e80f92231131e7e780f9205d12f68bd907b083a461a25bcfcb2186456493c917488fb03e481a9025206240346038c70886b10d423e90dd0a32436225ad0bf1e824522206ccd314da321c34e8c5087f7054c1fd81b320ca15f420644ad94860202252c16f00090236046808b0009127e3719444845b08b482a40919486024224cc0ff01f63ddc72a8f7c81ef45cc82280f71fcd0a7e93d829e892b290c5b34491a29e455c20a915080c301841c74479806e01047c2443d88f210f2238c471086512369c1838e88ff39548a4447981ee13a2238c2d527050b8e8068f41204d090612282e3048111b67c48fc51f860c447ea444f84520792222d22d14d910f67d28f411fb103a6074861e852f0f34074859c803f101c205801f052d10e62339064886b11f4293851d236d109e6608ce307aa277a20fca9909462dca20dc2ab197910660c2848687370e6c1794285880e0a1415c407f8d6e1afc360807e8827163c935440d8c5246ac84e84192111100e5b6891d16cd0fee3b9841b1072410203ec4c3097e109c03e43f380b2284470c439996ba2d2c5c48b8f13321b5c52894af26b904de09b8cce83b7328c0ed407d80fa164c1cc43ed96a62dc4513844d08aa2da42968b6683a3279c4ed89c7137e27740e889de87bf110426742738196032400d827287b72c645118b10878b2a6405b8992872b2844806435ba29a2844861435793224cac4cc43519b3a2f7219ec4d300590c061ff8e7085f32c5c5c28b5716fe265c1d28b74839b0d5c0e6851a85e32d5c9618b7e85bf0c7446e42d996da2d4c54c8b6b092a21a215cc361080d0ac64c98b6d16e20ab45b481ff11d905167bd81451f990abe53a897907aa29aa150caf1016e276a076c3cd01da4d4a14ec5d501de0a82138ce6b1f3909ae2a186fe8127006c00e809309a5099e7e98f9d04ee3dea12ec3db0865096e2df82f6849704c49a9423381c6328a10fd38116dd06f62df83c683730ab45a98a2316d906ce1e28abc8213272c1ea8c84819b273c0de8c9e8103332c53682f9190d01ee19c84bc80c34824971405f836606bc0854005871a0012022c07b2209001604082e903720014030801980024cf409c8778800b0e2404082d9003206e40028109008a02d415d8451019a195c2594019800a02040dc8109020e115c16c81930002018432280b50576114402f824b02a610341e183190b5e280c00c405f80be02d415d819b836206b4085409196ae066c5118b7e80c30204002804500c2024432d82d9053a0fd410f408187120202116cf4120e1087602092fa81030ddc0dc808105a60c9c0028109008a) (ReplayFast.packedGroup 6 0x7e041806f0ade2ab400784550c32007c01c408789b208aa041c3130196020c03783810dd61b8422a8087091e1eec19c809726920c6a043c08300de15bc1c686eb08aa021c07b837713964b0c4f0408781061bac03783810dc2115409b408380de15bc22a84570896003c2a6920f056101be00785fc80732c4c01081b8803f0e049d9929701de078c9a982d0801f00e4225844d08a2007c1c1806f00c6003c123824d011e0b9404192311485020e2ca80b300d601b41d785af0cfe020c8a490f7227a017426740839cd642ec30580ae80df007c031800f048e0b9441b83fc80c7003c00f824d00de020c12380390bb210c41c180628107071485e851d22a5018e04380631bba1d0c3a286f30dee020c8af924d2205018e03190c6810f452487b924d0f6e208471a915280df003c00f808f0272240c043824d15b6008416a86010dc201ba043c44b0071018e85f8063214d01b68638e6b22a501ae8ab8e6b2195018e1a38e348073003c17680630072003c00f808f08c6091c038806b0d324f6418783fd095901ae2d7806380c600e4007801f011e09342318adb02ba01c4172869914860eb2031c039001e007c047824d08c62b6c0ae85c50d8a10843d78283010e203c123824d00e20b9416a827306b602041fd8a430816101c34481210956076c19c403988ae007c1c1800f003e023c036845500721a64126843508220b9416a830f063210bc34a86990d22362c3b280cb0c8601ac1f980cd01ba045c08c8063280a1cfa01cc06d001e007c12685a70b4a1ef400b817b0c0a23fc2ec867f08220c3c27a9395007202bc0f4406d88aa01b42d740838aaa38d40b1406d801e007c1268383010e020c047807105ca0b54208806d086a108400b813d04e604c406680dd00c60c0404b8188827b10d4208813101ba064c09bc663012e0eda098c021027218043648a3717664dfc5e1410b846a4f7207ec1391b8a0cb408c40f581ea03f2049ce6b21761774865404b948e1c1a00fc00f0096042c18782d5002e04f4007804b05ca042c18781310d2a1a6404984e703ae113400f85951486106a00fc6990d221a544d58dc5027203d4956801e8127003c17582e50216012c17681310d32165400b84630296024c52183810ad204dc059414b9b8a0cb434c89ab027203d422088108263003c17582e50216012c176831908aa112c34c842f061e0b5400b806b026204f6956848d070215a409b406380c6067c1ca9026826f1d9492f81bc8263115408bc0cb0076094a035c3e31b8a01ac956803a8217012c2d740b383c202cc18e807f193d02cea3d84ed265613cc15589f280d700843f080b300d60ad45e68bc9027a28d2059c0210fc22f3c5db869d147d01fe0ff840080db01647358d768097003c176804a803f0d8400f406b935a26cc4ba813d135d012e007804b0b4e16942b7801705aa0bac035824f045207940368adb08c601fc408406d8ade172c285406b801e012c37086870ade52fa025c00f0ade052c35686b10dd2012c1c78199001e0b54175846306de10fc035824f02163bfc2428491026e0332035c00f05d60b54098404b801e0b542258459082215bc0a5838f0dd21ad4364806b0332005c127848d05c608a4036806124f61624059826108ea053c0e38161022e10bc1ff802d02aa012c0cd80ca819b03348a8411785ea005c24784af01962294025802d022e11f40a8416184e23f120a8c151140a27444e090d312f90546961930f137a20143c084d4829f1044186802101960c2c0a784990879053e4d189b321a626920a5c00f0ade0e3c30085cb08e2093a098c02100dd042e59285871cde0ea207ec41f1475037606e90bd20e2178489e40dd9cd60d3c86540cd9cd64312048ca3717c22eb45348bdc80d70b940074067874e121a007c00f0cba003c230800f05d2001422b838f08a21174033806b24e20242035c00f000a115c1c7845108ba019c035800f0cb6117430085c9027213d4156825280d716bc00782e9000a115c1c7845108ba196c03386010b9204e452182f880cf1a6432d82e90b5e123c30086c50b92172c09c88f505e2006c035806727f6054c344805f06722a22057ca110606432a049c38f08c610c421f836f02a607848bc90c31f9645c489f8c5522e9003e057800f08b2117c173927101261a6404840af8126003c34c8315063249c4065825307da0f42049c5af001f12940078017012615342af85f5030603341798aad02da02bc007801703060c3c34c85911312290c6438cd318a21a2c4ed40cd862a003a049c00f0b4e16943708017071e1ef447f817b0c0211c42e483150126117c0dc409385e617bc0a8833a801f1294007406f946e2f745f18bad17c211245eb400f801e114c007806f0abe17dc2fa80930a9a0b5c173845f02ae05b405780cd03260c342c88717112e11b41e184df01f203f415d80dd0366290c1b0847b0c86065a06ecb83166e247c5ab40cd801e0b5c03785f705ce0c6c0b082a2815f08a4121826b03ca02bc098409385ae0b9c556406f801e114c22c82d7071e47ec173845f033201bc358829f06da2d9c42f807d878a2db2037c6010b9204e40dc400f80fa17d42fb855f002e01bc06e873505e60c4c183844d064e14ac00b82a30b0e1344218844b0882130c11080f5199a333c5788a6d18de003c669406f80fa)) (q (ReplayFast.packedGroup 6 0x62027c04f07e60aec05a8649065a0c9c6e2832d057602d432483270ade2622027cead004201647018e41294e3daa015c51f0c1600cc015922114961a0c34087a3009e1e9203bc42500820d04305811b00ee3cc40c0821d0d061a043d187a903de06543ba882d2142485ca2d813f273218c43c5878f0f121e040e78819059202542bb8214809f0c441f581ef0eea485c0ba90a10c16046c10c842500820d0406c82ff0af61d0402781310a6a0f3a027c04f01361bc206cc631064604fc08d821900820d043c5878f0f121e0442481cf103234e495080d90a6a176c2bb82890b8504c633b884f254100ae098802a80ef147c31392ed1e6100c607c80310e1a1c5403b80092469058e0e4842b2612004c00a81be81d30adc0008350815b02b407483a8817702ec982407f8b961bea01cc03909ae01fa0b0c20109ae229403984da82bf145c0e6415d87be191a0aac1650321054e371844d0e5905467e880f922e9053e2978f32829b053436d86d119e1053664786cd192503fe8309081004203fc72a908c81ff0e1c07f4143a4c208aa07fc0ff07123e6207fd08101fe42940a1837b2121050e0108fe920c103fe07f9098825f14742f1920102e10386000800f0ade169c21486e10002005c0c681430c0102ee071806e81271ba498340818092508a036c1fd06621e7438c810301ae33246618493198100be1e381870791009e046810f025e02340138457065601cc04080e0804f00bc18c8699062a0d7c9d5800102924c9400087650a5e16b4286802708aa023429780011f82009405d800115820b62017c6950d2202d40978699082219fc04680f3000e0c5418c830f0eb20aec012842f089610d405d8aad070a09f4160863f00da0dcc0a6848b265200bc0c792ef012505366e8840f05ee2362097c12f011a079a097c12f011a0092097c001025d009e0008026825f115c09741498b0e1d4209bc45f142d03d614b8f8c81c30c5417940dd8b0a19aa066c2470009030e7068e351d7e51b41e08d6c817b1c4c91a40b3848e129200cc0191311018e000838700c5025e07493468107005c00a801d169218da040c025089e093a00fc001003d01ee114877880df01cc002811280d702349b140579422454a025c2d502d500b610f8b12804b043c012837304920bb41728057070e001c3bc830f28de0c64555807301e60e040618897005a012c208815307e201ea016c897001601cc079820d093e141c0b486e3089a1a6493b84c5077e054c016808080af015c087404b82c2291c025826e80af00942b0856905ca0bb416a8249000216bc1c380bd00de0e0402b8193036a290c06e405786e60c6c53084fd012e015c3318a4326921eec0664057800216bc106928908aa1134089806b09c2015a037c02504920b94061406b94860334037819d00d5009e2d6858704b5009601282e505aa093c013810f036a229c1b982fd051e091428085490f82039c19c8995076d009e012802680db290c21a813680c303848ba4027849e11c411488a706e6043c17682d500e6000417e828f048a0544005850124d61f040308027093e0adc0484061800203cc010834d05220c8415280f50bc62b2c69a90c0804f043c12782d5048a14043e08471051e002c93584f70436229c1b982e5000203cc275804926122b3c22a80b3024a0adc13d87bb02950096030824f046e08e49208373021e095417282ed05aa2aac0128049004e0c3c00380e7255a4cdc3018dfb0a12190c0a6838e804f000494492410b5e130c208808300de071c013806c810700042d7802101062f7a030c10f0002053c03040f582924322070d0c31f962b2c8ac4061849e08dc11c822925124904087825505ca0bb416a807300022aac01280490a6203841878007255a4cdc3018061148601b4037835b0516178c33988a321a6315a030c22925120bb416a80730002008415b838f00c210fc07a40e1821e0384944924106e609540398001063618f4377825905260f620a7c14f0b5d054614782450a9205ca0a7c30f000e1d6499b40b3883202ca09bc06d02c2294c7358acb229100b609b81ec804b4eac13d802d0f6a029c01240f5885e03d20a4cfd315964582070c6b907ea4cda045c0010115033e221877c8187000409c8779011700845e192fd17bd01ce04581e700e6033c87382eb02ce1164a3c81ad036a052415e935305ce006424a407381160bac08792f3019e030c22984590002038c072845f01c24efc98484f709f201cc0a740e181ca038c0708001071e137497185011b16053e6518ac1069a0b9c0a7405781be097c0c385010a12190c02b413d978e4b0c5f8411783ba22cc5be40cf8116033a05dc0010175033e23082e7019e081c08980e505d6000408b845f14160f6a067c151021e2aac103811301ca037c1b980cf05d6116400081a3065204bc22f84530816328c1d4813c82a3043c10381e702ce12cc024811301ca038406782eb0002117c26e8ac10a02362c651834c80f7290c012807a829f00641ed414ba3aa3f9c8dd8acb21c502f605e928280f7039c03d413d82be2b0425d823b069104de9d18320826314946f9406580ca432428b90c6822f0004067933c816735f419c407f863a01fa01cc31d007207dc4e840afa2aa46348a2831120fd020e8728e6b0fcd01be8aa8e6b219100e618e807f14c9) (ReplayFast.packedGroup 6 0x479c9df809709ee0274122834d096e04e473a408181da24cc32b406d805a012422f844d05aa05aa016c049005a032c0d8809a805b0e1c1bd81d303c601b48f393bf09f617f406792a323ce13e49df80cb005a02041e480910799020605a815300f603fa016c31927b2100c03d802d230901b61bd8429085a115406581e3016a0c6403d808108320f240be831322e60d5c036818e82fb0ab452783d0822f11d4a1d8c4f022e121a004c277001105861ea89e6805339cc1d880290f6502f60c890d0801303e429189eb23ee1d2c00480bc810b1ba40008017010a17f209fc45d14ed04de22a8a6c825701ec6638cbd0a5a32fa045c00113961bac9bc8992811315bc095405d9532022457981a500f60b94570808b15ee017457c83f708d206cc4c3405d85ca2b840d2808915e618bc0458af702c201ec72686d7261a1e6442486510a321e043f48a230bb200044c383d300ba0b54566412b81c2062a02ed4370c6a14ec99c805d24060daa045c2e515c204dc0d2808915e601ec296808a8113069403d8089130e113457b81b915c2114c50b812b07ee4b0c1e98af915de0dbc527817d027e2b320bec36f0b9219046f6844b047605f424086e1018904fe0448987089a2bdc0dc8ae1034a01ec2298a17261a1e6442487272586251c09f823115c6108c2258af083730b9454c4089837206940008af90da601cc50b844d076a1ca454c8aa115c2001c04441b9889a2bdc54c8073142e069403d812b05ca2b820d9c073142d06960d28987011a009454c41a58372069457c8afb07ee06cc57041a5834a06cc57d41a595f606f40d28aee837b00044c381b907a64cac57041b995ee117457d408983f201ec99d879d10122bdc98784690112112c57941b385de2a620d7c39f1dd906760ce8794835b00848c6826d2245068e3a484f10df9059601a8a0e81f73dfc7f180fb1f91057601f81a2820f05740b2810708e611040ef41a389061d2c39087430fb214cc258849b243906060108266805706040154077830201da0cfc1810e7506760c087028337060439b419783021aaa034c19700d242f20cbc043007e41c20cac6e126f5063e22d8c8c830301ec1f7400580e600141018180831b33e4203418b92ca48ea0c3ca8901e210220c1c32318ce31cc63d8c6d18f231dc19984c90cca16dc8584181821e00042d78113808a044a0bac0210b2e289207fc4bd02ea41e420a80fe82f731c401a86a682eb12f420b84232301054e5ba8b8116ae18e44cb40198032054a0b9c01920dd009600c8024819f0064067417180320a120b5c01904e5057600c815c82cf006415c41658032191a02fc01900bd04ee00c819a82630064408412f80320e12073c01901cd046600c84b2820f006426240fd80320fe2077c019077903b600c836281c7006472b40c580320462048c6b91ce2498a045c45515e101ee0768021020e2f8404880fd175a04e41bb808b146e0b945e180c500f6434a048c37705da0ddc045807f0042038c1bb812f045203f4175809081c70ddc045812f0472038c010800111fe17f4049880f01d203bc19f800e825f04e41bb812f0dc24de2097c08b27ba0084000837700fe0d445ee81390536038c0978be102761624395800e825f008407e8bad06ee0baca638a36820f0bb41bb40fd85aa0dda076c2eb06ed038e2b7837681bf006440940d983e207cc52f807313950316010843881170ddc172808b00422f0a045c0c50552008404589a6818b00845ce40bb8dc2483a04ec5fd0075026e00c86ba805f50142c9802e812b1724a0280ec80f304bc9d0822680b30a845eb404fa2ea14e48ac40458032000402780450466038c083818701be098c01280190129013e0228021020e02d402790c32192431c2f180e304a20084072800100b209e4127875b165a2a945bc404f8042014410980e3020e011411985750b2609441f780e5000203cc0278d571fa63f447e58fc90bc60d1402c8fc3049e3ebc5968b790a764ce47de83b31036208440f87690e821f5441486130c1e0f842cc86cf0d550146291851d2311013e022802100f2026c027805100b2441204dc021020e03cc04d8059152243f204dc5e3000201641278b6e80b308cc28081d500b101e602282330a0200840ea804f00a2440c02cc0bb05aa0312027c0f314b101361bd9160808b008408380e501c60754079834d054a01640278291008a02ec21985010642014c04d8035009a01e42f187050de639cc935916c81370164071804508660c840ea80bb0a020d3402782910042039406f80f3219242a42f1800307524302022c107054a0d340278291004203cc022809b2192178c28b86d90066415204dc0f30139013e00c8059020e0a941a6802101ca038c06f81d503ba0004079824b008a0144027837d0642026c0fd803500f21c1437983e7222e09b48b6404580420112027c019020e0a940f6805901c607540ee824b01e60e040108a47009d026e00c84130752162c04ac1eb0651016600c81070049013e43f8db10a52432200cc04f03ca08a400c80590999006600c8eb71c32376401f81e500b23ab447c81e51c32149c04a815702de119c6ac40958c8a013c0f2805904520cac19384cd05e501661c3804f87e6013c05a82ba809f1af435a86c1064e013c32480fc809f013c2a68d5e80330794114832d064e))) (q (q (ReplayFast.packedGroup 6 0x123c3108054802715bc513401181e61764093813f146e297c009805d1c0e1e543b1879d0e32177c2ec854d00f6004451380d510c24e1c16e401381e617640938a5f146e117418c8a7714f20044515830d14b5004651380f3024e0abc2268a6f1492042c3178a5f03fa01ec52b80111b96051c114834a802329242a6801101e6297c36b807b27ba0abc53592b30209004603d8a5f03fa372c3ce88090dae4f74535809305f629ca006c01500460e1c2ec801100f600d42978389000a0dec00193090026005c00685c9078e1804370814e801b03cc03d81d91bee0d4400c80b701f201747ea8319001900668158f7b206240a481a85191c6a480c73940178a5e01ec01a80032612004c1bd800507120e1c21087af004603cc56d844d15ba0a0c04280470c9e0da4265801d028a03e48159031005240a200ac011004603cc03d80350a5e16bc91887651b162ebc18c828702620174065838906f6019c1c380f700924c2441f803b002a2a6c226845f27b20064205851d00720abc022810905820b340a2812b203218e408f401180f600d401180f30022005c2978d8b175e037406f40118a5e05e42e385c90b960e24001930908ba00441208299055900e603d8be117b22f5c01c8bc2808f161c0a78df7075612a45af404580ba01ec05b805912f2272c4f2852d13b900e62968a368047008c03d80350a5e16bc6c58baf1f8216b418c850d008a269c06580030a5e01ec98489db002a05543578699020e03fa011c0230a5e00e4370819501c24c24008804700960a6201cc0010bb214bc01180610ade01ec01a89e7010a16c44f08583011608040d5879d10122fa400189da804700044c9401d880e102430b8121142a063400e803b06a200840078225004612e45214023a47612ec02f806f01cd00760c6800f08122d242038617024628541f1807b0122007406286e30dda117c08482af03f213842728081036e017200ec4070a12102401183ab0122109c03d8503003a0de430b84fb0242048c50a83e3002e1ac42eb845f01120c64102845d01060ee411e848f073a09a4050831303a209d40a68a5100721e743c994d28123101c30b8a150dd20a0c22f8167030e0814044c05d15da059c03d8a1501121a6c048842702ee059c04882af02e2101c204861709f614240908123142a005c18a8109063e138c077823d01a209a4a08819d018d02462038617142a0a0c27181868113101c284840900460174576807b0c2e13ec2818123142a0f8c00b84c127b20c6c04084fd0506097a040c14d084e042419b879d0f26274c0b0406f8b961724078406197be00044d340558da20d9c5c5404f80f600d601a838706b500d601a837b06b500d6027907722ea430c28e821300de3f2c8ac8053068600cc01a83e31d3e31c4030817b0e861d2c3a281f702520564379870b0dee1bc406180d3013e02640cf404fa0ee02240378fcb0122056c0ac803507c63a7c8ba90c30102025c38f9159009e31c403084770e861bcca368ebf2866035c3f587ef0b66066c02a8102812f0dec0e3409180de3f2c01980810e3e04cc08d913e81031ea43a4806f1f96430c0488c710101024615f914c806b45e401a90c3090641da01ac74b0f560244208806f1f96430c01a8527012e0d648a640978a4e01bc7e580350e9220b43a587210e861f648b886090122104421690771aa245ca048d17100de3f2c8bc8609218600d42939077023a107404887430e961d243ec8721105a156409a8abf08ca064c24d867f098245ca048d0772186120c8bc4089870e071a040c38722e901be1c481c70712453483b842522f101b636b86511c3e0b12020c04308f100fe020803f1f3d00e603d81831875006e13b90c0801b19143aa82250c4233241e98cec8007019c216842906f60e1c1af835d00064a5c52785c903ba003407a85fc801b4ecc00080170cd248140a1819912c9000e1bd8429085a019c1c3801b00ce0e1c2fe837b000a10a4216807b00ce0e241c3845508ae1164037835d0002104404085b10aea000400b880f0a9e03a47c6859503b217649c9803905c21414001849700da003481a900102ba09fa006c0f902a23f1c7ea80fb0a3214e40064003898e457488e800322d101be1ae800100de17f47f6808181120ab2037ca4f0aa6045a033c37b008a115401d8049000a00f40178190809305244da83c6808b00141c4810e803717f421084850912077494b80b0800b0e2400d8025000a08340378455277e0114589402d80f60fb2002c005085a0e84024801b000a229c01680810cde10b40128073000e037c17984630c82039a002c0810036001418c83731d864c92002c0050102006c012838706f6229c1b980670852000407981a70122038c10582a680cf122424386b90152002c1d340058102006c01280c1030a01ec453800502e603a403391730852100a040c01b06f60e1c012808107960004079807b15820182048cac102950206024801b004a0834453837300de115422691e7031a13fc09285b4805b082c18c811880370124064801b0092029405180fd005a05aa036d17d22e2459c8ad8fcd0052446a016c387005a006c05280a301fa02040e9806d05b6024200dc387005a01b439180a5014603f400d893305b603b4048c13b0421006e05480a70046006c2188387049e005c024837b0896) (ReplayFast.packedGroup 6 0x568e38e8a8027008400d902a801b008401a800d04ee40a480c810d1d15003601a900d217e016c8534003801a00d40078011000642f47ce90c70bc6004c00e92910f4a1bdc70b854502be146c1f286cb09de14dc29a90cb0d0218840cb878520aa34e485d400d9422003c001800b001a00540008256802b003c00880350a8a088c3a587ab252201e40009026801b015c001c03500060dec0078011000a00347e88f7b03023f1c7ea8039035e00547c48fc9083a058c7e6400d801e00d4001837b00ca001401a8019201a40c4814800d0d51006601a80f9004e431c0068018804f00d407c8065002209dc03c915f231641f4029883500ea1d2c38980bf025a00e200acf891f9e3e7400a8f7a800f001c5ef4019800e0062012c47f217d0036006801f8bc60046055801121920e1c028918920fe3f4c019880b0e861d2c3a280350de61c2c37b8e8f009900461c480aa800f009401f804f000e004400f4007801e117c003401f801e0004074833504ae08fc00f8425007100961c3803e802b1a1421180148047116401c40178a3e01da00ac523044e068c91c4011808a00fc00b801505ce01ec22f8157001e11641c38381005e05b494b8a4f280a0774486863d03260ebc2368001009e003c2ec81b70282123c00880230279005e00a808f094900560078027007d004607c80310fae0f72003c0110cba15bc003802c8023001c1c3801f070219742b7804f0736005c02340078dd611ac18380370e7e001c05e400b8082004401d400180f60002003c313000d00060148005000e06d40008457001500060028007036a0004005ca430071000622c844b08aa012c0028007063206d40c9800f006a0124012800b002a0004317800f085e0f8ca1980af02fe1f9495288450bc61572025c005000e0c640da854d148600a432e8035007211542258459085e0094000800b07c60b1c4704029800e00140da8a43003e00e2000c00100510126000809c808f0004156403d80024a8a012c00127ed006600089e2802b11940038313061a4ab411784550002064c0078411003e371401a803d008e0c940f68019009202ba003c0cb000300540008203000d000604680250001011e835905520fe09b41164007801e013c046804a80030054027800100aa2b0402c8b7316da03ac22b804716e201ec039800b00022dbc5a98469000e1ca45b44059808e01ec00a807c808f0054027808d0002011a02ac015009e02340008055008f011c92c40558cfe0a9c00ac08d004a0234106800f002a2c4a025c8a706e6005407180e880931a14253404781ca2b02022c00f0175010e86390a7219242f42f187c480571094015403f801e17f2017c381005d00ee01f905680732d9c17582e505da0b54206400f801a003a01bc60100c617fa014ccdb13ba0f5c66c40278c3215ac2b783810aa64a5c013920f03c61bac10b40278ade10cc00b400f801e009c18a8110804f044401381110d32127c046802500e604bc01481bb05e500a608880070d22037a011d001206a1094813401d806e010c7ce4019835a432a00bc56f0129004e01b87c48023010c0b2400b80f6002c00b8a730022297c00994152585004e00b8013003a080c00c807b0022297c00b8a2314e500764bc8a750022297c1fb8a72802328dc00b8a73001629e40098a75002225e498f831300b900469bb8023003a01740058a79002629d451b80111491008e1058018803b082c0058a79002629d451b801714e600640fa84a10b2e05d435289828033005c539801300d6036a00bc45d002e01740098a75001629e43668a77026e128c310844d14de5074423882f1ede28da00bc0170626297a008c5670021005e0058a79146e005c4bc832f0f322124226845d08aa29bc53b8a6d0c5e21f200bc00b146e004c2d78205011a0056089810e80230c2452d400b946e004c53a831514be002c18c86e300ba381c3ce879300220834226816908aa139c5378a7114da123c432830f14b5004651b831514be004c53a800b06320174703879d0e661e6442487e901b2005453b86db00f625e406580b7089a11545378a6d0c5e005c008864b00322dec0d481c1083a10ea00cc423082a06840e0843a802f02dc399864d24d241240e184230341002e0098a75062a297c539800b07ee25e2005c01514ee0c6402e8a73146e0c5452f801314ea381c3ce8809056629b403d92c31446123c06d8a37062a297c0098a750632017470387990fd2005453b80070e52002c5378365086e0f8c001842e802b117418c805d08ae28dc5368a73062a0c1452f4013802600044bc801514e60c541898307146e29e402e826514b50056009820f272e123c22a8a6d08ba29dc0008979062a0c4c1838a3714f2017452d80b70d96188457680b88027297c00a8a730dba004c000897900f64c343ce880905f629ac2e487b9113a004c00a8a7314be01ec961848f261a1e74404800112f21b7417d8a6b282a045453c849d14da007c0c29261276600341af835d12ca06240438295074602b41b84015944e004c00a8add14d5005600a800d002617f200ac00112f2035c52f845d14ee1b5c00985d900f628dc03f8a49002a017405b8a5102021e643ca80710fd21d8c1c7828d089a0d94537862f0c6a003c0368545023d0056000897903fa01ec22a8e7706324f145368a7114f2)) (q (ReplayFast.packedGroup 3 0x14009800b13721d2c3d59460802b0d542fc9000801300140098015002e00240274017802601ec813401380f60014009401580f63f12006c07b0021000e0018b12800f000c00385eb003d0016027800f07060e241c680b300f6000c008802500d2010c7aa83928007003c0008003001a095c0c882510042004419a8015047e11bc8068e17002d000e22c8005004200e4007833500320e1c001400580460014010803d1485000e0b78002802b008400a4019847e109412b4015a17609dc812400d80420034009c38700050036010801107160dfc0668f73006a003400981410502006413b90bf002a429a00cd0292032) (q (ReplayFast.packedGroup 1 0xe1c126801100260014006800b00560022000c001218d004e00090bc801b000482a400b800242ea004c0011f3900168658001801e00340008009002a) (ReplayFast.packedGroup 0 0x300f6003c01a80070002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31896 : (runProg 6 (evenMask 217) (s31896,get4 s31896 0) p31896).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1.H3 := by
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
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
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z733 := (m.upC 14 0 [12, 30] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z736 := (m.upC 14 0 [10, 30] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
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
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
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
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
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
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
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
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3894 := (m.poolC true [7] [16, 32] 0 1 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3987 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5926 := (m.poolC false [39] [30, 46] 0 1 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5973 := (m.poolC false [3, 23] [30] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6013 := (m.poolC false [3, 45] [30] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 53] [30] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6177 := (m.poolC false [17, 23] [30] 0 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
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
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6385 := (m.poolC false [23, 45] [30] 0 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 36] [30] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6649 := (m.poolC false [39, 57] [30] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [20, 23, 40] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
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
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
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
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  intro h20 h38 h86 h88 h90 h92 h94 h100 h102 h104 h108
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u89 := (R u94 (R u92 (R u90 Z1315 90) 92) 94)
  have u82 := (R u94 (R u92 (R u90 Z1325 90) 92) 94)
  have u74 := (R u94 (R u92 (R u90 Z1326 90) 92) 94)
  have u122 := (R u94 (R u92 (R u90 Z1327 90) 92) 94)
  have u28 := (R u92 Z1394 92)
  have u30 := (R u94 Z1500 94)
  have u36 := (R u100 Z1818 100)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s31896 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3758,(R (R Z6887 u74 74) u88 88),(R u1 Z3 1)⟩,⟨(R u15 Z768 15),Z4897,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z2119,(R Z5415 u86 86),Z2119,Z2119⟩,⟨(R (R Z2910 u88 88) u104 104),(R Z6156 u74 74),(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩⟩,⟨⟨(R u100 Z174 100),Z4006,(R (R (R Z7094 u74 74) u88 88) u122 122),(R u100 Z174 100)⟩,⟨Z1129,Z5039,Z1129,Z1129⟩,⟨Z2338,Z5702,Z2338,Z2338⟩,⟨Z3182,Z6312,Z3182,Z3182⟩⟩,⟨⟨Z374,(R Z4310 u86 86),(R Z7316 u88 88),Z374⟩,⟨(R u94 Z1481 94),Z5168,(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R u113 Z2530 113),Z5824,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3326,(R Z6567 u122 122),Z3326,Z3326⟩⟩,⟨⟨(R u79 Z646 79),(R Z4751 u20 20),(R (R Z7556 u88 88) u122 122),(R u79 Z646 79)⟩,⟨(R u108 (R u100 Z1852 100) 108),(R Z5295 u20 20),(R u108 (R u100 Z1852 100) 108),(R u108 (R u100 Z1852 100) 108)⟩,⟨(R u49 Z2719 49),Z6015,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3575,Z6727,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3799,Z6944,(R u65 Z27 65)⟩,⟨(R (R Z886 u20 20) u26 26),(R Z4922 u20 20),(R (R Z886 u20 20) u26 26),(R (R Z886 u20 20) u26 26)⟩,⟨Z2154,(R (R Z5478 u38 38) u102 102),Z2154,Z2154⟩,⟨Z2977,(R (R Z6184 u82 82) u89 89),Z2977,Z2977⟩⟩,⟨⟨(R u1 Z213 1),Z4092,(R Z7167 u74 74),(R u1 Z213 1)⟩,⟨Z1181,(R Z5069 u20 20),Z1181,Z1181⟩,⟨Z2364,Z5735,Z2364,Z2364⟩,⟨(R u63 Z3235 63),(R (R Z6374 u88 88) u104 104),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4478 u38 38) u102 102),(R Z7409 u88 88),(R u65 Z447 65)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5211 u20 20),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2547 49),Z5856,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3418,Z6595,Z3418,Z3418⟩⟩,⟨⟨(R Z692 u30 30),(R Z4784 u86 86),(R Z7747 u122 122),(R Z692 u30 30)⟩,⟨Z1897,(R Z5320 u86 86),Z1897,Z1897⟩,⟨(R Z2778 u38 38),(R Z6036 u82 82),(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3620,(R Z6755 u82 82),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3849,(R Z7000 u122 122),(R u1 Z44 1)⟩,⟨Z966,(R Z4951 u86 86),Z966,Z966⟩,⟨(R u108 Z2218 108),Z5601,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u127 Z3063 127),(R Z6222 u82 82),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z275,(R (R Z4189 u20 20) u86 86),(R (R Z7207 u82 82) u88 88),Z275⟩,⟨Z1341,(R Z5087 u86 86),Z1341,Z1341⟩,⟨(R Z2399 u102 102),(R (R Z5791 u38 38) u102 102),(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨(R u127 Z3259 127),(R Z6416 u89 89),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z4600 u38 38) u102 102),(R (R Z7497 u88 88) u89 89),(R u15 Z519 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5246 u20 20),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2622 113),Z5954,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3467,(R Z6642 u104 104),Z3467,Z3467⟩⟩,⟨⟨(R u15 Z731 15),Z4834,(R Z7786 u122 122),(R u15 Z731 15)⟩,⟨Z2001,(R Z5361 u86 86),Z2001,Z2001⟩,⟨(R u63 Z2826 63),Z6091,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3666,(R Z6792 u122 122),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3880,(R (R (R Z7052 u74 74) u82 82) u122 122),(R u65 Z117 65)⟩,⟨(R Z1074 u86 86),Z5004,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u108 (R u100 Z2288 100) 108),Z5642,(R u108 (R u100 Z2288 100) 108),(R u108 (R u100 Z2288 100) 108)⟩,⟨(R u63 Z3125 63),Z6258,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4256 u86 86),(R Z7270 u82 82),(R u79 Z331 79)⟩,⟨(R u92 Z1428 92),(R (R Z5139 u38 38) u102 102),(R u92 Z1428 92),(R u92 Z1428 92)⟩,⟨(R u108 Z2492 108),(R (R Z5807 u38 38) u102 102),(R u108 Z2492 108),(R u108 Z2492 108)⟩,⟨(R u127 Z3292 127),Z6538,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R (R Z590 u28 28) u44 44),Z4658,(R Z7537 u88 88),(R (R Z590 u28 28) u44 44)⟩,⟨(R u100 Z1754 100),(R Z5266 u20 20),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R u100 Z2683 100),Z5990,(R u100 Z2683 100),(R u100 Z2683 100)⟩,⟨Z3531,(R Z6698 u122 122),Z3531,Z3531⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z4872 u38 38) u102 102),(R Z7842 u122 122),(R u79 Z750 79)⟩,⟨(R (R Z2056 u36 36) u38 38),(R (R (R Z5388 u38 38) u86 86) u102 102),(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,⟨Z2866,(R Z6130 u74 74),Z2866,Z2866⟩,⟨Z3704,(R Z6855 u122 122),Z3704,Z3704⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3762,(R (R Z6900 u74 74) u122 122),(R u1 Z8 1)⟩,⟨(R u79 Z791 79),Z4902,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z2131,Z5439,Z2131,Z2131⟩,⟨(R u49 Z2920 49),(R Z6163 u74 74),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z184,(R (R Z4016 u38 38) u102 102),(R Z7134 u74 74),Z184⟩,⟨Z1148,Z5048,Z1148,Z1148⟩,⟨Z2344,(R (R Z5719 u38 38) u102 102),Z2344,Z2344⟩,⟨(R Z3199 u30 30),Z6336,(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨Z390,(R (R Z4336 u38 38) u102 102),Z7356,Z390⟩,⟨(R u94 Z1529 94),Z5190,(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨(R u113 Z2534 113),Z5834,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3353,(R Z6574 u104 104),Z3353,Z3353⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4768 u20 20) u86 86),(R Z7564 u88 88),(R u79 Z657 79)⟩,⟨(R u108 (R u100 Z1859 100) 108),(R Z5303 u20 20),(R u108 (R u100 Z1859 100) 108),(R u108 (R u100 Z1859 100) 108)⟩,⟨(R u113 Z2733 113),Z6020,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3591,(R (R Z6734 u74 74) u88 88),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3813,(R Z6950 u88 88),(R u65 Z31 65)⟩,⟨Z917,(R Z4930 u20 20),Z917,Z917⟩,⟨(R u108 Z2164 108),Z5489,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R Z2991 u26 26),(R Z6198 u82 82),(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4128 u86 86),(R (R Z7188 u82 82) u88 88),(R u65 Z227 65)⟩,⟨Z1190,(R Z5073 u86 86),Z1190,Z1190⟩,⟨Z2377,Z5740,Z2377,Z2377⟩,⟨(R u63 Z3244 63),(R Z6387 u88 88),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z463,(R (R Z4520 u38 38) u102 102),Z7449,Z463⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5216 u20 20),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2551 49),Z5865,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3437,(R Z6602 u104 104),Z3437,Z3437⟩⟩,⟨⟨(R Z696 u30 30),(R Z4791 u86 86),Z7755,(R Z696 u30 30)⟩,⟨(R Z1920 u102 102),(R Z5326 u86 86),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R Z2800 u102 102),(R Z6050 u89 89),(R Z2800 u102 102),(R Z2800 u102 102)⟩,⟨Z3637,(R Z6761 u82 82),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3860,(R (R Z7021 u104 104) u122 122),(R u65 Z68 65)⟩,⟨(R u92 Z1005 92),(R (R Z4957 u38 38) u102 102),(R u92 Z1005 92),(R u92 Z1005 92)⟩,⟨Z2241,Z5605,Z2241,Z2241⟩,⟨Z3082,(R Z6227 u82 82),Z3082,Z3082⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),(R Z4206 u20 20),(R (R Z7213 u82 82) u88 88),(R (R Z296 u86 86) u102 102)⟩,⟨(R Z1366 u28 28),Z5101,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z5795 u38 38) u102 102),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3264,(R Z6426 u89 89),Z3264,Z3264⟩⟩,⟨⟨(R u79 Z539 79),(R (R Z4608 u38 38) u102 102),(R Z7522 u88 88),(R u79 Z539 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5253 u20 20),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2635 113),(R Z5960 u74 74),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3493,Z6659,Z3493,Z3493⟩⟩,⟨⟨(R u15 Z736 15),Z4845,(R (R Z7802 u104 104) u122 122),(R u15 Z736 15)⟩,⟨(R Z2025 u104 104),(R Z5367 u86 86),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u127 Z2840 127),(R Z6098 u122 122),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3684,(R Z6798 u88 88),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3885,(R (R Z7067 u74 74) u122 122),(R u65 Z128 65)⟩,⟨Z1080,Z5010,Z1080,Z1080⟩,⟨Z2301,Z5656,Z2301,Z2301⟩,⟨(R u63 Z3140 63),Z6272,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4268 u86 86),(R (R (R Z7277 u82 82) u104 104) u122 122),(R u79 Z341 79)⟩,⟨(R u92 (R u90 Z1433 90) 92),Z5145,(R u92 (R u90 Z1433 90) 92),(R u92 (R u90 Z1433 90) 92)⟩,⟨(R u49 Z2509 49),(R (R Z5811 u38 38) u102 102),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3298 127),Z6547,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u92 Z608 92),Z4684,(R Z7542 u88 88),(R u92 Z608 92)⟩,⟨(R Z1787 u36 36),(R (R (R Z5279 u20 20) u38 38) u102 102),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u100 Z2689 100),Z5995,(R u100 Z2689 100),(R u100 Z2689 100)⟩,⟨Z3543,Z6704,Z3543,Z3543⟩⟩,⟨⟨(R u79 Z755 79),Z4876,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z2095,(R Z5394 u86 86),Z2095,Z2095⟩,⟨Z2876,(R Z6135 u74 74),Z2876,Z2876⟩,⟨Z3719,(R Z6866 u104 104),Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3767,(R (R Z6910 u82 82) u104 104),(R u65 Z19 65)⟩,⟨Z810,Z4908,Z810,Z810⟩,⟨Z2136,Z5453,Z2136,Z2136⟩,⟨(R u49 Z2929 49),(R Z6170 u82 82),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨Z188,Z4038,(R (R Z7144 u74 74) u122 122),Z188⟩,⟨Z1167,(R Z5058 u20 20),Z1167,Z1167⟩,⟨Z2349,(R (R Z5723 u38 38) u102 102),Z2349,Z2349⟩,⟨(R u94 Z3212 94),(R Z6346 u122 122),(R u94 Z3212 94),(R u94 Z3212 94)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z4426,(R (R Z7398 u88 88) u89 89),(R (R Z403 u88 88) u104 104)⟩,⟨(R u94 Z1536 94),(R (R Z5197 u20 20) u86 86),(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R u113 Z2538 113),Z5846,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3376,Z6580,Z3376,Z3376⟩⟩,⟨⟨Z669,(R Z4773 u20 20),(R Z7594 u89 89),Z669⟩,⟨Z1871,(R Z5309 u20 20),Z1871,Z1871⟩,⟨(R u113 Z2744 113),(R Z6026 u122 122),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3596,(R Z6742 u74 74),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3826,(R Z6956 u88 88),(R u1 Z36 1)⟩,⟨(R Z940 u20 20),(R Z4936 u20 20),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2189,Z5495,Z2189,Z2189⟩,⟨(R u63 Z3025 63),(R Z6203 u82 82),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u65 Z238 65),Z4145,(R Z7194 u82 82),(R u65 Z238 65)⟩,⟨Z1197,(R (R (R Z5079 u38 38) u86 86) u102 102),Z1197,Z1197⟩,⟨Z2384,Z5744,Z2384,Z2384⟩,⟨(R u127 Z3250 127),(R Z6392 u88 88),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z481,Z4542,(R Z7470 u104 104),Z481⟩,⟨(R (R Z1627 u28 28) u30 30),(R Z5221 u20 20),(R (R Z1627 u28 28) u30 30),(R (R Z1627 u28 28) u30 30)⟩,⟨(R (R Z2593 u82 82) u122 122),(R Z5882 u74 74),(R (R Z2593 u82 82) u122 122),(R (R Z2593 u82 82) u122 122)⟩,⟨Z3454,Z6620,Z3454,Z3454⟩⟩,⟨⟨(R u94 Z711 94),(R Z4796 u86 86),Z7764,(R u94 Z711 94)⟩,⟨Z1978,(R Z5345 u86 86),Z1978,Z1978⟩,⟨(R (R Z2804 u86 86) u102 102),Z6066,(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩,⟨Z3644,Z6769,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3866,(R Z7036 u122 122),(R u1 Z91 1)⟩,⟨Z1023,Z4963,Z1023,Z1023⟩,⟨(R u108 (R u100 Z2276 100) 108),(R (R Z5618 u38 38) u102 102),(R u108 (R u100 Z2276 100) 108),(R u108 (R u100 Z2276 100) 108)⟩,⟨(R (R Z3096 u28 28) u44 44),(R (R Z6232 u82 82) u122 122),(R (R Z3096 u28 28) u44 44),(R (R Z3096 u28 28) u44 44)⟩⟩,⟨⟨Z300,(R (R (R Z4220 u20 20) u38 38) u102 102),(R (R Z7225 u82 82) u89 89),Z300⟩,⟨(R Z1393 u89 89),Z5121,(R Z1393 u89 89),(R Z1393 u89 89)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z5799 u38 38) u102 102),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3268 63),(R Z6440 u89 89),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4616 u38 38) u102 102),(R Z7527 u88 88),(R u79 Z555 79)⟩,⟨Z1712,(R Z5257 u20 20),Z1712,Z1712⟩,⟨Z2658,Z5966,Z2658,Z2658⟩,⟨Z3500,Z6667,Z3500,Z3500⟩⟩,⟨⟨(R u79 Z742 79),Z4855,(R Z7817 u122 122),(R u79 Z742 79)⟩,⟨Z2038,(R Z5371 u86 86),Z2038,Z2038⟩,⟨(R u127 Z2849 127),(R Z6106 u74 74),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3691,(R Z6803 u88 88),Z3691,Z3691⟩⟩⟩,⟨⟨⟨Z141,(R (R Z3938 u38 38) u102 102),(R (R Z7085 u74 74) u88 88),Z141⟩,⟨Z1088,(R (R Z5024 u38 38) u102 102),Z1088,Z1088⟩,⟨Z2315,(R (R Z5674 u38 38) u102 102),Z2315,Z2315⟩,⟨(R u127 Z3154 127),Z6284,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z349,(R (R (R Z4280 u38 38) u86 86) u102 102),(R (R Z7291 u82 82) u122 122),Z349⟩,⟨(R u92 Z1440 92),(R (R Z5158 u38 38) u102 102),(R u92 Z1440 92),(R u92 Z1440 92)⟩,⟨(R u49 Z2518 49),(R (R Z5815 u38 38) u102 102),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3317,Z6556,Z3317,Z3317⟩⟩,⟨⟨Z618,Z4733,(R (R Z7546 u88 88) u104 104),Z618⟩,⟨(R u100 Z1797 100),(R (R (R Z5283 u20 20) u38 38) u102 102),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u100 Z2693 100),Z6000,(R u100 Z2693 100),(R u100 Z2693 100)⟩,⟨Z3550,(R Z6710 u122 122),Z3550,Z3550⟩⟩,⟨⟨(R u15 Z760 15),Z4884,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2107,(R Z5399 u86 86),Z2107,Z2107⟩,⟨Z2883,(R Z6140 u74 74),Z2883,Z2883⟩,⟨Z3733,(R Z6873 u122 122),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3774,(R Z6918 u88 88),(R u65 Z23 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4915,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2144,(R (R Z5474 u38 38) u102 102),Z2144,Z2144⟩,⟨(R u113 Z2955 113),(R (R Z6178 u82 82) u88 88),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u1 Z201 1),Z4064,(R (R (R Z7157 u74 74) u104 104) u122 122),(R u1 Z201 1)⟩,⟨(R Z1176 u88 88),(R (R (R Z5064 u20 20) u38 38) u102 102),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2355,Z5729,Z2355,Z2355⟩,⟨(R u94 Z3223 94),(R Z6367 u88 88),(R u94 Z3223 94),(R u94 Z3223 94)⟩⟩,⟨⟨(R u1 Z411 1),Z4448,(R (R Z7404 u88 88) u104 104),(R u1 Z411 1)⟩,⟨(R u94 (R u90 Z1545 90) 94),(R (R Z5204 u20 20) u86 86),(R u94 (R u90 Z1545 90) 94),(R u94 (R u90 Z1545 90) 94)⟩,⟨(R u49 Z2543 49),Z5850,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3397,Z6590,Z3397,Z3397⟩⟩,⟨⟨Z682,(R Z4780 u20 20),Z7737,Z682⟩,⟨(R Z1892 u38 38),(R Z5314 u86 86),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R Z2774 u38 38),(R Z6031 u74 74),(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3616,(R (R Z6747 u74 74) u122 122),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3832,(R Z6994 u104 104),(R u1 Z40 1)⟩,⟨Z950,(R Z4944 u86 86),Z950,Z950⟩,⟨(R Z2211 u44 44),Z5505,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u127 Z3056 127),(R Z6211 u82 82),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R Z269 u38 38),Z4160,(R (R Z7201 u82 82) u122 122),(R Z269 u38 38)⟩,⟨(R Z1207 u20 20),(R Z5083 u86 86),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R Z2395 u102 102),Z5750,(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨(R u127 Z3254 127),(R (R Z6399 u88 88) u122 122),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z512,(R (R Z4592 u38 38) u102 102),(R Z7485 u122 122),Z512⟩,⟨(R Z1631 u28 28),(R Z5241 u20 20),(R Z1631 u28 28),(R Z1631 u28 28)⟩,⟨(R u49 Z2597 49),Z5918,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3462,(R Z6630 u104 104),Z3462,Z3462⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z4804 u38 38) u102 102),(R Z7768 u122 122),(R u15 Z726 15)⟩,⟨Z1989,(R Z5350 u86 86),Z1989,Z1989⟩,⟨(R u63 Z2815 63),Z6072,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3651,(R Z6779 u88 88),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3875,(R (R (R Z7046 u74 74) u82 82) u104 104),(R u1 Z102 1)⟩,⟨Z1064,Z4987,Z1064,Z1064⟩,⟨(R u108 (R u100 Z2283 100) 108),Z5633,(R u108 (R u100 Z2283 100) 108),(R u108 (R u100 Z2283 100) 108)⟩,⟨(R u108 Z3114 108),(R Z6242 u89 89),(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R u15 Z315 15),(R Z4244 u20 20),(R Z7254 u82 82),(R u15 Z315 15)⟩,⟨(R u92 (R u90 Z1424 90) 92),(R (R Z5129 u38 38) u102 102),(R u92 (R u90 Z1424 90) 92),(R u92 (R u90 Z1424 90) 92)⟩,⟨(R Z2476 u44 44),(R (R Z5803 u38 38) u102 102),(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨(R u63 Z3272 63),(R (R Z6448 u89 89) u122 122),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z567,Z4634,(R (R Z7532 u88 88) u104 104),Z567⟩,⟨(R Z1736 u36 36),(R Z5262 u20 20),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R (R Z2672 u20 20) u36 36),(R Z5974 u88 88),(R (R Z2672 u20 20) u36 36),(R (R Z2672 u20 20) u36 36)⟩,⟨Z3519,Z6691,Z3519,Z3519⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z4868 u38 38) u102 102),(R Z7830 u104 104),(R u79 Z746 79)⟩,⟨(R (R Z2051 u36 36) u38 38),(R (R (R Z5384 u38 38) u86 86) u102 102),(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨Z2859,(R (R Z6114 u74 74) u88 88),Z2859,Z2859⟩,⟨Z3697,(R Z6841 u104 104),Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R Z3986 u86 86),(R (R Z7089 u74 74) u88 88),(R (R Z164 u20 20) u36 36)⟩,⟨(R Z1097 u30 30),(R (R Z5028 u38 38) u102 102),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z2326,(R (R Z5678 u38 38) u102 102),Z2326,Z2326⟩,⟨(R u127 Z3165 127),(R Z6294 u88 88),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z366,(R Z4297 u86 86),(R Z7311 u88 88),Z366⟩,⟨Z1465,(R (R Z5162 u38 38) u102 102),Z1465,Z1465⟩,⟨(R u113 Z2526 113),Z5820,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3321,Z6562,Z3321,Z3321⟩⟩,⟨⟨(R u15 Z632 15),(R (R Z4742 u38 38) u102 102),(R (R (R Z7551 u88 88) u104 104) u122 122),(R u15 Z632 15)⟩,⟨Z1817,(R Z5289 u20 20),Z1817,Z1817⟩,⟨(R u49 Z2706 49),Z6007,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3559,Z6716,Z3559,Z3559⟩⟩,⟨⟨(R u15 Z764 15),Z4890,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z2112,(R Z5410 u86 86),Z2112,Z2112⟩,⟨(R Z2906 u104 104),(R Z6147 u74 74),(R Z2906 u104 104),(R Z2906 u104 104)⟩,⟨Z3741,Z6881,Z3741,Z3741⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3759,(R Z6891 u74 74),(R u1 Z4 1)⟩,⟨(R u79 Z786 79),Z4898,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2121,(R Z5416 u86 86),Z2121,Z2121⟩,⟨(R (R Z2911 u88 88) u104 104),(R Z6158 u74 74),(R (R Z2911 u88 88) u104 104),(R (R Z2911 u88 88) u104 104)⟩⟩,⟨⟨(R u100 Z177 100),Z4007,(R (R Z7097 u74 74) u89 89),(R u100 Z177 100)⟩,⟨Z1130,Z5042,Z1130,Z1130⟩,⟨Z2340,Z5703,Z2340,Z2340⟩,⟨Z3188,Z6314,Z3188,Z3188⟩⟩,⟨⟨Z377,Z4320,(R Z7317 u88 88),Z377⟩,⟨(R u94 Z1482 94),Z5178,(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨(R u113 Z2531 113),Z5828,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3327,(R Z6568 u122 122),Z3327,Z3327⟩⟩,⟨⟨(R u79 Z647 79),(R Z4752 u86 86),(R Z7561 u88 88),(R u79 Z647 79)⟩,⟨(R u108 (R u100 Z1853 100) 108),(R Z5296 u20 20),(R u108 (R u100 Z1853 100) 108),(R u108 (R u100 Z1853 100) 108)⟩,⟨(R u113 Z2727 113),Z6016,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3578,Z6729,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3800,(R Z6945 u122 122),(R u65 Z28 65)⟩,⟨(R Z887 u20 20),(R Z4925 u20 20),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z2155,(R (R Z5479 u38 38) u102 102),Z2155,Z2155⟩,⟨Z2979,(R Z6194 u82 82),Z2979,Z2979⟩⟩,⟨⟨(R u65 Z221 65),(R Z4122 u20 20),(R (R Z7169 u74 74) u122 122),(R u65 Z221 65)⟩,⟨Z1184,(R Z5070 u20 20),Z1184,Z1184⟩,⟨Z2367,Z5736,Z2367,Z2367⟩,⟨(R u63 Z3237 63),(R (R Z6375 u88 88) u104 104),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4480 u38 38) u102 102),(R (R Z7410 u88 88) u122 122),(R u65 Z450 65)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R (R Z5213 u20 20) u38 38) u102 102),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2548 49),Z5857,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3420,(R Z6598 u122 122),Z3420,Z3420⟩⟩,⟨⟨Z693,(R Z4786 u86 86),(R Z7751 u104 104),Z693⟩,⟨Z1911,(R Z5323 u86 86),Z1911,Z1911⟩,⟨(R Z2779 u38 38),Z6038,(R Z2779 u38 38),(R Z2779 u38 38)⟩,⟨Z3632,(R Z6756 u82 82),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3854,Z7007,(R u1 Z45 1)⟩,⟨Z967,Z4953,Z967,Z967⟩,⟨(R u108 Z2219 108),Z5602,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3068,(R Z6223 u82 82),Z3068,Z3068⟩⟩,⟨⟨Z284,(R (R Z4190 u20 20) u86 86),(R (R (R Z7208 u82 82) u88 88) u104 104),Z284⟩,⟨Z1355,Z5091,Z1355,Z1355⟩,⟨(R Z2400 u102 102),(R (R Z5792 u38 38) u102 102),(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨(R u127 Z3260 127),(R Z6418 u89 89),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z524 15),(R (R Z4602 u38 38) u102 102),(R (R Z7498 u88 88) u89 89),(R u15 Z524 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5247 u20 20),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2624 113),Z5955,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3488,(R Z6644 u104 104),Z3488,Z3488⟩⟩,⟨⟨(R u15 Z732 15),Z4835,(R Z7793 u122 122),(R u15 Z732 15)⟩,⟨Z2002,(R (R (R Z5364 u38 38) u86 86) u102 102),Z2002,Z2002⟩,⟨Z2829,Z6092,Z2829,Z2829⟩,⟨Z3668,(R (R Z6793 u88 88) u89 89),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3881,(R (R Z7054 u74 74) u88 88),(R u65 Z118 65)⟩,⟨Z1075,Z5005,Z1075,Z1075⟩,⟨(R u108 Z2291 108),Z5647,(R u108 Z2291 108),(R u108 Z2291 108)⟩,⟨(R u63 Z3126 63),Z6260,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u79 Z334 79),(R Z4262 u86 86),(R (R Z7274 u82 82) u104 104),(R u79 Z334 79)⟩,⟨(R u92 Z1429 92),Z5140,(R u92 Z1429 92),(R u92 Z1429 92)⟩,⟨(R u108 Z2493 108),(R (R Z5808 u38 38) u102 102),(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨(R u127 Z3293 127),Z6539,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u92 Z599 92),Z4660,(R (R Z7538 u88 88) u122 122),(R u92 Z599 92)⟩,⟨(R Z1763 u102 102),(R Z5267 u20 20),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u100 Z2685 100),Z5991,(R u100 Z2685 100),(R u100 Z2685 100)⟩,⟨Z3536,(R Z6700 u122 122),Z3536,Z3536⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z4873 u38 38) u102 102),(R Z7851 u122 122),(R u79 Z751 79)⟩,⟨Z2083,(R (R (R Z5389 u38 38) u86 86) u102 102),Z2083,Z2083⟩,⟨Z2871,(R Z6131 u74 74),Z2871,Z2871⟩,⟨Z3706,(R Z6856 u104 104),Z3706,Z3706⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3763,(R Z6902 u82 82),(R u1 Z9 1)⟩,⟨(R u79 Z792 79),(R Z4904 u20 20),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z2133,(R (R Z5445 u38 38) u102 102),Z2133,Z2133⟩,⟨(R u49 Z2921 49),(R Z6164 u74 74),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u100 Z185 100),Z4017,(R Z7135 u74 74),(R u100 Z185 100)⟩,⟨Z1153,Z5051,Z1153,Z1153⟩,⟨Z2345,(R (R Z5720 u38 38) u102 102),Z2345,Z2345⟩,⟨(R Z3200 u30 30),Z6338,(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨(R Z400 u88 88),Z4352,(R Z7361 u122 122),(R Z400 u88 88)⟩,⟨(R u94 Z1530 94),(R (R Z5193 u20 20) u86 86),(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨(R u113 Z2535 113),Z5838,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3357,(R Z6576 u104 104),Z3357,Z3357⟩⟩,⟨⟨(R u79 Z658 79),(R Z4769 u20 20),(R (R Z7565 u88 88) u122 122),(R u79 Z658 79)⟩,⟨(R u100 Z1860 100),(R Z5306 u20 20),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u113 Z2738 113),Z6022,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3593,(R Z6738 u74 74),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3817,(R Z6951 u88 88),(R u65 Z32 65)⟩,⟨Z934,(R Z4933 u20 20),Z934,Z934⟩,⟨Z2167,Z5490,Z2167,Z2167⟩,⟨Z3018,(R Z6199 u82 82),Z3018,Z3018⟩⟩,⟨⟨(R u65 Z232 65),Z4132,(R (R Z7189 u82 82) u89 89),(R u65 Z232 65)⟩,⟨Z1191,(R Z5075 u86 86),Z1191,Z1191⟩,⟨Z2378,Z5741,Z2378,Z2378⟩,⟨(R u63 Z3247 63),(R Z6388 u88 88),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z470,Z4534,Z7451,Z470⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5218 u20 20),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2568 113),Z5866,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3439,Z6616,Z3439,Z3439⟩⟩,⟨⟨(R Z697 u30 30),(R Z4792 u86 86),Z7756,(R Z697 u30 30)⟩,⟨(R Z1922 u102 102),(R Z5341 u86 86),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R Z2801 u86 86),Z6062,(R Z2801 u86 86),(R Z2801 u86 86)⟩,⟨Z3639,(R Z6762 u82 82),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R (R Z87 u74 74) u82 82),Z3861,Z7023,(R (R Z87 u74 74) u82 82)⟩,⟨Z1006,Z4958,Z1006,Z1006⟩,⟨(R u108 (R u100 Z2270 100) 108),Z5606,(R u108 (R u100 Z2270 100) 108),(R u108 (R u100 Z2270 100) 108)⟩,⟨(R Z3092 u44 44),(R Z6228 u82 82),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),(R Z4208 u20 20),(R (R (R Z7214 u82 82) u88 88) u122 122),(R (R Z297 u86 86) u102 102)⟩,⟨(R u92 Z1375 92),Z5116,(R u92 Z1375 92),(R u92 Z1375 92)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z5796 u38 38) u102 102),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3265 63),(R Z6436 u89 89),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z543 79),(R (R Z4610 u38 38) u102 102),(R Z7523 u88 88),(R u79 Z543 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5254 u20 20),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2636 113),(R Z5962 u82 82),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3495,Z6660,Z3495,Z3495⟩⟩,⟨⟨(R u15 Z737 15),(R (R Z4850 u38 38) u102 102),Z7804,(R u15 Z737 15)⟩,⟨(R Z2027 u104 104),(R Z5368 u86 86),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u127 Z2841 127),(R (R Z6102 u74 74) u82 82),(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3686,(R (R Z6799 u88 88) u104 104),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3886,(R (R Z7068 u74 74) u88 88),(R u65 Z129 65)⟩,⟨Z1082,(R (R Z5021 u38 38) u102 102),Z1082,Z1082⟩,⟨Z2302,Z5660,Z2302,Z2302⟩,⟨(R u127 Z3151 127),Z6278,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4270 u86 86),(R Z7279 u82 82),(R u79 Z343 79)⟩,⟨(R u92 (R u90 Z1434 90) 92),Z5146,(R u92 (R u90 Z1434 90) 92),(R u92 (R u90 Z1434 90) 92)⟩,⟨(R u49 Z2510 49),(R (R Z5812 u38 38) u102 102),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3299 127),Z6548,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u108 Z609 108),Z4700,(R Z7543 u88 88),(R u108 Z609 108)⟩,⟨(R Z1788 u36 36),(R (R (R Z5280 u20 20) u38 38) u102 102),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u100 Z2690 100),Z5996,(R u100 Z2690 100),(R u100 Z2690 100)⟩,⟨Z3545,(R Z6706 u122 122),Z3545,Z3545⟩⟩,⟨⟨(R u79 Z757 79),Z4877,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z2096,(R Z5395 u86 86),Z2096,Z2096⟩,⟨Z2878,(R Z6136 u74 74),Z2878,Z2878⟩,⟨Z3721,(R Z6867 u104 104),Z3721,Z3721⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3769,(R Z6914 u82 82),(R u65 Z20 65)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4909,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2141,(R (R Z5455 u38 38) u102 102),Z2141,Z2141⟩,⟨(R u49 Z2930 49),(R Z6172 u82 82),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z194,Z4040,(R Z7146 u74 74),Z194⟩,⟨Z1168,(R Z5060 u20 20),Z1168,Z1168⟩,⟨Z2351,(R (R Z5724 u38 38) u102 102),Z2351,Z2351⟩,⟨(R u94 Z3213 94),(R Z6362 u88 88),(R u94 Z3213 94),(R u94 Z3213 94)⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),(R (R Z4434 u38 38) u102 102),(R Z7401 u88 88),(R (R Z404 u88 88) u104 104)⟩,⟨(R u94 (R u90 Z1538 90) 94),(R (R (R (R Z5199 u20 20) u38 38) u86 86) u102 102),(R u94 (R u90 Z1538 90) 94),(R u94 (R u90 Z1538 90) 94)⟩,⟨(R u113 Z2540 113),Z5847,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3378,Z6586,Z3378,Z3378⟩⟩,⟨⟨Z671,(R (R (R Z4775 u20 20) u38 38) u102 102),(R Z7595 u89 89),Z671⟩,⟨Z1885,(R Z5310 u20 20),Z1885,Z1885⟩,⟨(R u113 Z2745 113),(R Z6027 u122 122),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3613,(R Z6744 u74 74),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3829,(R Z6957 u88 88),(R u1 Z37 1)⟩,⟨(R Z941 u20 20),(R Z4937 u86 86),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z2203,Z5498,Z2203,Z2203⟩,⟨(R u63 Z3030 63),(R Z6204 u82 82),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u65 Z239 65),Z4147,(R (R Z7195 u82 82) u104 104),(R u65 Z239 65)⟩,⟨Z1198,(R Z5080 u86 86),Z1198,Z1198⟩,⟨Z2386,Z5747,Z2386,Z2386⟩,⟨(R u127 Z3251 127),(R Z6395 u88 88),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R Z483 u26 26),Z4544,(R Z7471 u104 104),(R Z483 u26 26)⟩,⟨(R (R Z1628 u28 28) u30 30),(R Z5236 u20 20),(R (R Z1628 u28 28) u30 30),(R (R Z1628 u28 28) u30 30)⟩,⟨Z2594,(R Z5886 u82 82),Z2594,Z2594⟩,⟨Z3456,Z6622,Z3456,Z3456⟩⟩,⟨⟨(R u94 Z713 94),(R Z4797 u86 86),(R Z7765 u122 122),(R u94 Z713 94)⟩,⟨Z1980,(R Z5346 u86 86),Z1980,Z1980⟩,⟨(R (R Z2805 u86 86) u102 102),Z6067,(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩,⟨Z3645,Z6770,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3868,(R (R Z7038 u74 74) u82 82),(R u1 Z92 1)⟩,⟨Z1025,Z4965,Z1025,Z1025⟩,⟨(R u108 (R u100 Z2277 100) 108),(R (R Z5619 u38 38) u102 102),(R u108 (R u100 Z2277 100) 108),(R u108 (R u100 Z2277 100) 108)⟩,⟨(R (R Z3097 u28 28) u44 44),Z6234,(R (R Z3097 u28 28) u44 44),(R (R Z3097 u28 28) u44 44)⟩⟩,⟨⟨(R u15 Z302 15),(R Z4230 u20 20),(R (R Z7250 u82 82) u104 104),(R u15 Z302 15)⟩,⟨(R u92 (R u90 Z1421 90) 92),Z5122,(R u92 (R u90 Z1421 90) 92),(R u92 (R u90 Z1421 90) 92)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z5800 u38 38) u102 102),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3269 63),(R Z6442 u89 89),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4620 u38 38) u102 102),(R Z7528 u88 88),(R u79 Z557 79)⟩,⟨(R (R Z1733 u36 36) u38 38),(R (R (R Z5259 u20 20) u38 38) u102 102),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R Z2668 u36 36),Z5968,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3503,(R Z6669 u122 122),Z3503,Z3503⟩⟩,⟨⟨(R u79 Z743 79),Z4856,(R (R Z7822 u104 104) u122 122),(R u79 Z743 79)⟩,⟨Z2039,(R Z5372 u86 86),Z2039,Z2039⟩,⟨(R u127 Z2850 127),(R Z6108 u74 74),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3692,(R Z6804 u88 88),Z3692,Z3692⟩⟩⟩,⟨⟨⟨Z152,Z3980,(R (R Z7086 u74 74) u88 88),Z152⟩,⟨Z1089,(R (R Z5025 u38 38) u102 102),Z1089,Z1089⟩,⟨Z2318,(R (R Z5675 u38 38) u102 102),Z2318,Z2318⟩,⟨(R u127 Z3162 127),Z6286,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z353,(R Z4286 u86 86),(R (R Z7292 u82 82) u122 122),Z353⟩,⟨(R u92 Z1445 92),(R (R Z5159 u38 38) u102 102),(R u92 Z1445 92),(R u92 Z1445 92)⟩,⟨(R u49 Z2520 49),(R (R Z5816 u38 38) u102 102),(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨Z3318,Z6558,Z3318,Z3318⟩⟩,⟨⟨(R u15 Z619 15),(R Z4734 u20 20),(R (R Z7548 u88 88) u104 104),(R u15 Z619 15)⟩,⟨(R u100 Z1798 100),(R (R (R Z5284 u20 20) u38 38) u102 102),(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨Z2695,(R Z6002 u104 104),Z2695,Z2695⟩,⟨Z3551,(R Z6712 u122 122),Z3551,Z3551⟩⟩,⟨⟨(R u15 Z761 15),Z4885,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z2108,(R Z5400 u86 86),Z2108,Z2108⟩,⟨Z2884,(R (R Z6142 u74 74) u104 104),Z2884,Z2884⟩,⟨Z3735,Z6878,Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3793,Z6930,(R u65 Z24 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4917,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2145,(R (R Z5475 u38 38) u102 102),Z2145,Z2145⟩,⟨(R (R Z2961 u89 89) u122 122),(R (R Z6179 u82 82) u88 88),(R (R Z2961 u89 89) u122 122),(R (R Z2961 u89 89) u122 122)⟩⟩,⟨⟨(R u1 Z206 1),Z4078,(R Z7159 u74 74),(R u1 Z206 1)⟩,⟨(R Z1177 u88 88),(R Z5065 u20 20),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2358,Z5730,Z2358,Z2358⟩,⟨(R Z3224 u122 122),(R Z6368 u88 88),(R Z3224 u122 122),(R Z3224 u122 122)⟩⟩,⟨⟨(R u1 Z414 1),Z4454,(R Z7405 u88 88),(R u1 Z414 1)⟩,⟨(R u94 (R Z1550 u86 86) 94),(R (R Z5205 u20 20) u86 86),(R u94 (R Z1550 u86 86) 94),(R u94 (R Z1550 u86 86) 94)⟩,⟨(R u49 Z2544 49),Z5851,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3399,Z6591,Z3399,Z3399⟩⟩,⟨⟨Z684,(R Z4781 u20 20),(R Z7740 u122 122),Z684⟩,⟨(R Z1893 u38 38),(R Z5316 u86 86),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2775,(R Z6032 u74 74),Z2775,Z2775⟩,⟨Z3617,(R Z6749 u82 82),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3842,Z6995,(R u1 Z41 1)⟩,⟨Z961,(R Z4945 u86 86),Z961,Z961⟩,⟨(R Z2212 u44 44),(R (R Z5589 u38 38) u102 102),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 Z3057 127),(R Z6212 u82 82),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R Z270 u38 38),Z4164,(R (R (R Z7202 u82 82) u88 88) u89 89),(R Z270 u38 38)⟩,⟨Z1248,(R Z5084 u86 86),Z1248,Z1248⟩,⟨(R Z2396 u102 102),Z5751,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨(R u127 Z3255 127),(R Z6410 u89 89),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z513 15),(R (R Z4594 u38 38) u102 102),Z7486,(R u15 Z513 15)⟩,⟨(R u94 (R u92 Z1644 92) 94),(R Z5243 u20 20),(R u94 (R u92 Z1644 92) 94),(R u94 (R u92 Z1644 92) 94)⟩,⟨(R u49 Z2598 49),(R Z5926 u104 104),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3463,(R Z6632 u104 104),Z3463,Z3463⟩⟩,⟨⟨(R u15 Z727 15),Z4810,(R Z7778 u104 104),(R u15 Z727 15)⟩,⟨Z1990,(R Z5352 u86 86),Z1990,Z1990⟩,⟨(R u63 Z2820 63),Z6080,(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3661,Z6785,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3876,(R (R Z7047 u74 74) u82 82),(R u1 Z103 1)⟩,⟨(R Z1070 u86 86),(R (R Z4993 u38 38) u102 102),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u108 Z2284 108),Z5634,(R u108 Z2284 108),(R u108 Z2284 108)⟩,⟨(R u108 (R u92 Z3116 92) 108),(R Z6244 u89 89),(R u108 (R u92 Z3116 92) 108),(R u108 (R u92 Z3116 92) 108)⟩⟩,⟨⟨(R u15 Z318 15),(R Z4250 u20 20),(R Z7255 u82 82),(R u15 Z318 15)⟩,⟨(R u92 Z1425 92),Z5131,(R u92 Z1425 92),(R u92 Z1425 92)⟩,⟨(R Z2477 u44 44),(R (R Z5804 u38 38) u102 102),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u63 Z3273 63),Z6535,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z576,Z4636,(R Z7533 u88 88),Z576⟩,⟨(R Z1737 u38 38),(R Z5263 u20 20),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R (R Z2673 u20 20) u36 36),(R Z5975 u88 88),(R (R Z2673 u20 20) u36 36),(R (R Z2673 u20 20) u36 36)⟩,⟨Z3527,Z6692,Z3527,Z3527⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z4869 u38 38) u102 102),(R (R Z7832 u104 104) u122 122),(R u79 Z747 79)⟩,⟨(R (R Z2052 u36 36) u38 38),(R (R (R Z5385 u38 38) u86 86) u102 102),(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨Z2860,(R (R Z6116 u74 74) u88 88),Z2860,Z2860⟩,⟨Z3699,Z6842,Z3699,Z3699⟩⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),(R Z3987 u86 86),(R (R Z7091 u74 74) u88 88),(R (R Z165 u20 20) u36 36)⟩,⟨(R Z1100 u30 30),Z5029,(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z2327,(R (R Z5679 u38 38) u102 102),Z2327,Z2327⟩,⟨(R u127 Z3166 127),(R Z6298 u89 89),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z369,(R Z4298 u86 86),(R Z7312 u88 88),Z369⟩,⟨Z1466,(R (R Z5163 u38 38) u102 102),Z1466,Z1466⟩,⟨(R u113 Z2527 113),Z5821,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3323,Z6563,Z3323,Z3323⟩⟩,⟨⟨(R u15 Z634 15),Z4745,(R Z7553 u88 88),(R u15 Z634 15)⟩,⟨(R u108 (R u100 Z1846 100) 108),(R Z5290 u20 20),(R u108 (R u100 Z1846 100) 108),(R u108 (R u100 Z1846 100) 108)⟩,⟨(R u49 Z2707 49),Z6008,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3560,(R Z6717 u88 88),Z3560,Z3560⟩⟩,⟨⟨(R u15 Z765 15),Z4891,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z2113,(R Z5412 u86 86),Z2113,Z2113⟩,⟨(R Z2907 u88 88),(R Z6148 u74 74),(R Z2907 u88 88),(R Z2907 u88 88)⟩,⟨Z3745,(R Z6882 u122 122),Z3745,Z3745⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3760,(R Z6895 u74 74),(R u1 Z5 1)⟩,⟨(R u79 Z788 79),Z4899,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z2122,(R Z5417 u86 86),Z2122,Z2122⟩,⟨Z2912,(R Z6159 u74 74),Z2912,Z2912⟩⟩,⟨⟨(R u100 Z180 100),Z4008,(R Z7131 u74 74),(R u100 Z180 100)⟩,⟨Z1135,Z5043,Z1135,Z1135⟩,⟨Z2342,(R (R Z5717 u38 38) u102 102),Z2342,Z2342⟩,⟨Z3194,Z6318,Z3194,Z3194⟩⟩,⟨⟨Z378,Z4324,(R Z7318 u88 88),Z378⟩,⟨(R Z1499 u89 89),Z5187,(R Z1499 u89 89),(R Z1499 u89 89)⟩,⟨(R u113 Z2532 113),Z5832,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3351,Z6570,Z3351,Z3351⟩⟩,⟨⟨(R u79 Z648 79),Z4757,(R Z7562 u88 88),(R u79 Z648 79)⟩,⟨(R u100 Z1854 100),(R Z5297 u20 20),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u113 Z2731 113),Z6018,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3579,(R (R Z6731 u74 74) u82 82),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3810,(R (R Z6946 u88 88) u89 89),(R u65 Z29 65)⟩,⟨(R (R Z888 u20 20) u26 26),(R Z4926 u20 20),(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨Z2156,Z5484,Z2156,Z2156⟩,⟨(R Z2989 u26 26),(R Z6195 u82 82),(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u65 Z225 65),(R Z4124 u20 20),(R (R Z7171 u74 74) u122 122),(R u65 Z225 65)⟩,⟨Z1185,(R Z5071 u20 20),Z1185,Z1185⟩,⟨(R Z2369 u38 38),Z5737,(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨(R u63 Z3238 63),(R Z6379 u88 88),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R (R Z455 u74 74) u89 89),Z4498,(R (R Z7416 u89 89) u104 104),(R (R Z455 u74 74) u89 89)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5214 u20 20),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2549 49),Z5863,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3432,(R Z6599 u122 122),Z3432,Z3432⟩⟩,⟨⟨(R Z694 u30 30),(R Z4788 u86 86),(R Z7752 u104 104),(R Z694 u30 30)⟩,⟨(R Z1918 u102 102),(R Z5324 u86 86),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2781,Z6042,Z2781,Z2781⟩,⟨Z3633,(R (R Z6757 u82 82) u104 104),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3858,(R Z7018 u104 104),(R u65 Z62 65)⟩,⟨Z969,Z4954,Z969,Z969⟩,⟨(R u108 Z2223 108),Z5603,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3071,(R Z6224 u82 82),Z3071,Z3071⟩⟩,⟨⟨(R Z294 u86 86),(R (R Z4191 u20 20) u86 86),(R (R Z7211 u82 82) u88 88),(R Z294 u86 86)⟩,⟨Z1356,(R (R Z5093 u38 38) u102 102),Z1356,Z1356⟩,⟨Z2401,(R (R Z5793 u38 38) u102 102),Z2401,Z2401⟩,⟨(R u127 Z3261 127),(R (R Z6422 u89 89) u104 104),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z530 15),(R (R Z4604 u38 38) u102 102),(R (R Z7499 u88 88) u89 89),(R u15 Z530 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R (R Z5249 u20 20) u38 38) u102 102),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2632 113),Z5956,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3489,(R (R Z6649 u104 104) u122 122),Z3489,Z3489⟩⟩,⟨⟨(R u15 Z733 15),Z4836,(R Z7800 u104 104),(R u15 Z733 15)⟩,⟨Z2015,(R Z5365 u86 86),Z2015,Z2015⟩,⟨(R u127 Z2834 127),Z6093,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3670,(R Z6796 u88 88),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3882,(R Z7058 u74 74),(R u65 Z126 65)⟩,⟨Z1077,Z5008,Z1077,Z1077⟩,⟨Z2295,Z5650,Z2295,Z2295⟩,⟨(R u63 Z3127 63),Z6262,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4264 u86 86),(R (R Z7275 u82 82) u104 104),(R u79 Z335 79)⟩,⟨(R u92 (R u90 Z1431 90) 92),Z5141,(R u92 (R u90 Z1431 90) 92),(R u92 (R u90 Z1431 90) 92)⟩,⟨(R u108 Z2499 108),(R (R Z5809 u38 38) u102 102),(R u108 Z2499 108),(R u108 Z2499 108)⟩,⟨(R u127 Z3294 127),Z6540,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u108 Z600 108),Z4664,(R (R Z7539 u88 88) u104 104),(R u108 Z600 108)⟩,⟨Z1765,(R (R (R Z5277 u20 20) u38 38) u102 102),Z1765,Z1765⟩,⟨Z2686,Z5992,Z2686,Z2686⟩,⟨Z3538,Z6702,Z3538,Z3538⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z4874 u38 38) u102 102),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z2084,(R Z5390 u86 86),Z2084,Z2084⟩,⟨Z2872,(R Z6132 u74 74),Z2872,Z2872⟩,⟨Z3716,Z6861,Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3764,(R (R Z6903 u82 82) u88 88),(R u1 Z15 1)⟩,⟨(R u79 Z793 79),(R Z4905 u86 86),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z2134,Z5447,Z2134,Z2134⟩,⟨(R u49 Z2926 49),(R (R Z6166 u74 74) u122 122),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u100 Z186 100),Z4018,(R (R Z7136 u74 74) u122 122),(R u100 Z186 100)⟩,⟨Z1154,Z5054,Z1154,Z1154⟩,⟨Z2347,(R (R Z5721 u38 38) u102 102),Z2347,Z2347⟩,⟨(R Z3201 u30 30),Z6340,(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨(R Z401 u104 104),Z4354,(R Z7363 u104 104),(R Z401 u104 104)⟩,⟨(R u94 (R u90 Z1532 90) 94),(R (R Z5195 u20 20) u86 86),(R u94 (R u90 Z1532 90) 94),(R u94 (R u90 Z1532 90) 94)⟩,⟨(R u113 Z2536 113),Z5843,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3359,Z6578,Z3359,Z3359⟩⟩,⟨⟨(R u79 Z659 79),(R Z4771 u20 20),(R (R Z7566 u88 88) u122 122),(R u79 Z659 79)⟩,⟨(R u108 (R u100 Z1864 100) 108),(R Z5307 u20 20),(R u108 (R u100 Z1864 100) 108),(R u108 (R u100 Z1864 100) 108)⟩,⟨(R u113 Z2739 113),Z6023,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3594,(R Z6739 u74 74),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3820,(R (R Z6952 u88 88) u104 104),(R u65 Z34 65)⟩,⟨Z935,(R Z4934 u20 20),Z935,Z935⟩,⟨(R u108 Z2173 108),Z5492,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u63 Z3023 63),(R Z6200 u82 82),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u65 Z233 65),Z4140,(R Z7192 u82 82),(R u65 Z233 65)⟩,⟨Z1192,(R Z5076 u86 86),Z1192,Z1192⟩,⟨Z2380,Z5742,Z2380,Z2380⟩,⟨(R u127 Z3248 127),(R Z6390 u88 88),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z472,Z4536,(R Z7452 u122 122),Z472⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5219 u20 20),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2570 113),Z5869,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3443,Z6618,Z3443,Z3443⟩⟩,⟨⟨(R u94 Z705 94),(R Z4793 u86 86),Z7757,(R u94 Z705 94)⟩,⟨Z1923,(R (R (R Z5343 u38 38) u86 86) u102 102),Z1923,Z1923⟩,⟨(R (R Z2802 u86 86) u102 102),Z6063,(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩,⟨Z3641,(R (R Z6763 u82 82) u122 122),Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z88,Z3863,(R Z7026 u122 122),Z88⟩,⟨(R u92 Z1016 92),Z4959,(R u92 Z1016 92),(R u92 Z1016 92)⟩,⟨(R u108 (R u100 Z2273 100) 108),Z5607,(R u108 (R u100 Z2273 100) 108),(R u108 (R u100 Z2273 100) 108)⟩,⟨(R (R Z3094 u28 28) u44 44),(R (R Z6230 u82 82) u122 122),(R (R Z3094 u28 28) u44 44),(R (R Z3094 u28 28) u44 44)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),(R Z4210 u20 20),(R (R Z7217 u82 82) u89 89),(R (R Z298 u86 86) u102 102)⟩,⟨(R u92 Z1376 92),(R (R Z5118 u38 38) u102 102),(R u92 Z1376 92),(R u92 Z1376 92)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z5797 u38 38) u102 102),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3266 63),(R Z6438 u89 89),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z544 79),(R (R Z4612 u38 38) u102 102),(R (R Z7524 u88 88) u104 104),(R u79 Z544 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5255 u20 20),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2647,(R Z5963 u82 82),Z2647,Z2647⟩,⟨Z3496,Z6663,Z3496,Z3496⟩⟩,⟨⟨(R u15 Z739 15),Z4851,(R Z7807 u122 122),(R u15 Z739 15)⟩,⟨(R Z2028 u104 104),(R Z5369 u86 86),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u127 Z2846 127),(R (R Z6103 u74 74) u82 82),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3689,(R Z6800 u88 88),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3894,(R Z7080 u74 74),(R u65 Z130 65)⟩,⟨Z1083,(R (R Z5022 u38 38) u102 102),Z1083,Z1083⟩,⟨Z2303,(R (R Z5672 u38 38) u102 102),Z2303,Z2303⟩,⟨(R u127 Z3152 127),Z6280,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4272 u86 86),(R (R Z7282 u82 82) u122 122),(R u79 Z344 79)⟩,⟨(R u92 (R u90 Z1435 90) 92),Z5147,(R u92 (R u90 Z1435 90) 92),(R u92 (R u90 Z1435 90) 92)⟩,⟨(R u49 Z2514 49),(R (R Z5813 u38 38) u102 102),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3300 127),Z6554,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u108 (R u92 Z610 92) 108),Z4710,(R Z7544 u88 88),(R u108 (R u92 Z610 92) 108)⟩,⟨(R Z1789 u36 36),(R (R (R Z5281 u20 20) u38 38) u102 102),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2691,Z5998,Z2691,Z2691⟩,⟨Z3546,(R Z6707 u122 122),Z3546,Z3546⟩⟩,⟨⟨Z758,Z4878,Z758,Z758⟩,⟨Z2099,(R Z5397 u86 86),Z2099,Z2099⟩,⟨Z2880,(R Z6138 u74 74),Z2880,Z2880⟩,⟨Z3722,(R (R Z6868 u104 104) u122 122),Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3771,(R Z6915 u82 82),(R u65 Z21 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4910,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2142,Z5461,Z2142,Z2142⟩,⟨(R u49 Z2932 49),(R Z6176 u82 82),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u1 Z195 1),(R Z4054 u20 20),(R (R Z7152 u74 74) u104 104),(R u1 Z195 1)⟩,⟨Z1171,(R Z5061 u20 20),Z1171,Z1171⟩,⟨Z2352,Z5725,Z2352,Z2352⟩,⟨(R u94 Z3218 94),(R Z6363 u88 88),(R u94 Z3218 94),(R u94 Z3218 94)⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),(R (R Z4436 u38 38) u102 102),(R Z7402 u88 88),(R (R Z405 u88 88) u104 104)⟩,⟨(R u94 (R u90 Z1539 90) 94),(R (R Z5200 u20 20) u86 86),(R u94 (R u90 Z1539 90) 94),(R u94 (R u90 Z1539 90) 94)⟩,⟨Z2541,Z5848,Z2541,Z2541⟩,⟨Z3380,Z6587,Z3380,Z3380⟩⟩,⟨⟨Z676,(R Z4776 u20 20),(R (R Z7596 u89 89) u122 122),Z676⟩,⟨Z1886,(R Z5311 u20 20),Z1886,Z1886⟩,⟨Z2753,(R Z6028 u122 122),Z2753,Z2753⟩,⟨Z3614,(R Z6745 u74 74),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3830,(R (R Z6958 u88 88) u122 122),(R u1 Z38 1)⟩,⟨Z948,(R Z4941 u86 86),Z948,Z948⟩,⟨Z2204,Z5499,Z2204,Z2204⟩,⟨(R u63 Z3036 63),(R (R Z6206 u82 82) u104 104),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨Z247,(R (R Z4154 u38 38) u102 102),(R Z7198 u82 82),Z247⟩,⟨Z1202,(R Z5081 u86 86),Z1202,Z1202⟩,⟨Z2390,Z5748,Z2390,Z2390⟩,⟨(R u127 Z3252 127),(R Z6396 u88 88),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R Z484 u26 26),Z4546,(R Z7472 u104 104),(R Z484 u26 26)⟩,⟨(R (R Z1629 u28 28) u30 30),(R (R (R Z5238 u20 20) u38 38) u102 102),(R (R Z1629 u28 28) u30 30),(R (R Z1629 u28 28) u30 30)⟩,⟨(R u49 Z2595 49),Z5890,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3458,(R Z6626 u122 122),Z3458,Z3458⟩⟩,⟨⟨(R u94 Z717 94),(R Z4798 u86 86),Z7766,(R u94 Z717 94)⟩,⟨Z1983,(R Z5348 u86 86),Z1983,Z1983⟩,⟨Z2806,Z6070,Z2806,Z2806⟩,⟨Z3647,Z6771,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3873,(R (R (R Z7039 u74 74) u82 82) u88 88),(R u1 Z100 1)⟩,⟨Z1046,Z4980,Z1046,Z1046⟩,⟨(R u108 (R u100 Z2279 100) 108),(R (R Z5620 u38 38) u102 102),(R u108 (R u100 Z2279 100) 108),(R u108 (R u100 Z2279 100) 108)⟩,⟨(R u108 Z3105 108),(R Z6238 u88 88),(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4238 u20 20),(R Z7251 u82 82),(R u15 Z308 15)⟩,⟨(R u92 (R u90 Z1422 90) 92),Z5123,(R u92 (R u90 Z1422 90) 92),(R u92 (R u90 Z1422 90) 92)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z5801 u38 38) u102 102),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3270 63),(R Z6443 u89 89),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z562,Z4628,(R Z7529 u88 88),Z562⟩,⟨(R (R Z1734 u36 36) u38 38),(R Z5260 u20 20),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R (R Z2670 u20 20) u36 36),Z5970,(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩,⟨Z3505,(R Z6670 u122 122),Z3505,Z3505⟩⟩,⟨⟨(R u79 Z744 79),Z4857,(R Z7827 u104 104),(R u79 Z744 79)⟩,⟨Z2040,(R (R (R Z5382 u38 38) u86 86) u102 102),Z2040,Z2040⟩,⟨(R u127 Z2852 127),(R Z6110 u74 74),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3694,(R (R Z6805 u88 88) u122 122),Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z3982 u20 20),(R (R Z7087 u74 74) u88 88),(R Z162 u20 20)⟩,⟨Z1092,(R (R Z5026 u38 38) u102 102),Z1092,Z1092⟩,⟨Z2319,(R (R Z5676 u38 38) u102 102),Z2319,Z2319⟩,⟨(R u127 Z3163 127),(R Z6290 u122 122),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z364,(R Z4288 u86 86),(R Z7293 u88 88),Z364⟩,⟨Z1447,(R (R Z5160 u38 38) u102 102),Z1447,Z1447⟩,⟨(R u49 Z2524 49),Z5818,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3319,Z6559,Z3319,Z3319⟩⟩,⟨⟨(R u15 Z621 15),(R Z4735 u86 86),(R (R Z7549 u88 88) u104 104),(R u15 Z621 15)⟩,⟨(R u100 Z1799 100),(R Z5285 u20 20),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2700,(R Z6004 u104 104),Z2700,Z2700⟩,⟨Z3553,(R Z6713 u74 74),Z3553,Z3553⟩⟩,⟨⟨(R u15 Z762 15),Z4886,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2109,(R Z5401 u86 86),Z2109,Z2109⟩,⟨Z2886,(R (R Z6144 u74 74) u104 104),Z2886,Z2886⟩,⟨Z3737,Z6879,Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3794,(R Z6932 u88 88),(R u65 Z25 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4918,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2146,(R (R Z5476 u38 38) u102 102),Z2146,Z2146⟩,⟨Z2966,(R (R Z6180 u82 82) u88 88),Z2966,Z2966⟩⟩,⟨⟨(R u1 Z211 1),(R (R Z4086 u38 38) u102 102),(R Z7160 u74 74),(R u1 Z211 1)⟩,⟨(R Z1179 u88 88),(R Z5066 u20 20),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2360,Z5733,Z2360,Z2360⟩,⟨(R u63 Z3232 63),(R Z6370 u88 88),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u1 Z415 1),Z4470,(R Z7407 u88 88),(R u1 Z415 1)⟩,⟨Z1553,(R (R Z5206 u20 20) u86 86),Z1553,Z1553⟩,⟨(R u49 Z2545 49),Z5853,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3412,Z6592,Z3412,Z3412⟩⟩,⟨⟨Z686,(R Z4782 u20 20),Z7744,Z686⟩,⟨(R Z1894 u38 38),(R (R (R Z5318 u38 38) u86 86) u102 102),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R Z2776 u38 38),(R Z6034 u82 82),(R Z2776 u38 38),(R Z2776 u38 38)⟩,⟨Z3618,(R (R Z6750 u82 82) u88 88),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3847,Z6997,(R u1 Z42 1)⟩,⟨Z964,(R Z4948 u86 86),Z964,Z964⟩,⟨(R Z2214 u44 44),Z5593,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 Z3061 127),(R Z6219 u82 82),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R Z272 u38 38),Z4168,(R (R Z7205 u82 82) u88 88),(R Z272 u38 38)⟩,⟨(R Z1259 u26 26),(R Z5085 u86 86),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2397,(R (R Z5789 u38 38) u102 102),Z2397,Z2397⟩,⟨(R u127 Z3256 127),(R Z6412 u89 89),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z517 15),(R (R Z4596 u38 38) u102 102),(R (R Z7491 u88 88) u89 89),(R u15 Z517 15)⟩,⟨(R u94 (R u92 Z1645 92) 94),(R Z5244 u20 20),(R u94 (R u92 Z1645 92) 94),(R u94 (R u92 Z1645 92) 94)⟩,⟨(R u49 Z2610 49),Z5938,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3464,(R Z6638 u104 104),Z3464,Z3464⟩⟩,⟨⟨(R u15 Z728 15),Z4827,(R (R Z7781 u104 104) u122 122),(R u15 Z728 15)⟩,⟨Z1993,(R Z5359 u86 86),Z1993,Z1993⟩,⟨(R u63 Z2821 63),Z6088,(R u63 Z2821 63),(R u63 Z2821 63)⟩,⟨Z3663,Z6789,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3878,(R (R Z7049 u74 74) u82 82),(R u1 Z104 1)⟩,⟨(R Z1071 u86 86),Z4998,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u108 (R u100 Z2285 100) 108),Z5639,(R u108 (R u100 Z2285 100) 108),(R u108 (R u100 Z2285 100) 108)⟩,⟨(R u108 (R u92 Z3117 92) 108),Z6254,(R u108 (R u92 Z3117 92) 108),(R u108 (R u92 Z3117 92) 108)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4252 u20 20),(R (R Z7256 u82 82) u122 122),(R u15 Z320 15)⟩,⟨(R u92 Z1426 92),Z5132,(R u92 Z1426 92),(R u92 Z1426 92)⟩,⟨Z2478,(R (R Z5805 u38 38) u102 102),Z2478,Z2478⟩,⟨(R u63 Z3274 63),Z6536,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R Z587 u44 44),Z4638,(R Z7535 u88 88),(R Z587 u44 44)⟩,⟨(R u100 Z1752 100),(R Z5264 u20 20),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨Z2678,(R Z5976 u88 88),Z2678,Z2678⟩,⟨Z3528,Z6695,Z3528,Z3528⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4870 u38 38) u102 102),(R Z7839 u122 122),(R u79 Z748 79)⟩,⟨(R (R Z2053 u36 36) u38 38),(R (R (R Z5386 u38 38) u86 86) u102 102),(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨Z2862,(R (R Z6118 u74 74) u89 89),Z2862,Z2862⟩,⟨Z3701,(R Z6847 u122 122),Z3701,Z3701⟩⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),(R Z3988 u86 86),(R (R Z7092 u74 74) u88 88),(R (R Z166 u20 20) u36 36)⟩,⟨(R Z1101 u30 30),Z5032,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2328,Z5698,Z2328,Z2328⟩,⟨Z3175,Z6310,Z3175,Z3175⟩⟩,⟨⟨Z371,(R Z4299 u86 86),(R (R Z7313 u88 88) u104 104),Z371⟩,⟨(R Z1470 u30 30),(R (R Z5164 u38 38) u102 102),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u113 Z2528 113),Z5822,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3324,Z6564,Z3324,Z3324⟩⟩,⟨⟨Z643,Z4747,(R Z7554 u88 88),Z643⟩,⟨(R u100 Z1847 100),(R Z5291 u20 20),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u49 Z2712 49),Z6013,(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3561,Z6721,Z3561,Z3561⟩⟩,⟨⟨(R u15 Z766 15),Z4892,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z2115,(R Z5413 u86 86),Z2115,Z2115⟩,⟨(R (R Z2908 u88 88) u104 104),(R Z6154 u74 74),(R (R Z2908 u88 88) u104 104),(R (R Z2908 u88 88) u104 104)⟩,⟨Z3746,(R Z6883 u122 122),Z3746,Z3746⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3761,(R Z6899 u74 74),(R u1 Z6 1)⟩,⟨(R u79 Z789 79),Z4901,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z2130,Z5436,Z2130,Z2130⟩,⟨(R u49 Z2917 49),(R Z6160 u74 74),(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u100 Z183 100),(R (R Z4014 u38 38) u102 102),(R Z7133 u74 74),(R u100 Z183 100)⟩,⟨Z1139,Z5046,Z1139,Z1139⟩,⟨Z2343,(R (R Z5718 u38 38) u102 102),Z2343,Z2343⟩,⟨Z3198,(R Z6322 u104 104),Z3198,Z3198⟩⟩,⟨⟨Z380,(R (R Z4334 u38 38) u102 102),(R (R Z7319 u88 88) u122 122),Z380⟩,⟨(R u94 (R u90 Z1527 90) 94),Z5188,(R u94 (R u90 Z1527 90) 94),(R u94 (R u90 Z1527 90) 94)⟩,⟨(R u113 Z2533 113),Z5833,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3352,Z6571,Z3352,Z3352⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4759 u38 38) u102 102),(R (R Z7563 u88 88) u122 122),(R u79 Z656 79)⟩,⟨(R u108 (R u100 Z1858 100) 108),(R Z5300 u20 20),(R u108 (R u100 Z1858 100) 108),(R u108 (R u100 Z1858 100) 108)⟩,⟨(R u113 Z2732 113),Z6019,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3589,(R Z6733 u74 74),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3811,(R Z6949 u88 88),(R u65 Z30 65)⟩,⟨(R Z889 u26 26),(R (R (R Z4928 u20 20) u38 38) u102 102),(R Z889 u26 26),(R Z889 u26 26)⟩,⟨(R u108 Z2163 108),Z5488,(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨(R Z2990 u26 26),(R Z6196 u82 82),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4126 u86 86),(R (R Z7174 u82 82) u88 88),(R u65 Z226 65)⟩,⟨Z1186,(R Z5072 u20 20),Z1186,Z1186⟩,⟨(R Z2373 u38 38),Z5738,(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨(R u63 Z3242 63),(R Z6385 u88 88),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z460,(R (R Z4518 u38 38) u102 102),(R Z7446 u104 104),Z460⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5215 u20 20),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2550 49),Z5864,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3434,(R Z6600 u122 122),Z3434,Z3434⟩⟩,⟨⟨(R Z695 u30 30),(R (R (R Z4790 u38 38) u86 86) u102 102),(R (R Z7753 u104 104) u122 122),(R Z695 u30 30)⟩,⟨(R Z1919 u102 102),(R Z5325 u86 86),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2790,(R Z6046 u88 88),Z2790,Z2790⟩,⟨Z3635,(R Z6760 u82 82),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3859,(R Z7020 u104 104),(R u65 Z65 65)⟩,⟨(R u92 Z1004 92),Z4955,(R u92 Z1004 92),(R u92 Z1004 92)⟩,⟨(R u108 Z2224 108),Z5604,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3073,(R Z6226 u82 82),Z3073,Z3073⟩⟩,⟨⟨(R Z295 u102 102),(R Z4194 u20 20),(R (R Z7212 u82 82) u88 88),(R Z295 u102 102)⟩,⟨(R Z1364 u28 28),Z5095,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z5794 u38 38) u102 102),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3263 127),(R (R Z6424 u89 89) u104 104),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4606 u38 38) u102 102),(R (R (R Z7500 u88 88) u89 89) u122 122),(R u15 Z531 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5251 u20 20),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2633 113),(R Z5959 u74 74),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3491,(R (R Z6652 u104 104) u122 122),Z3491,Z3491⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z4840 u38 38) u102 102),(R Z7801 u104 104),(R u15 Z735 15)⟩,⟨(R Z2024 u104 104),(R Z5366 u86 86),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u127 Z2837 127),Z6095,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3680,(R Z6797 u88 88),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3883,(R Z7062 u74 74),(R u65 Z127 65)⟩,⟨Z1079,Z5009,Z1079,Z1079⟩,⟨Z2300,(R (R Z5654 u38 38) u102 102),Z2300,Z2300⟩,⟨(R u63 Z3128 63),(R Z6266 u104 104),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4266 u86 86),(R (R Z7276 u82 82) u104 104),(R u79 Z340 79)⟩,⟨(R u92 (R u90 Z1432 90) 92),Z5144,(R u92 (R u90 Z1432 90) 92),(R u92 (R u90 Z1432 90) 92)⟩,⟨(R Z2504 u104 104),(R (R Z5810 u38 38) u102 102),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨(R u127 Z3295 127),(R Z6544 u104 104),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u108 (R u92 Z601 92) 108),Z4676,(R Z7540 u88 88),(R u108 (R u92 Z601 92) 108)⟩,⟨(R Z1786 u36 36),(R (R (R Z5278 u20 20) u38 38) u102 102),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u100 Z2687 100),Z5994,(R u100 Z2687 100),(R u100 Z2687 100)⟩,⟨Z3540,Z6703,Z3540,Z3540⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z4875 u38 38) u102 102),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z2089,(R Z5393 u86 86),Z2089,Z2089⟩,⟨Z2875,(R Z6134 u74 74),Z2875,Z2875⟩,⟨Z3718,(R Z6865 u104 104),Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3765,(R Z6907 u82 82),(R u1 Z18 1)⟩,⟨(R u79 Z794 79),Z4906,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z2135,Z5450,Z2135,Z2135⟩,⟨(R u49 Z2927 49),(R (R Z6168 u74 74) u122 122),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u100 Z187 100),Z4034,(R Z7139 u74 74),(R u100 Z187 100)⟩,⟨Z1155,(R (R Z5057 u20 20) u86 86),Z1155,Z1155⟩,⟨Z2348,(R (R Z5722 u38 38) u102 102),Z2348,Z2348⟩,⟨(R Z3203 u30 30),Z6342,(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z4356,(R Z7387 u122 122),(R (R Z402 u88 88) u104 104)⟩,⟨(R u94 (R u90 Z1533 90) 94),(R (R Z5196 u20 20) u86 86),(R u94 (R u90 Z1533 90) 94),(R u94 (R u90 Z1533 90) 94)⟩,⟨(R u113 Z2537 113),Z5844,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3375,Z6579,Z3375,Z3375⟩⟩,⟨⟨(R u79 Z660 79),(R Z4772 u20 20),(R Z7591 u89 89),(R u79 Z660 79)⟩,⟨(R (R u100 Z1867 100) u104 104),(R Z5308 u20 20),(R (R u100 Z1867 100) u104 104),(R (R u100 Z1867 100) u104 104)⟩,⟨(R u113 Z2743 113),Z6024,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3595,(R (R Z6741 u74 74) u104 104),Z3595,Z3595⟩⟩⟩,⟨⟨⟨Z35,Z3823,(R Z6955 u88 88),Z35⟩,⟨Z937,(R Z4935 u20 20),Z937,Z937⟩,⟨(R (R Z2187 u74 74) u122 122),Z5494,(R (R Z2187 u74 74) u122 122),(R (R Z2187 u74 74) u122 122)⟩,⟨(R u63 Z3024 63),(R Z6202 u82 82),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u65 Z237 65),Z4144,(R Z7193 u82 82),(R u65 Z237 65)⟩,⟨Z1196,(R Z5077 u86 86),Z1196,Z1196⟩,⟨Z2381,Z5743,Z2381,Z2381⟩,⟨(R u127 Z3249 127),(R Z6391 u88 88),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z474,Z4538,Z7459,Z474⟩,⟨Z1606,(R Z5220 u20 20),Z1606,Z1606⟩,⟨(R u113 Z2573 113),Z5870,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3452,Z6619,Z3452,Z3452⟩⟩,⟨⟨(R u94 Z707 94),(R Z4795 u86 86),(R Z7758 u122 122),(R u94 Z707 94)⟩,⟨Z1977,(R Z5344 u86 86),Z1977,Z1977⟩,⟨(R (R Z2803 u86 86) u102 102),Z6064,(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩,⟨Z3642,(R Z6765 u88 88),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3864,Z7034,(R u1 Z89 1)⟩,⟨(R (R Z1019 u82 82) u88 88),Z4960,(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨(R u108 Z2275 108),(R (R Z5617 u38 38) u102 102),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R (R Z3095 u28 28) u44 44),(R (R Z6231 u82 82) u122 122),(R (R Z3095 u28 28) u44 44),(R (R Z3095 u28 28) u44 44)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),(R Z4212 u20 20),(R (R (R Z7220 u82 82) u89 89) u104 104),(R (R Z299 u86 86) u102 102)⟩,⟨(R u92 Z1377 92),Z5120,(R u92 Z1377 92),(R u92 Z1377 92)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z5798 u38 38) u102 102),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3267 63),(R Z6439 u89 89),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4614 u38 38) u102 102),(R Z7525 u88 88),(R u79 Z550 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5256 u20 20),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2652,(R Z5964 u82 82),Z2652,Z2652⟩,⟨Z3498,Z6664,Z3498,Z3498⟩⟩,⟨⟨(R u15 Z741 15),Z4852,(R Z7814 u122 122),(R u15 Z741 15)⟩,⟨Z2029,(R Z5370 u86 86),Z2029,Z2029⟩,⟨(R u127 Z2847 127),(R (R Z6104 u74 74) u82 82),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3690,(R Z6802 u88 88),Z3690,Z3690⟩⟩⟩,⟨⟨⟨Z139,Z3902,(R (R Z7081 u74 74) u122 122),Z139⟩,⟨Z1086,(R (R Z5023 u38 38) u102 102),Z1086,Z1086⟩,⟨Z2314,(R (R Z5673 u38 38) u102 102),Z2314,Z2314⟩,⟨(R u127 Z3153 127),Z6282,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z346 79),(R (R (R Z4278 u38 38) u86 86) u102 102),(R Z7290 u82 82),(R u79 Z346 79)⟩,⟨(R u92 Z1438 92),(R (R Z5157 u38 38) u102 102),(R u92 Z1438 92),(R u92 Z1438 92)⟩,⟨(R u49 Z2515 49),(R (R Z5814 u38 38) u102 102),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3316,Z6555,Z3316,Z3316⟩⟩,⟨⟨(R u108 (R u92 Z611 92) 108),Z4712,(R (R Z7545 u88 88) u122 122),(R u108 (R u92 Z611 92) 108)⟩,⟨(R u100 Z1796 100),(R (R (R Z5282 u20 20) u38 38) u102 102),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u100 Z2692 100),Z5999,(R u100 Z2692 100),(R u100 Z2692 100)⟩,⟨Z3547,(R Z6708 u122 122),Z3547,Z3547⟩⟩,⟨⟨(R u15 Z759 15),Z4880,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z2104,(R Z5398 u86 86),Z2104,Z2104⟩,⟨Z2881,(R Z6139 u74 74),Z2881,Z2881⟩,⟨Z3724,Z6870,Z3724,Z3724⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3773,(R (R Z6916 u82 82) u122 122),(R u65 Z22 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R Z4912 u38 38) u102 102),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2143,(R (R Z5473 u38 38) u102 102),Z2143,Z2143⟩,⟨(R u113 Z2952 113),(R (R Z6177 u82 82) u88 88),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u1 Z200 1),Z4062,(R (R Z7156 u74 74) u104 104),(R u1 Z200 1)⟩,⟨Z1174,(R Z5062 u20 20),Z1174,Z1174⟩,⟨Z2354,Z5727,Z2354,Z2354⟩,⟨(R u94 Z3219 94),(R Z6364 u88 88),(R u94 Z3219 94),(R u94 Z3219 94)⟩⟩,⟨⟨Z406,Z4440,(R Z7403 u88 88),Z406⟩,⟨(R u94 Z1542 94),(R (R Z5201 u20 20) u86 86),(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨(R u49 Z2542 49),Z5849,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3395,Z6588,Z3395,Z3395⟩⟩,⟨⟨Z678,(R Z4777 u20 20),(R (R Z7632 u89 89) u122 122),Z678⟩,⟨Z1887,(R Z5312 u20 20),Z1887,Z1887⟩,⟨Z2768,(R Z6030 u74 74),Z2768,Z2768⟩,⟨Z3615,(R Z6746 u74 74),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3831,(R Z6969 u89 89),(R u1 Z39 1)⟩,⟨Z949,(R (R (R Z4943 u38 38) u86 86) u102 102),Z949,Z949⟩,⟨(R Z2210 u44 44),Z5503,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u63 Z3037 63),(R (R Z6208 u82 82) u104 104),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z261,(R (R Z4156 u38 38) u102 102),(R Z7200 u82 82),Z261⟩,⟨(R Z1203 u20 20),(R Z5082 u86 86),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2393,Z5749,Z2393,Z2393⟩,⟨(R u127 Z3253 127),(R (R Z6398 u88 88) u122 122),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R Z485 u26 26),(R (R Z4590 u38 38) u102 102),(R (R Z7473 u104 104) u122 122),(R Z485 u26 26)⟩,⟨(R Z1630 u30 30),(R Z5240 u20 20),(R Z1630 u30 30),(R Z1630 u30 30)⟩,⟨(R u49 Z2596 49),Z5915,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3460,(R Z6628 u122 122),Z3460,Z3460⟩⟩,⟨⟨(R Z719 u74 74),Z4802,(R Z7767 u122 122),(R Z719 u74 74)⟩,⟨Z1984,(R Z5349 u86 86),Z1984,Z1984⟩,⟨(R u63 Z2814 63),Z6071,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3649,Z6777,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3874,(R (R Z7043 u74 74) u82 82),(R u1 Z101 1)⟩,⟨Z1063,(R (R Z4982 u38 38) u102 102),Z1063,Z1063⟩,⟨(R u108 (R u100 Z2282 100) 108),(R (R Z5622 u38 38) u102 102),(R u108 (R u100 Z2282 100) 108),(R u108 (R u100 Z2282 100) 108)⟩,⟨(R u108 (R u92 Z3107 92) 108),(R Z6240 u88 88),(R u108 (R u92 Z3107 92) 108),(R u108 (R u92 Z3107 92) 108)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4242 u20 20),(R Z7253 u82 82),(R u15 Z309 15)⟩,⟨(R u92 (R u90 Z1423 90) 92),Z5126,(R u92 (R u90 Z1423 90) 92),(R u92 (R u90 Z1423 90) 92)⟩,⟨Z2454,(R (R Z5802 u38 38) u102 102),Z2454,Z2454⟩,⟨(R u63 Z3271 63),(R (R Z6446 u89 89) u122 122),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z565,Z4632,(R (R Z7530 u88 88) u122 122),Z565⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z5261 u20 20),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R (R Z2671 u20 20) u36 36),(R Z5973 u88 88),(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,⟨Z3517,(R Z6672 u122 122),Z3517,Z3517⟩⟩,⟨⟨(R u79 Z745 79),Z4858,(R Z7828 u104 104),(R u79 Z745 79)⟩,⟨Z2050,(R (R (R Z5383 u38 38) u86 86) u102 102),Z2050,Z2050⟩,⟨Z2855,(R Z6112 u74 74),Z2855,Z2855⟩,⟨Z3696,(R Z6808 u89 89),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z3984 u20 20),(R (R (R Z7088 u74 74) u88 88) u104 104),(R Z163 u36 36)⟩,⟨Z1095,(R (R Z5027 u38 38) u102 102),Z1095,Z1095⟩,⟨Z2321,(R (R Z5677 u38 38) u102 102),Z2321,Z2321⟩,⟨(R u127 Z3164 127),(R Z6292 u122 122),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z365,(R Z4292 u86 86),(R Z7310 u88 88),Z365⟩,⟨Z1464,(R (R Z5161 u38 38) u102 102),Z1464,Z1464⟩,⟨(R u113 Z2525 113),Z5819,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3320,Z6560,Z3320,Z3320⟩⟩,⟨⟨(R u15 Z622 15),Z4740,(R (R Z7550 u88 88) u104 104),(R u15 Z622 15)⟩,⟨Z1808,(R Z5288 u20 20),Z1808,Z1808⟩,⟨(R u49 Z2701 49),Z6006,(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3555,(R Z6714 u82 82),Z3555,Z3555⟩⟩,⟨⟨(R u15 Z763 15),Z4888,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2110,(R Z5403 u86 86),Z2110,Z2110⟩,⟨Z2896,(R Z6146 u74 74),Z2896,Z2896⟩,⟨Z3739,(R Z6880 u122 122),Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3795,(R Z6939 u104 104),(R u65 Z26 65)⟩,⟨(R (R Z885 u20 20) u26 26),(R (R Z4921 u20 20) u86 86),(R (R Z885 u20 20) u26 26),(R (R Z885 u20 20) u26 26)⟩,⟨Z2153,(R (R Z5477 u38 38) u102 102),Z2153,Z2153⟩,⟨Z2976,(R (R Z6182 u82 82) u89 89),Z2976,Z2976⟩⟩,⟨⟨(R u1 Z212 1),(R (R Z4088 u38 38) u102 102),(R (R Z7162 u74 74) u122 122),(R u1 Z212 1)⟩,⟨(R Z1180 u88 88),(R Z5067 u20 20),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2361,Z5734,Z2361,Z2361⟩,⟨(R u63 Z3233 63),(R (R Z6373 u88 88) u104 104),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u1 Z426 1),Z4472,(R Z7408 u88 88),(R u1 Z426 1)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5207 u20 20) u86 86),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2546 49),Z5855,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3417,Z6594,Z3417,Z3417⟩⟩,⟨⟨Z689,(R Z4783 u20 20),Z7746,Z689⟩,⟨(R Z1896 u38 38),(R Z5319 u86 86),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R Z2777 u38 38),(R Z6035 u82 82),(R Z2777 u38 38),(R Z2777 u38 38)⟩,⟨Z3619,(R Z6754 u82 82),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3848,Z6999,(R u1 Z43 1)⟩,⟨Z965,(R Z4949 u86 86),Z965,Z965⟩,⟨(R u108 Z2217 108),Z5600,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u127 Z3062 127),(R Z6220 u82 82),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R Z273 u38 38),Z4176,(R (R Z7206 u82 82) u88 88),(R Z273 u38 38)⟩,⟨(R Z1260 u26 26),(R Z5086 u86 86),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R Z2398 u102 102),(R (R Z5790 u38 38) u102 102),(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u127 Z3257 127),(R Z6414 u89 89),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z4598 u38 38) u102 102),(R (R (R Z7494 u88 88) u89 89) u104 104),(R u15 Z518 15)⟩,⟨Z1659,(R Z5245 u20 20),Z1659,Z1659⟩,⟨(R u113 Z2621 113),Z5942,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3465,(R Z6640 u104 104),Z3465,Z3465⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z4829 u38 38) u102 102),Z7783,(R u15 Z730 15)⟩,⟨Z1998,(R Z5360 u86 86),Z1998,Z1998⟩,⟨(R u63 Z2824 63),Z6090,(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3665,Z6791,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3879,(R (R Z7051 u74 74) u82 82),(R u65 Z116 65)⟩,⟨(R Z1072 u86 86),(R (R Z5003 u38 38) u102 102),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u108 (R u100 Z2286 100) 108),Z5640,(R u108 (R u100 Z2286 100) 108),(R u108 (R u100 Z2286 100) 108)⟩,⟨Z3124,Z6256,Z3124,Z3124⟩⟩,⟨⟨(R u79 Z328 79),(R Z4254 u86 86),(R Z7263 u82 82),(R u79 Z328 79)⟩,⟨(R u92 Z1427 92),Z5133,(R u92 Z1427 92),(R u92 Z1427 92)⟩,⟨(R Z2479 u44 44),(R (R Z5806 u38 38) u102 102),(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨(R u127 Z3291 127),Z6537,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R (R Z588 u28 28) u44 44),Z4648,(R Z7536 u88 88),(R (R Z588 u28 28) u44 44)⟩,⟨(R u100 Z1753 100),(R Z5265 u20 20),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u100 Z2679 100),(R Z5978 u89 89),(R u100 Z2679 100),(R u100 Z2679 100)⟩,⟨Z3530,Z6696,Z3530,Z3530⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z4871 u38 38) u102 102),(R Z7841 u122 122),(R u79 Z749 79)⟩,⟨(R Z2055 u36 36),(R (R (R Z5387 u38 38) u86 86) u102 102),(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨Z2865,(R (R Z6120 u74 74) u89 89),Z2865,Z2865⟩,⟨Z3703,Z6852,Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R (R Z167 u20 20) u36 36),Z4005,(R (R Z7093 u74 74) u88 88),(R (R Z167 u20 20) u36 36)⟩,⟨(R Z1102 u30 30),Z5038,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2331,Z5700,Z2331,Z2331⟩,⟨Z3177,Z6311,Z3177,Z3177⟩⟩,⟨⟨Z372,(R Z4300 u86 86),(R Z7314 u88 88),Z372⟩,⟨(R Z1471 u30 30),Z5166,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u113 Z2529 113),Z5823,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3325,(R Z6566 u122 122),Z3325,Z3325⟩⟩,⟨⟨(R u79 Z645 79),Z4748,(R Z7555 u88 88),(R u79 Z645 79)⟩,⟨(R u100 Z1848 100),(R Z5294 u20 20),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u49 Z2717 49),Z6014,(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3572,Z6723,Z3572,Z3572⟩⟩,⟨⟨(R u15 Z767 15),Z4894,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2116,(R Z5414 u86 86),Z2116,Z2116⟩,⟨(R (R Z2909 u88 88) u104 104),(R Z6155 u74 74),(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩,⟨Z3756,(R (R Z6884 u74 74) u82 82),Z3756,Z3756⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31896 ok31896)
