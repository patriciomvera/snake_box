import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1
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
private def s30441 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3260781) (lf 8560181053094384680996) (lf 57349)) (node (lf 1319055) (lf 100059182432272) (lf 1319055) (lf 1319055)) (node (lf 50033081294923) (lf 102259413696564) (lf 50033081294923) (lf 50033081294923)) (node (lf 7718199347) (lf 945860936248999974) (lf 7718199347) (lf 7718199347))) (node (node (lf 13745036271623) (lf 107212584681496) (lf 8707746011679214305340) (lf 13745036271623)) (node (lf 1908921) (lf 83567179055128) (lf 1908921) (lf 1908921)) (node (lf 63227757748243) (lf 9150503894947532996662) (lf 63227757748243) (lf 63227757748243)) (node (lf 16980599003) (lf 1062958376529264710) (lf 16980599003) (lf 16980599003))) (node (node (lf 1204243) (lf 136347495284771) (lf 1204243) (lf 1204243)) (node (lf 31339772796951) (lf 85765397004316) (lf 31339772796951) (lf 31339772796951)) (node (lf 12839492374438240419868) (lf 1135026961187029064) (lf 12839492374438240419868) (lf 12839492374438240419868)) (node (lf 3178761) (lf 7453367386077380771848) (lf 3178761) (lf 3178761))) (node (node (lf 84122774184073) (lf 13087146056) (lf 84122774184073) (lf 84122774184073)) (node (lf 68723839311901) (lf 1134992876326748188) (lf 68723839311901) (lf 68723839311901)) (node (lf 15503777959) (lf 860268902083624972) (lf 15503777959) (lf 15503777959)) (node (lf 3277117) (lf 6936723450620822208532) (lf 3277117) (lf 3277117)))) (node (node (node (lf 1204359) (lf 3506553) (lf 6936777505910978658346) (lf 1204359)) (node (lf 6509830169) (lf 1116992771199516688) (lf 6509830169) (lf 6509830169)) (node (lf 8634004080183119200394) (lf 138546787123252) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16913416420) (lf 860290894866645042) (lf 16913416420) (lf 16913416420))) (node (node (lf 5033385995) (lf 1116976278524944408) (lf 8707908146763358076998) (lf 5033385995)) (node (lf 11476967565) (lf 83570400329752) (lf 11476967565) (lf 11476967565)) (node (lf 14430134471) (lf 1135009369001164858) (lf 14430134471) (lf 14430134471)) (node (lf 1153060609606910140) (lf 6567671468958578475016) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 14161436819) (lf 119859854393396) (lf 14161436819) (lf 14161436819)) (node (lf 1515577) (lf 963856087936040988) (lf 1515577) (lf 1515577)) (node (lf 876647) (lf 9298167931624653324364) (lf 876647) (lf 876647)) (node (lf 3424537) (lf 6272631652368769122316) (lf 3424537) (lf 3424537))) (node (node (lf 3959660571) (lf 1008926174237950042) (lf 3959660571) (lf 3959660571)) (node (lf 1564855) (lf 1116992771199516718) (lf 1564855) (lf 1564855)) (node (lf 7315742795) (lf 1044940126306500620) (lf 7315742795) (lf 7315742795)) (node (lf 3211591) (lf 8560117993903508357140) (lf 3211591) (lf 3211591)))) (node (node (node (lf 4630618117) (lf 10939293742) (lf 8560118010396182773810) (lf 4630618117)) (node (lf 1466531) (lf 117653516124176) (lf 1466531) (lf 1466531)) (node (lf 13758980237) (lf 113257214492724) (lf 13758980237) (lf 13758980237)) (node (lf 16577880279) (lf 945860937456959544) (lf 16577880279) (lf 16577880279))) (node (node (lf 42333143965709) (lf 927831143905607708) (lf 42333143965709) (lf 42333143965709)) (node (lf 1466419) (lf 927825091357048856) (lf 1466419) (lf 1466419)) (node (lf 1794139) (lf 1008919572671742016) (lf 1794139) (lf 1794139)) (node (lf 2056431) (lf 8707529810309797806088) (lf 2056431) (lf 2056431))) (node (node (lf 83572884127876) (lf 100066497790006) (lf 83572884127876) (lf 83572884127876)) (node (lf 136901614297241) (lf 9150422815860589019164) (lf 136901614297241) (lf 136901614297241)) (node (lf 1925283) (lf 1135030259722092640) (lf 1925283) (lf 1925283)) (node (lf 3211559) (lf 7231952416195958210572) (lf 3211559) (lf 3211559))) (node (node (lf 33537051025429) (lf 83567715745808) (lf 33537051025429) (lf 33537051025429)) (node (lf 1613893) (lf 136347495432238) (lf 1613893) (lf 1613893)) (node (lf 62129722712141) (lf 909808494965243924) (lf 62129722712141) (lf 62129722712141)) (node (lf 3490127) (lf 8707773011286746021908) (lf 3490127) (lf 3490127)))) (node (node (node (lf 2617319431) (lf 10939269136) (lf 7453367412465659838520) (lf 2617319431)) (node (lf 15503646887) (lf 1117012562409111568) (lf 15503646887) (lf 15503646887)) (node (lf 13893197967) (lf 7527109351664846848054) (lf 13893197967) (lf 13893197967)) (node (lf 16712130745) (lf 1062954528037240892) (lf 16712130745) (lf 16712130745))) (node (node (lf 1140973579) (lf 10939334702) (lf 1140973579) (lf 1140973579)) (node (lf 8929061901273685835922) (lf 8265060162915189489688) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 6510305309) (lf 981896874993221704) (lf 6510305309) (lf 6510305309)) (node (lf 8657969217) (lf 7305712368694143107080) (lf 8657969217) (lf 8657969217))) (node (node (lf 12282159239) (lf 119857706909760) (lf 12282159239) (lf 12282159239)) (node (lf 138001260109995) (lf 1134992876326420508) (lf 138001260109995) (lf 138001260109995)) (node (lf 15906676933) (lf 860285394489851912) (lf 15906676933) (lf 15906676933)) (node (lf 3277107) (lf 8707773006888699510796) (lf 3277107) (lf 3277107))) (node (node (lf 846764701413228692) (lf 1008892084880637968) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 98531217821732469624815622) (lf 117655261069358) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7584211023) (lf 891802892548751396) (lf 7584211023) (lf 7584211023)) (node (lf 3473761) (lf 7305739405685070168100) (lf 3473761) (lf 3473761))))) (node (node (node (node (lf 548869) (lf 3375473) (lf 8707908128071660404772) (lf 548869)) (node (lf 1564827) (lf 112155286732816) (lf 1564827) (lf 1564827)) (node (lf 99739700883462732043010058) (lf 1008908577555300404) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1990835) (lf 1062954526560845862) (lf 1990835) (lf 1990835))) (node (node (lf 40133852274697) (lf 83567380529176) (lf 8560235109484052758588) (lf 40133852274697)) (node (lf 32438747488267) (lf 1008889885857529880) (lf 32438747488267) (lf 32438747488267)) (node (lf 981902380672499858) (lf 102259413745722) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16846250203) (lf 1044946177043005514) (lf 16846250203) (lf 16846250203))) (node (node (lf 3422740499) (lf 107214597963828) (lf 3422740499) (lf 3422740499)) (node (lf 65424633258023) (lf 918820090991198236) (lf 65424633258023) (lf 65424633258023)) (node (lf 778319) (lf 136347495825480) (lf 778319) (lf 778319)) (node (lf 3178765) (lf 8707754990291166740488) (lf 3178765) (lf 3178765))) (node (node (lf 12416393367) (lf 981896882039767116) (lf 12416393367) (lf 12416393367)) (node (lf 11658900736126696718364) (lf 4295393326) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 62129454243913) (lf 860280996711710732) (lf 62129454243913) (lf 62129454243913)) (node (lf 3440961) (lf 6936741465019331723284) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1335435) (lf 3391869) (lf 8707691958588081111082) (lf 1335435)) (node (lf 10805813401) (lf 1135009369000722448) (lf 10805813401) (lf 10805813401)) (node (lf 5167996997) (lf 123151745351732) (lf 5167996997) (lf 5167996997)) (node (lf 8121147495) (lf 891817741525762098) (lf 8121147495) (lf 8121147495))) (node (node (lf 11476770955) (lf 107212853116956) (lf 11476770955) (lf 11476770955)) (node (lf 1351821) (lf 819738699897421848) (lf 1351821) (lf 1351821)) (node (lf 14430036119) (lf 117653516124224) (lf 14430036119) (lf 14430036119)) (node (lf 1007735) (lf 7305541231908302716936) (lf 1007735) (lf 1007735))) (node (node (lf 1677893651) (lf 7516741684) (lf 1677893651) (lf 1677893651)) (node (lf 35737953558553) (lf 1116978477548339228) (lf 35737953558553) (lf 35737953558553)) (node (lf 106994141370981130044981282) (lf 8043744299713359953998) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3490077) (lf 7453223273088327909388) (lf 3490077) (lf 3490077))) (node (node (lf 85232590957988797898440714) (lf 1135026965952036954) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 96718788228421268288241696) (lf 927843783054671918) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16040960235) (lf 860277698713649172) (lf 16040960235) (lf 16040960235)) (node (lf 3375433) (lf 7453331363877431509012) (lf 3375433) (lf 3375433)))) (node (node (node (lf 9463472261) (lf 89620398407696) (lf 8707709977384637136946) (lf 9463472261)) (node (lf 1315106069256880132) (lf 963882476215304208) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 13758931085) (lf 117655261069364) (lf 13758931085) (lf 13758931085)) (node (lf 16577650871) (lf 1062954527768805432) (lf 16577650871) (lf 16577650871))) (node (node (lf 9887797112474236461066) (lf 89620667564060) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 63225878470707) (lf 1116976278525181976) (lf 63225878470707) (lf 63225878470707)) (node (lf 67626072694811) (lf 1117010363385823296) (lf 67626072694811) (lf 67626072694811)) (node (lf 1958111) (lf 7305649318299359805448) (lf 1958111) (lf 1958111))) (node (node (lf 3691192343) (lf 918836589504331834) (lf 3691192343) (lf 3691192343)) (node (lf 33539064487979) (lf 981870486714056732) (lf 33539064487979) (lf 33539064487979)) (node (lf 1876069) (lf 105015709261880) (lf 1876069) (lf 1876069)) (node (lf 3162411) (lf 8707691942095406694412) (lf 3162411) (lf 3162411))) (node (node (lf 1946329101) (lf 981868287690473488) (lf 1946329101) (lf 1946329101)) (node (lf 5167947781) (lf 119852807815214) (lf 5167947781) (lf 5167947781)) (node (lf 13429734148749317144652) (lf 1062954525352886292) (lf 13429734148749317144652) (lf 13429734148749317144652)) (node (lf 3359063) (lf 6936723459416915230756) (lf 3359063) (lf 3359063)))) (node (node (node (lf 4765048839) (lf 117660831105040) (lf 7748524324844804292664) (lf 4765048839)) (node (lf 11208532105) (lf 702645107840745496) (lf 11208532105) (lf 11208532105)) (node (lf 8781650092016033906830) (lf 927841584031465526) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 2039993) (lf 909834883244310596) (lf 2039993) (lf 2039993))) (node (node (lf 3154239499) (lf 113254932529187) (lf 3154239499) (lf 3154239499)) (node (lf 33538661834789) (lf 7896134288639582126104) (lf 33538661834789) (lf 33538661834789)) (node (lf 8389353549) (lf 1135019264605519944) (lf 8389353549) (lf 8389353549)) (node (lf 17249018081) (lf 7231952413996934955016) (lf 17249018081) (lf 17249018081))) (node (node (lf 1253401) (lf 136347495432227) (lf 1253401) (lf 1253401)) (node (lf 9224227824150620029082) (lf 918820093407363100) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1892455) (lf 860290892048072712) (lf 1892455) (lf 1892455)) (node (lf 3424567) (lf 6272631656766815633428) (lf 3424567) (lf 3424567))) (node (node (lf 270363) (lf 3490037776) (lf 270363) (lf 270363)) (node (lf 127007486173319) (lf 138546787516462) (lf 127007486173319) (lf 127007486173319)) (node (lf 16040911055) (lf 945846088077295652) (lf 16040911055) (lf 16040911055)) (node (lf 3162467) (lf 7231970443788607258660) (lf 3162467) (lf 3162467))))) (node (node (node (node (lf 548883) (lf 3482023) (lf 6936804525309719674918) (lf 548883)) (node (lf 8191210140627507527822) (lf 123151745187856) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 120410416455883) (lf 4832362548) (lf 120410416455883) (lf 120410416455883)) (node (lf 16846315699) (lf 882798991828877354) (lf 16846315699) (lf 16846315699))) (node (node (lf 10268778631) (lf 927848735823216664) (lf 8707755023276515573828) (lf 10268778631)) (node (lf 10994736881380117200906) (lf 819738698689445912) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 680005) (lf 1116994970222854202) (lf 680005) (lf 680005)) (node (lf 2072701) (lf 1044950575089516626) (lf 2072701) (lf 2072701))) (node (node (lf 10134659219) (lf 10939269172) (lf 10134659219) (lf 10134659219)) (node (lf 135802102669491) (lf 1116978477548290076) (lf 135802102669491) (lf 135802102669491)) (node (lf 1827023) (lf 8043744298613848326220) (lf 1827023) (lf 1827023)) (node (lf 3375377) (lf 6124985642184786214924) (lf 3375377) (lf 3375377))) (node (node (lf 10268876937) (lf 981897979403911246) (lf 10268876937) (lf 10268876937)) (node (lf 16980091037) (lf 117653515960366) (lf 16980091037) (lf 16980091037)) (node (lf 13282196226605860044900) (lf 882810539720867852) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3547567) (lf 7231925398996240449556) (lf 3547567) (lf 3547567)))) (node (node (node (lf 7158066364012550996100) (lf 3359103) (lf 7453367404769078444074) (lf 7158066364012550996100)) (node (lf 1335331) (lf 117653516058640) (lf 1335331) (lf 1335331)) (node (lf 5167996941) (lf 963882476215304244) (lf 5167996941) (lf 5167996941)) (node (lf 7986896951) (lf 1062954527366152242) (lf 7986896951) (lf 7986896951))) (node (node (lf 11476885643) (lf 89620667170844) (lf 11476885643) (lf 11476885643)) (node (lf 1941645) (lf 819738702581776408) (lf 1941645) (lf 1941645)) (node (lf 15101255833) (lf 136347495497792) (lf 15101255833) (lf 15101255833)) (node (lf 974943) (lf 6051198663690790535176) (lf 974943) (lf 974943))) (node (node (lf 3556974613) (lf 837769597188259894) (lf 3556974613) (lf 3556974613)) (node (lf 66524816023605) (lf 819740898920677404) (lf 66524816023605) (lf 66524816023605)) (node (lf 1876163) (lf 9298122896727891165262) (lf 1876163) (lf 1876163)) (node (lf 3522847) (lf 6567788564747913576460) (lf 3522847) (lf 3522847))) (node (node (lf 14698127515) (lf 136350381572208) (lf 14698127515) (lf 14698127515)) (node (lf 565315) (lf 1116994970222805038) (lf 565315) (lf 565315)) (node (lf 16040943819) (lf 860285395295158292) (lf 16040943819) (lf 16040943819)) (node (lf 3244363) (lf 7305793440084505690132) (lf 3244363) (lf 3244363)))) (node (node (node (lf 11074117765) (lf 10939121680) (lf 8560181060790966075442) (lf 11074117765)) (node (lf 1876133) (lf 981897974504865808) (lf 1876133) (lf 1876133)) (node (lf 1695823) (lf 1135026961187029044) (lf 1695823) (lf 1695823)) (node (lf 13872528070710259417144) (lf 891816086688284732) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 112710479093899) (lf 10939170862) (lf 112710479093899) (lf 112710479093899)) (node (lf 92487031301390908245950482) (lf 963853888912949272) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1126021967331868874) (lf 1135026961187029056) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 8658067577) (lf 6789167505832317108232) (lf 8658067577) (lf 8658067577))) (node (node (lf 5838659591) (lf 1008913531397734458) (lf 5838659591) (lf 5838659591)) (node (lf 67623924949035) (lf 1134992876326354972) (lf 67623924949035) (lf 67623924949035)) (node (lf 7315693637) (lf 860268901815189512) (lf 7315693637) (lf 7315693637)) (node (lf 3309867) (lf 8707709956493916209164) (lf 3309867) (lf 3309867))) (node (node (lf 86322065875085) (lf 1134990677302771728) (lf 86322065875085) (lf 86322065875085)) (node (lf 1026932878448541828) (lf 138546787188782) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16980484331) (lf 860280998322323492) (lf 16980484331) (lf 16980484331)) (node (lf 3539287) (lf 7231889378995314442276) (lf 3539287) (lf 3539287)))) (node (node (node (lf 13355786375) (lf 123158389325840) (lf 8707773031077955321912) (lf 13355786375)) (node (lf 1908903) (lf 702645109585575960) (lf 1908903) (lf 1908903)) (node (lf 15034073292) (lf 1116992771199598646) (lf 15034073292) (lf 15034073292)) (node (lf 8389615731) (lf 1044942872669577284) (lf 8389615731) (lf 8389615731))) (node (node (lf 13892706439) (lf 117658683621422) (lf 13892706439) (lf 13892706439)) (node (lf 33538930286613) (lf 963853890657894424) (lf 33538930286613) (lf 33538930286613)) (node (lf 794653) (lf 113257214492744) (lf 794653) (lf 794653)) (node (lf 3195139) (lf 8560117987306438590472) (lf 3195139) (lf 3195139))) (node (node (lf 31338296188949) (lf 113254932742211) (lf 31338296188949) (lf 31338296188949)) (node (lf 35738222026805) (lf 8043744272225569259548) (lf 35738222026805) (lf 35738222026805)) (node (lf 6912794663) (lf 891787499385962504) (lf 6912794663) (lf 6912794663)) (node (lf 3211577) (lf 7231862348601457147924) (lf 3211577) (lf 3211577))) (node (node (lf 221207) (lf 4832215056) (lf 221207) (lf 221207)) (node (lf 1035945575395639430) (lf 100060390408244) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 13577380161132323242088) (lf 860280998456541222) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3342691) (lf 8560136017098110894116) (lf 3342691) (lf 3342691))))) (node (node (node (node (lf 1204357) (lf 3375481) (lf 8560136018197622521894) (lf 1204357)) (node (lf 4362346525) (lf 100059853537296) (lf 4362346525) (lf 4362346525)) (node (lf 120410282221707) (lf 119852807749684) (lf 120410282221707) (lf 120410282221707)) (node (lf 138555110080740) (lf 1044928579018416170) (lf 138555110080740) (lf 138555110080740))) (node (node (lf 1006739467) (lf 1008895936929988632) (lf 8560235113882099269700) (lf 1006739467)) (node (lf 1400997) (lf 918817891967991832) (lf 1400997) (lf 1400997)) (node (lf 1761367) (lf 1135009369000837178) (lf 1761367) (lf 1761367)) (node (lf 16980598973) (lf 1062977068226936936) (lf 16980598973) (lf 16980598973))) (node (node (lf 12013723795) (lf 13086818356) (lf 12013723795) (lf 12013723795)) (node (lf 9076653869361651925158) (lf 85766202359836) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1843361) (lf 9298122895628379537484) (lf 1843361) (lf 1843361)) (node (lf 3522833) (lf 7231790286609372577804) (lf 3522833) (lf 3522833))) (node (node (lf 12416393353) (lf 981902379597906006) (lf 12416393353) (lf 12416393353)) (node (lf 516155) (lf 138546787024942) (lf 516155) (lf 516155)) (node (lf 16712016101) (lf 909832137485139980) (lf 16712016101) (lf 16712016101)) (node (lf 3260741) (lf 7231952420594004721684) (lf 3260741) (lf 3260741)))) (node (node (node (lf 2483101701) (lf 3539327) (lf 8707809052178392956970) (lf 2483101701)) (node (lf 417827) (lf 136347495432208) (lf 417827) (lf 417827)) (node (lf 59928551661581) (lf 1117004865827602484) (lf 59928551661581) (lf 59928551661581)) (node (lf 16712130803) (lf 882806688410271800) (lf 16712130803) (lf 16712130803))) (node (node (lf 1155085) (lf 107212853280796) (lf 1155085) (lf 1155085)) (node (lf 61026049810471) (lf 9150422813661565763608) (lf 61026049810471) (lf 61026049810471)) (node (lf 15034138776) (lf 112157702848576) (lf 15034138776) (lf 15034138776)) (node (lf 2105591) (lf 7231790284410349322248) (lf 2105591) (lf 2105591))) (node (node (lf 86321931657349) (lf 918834390481076278) (lf 86321931657349) (lf 86321931657349)) (node (lf 11511308769138242404376) (lf 837755297430192156) (lf 11511308769138242404376) (lf 11511308769138242404376)) (node (lf 1892547) (lf 9150593986731289870426) (lf 1892547) (lf 1892547)) (node (lf 3260709) (lf 8707628891700623392780) (lf 3260709) (lf 3260709))) (node (node (lf 14698111115) (lf 83566373568528) (lf 14698111115) (lf 14698111115)) (node (lf 1614019) (lf 113254932676654) (lf 1614019) (lf 1614019)) (node (lf 15772246187) (lf 882810540257738772) (lf 15772246187) (lf 15772246187)) (node (lf 3359055) (lf 8707745989688981749780) (lf 3359055) (lf 3359055)))) (node (node (node (lf 13221798021) (lf 13086654480) (lf 7748479288848530505784) (lf 13221798021)) (node (lf 10846928735012479320070) (lf 1117010363385823248) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 12322920488879339945998) (lf 136347495825460) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 1693423836756508728) (lf 945859282216828988) (lf 1693423836756508728) (lf 1693423836756508728))) (node (node (lf 13758472325) (lf 102265520603182) (lf 13758472325) (lf 13758472325)) (node (lf 837769598262853778) (lf 1134990677303164952) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 9224371956382669815962) (lf 136347495825472) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 8658034801) (lf 8560054936911655288840) (lf 8658034801) (lf 8658034801))) (node (node (lf 12282175639) (lf 112161125400640) (lf 12282175639) (lf 12282175639)) (node (lf 103916399648939) (lf 981870486714122268) (lf 103916399648939) (lf 103916399648939)) (node (lf 1908965) (lf 860278797419986952) (lf 1908965) (lf 1908965)) (node (lf 3506479) (lf 8707745985290935238668) (lf 3506479) (lf 3506479))) (node (node (lf 103914654638229) (lf 85766202163216) (lf 103914654638229) (lf 103914654638229)) (node (lf 47834058006599) (lf 1135019264605519918) (lf 47834058006599) (lf 47834058006599)) (node (lf 16980484301) (lf 882810541331480612) (lf 16980484301) (lf 16980484301)) (node (lf 3342685) (lf 7305712384087305895972) (lf 3342685) (lf 3342685)))) (node (node (node (lf 13355901063) (lf 878287699444989976) (lf 7305793462074738245692) (lf 13355901063)) (node (lf 1351817) (lf 9150287705672744402968) (lf 1351817) (lf 1351817)) (node (lf 6107619411) (lf 1116992771199664182) (lf 6107619411) (lf 6107619411)) (node (lf 8255266875) (lf 909835982755938374) (lf 8255266875) (lf 8255266875))) (node (node (lf 1224988445433233416) (lf 123151745310766) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 11363446580124630417428) (lf 9298167903037351002136) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 1024077) (lf 117655261069384) (lf 1024077) (lf 1024077)) (node (lf 3293443) (lf 7453331357280361742344) (lf 3293443) (lf 3293443))) (node (node (lf 10330428900450345598996) (lf 123156241842248) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 68723570860085) (lf 1008892085954936860) (lf 68723570860085) (lf 68723570860085)) (node (lf 16040911047) (lf 1044940126038065160) (lf 16040911047) (lf 16040911047)) (node (lf 3391803) (lf 8560027921910960783380) (lf 3391803) (lf 3391803))) (node (node (lf 778255) (lf 119852807602192) (lf 778255) (lf 778255)) (node (lf 57729259970569) (lf 100063074762804) (lf 57729259970569) (lf 57729259970569)) (node (lf 1657395039200706664) (lf 882810541465698342) (lf 1657395039200706664) (lf 1657395039200706664)) (node (lf 3342697) (lf 7748515306650433257508) (lf 3342697) (lf 3342697)))))) (node (node (node (node (node (lf 90117) (lf 3309933) (lf 8707773020082839044132) (lf 90117)) (node (lf 1564833) (lf 102258474123280) (lf 1564833) (lf 1564833)) (node (lf 58829174317131) (lf 918836583665713204) (lf 58829174317131) (lf 58829174317131)) (node (lf 2023667) (lf 945847187588923430) (lf 2023667) (lf 2023667))) (node (node (lf 40133315338247) (lf 878304192119652376) (lf 8560181066288524214332) (lf 40133315338247)) (node (lf 1908873) (lf 83567715926040) (lf 1908873) (lf 1908873)) (node (lf 102158438020456222074355730) (lf 8265123229802647207990) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16980598971) (lf 1062958370959122502) (lf 16980598971) (lf 16980598971))) (node (node (lf 1543675923) (lf 136347495456814) (lf 1543675923) (lf 1543675923)) (node (lf 31339772698647) (lf 837755296490569756) (lf 31339772698647) (lf 31339772698647)) (node (lf 794719) (lf 123152819290184) (lf 794719) (lf 794719)) (node (lf 3211529) (lf 7748515291257270468616) (lf 3211529) (lf 3211529))) (node (node (lf 101715094462613) (lf 138546787188771) (lf 101715094462613) (lf 101715094462613)) (node (lf 68723570810909) (lf 9298275991627431346204) (lf 68723570810909) (lf 68723570810909)) (node (lf 9076870068535266164902) (lf 666609717040283660) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3350935) (lf 7231871355800711905300) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1335431) (lf 3539321) (lf 6936804527508742930474) (lf 1335431)) (node (lf 4362346513) (lf 102258876825616) (lf 4362346513) (lf 4362346513)) (node (lf 8634058123378647646346) (lf 112155286896692) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16913465572) (lf 846774592856358962) (lf 16913465572) (lf 16913465572))) (node (node (lf 5033517067) (lf 1116976278525206552) (lf 8707908148962381332554) (lf 5033517067)) (node (lf 15906349227) (lf 1116976278525083672) (lf 15906349227) (lf 15906349227)) (node (lf 16577650899) (lf 9298276008120105762874) (lf 16577650899) (lf 16577650899)) (node (lf 1056887) (lf 6789032397843495747592) (lf 1056887) (lf 1056887))) (node (node (lf 7748434236364146507923) (lf 123156241842228) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 35737953558581) (lf 981870486713958428) (lf 35737953558581) (lf 35737953558581)) (node (lf 942183) (lf 1117004865827897420) (lf 942183) (lf 942183)) (node (lf 3490073) (lf 6789140486433576091660) (lf 3490073) (lf 3490073))) (node (node (lf 6107144219) (lf 1008926176385433690) (lf 6107144219) (lf 6107144219)) (node (lf 35738222010401) (lf 102258876825646) (lf 35738222010401) (lf 35738222010401)) (node (lf 7315742763) (lf 1044912086343999500) (lf 7315742763) (lf 7315742763)) (node (lf 3227975) (lf 8707691946493453205524) (lf 3227975) (lf 3227975)))) (node (node (node (lf 2483200005) (lf 107214597963811) (lf 7231970451485188653106) (lf 2483200005)) (node (lf 1351717) (lf 7516782608) (lf 1351717) (lf 1351717)) (node (lf 112713566560397) (lf 1117005965339246644) (lf 112713566560397) (lf 112713566560397)) (node (lf 16577880247) (lf 945857083193573432) (lf 16577880247) (lf 16577880247))) (node (node (lf 9887580933094851559428) (lf 981874339434151964) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 32439284441139) (lf 963853888912883736) (lf 32439284441139) (lf 32439284441139)) (node (lf 6107586635) (lf 113257214492736) (lf 6107586635) (lf 6107586635)) (node (lf 2056383) (lf 6789140484234552836104) (lf 2056383) (lf 2056383))) (node (node (lf 85771907383428) (lf 107214598438966) (lf 85771907383428) (lf 85771907383428)) (node (lf 16711622809) (lf 9297996768450533867548) (lf 16711622809) (lf 16711622809)) (node (lf 1990851) (lf 105013293342740) (lf 1990851) (lf 1990851)) (node (lf 3227943) (lf 7305739392490930634764) (lf 3227943) (lf 3227943))) (node (node (lf 1946378253) (lf 918817891967762448) (lf 1946378253) (lf 1946378253)) (node (lf 5167980613) (lf 138546787123246) (lf 5167980613) (lf 5167980613)) (node (lf 68727060930661) (lf 945837291984273428) (lf 68727060930661) (lf 68727060930661)) (node (lf 3539279) (lf 8560235087493820203028) (lf 3539279) (lf 3539279)))) (node (node (node (lf 4764803079) (lf 13086818320) (lf 7748515317645549535288) (lf 4764803079)) (node (lf 15503515783) (lf 1117015860944044048) (lf 15503515783) (lf 15503515783)) (node (lf 16040714439) (lf 9297996782744185028662) (lf 16040714439) (lf 16040714439)) (node (lf 17249018089) (lf 891820491177246788) (lf 17249018089) (lf 17249018089))) (node (node (lf 1140973575) (lf 4832387118) (lf 1140973575) (lf 1140973575)) (node (lf 33538930286643) (lf 918817894384107544) (lf 33538930286643) (lf 33538930286643)) (node (lf 745549) (lf 1008918473160097864) (lf 745549) (lf 745549)) (node (lf 8657838145) (lf 8560090965708674318344) (lf 8657838145) (lf 8657838145))) (node (node (lf 14429642887) (lf 119859854393408) (lf 14429642887) (lf 14429642887)) (node (lf 138001260109979) (lf 7896125283639350624284) (lf 138001260109979) (lf 138001260109979)) (node (lf 1876165) (lf 801715506838388744) (lf 1876165) (lf 1876165)) (node (lf 3326259) (lf 8560235083095773691916) (lf 3326259) (lf 3326259))) (node (node (lf 846764701413228684) (lf 85769423388688) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 98531217821735768159698950) (lf 123152819290158) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7584210991) (lf 909832139095752740) (lf 7584210991) (lf 7584210991)) (node (lf 3490145) (lf 7748461263454904713252) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 90119) (lf 3408241) (lf 6936741474914936373286) (lf 90119)) (node (lf 1826971) (lf 113254932578320) (lf 1826971) (lf 1826971)) (node (lf 99740291179273090748661770) (lf 102262098051124) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16577880275) (lf 860285396771553322) (lf 16577880275) (lf 16577880275))) (node (node (lf 9739988966106397196292) (lf 107212584845336) (lf 8707908141265799938108) (lf 9739988966106397196292)) (node (lf 58827831894059) (lf 83570400280600) (lf 58827831894059) (lf 58827831894059)) (node (lf 1089988771729391762) (lf 918836583665762362) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16846250171) (lf 1044946171204460618) (lf 16846250171) (lf 16846250171))) (node (node (lf 3422773267) (lf 102265520603188) (lf 3422773267) (lf 3422773267)) (node (lf 65424633258007) (lf 927827290380156956) (lf 65424633258007) (lf 65424633258007)) (node (lf 1843423) (lf 138546787516488) (lf 1843423) (lf 1843423)) (node (lf 3244301) (lf 8560235080896750436360) (lf 3244301) (lf 3244301))) (node (node (lf 88520954912905) (lf 1008918477656555596) (lf 88520954912905) (lf 88520954912905)) (node (lf 12685107357) (lf 4832264238) (lf 12685107357) (lf 12685107357)) (node (lf 66528037642341) (lf 860285394758287372) (lf 66528037642341) (lf 66528037642341)) (node (lf 3473729) (lf 7453250299084138692628) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1597579) (lf 3416479) (lf 8560136020396645777450) (lf 1597579)) (node (lf 15100813469) (lf 4832362512) (lf 15100813469) (lf 15100813469)) (node (lf 59928551710789) (lf 7516782644) (lf 59928551710789) (lf 59928551710789)) (node (lf 8121147479) (lf 909832140035276850) (lf 8121147479) (lf 8121147479))) (node (node (lf 13624254603) (lf 819744752848519196) (lf 13624254603) (lf 13624254603)) (node (lf 1941669) (lf 7527091320773662916632) (lf 1941669) (lf 1941669)) (node (lf 16577650839) (lf 119852807815232) (lf 16577650839) (lf 16577650839)) (node (lf 1007727) (lf 7453115184498247565320) (lf 1007727) (lf 1007727))) (node (node (lf 29139004497941) (lf 13087146036) (lf 29139004497941) (lf 29139004497941)) (node (lf 66524816023607) (lf 1134992876326256668) (lf 66524816023607) (lf 66524816023607)) (node (lf 1892581) (lf 8265105228598277226574) (lf 1892581) (lf 1892581)) (node (lf 3359007) (lf 7748371178268217606156) (lf 3359007) (lf 3359007))) (node (node (lf 10537361555) (lf 123156241973344) (lf 10537361555) (lf 10537361555)) (node (lf 11806492703664705601568) (lf 963872580610506798) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 16846266603) (lf 738671709124853780) (lf 16846266603) (lf 16846266603)) (node (lf 3539273) (lf 7748479269057321205780) (lf 3539273) (lf 3539273)))) (node (node (node (lf 10000343173) (lf 107212584452112) (lf 7305793456577180106802) (lf 10000343173)) (node (lf 10773348927598900822020) (lf 981896874993221648) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 15906480269) (lf 1135024762163740724) (lf 15906480269) (lf 15906480269)) (node (lf 9150697582724241866934) (lf 882810542942093372) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 9887797112474035109892) (lf 1116978477548199964) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 63225878437907) (lf 1134990677303099416) (lf 63225878437907) (lf 63225878437907)) (node (lf 138003407855819) (lf 1135024762163740736) (lf 138003407855819) (lf 138003407855819)) (node (lf 1958079) (lf 7748371176069194350600) (lf 1958079) (lf 1958079))) (node (node (lf 5838675991) (lf 927843788759089210) (lf 5838675991) (lf 5838675991)) (node (lf 67624059232307) (lf 1008892084880932892) (lf 67624059232307) (lf 67624059232307)) (node (lf 7315726437) (lf 107764958093380) (lf 7315726437) (lf 7315726437)) (node (lf 3195179) (lf 7231970430594467725324) (lf 3195179) (lf 3195179))) (node (node (lf 4093878293) (lf 1008889885857349648) (lf 4093878293) (lf 4093878293)) (node (lf 97926681079912863791333380) (lf 123151745351726) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 13429788193594314408012) (lf 1062930883168428052) (lf 13429788193594314408012) (lf 13429788193594314408012)) (node (lf 3424599) (lf 7231871364596804927524) (lf 3424599) (lf 3424599)))) (node (node (node (lf 9597689991) (lf 119857706909712) (lf 8560181064089500958776) (lf 9597689991)) (node (lf 15637733541) (lf 702645108243398680) (lf 15637733541) (lf 15637733541)) (node (lf 15101190349) (lf 981884780365217846) (lf 15101190349) (lf 15101190349)) (node (lf 17249018089) (lf 945863686705791044) (lf 17249018089) (lf 17249018089))) (node (node (lf 3154239495) (lf 113260637044782) (lf 3154239495) (lf 3154239495)) (node (lf 33538661834773) (lf 8043708241229526974488) (lf 33538661834773) (lf 33538661834773)) (node (lf 8389353501) (lf 963883575726948424) (lf 8389353501) (lf 8389353501)) (node (lf 141304157634784) (lf 7305739390291907379208) (lf 141304157634784) (lf 141304157634784))) (node (node (lf 13745439023113) (lf 136350381572160) (lf 13745439023113) (lf 13745439023113)) (node (lf 9224227824150619963546) (lf 9150503880653881835548) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 7047274567) (lf 882810539452432392) (lf 7047274567) (lf 7047274567)) (node (lf 3506487) (lf 6567779561946705330196) (lf 3506487) (lf 3506487))) (node (node (lf 270359) (lf 100059182383120) (lf 270359) (lf 270359)) (node (lf 1035945575865442498) (lf 1135043453861691438) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 131407344877774) (lf 1044940127917113380) (lf 131407344877774) (lf 131407344877774)) (node (lf 3195235) (lf 7305757420083579682852) (lf 3195235) (lf 3195235))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506545) (lf 7231952430489609371686) (lf 77978150488493595035746308)) (node (lf 1318945) (lf 7516618768) (lf 1318945) (lf 1318945)) (node (lf 129206509478091) (lf 112155286831156) (lf 129206509478091) (lf 129206509478091)) (node (lf 16309182643) (lf 891817740988891178) (lf 16309182643) (lf 16309182643))) (node (node (lf 10268778629) (lf 963859940656201752) (lf 7748542345840383574084) (lf 10268778629)) (node (lf 12550758539) (lf 837753097467363352) (lf 12550758539) (lf 12550758539)) (node (lf 679957) (lf 1135009369000771642) (lf 679957) (lf 679957)) (node (lf 8389500989) (lf 1044950569250971730) (lf 8389500989) (lf 8389500989))) (node (node (lf 10403094675) (lf 4496818228) (lf 10403094675) (lf 10403094675)) (node (lf 100617327796375) (lf 1134992876326207516) (lf 100617327796375) (lf 100617327796375)) (node (lf 1843297) (lf 8265105227498765598796) (lf 1843297) (lf 1843297)) (node (lf 3440913) (lf 6567707499954620760076) (lf 3440913) (lf 3440913))) (node (node (lf 12416393365) (lf 981897981551394894) (lf 12416393365) (lf 12416393365)) (node (lf 138551150198940) (lf 123151745187886) (lf 138551150198940) (lf 138551150198940)) (node (lf 13282160193960349040712) (lf 882782499154460684) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3178821) (lf 7305712375291212873748) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1089541) (lf 3383707) (lf 8560172049193664806954) (lf 1089541)) (node (lf 303139) (lf 119852807749648) (lf 303139) (lf 303139)) (node (lf 59928551710733) (lf 981896874993221684) (lf 59928551710733) (lf 59928551710733)) (node (lf 7986798679) (lf 860290895269298232) (lf 7986798679) (lf 7986798679))) (node (node (lf 13624369291) (lf 107212853215260) (lf 13624369291) (lf 13624369291)) (node (lf 12684927117) (lf 9150404799263056248856) (lf 12684927117) (lf 12684927117)) (node (lf 16711868569) (lf 138546787188800) (lf 16711868569) (lf 16711868569)) (node (lf 909407) (lf 6567707497755597504520) (lf 909407) (lf 909407))) (node (node (lf 3557007381) (lf 878304194132918326) (lf 3557007381) (lf 3557007381)) (node (lf 66524279119897) (lf 7527091322972686172188) (lf 66524279119897) (lf 66524279119897)) (node (lf 1876131) (lf 8265123242996786741326) (lf 1876131) (lf 1876131)) (node (lf 3178789) (lf 6936723446222775697420) (lf 3178789) (lf 3178789))) (node (node (lf 12550627475) (lf 138549404860528) (lf 12550627475) (lf 12550627475)) (node (lf 581699) (lf 1135009369000722478) (lf 581699) (lf 581699)) (node (lf 16040943787) (lf 860288693830090772) (lf 16040943787) (lf 16040943787)) (node (lf 3260747) (lf 7453367392674450538516) (lf 3260747) (lf 3260747)))) (node (node (node (lf 13221601413) (lf 13086605328) (lf 8707908135768241799218) (lf 13221601413)) (node (lf 1368103) (lf 1117005965339246608) (lf 1368103) (lf 1368103)) (node (lf 43435743043599) (lf 123152819290164) (lf 43435743043599) (lf 43435743043599)) (node (lf 1693423836756623416) (lf 909832140706365500) (lf 1693423836756623416) (lf 1693423836756623416))) (node (node (lf 13758472331) (lf 13086654510) (lf 13758472331) (lf 13758472331)) (node (lf 92487031319405306755432466) (lf 1008889885857742872) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 999919527894007962) (lf 123152819290176) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 8658067569) (lf 6936741458422261956616) (lf 8658067569) (lf 8658067569))) (node (node (lf 5838921751) (lf 102265521045562) (lf 5838921751) (lf 5838921751)) (node (lf 67623924883483) (lf 918820090991411228) (lf 67623924883483) (lf 67623924883483)) (node (lf 7315693605) (lf 666607518017028104) (lf 7315693605) (lf 7315693605)) (node (lf 3359023) (lf 7305793435686459179020) (lf 3359023) (lf 3359023))) (node (node (lf 103914386186389) (lf 85764994203664) (lf 103914386186389) (lf 103914386186389)) (node (lf 125357547602052) (lf 1008918473160097838) (lf 125357547602052) (lf 125357547602052)) (node (lf 15906726093) (lf 860285396368900132) (lf 15906726093) (lf 15906726093)) (node (lf 3178845) (lf 7453250307880231714852) (lf 3178845) (lf 3178845)))) (node (node (node (lf 11208351879) (lf 10939662352) (lf 8560235107285029503032) (lf 11208351879)) (node (lf 12416508041) (lf 7526974227183351070744) (lf 12416508041) (lf 12416508041)) (node (lf 1835214) (lf 1135007169977516086) (lf 1835214) (lf 1835214)) (node (lf 8389615723) (lf 1062957277017636932) (lf 8389615723) (lf 8389615723))) (node (node (lf 113259295359110) (lf 119857706909742) (lf 113259295359110) (lf 113259295359110)) (node (lf 31339638464533) (lf 8265123213309972791320) (lf 31339638464533) (lf 31339638464533)) (node (lf 8389402701) (lf 1117005965339246664) (lf 8389402701) (lf 8389402701)) (node (lf 3219847) (lf 8707691939896383438856) (lf 3219847) (lf 3219847))) (node (node (lf 31337759285257) (lf 117660831105096) (lf 31337759285257) (lf 31337759285257)) (node (lf 35738222026781) (lf 8265123215508996046876) (lf 35738222026781) (lf 35738222026781)) (node (lf 16040927463) (lf 909832137216704520) (lf 16040927463) (lf 16040927463)) (node (lf 3277113) (lf 7305649324896429572116) (lf 3277113) (lf 3277113))) (node (node (lf 221199) (lf 112155286683664) (lf 221199) (lf 221199)) (node (lf 57729259987013) (lf 918834384642424884) (lf 57729259987013) (lf 57729259987013)) (node (lf 1657386792662171752) (lf 860285396503117862) (lf 1657386792662171752) (lf 1657386792662171752)) (node (lf 3178857) (lf 8707709969688055742500) (lf 3178857) (lf 3178857))))) (node (node (node (node (lf 1335429) (lf 3424633) (lf 8707709970787567370278) (lf 1335429)) (node (lf 6509830173) (lf 100060390408208) (lf 6509830173) (lf 6509830173)) (node (lf 129207314800843) (lf 123151745286196) (lf 129207314800843) (lf 129207314800843)) (node (lf 138555110080740) (lf 1062954526829281322) (lf 138555110080740) (lf 138555110080740))) (node (node (lf 2885787659) (lf 1008913529116033048) (lf 8707809066472044118084) (lf 2885787659)) (node (lf 1548459) (lf 927825091356950552) (lf 1548459) (lf 1548459)) (node (lf 12617996332616565440534) (lf 9150503897146556252218) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 17249050861) (lf 1062977062656868447) (lf 17249050861) (lf 17249050861))) (node (node (lf 14161207443) (lf 113260637044788) (lf 14161207443) (lf 14161207443)) (node (lf 9076653869361651925142) (lf 85766739230748) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 843877) (lf 8265123241897275113548) (lf 843877) (lf 843877)) (node (lf 3277077) (lf 7453151215494289850380) (lf 3277077) (lf 3277077))) (node (node (lf 6789122479188201341064) (lf 1008923975214694486) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 516151) (lf 100059853537326) (lf 516151) (lf 516151)) (node (lf 136355080093924) (lf 909804096918732812) (lf 136355080093924) (lf 136355080093924)) (node (lf 3293509) (lf 7305739396888977145876) (lf 3293509) (lf 3293509)))) (node (node (node (lf 4630585349) (lf 10939293712) (lf 6936804531906789441586) (lf 4630585349)) (node (lf 1351843) (lf 138546787123216) (lf 1351843) (lf 1351843)) (node (lf 7315496973) (lf 1135019264605519924) (lf 7315496973) (lf 7315496973)) (node (lf 16712130791) (lf 891817741928415288) (lf 16712130791) (lf 16712130791))) (node (node (lf 15944059559947) (lf 918820090991108124) (lf 15944059559947) (lf 15944059559947)) (node (lf 11142112669538808283150) (lf 9297996766251510611992) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 136354475983000) (lf 1117004865827602496) (lf 136354475983000) (lf 136354475983000)) (node (lf 2105583) (lf 7305577260705321746440) (lf 2105583) (lf 2105583))) (node (node (lf 702645114753925252) (lf 963877534855512118) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 11511308769138242387992) (lf 7527109337371195686940) (lf 11511308769138242387992) (lf 11511308769138242387992)) (node (lf 1892515) (lf 9298167939321234718810) (lf 1892515) (lf 1892515)) (node (lf 3309861) (lf 6789203536828359393292) (lf 3309861) (lf 3309861))) (node (node (lf 14698373275) (lf 819738698689216528) (lf 14698373275) (lf 14698373275)) (node (lf 1630403) (lf 117653516058670) (lf 1630403) (lf 1630403)) (node (lf 9224444023324234301610) (lf 882786897200971796) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3408207) (lf 7748524305053594992660) (lf 3408207) (lf 3408207)))) (node (node (node (lf 7231862348606289805445) (lf 100066497314832) (lf 8560136028093227171896) (lf 7231862348606289805445)) (node (lf 10847144907794593103878) (lf 1135024762163740688) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 12322920488879339913230) (lf 138546787516468) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16712130793) (lf 1044938474622804028) (lf 16712130793) (lf 16712130793))) (node (node (lf 13758603405) (lf 107214866432046) (lf 13758603405) (lf 13758603405)) (node (lf 1089973376620322978) (lf 7600977376260437671960) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 794715) (lf 138546787516480) (lf 794715) (lf 794715)) (node (lf 8658034785) (lf 6789203534629336137736) (lf 8658034785) (lf 8658034785))) (node (node (lf 14429659287) (lf 112163272884288) (lf 14429659287) (lf 14429659287)) (node (lf 103916399648923) (lf 1008892084880998428) (lf 103916399648923) (lf 103916399648923)) (node (lf 15638241477) (lf 747672311309844488) (lf 15638241477) (lf 15638241477)) (node (lf 3522863) (lf 8560181039900245147660) (lf 3522863) (lf 3522863))) (node (node (lf 103914386137229) (lf 85766739034128) (lf 103914386137229) (lf 103914386137229)) (node (lf 98531217821735768226848834) (lf 1117005965339246638) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1135037413930598604) (lf 882795693293994020) (lf 1135037413930598604) (lf 1135037413930598604)) (node (lf 3318163) (lf 8560090981101837107236) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13356032135) (lf 89620398587928) (lf 7453367414664683094076) (lf 13356032135)) (node (lf 1908901) (lf 9297861658262689251352) (lf 1908901) (lf 1908901)) (node (lf 7718232147) (lf 1135007169977581622) (lf 7718232147) (lf 7718232147)) (node (lf 8255135803) (lf 945864779774967878) (lf 8255135803) (lf 8255135803))) (node (node (lf 1224996691971784716) (lf 123158389325870) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 11363464596172608667668) (lf 1116976278525575192) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 630813) (lf 1135024762163740744) (lf 630813) (lf 630813)) (node (lf 3318163) (lf 7748479262460251439112) (lf 3318163) (lf 3318163))) (node (node (lf 10330428896601853558792) (lf 123158389325896) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 68723570860061) (lf 9150593952646429409308) (lf 68723570860061) (lf 68723570860061)) (node (lf 16040911015) (lf 1044909887320743944) (lf 16040911015) (lf 16040911015)) (node (lf 3522875) (lf 8707601874500905631764) (lf 3522875) (lf 3522875))) (node (node (lf 86441664369572614215221262) (lf 123151745138704) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1477237857281687620) (lf 1116992771199516724) (lf 1477237857281687620) (lf 1477237857281687620)) (node (lf 1990771) (lf 882796792805621798) (lf 1990771) (lf 1990771)) (node (lf 3178861) (lf 8560172045895129923620) (lf 3178861) (lf 3178861)))))) (node (node (node (node (node (lf 155653) (lf 3342701) (lf 8560235096289913225252) (lf 155653)) (node (lf 1269911) (lf 4295393296) (lf 1269911) (lf 1269911)) (node (lf 50033081278475) (lf 927843783054671924) (lf 50033081278475) (lf 50033081278475)) (node (lf 2056435) (lf 1044940128051331110) (lf 2056435) (lf 2056435))) (node (node (lf 13745036271621) (lf 83567178965016) (lf 8560199080687033729084) (lf 13745036271621)) (node (lf 1044936279761125512) (lf 918817891967942680) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 133605361344659) (lf 9150593966940080570422) (lf 133605361344659) (lf 133605361344659)) (node (lf 16846315739) (lf 945866985240674378) (lf 16846315739) (lf 16846315739))) (node (node (lf 3422724115) (lf 100066497314868) (lf 3422724115) (lf 3422724115)) (node (lf 65424767508519) (lf 85766202310684) (lf 65424767508519) (lf 65424767508519)) (node (lf 778331) (lf 1117015860944044104) (lf 778331) (lf 778331)) (node (lf 3293449) (lf 8707745983091911983112) (lf 3293449) (lf 3293449))) (node (node (lf 10268893333) (lf 138546787188803) (lf 10268893333) (lf 10268893333)) (node (lf 11658900736126696767516) (lf 100059182432302) (lf 11658900736126696767516) (lf 11658900736126696767516)) (node (lf 1908841) (lf 860277698176778252) (lf 1908841) (lf 1908841)) (node (lf 3375425) (lf 8707610881700160389140) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1597575) (lf 3187075) (lf 7231952432688632627242) (lf 1597575)) (node (lf 6509830161) (lf 981886979388424208) (lf 6509830161) (lf 6509830161)) (node (lf 8634058124478159274122) (lf 113254932742196) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 2023543) (lf 882810542271004722) (lf 2023543) (lf 2023543))) (node (node (lf 9597722763) (lf 89620667023388) (lf 8707908153360427843666) (lf 9597722763)) (node (lf 15906201741) (lf 1134990677303001112) (lf 15906201741) (lf 15906201741)) (node (lf 14430134423) (lf 112155286896704) (lf 14430134423) (lf 14430134423)) (node (lf 1056879) (lf 6936606350433440595976) (lf 1056879) (lf 1056879))) (node (node (lf 1220629) (lf 123158389325876) (lf 1220629) (lf 1220629)) (node (lf 31339772813337) (lf 1008892084880834588) (lf 31339772813337) (lf 31339772813337)) (node (lf 942187) (lf 1135019264605814860) (lf 942187) (lf 942187)) (node (lf 3244315) (lf 6936714439023520940044) (lf 3244315) (lf 3244315))) (node (node (lf 3959644179) (lf 119857707090010) (lf 3959644179) (lf 3959644179)) (node (lf 11806208975238779568160) (lf 102259413696558) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 8255266859) (lf 1062954524816015372) (lf 8255266859) (lf 8255266859)) (node (lf 3293511) (lf 7231970434992514236436) (lf 3293511) (lf 3293511)))) (node (node (node (lf 4630683653) (lf 112161125400643) (lf 7748479285549995622450) (lf 4630683653)) (node (lf 1315079680977813508) (lf 136347495497744) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 130305886871693) (lf 1135020364117164084) (lf 130305886871693) (lf 130305886871693)) (node (lf 16577781975) (lf 1044940129259290680) (lf 16577781975) (lf 16577781975))) (node (node (lf 81000833945388945089052676) (lf 1008895937198424092) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 63225878454323) (lf 1008889885857677336) (lf 63225878454323) (lf 63225878454323)) (node (lf 8255135819) (lf 1117005965339246656) (lf 8255135819) (lf 8255135819)) (node (lf 2023663) (lf 6936714436824497684488) (lf 2023663) (lf 2023663))) (node (node (lf 85772108734596) (lf 102265520652346) (lf 85772108734596) (lf 85772108734596)) (node (lf 136351858475160) (lf 85766739329052) (lf 136351858475160) (lf 136351858475160)) (node (lf 1990819) (lf 105014367084580) (lf 1990819) (lf 1990819)) (node (lf 3309863) (lf 7453313345080875483148) (lf 3309863) (lf 3309863))) (node (node (lf 33537319477269) (lf 927825091356721168) (lf 33537319477269) (lf 33537319477269)) (node (lf 6778593349) (lf 112155286896686) (lf 6778593349) (lf 6778593349)) (node (lf 62129722662989) (lf 1044940126843371540) (lf 62129722662989) (lf 62129722662989)) (node (lf 3195219) (lf 8707908119275567382548) (lf 3195219) (lf 3195219)))) (node (node (node (lf 2617368583) (lf 112161125400592) (lf 8560172056890246201400) (lf 2617368583)) (node (lf 1035927981061849222) (lf 1135030259721961488) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 13893165199) (lf 100060390490166) (lf 13893165199) (lf 13893165199)) (node (lf 2105593) (lf 891820484734795844) (lf 2105593) (lf 2105593))) (node (node (lf 3154255887) (lf 13086818350) (lf 3154255887) (lf 3154255887)) (node (lf 31339638579237) (lf 9150503878454858579992) (lf 31339638579237) (lf 31339638579237)) (node (lf 1024091) (lf 112157702848584) (lf 1024091) (lf 1024091)) (node (lf 17249050873) (lf 8707664918298619166728) (lf 17249050873) (lf 17249050873))) (node (node (lf 14429905047) (lf 123156241842240) (lf 14429905047) (lf 14429905047)) (node (lf 7010609527555859234970) (lf 8043699236229295472668) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1876133) (lf 860288693024784392) (lf 1876133) (lf 1876133)) (node (lf 3424565) (lf 8707908114877520871436) (lf 3424565) (lf 3424565))) (node (node (lf 846763051944411276) (lf 1116978477548142608) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 127008023109831) (lf 1117015860944044078) (lf 127008023109831) (lf 127008023109831)) (node (lf 7449731119) (lf 909817291058266148) (lf 7449731119) (lf 7449731119)) (node (lf 3514795) (lf 8560118002699601379364) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 155655) (lf 3441009) (lf 6936777503711955402790) (lf 155655)) (node (lf 1237135) (lf 117653515960336) (lf 1237135) (lf 1237135)) (node (lf 99740291233316286277107722) (lf 1116994970222805044) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16577880243) (lf 860288695306485802) (lf 16577880243) (lf 16577880243))) (node (node (lf 9740205138888510980100) (lf 918823944382414872) (lf 7453376426261984362564) (lf 9740205138888510980100)) (node (lf 10994520702000933650442) (lf 1116976278525034520) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 1089990970752647314) (lf 1008908577555349562) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16846119099) (lf 1062960575552520266) (lf 16846119099) (lf 16846119099))) (node (node (lf 5570256915) (lf 102259078152244) (lf 5570256915) (lf 5570256915)) (node (lf 65424633159703) (lf 1008892084880785436) (lf 65424633159703) (lf 65424633159703)) (node (lf 1827035) (lf 1135043453861691464) (lf 1827035) (lf 1827035)) (node (lf 3293453) (lf 8707908112678497615880) (lf 3293453) (lf 3293453))) (node (node (lf 101715631349909) (lf 112161125695564) (lf 101715631349909) (lf 101715631349909)) (node (lf 16980091067) (lf 112155286732846) (lf 16980091067) (lf 16980091067)) (node (lf 62129454227529) (lf 860288693293219852) (lf 62129454227529) (lf 62129454227529)) (node (lf 3506497) (lf 8707628896098669903892) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1335443) (lf 3473789) (lf 8707709972986590625834) (lf 1335443)) (node (lf 15100813465) (lf 112155286831120) (lf 15100813465) (lf 15100813465)) (node (lf 42336231399437) (lf 136347495497780) (lf 42336231399437) (lf 42336231399437)) (node (lf 8121147447) (lf 945860937054306354) (lf 8121147447) (lf 8121147447))) (node (node (lf 11476787339) (lf 878301993364799516) (lf 11476787339) (lf 11476787339)) (node (lf 1548429) (lf 7600878297068635340824) (lf 1548429) (lf 1548429)) (node (lf 9076798001593970114710) (lf 123151745351744) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1007711) (lf 8559919828922833928200) (lf 1007711) (lf 1007711))) (node (node (lf 1946361877) (lf 136350381572148) (lf 1946361877) (lf 1946361877)) (node (lf 66524279136281) (lf 6863008536317934354460) (lf 66524279136281) (lf 66524279136281)) (node (lf 1925349) (lf 963883577471844430) (lf 1925349) (lf 1925349)) (node (lf 3473695) (lf 8560027917512914272268) (lf 3473695) (lf 3473695))) (node (node (lf 10537361547) (lf 123158389456992) (lf 10537361547) (lf 10537361547)) (node (lf 11806492703664705568800) (lf 1008908577555300398) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 15906726091) (lf 860278798225293332) (lf 15906726091) (lf 15906726091)) (node (lf 3162443) (lf 8560136008302017871892) (lf 3162443) (lf 3162443)))) (node (node (node (lf 13221568645) (lf 89620666875920) (lf 7748515314347014651954) (lf 13221568645)) (node (lf 10773348927598900822020) (lf 112157702848528) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 130305886822541) (lf 1008926169741606964) (lf 130305886822541) (lf 130305886822541)) (node (lf 2039929) (lf 882808887433527356) (lf 2039929) (lf 2039929))) (node (node (lf 9887797112474236461060) (lf 1116978477548462108) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 92484965266054652776169490) (lf 918817891968155672) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 120410684874907) (lf 1008926169741606976) (lf 120410684874907) (lf 120410684874907)) (node (lf 9445859000902036996286) (lf 8560027915313891016712) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 3691175955) (lf 981886984287633466) (lf 3691175955) (lf 3691175955)) (node (lf 33539064422427) (lf 85769423683612) (lf 33539064422427) (lf 33539064422427)) (node (lf 7047258181) (lf 860264503768612872) (lf 7047258181) (lf 7047258181)) (node (lf 3244331) (lf 7748479264659274694668) (lf 3244331) (lf 3244331))) (node (node (lf 4093878285) (lf 83570400100368) (lf 4093878285) (lf 4093878285)) (node (lf 125907840311429) (lf 7516782638) (lf 125907840311429) (lf 125907840311429)) (node (lf 13429788191944845590604) (lf 860278799299035172) (lf 13429788191944845590604) (lf 13429788191944845590604)) (node (lf 3473751) (lf 6789167521225479897124) (lf 3473751) (lf 3473751)))) (node (node (node (lf 10134560903) (lf 119859854393360) (lf 8707755016679445807160) (lf 10134560903)) (node (lf 1515687) (lf 6715317487938654404632) (lf 1515687) (lf 1515687)) (node (lf 15034073292) (lf 1008906378532094006) (lf 15034073292) (lf 15034073292)) (node (lf 17249018041) (lf 945863680263340100) (lf 17249018041) (lf 17249018041))) (node (node (lf 5301985295) (lf 113254932701230) (lf 5301985295) (lf 5301985295)) (node (lf 29140480991253) (lf 8265069170114444247064) (lf 29140480991253) (lf 29140480991253)) (node (lf 794701) (lf 981897974504865864) (lf 794701) (lf 794701)) (node (lf 3162371) (lf 7453313342881852227592) (lf 3162371) (lf 3162371))) (node (node (lf 31337759301653) (lf 136347495456832) (lf 31337759301653) (lf 31337759301653)) (node (lf 9224227823600260169882) (lf 9298077833243826683932) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7047274535) (lf 882780300131205128) (lf 7047274535) (lf 7047274535)) (node (lf 3522871) (lf 6789140490831622602772) (lf 3522871) (lf 3522871))) (node (node (lf 270351) (lf 102258474074128) (lf 270351) (lf 270351)) (node (lf 963883583311200390) (lf 837769590141796404) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 62129856946281) (lf 1044925280483532836) (lf 62129856946281) (lf 62129856946281)) (node (lf 3228003) (lf 7453331372673524531236) (lf 3228003) (lf 3228003))))) (node (node (node (node (lf 1106053) (lf 3539313) (lf 7231970444888118886438) (lf 1106053)) (node (lf 2214830105) (lf 136347495333904) (lf 2214830105) (lf 2214830105)) (node (lf 113813212455051) (lf 113254932676660) (lf 113813212455051) (lf 113813212455051)) (node (lf 16980582643) (lf 909820589593149482) (lf 16980582643) (lf 16980582643))) (node (node (lf 83572078723204) (lf 963877532842246168) (lf 8560199085085080240196) (lf 83572078723204)) (node (lf 15772115115) (lf 83567179104280) (lf 15772115115) (lf 15772115115)) (node (lf 5570600981) (lf 918836583665827898) (lf 5570600981) (lf 5570600981)) (node (lf 14020102025499227553852) (lf 1062964973599031378) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 12013707411) (lf 4832264227) (lf 12013707411) (lf 12013707411)) (node (lf 135801968418983) (lf 819740897712701468) (lf 135801968418983) (lf 135801968418983)) (node (lf 1585337444088922144) (lf 963882477960216652) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 3457297) (lf 6789068428839538032652) (lf 3457297) (lf 3457297))) (node (node (lf 10805780617) (lf 113260637323342) (lf 10805780617) (lf 10805780617)) (node (lf 1564735) (lf 7516618798) (lf 1564735) (lf 1564735)) (node (lf 13282196222757368004680) (lf 891817738975625228) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3195205) (lf 8560090972305744085012) (lf 3195205) (lf 3195205)))) (node (node (node (lf 872488965) (lf 3473791) (lf 8560181056392919564330) (lf 872488965)) (node (lf 319523) (lf 123151745286160) (lf 319523) (lf 319523)) (node (lf 7315497029) (lf 1008918473160097844) (lf 7315497029) (lf 7315497029)) (node (lf 7986798647) (lf 846777891391242296) (lf 7986798647) (lf 7986798647))) (node (node (lf 13624500363) (lf 89620667236380) (lf 13624500363) (lf 13624500363)) (node (lf 1062952877562298508) (lf 9297978751853001097240) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 16711950489) (lf 963882476215304256) (lf 16711950489) (lf 16711950489)) (node (lf 115457138689183988937637950) (lf 6789068426640514777096) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 83417800140907063963435012) (lf 100066497396790) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 66524816023577) (lf 9297978754052024352796) (lf 66524816023577) (lf 66524816023577)) (node (lf 1925351) (lf 8265123247394833252438) (lf 1925351) (lf 1925351)) (node (lf 3195173) (lf 7231871351402665394188) (lf 3195173) (lf 3195173))) (node (node (lf 14698111123) (lf 702645106632753168) (lf 14698111123) (lf 14698111123)) (node (lf 614467) (lf 4832362542) (lf 614467) (lf 614467)) (node (lf 16846250187) (lf 860290892853379092) (lf 16846250187) (lf 16846250187)) (node (lf 3293515) (lf 7748515297854340235284) (lf 3293515) (lf 3293515)))) (node (node (node (lf 11074183301) (lf 10939170832) (lf 7231970454783723536440) (lf 11074183301)) (node (lf 30239724199943) (lf 981902372551442448) (lf 30239724199943) (lf 30239724199943)) (node (lf 12322920488879339946054) (lf 1117015860944044084) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 1693419988264484920) (lf 909830485197799484) (lf 1693419988264484920) (lf 1693419988264484920))) (node (node (lf 10537246853) (lf 100066497314862) (lf 10537246853) (lf 10537246853)) (node (lf 102816619585683) (lf 83570400493592) (lf 102816619585683) (lf 102816619585683)) (node (lf 1126021967331868826) (lf 1117015860944044096) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 8658067553) (lf 7231889363602151653384) (lf 8658067553) (lf 8658067553))) (node (node (lf 10268893331) (lf 1116994973108994106) (lf 10268893331) (lf 10268893331)) (node (lf 94905178124558541550665754) (lf 927827290380369948) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 6778560549) (lf 860277697908342792) (lf 6778560549) (lf 6778560549)) (node (lf 3408175) (lf 7453367388276404027404) (lf 3408175) (lf 3408175))) (node (node (lf 103914386186381) (lf 85765396856848) (lf 103914386186381) (lf 103914386186381)) (node (lf 1026932878448541828) (lf 112157702848558) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16980484325) (lf 860288694903832612) (lf 16980484325) (lf 16980484325)) (node (lf 3277149) (lf 6789203550022498926628) (lf 3277149) (lf 3277149)))) (node (node (node (lf 13355835527) (lf 13087146000) (lf 8707809059874974351416) (lf 13355835527)) (node (lf 15637733513) (lf 8264843990133075312664) (lf 15637733513) (lf 15637733513)) (node (lf 1835212) (lf 963870381587365942) (lf 1835212) (lf 1835212)) (node (lf 8389615675) (lf 1062957271447494724) (lf 8389615675) (lf 8389615675))) (node (node (lf 9346855575561) (lf 123151745138723) (lf 9346855575561) (lf 9346855575561)) (node (lf 33538661720085) (lf 1008889886931681304) (lf 33538661720085) (lf 33538661720085)) (node (lf 6510190621) (lf 981902372551442504) (lf 6510190621) (lf 6510190621)) (node (lf 3227907) (lf 7231970428395444469768) (lf 3227907) (lf 3227907))) (node (node (lf 31338296188937) (lf 119857706909768) (lf 31338296188937) (lf 31338296188937)) (node (lf 68723839311931) (lf 981870488190664732) (lf 68723839311931) (lf 68723839311931)) (node (lf 16577798375) (lf 909801897895477256) (lf 16577798375) (lf 16577798375)) (node (lf 3309881) (lf 7453223277486374420500) (lf 3309881) (lf 3309881))) (node (node (lf 188431) (lf 113254932529168) (lf 188431) (lf 188431)) (node (lf 40136939708425) (lf 963870381587218484) (lf 40136939708425) (lf 40136939708425)) (node (lf 1657395039200723052) (lf 860288695038050342) (lf 1657395039200723052) (lf 1657395039200723052)) (node (lf 3211625) (lf 7305793448880598712356) (lf 3211625) (lf 3211625))))) (node (node (node (node (lf 1597573) (lf 3449251) (lf 8707773021182350671910) (lf 1597573)) (node (lf 2214797329) (lf 981884780365135888) (lf 2214797329) (lf 2214797329)) (node (lf 8634058124478226456770) (lf 7516717108) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 16913465586) (lf 860288695843356722) (lf 16913465586) (lf 16913465586))) (node (node (lf 5033271307) (lf 89620399128600) (lf 8707908145663846449220) (lf 5033271307)) (node (lf 1400973) (lf 963853888912785432) (lf 1400973) (lf 1400973)) (node (lf 12618104422856248672278) (lf 9298077849736501100602) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 17249050813) (lf 5460866824533992112136) (lf 17249050813) (lf 17249050813))) (node (node (lf 12013756563) (lf 113262784528436) (lf 12013756563) (lf 12013756563)) (node (lf 9076653869361651826838) (lf 918820090991247388) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 876645) (lf 9150566957436944203852) (lf 876645) (lf 876645)) (node (lf 3293461) (lf 8559955859918876213260) (lf 3293461) (lf 3293461))) (node (node (lf 1269787) (lf 1008923977362178134) (lf 1269787) (lf 1269787)) (node (lf 516143) (lf 100060390408238) (lf 516143) (lf 516143)) (node (lf 1925227) (lf 945860934504169484) (lf 1925227) (lf 1925227)) (node (lf 3342661) (lf 7453313349478921994260) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1409392645) (lf 107212584542232) (lf 7231952437086679138354) (lf 1409392645)) (node (lf 1368227) (lf 112155286896656) (lf 1368227) (lf 1368227)) (node (lf 13758980293) (lf 963883575726948404) (lf 13758980293) (lf 13758980293)) (node (lf 16712130775) (lf 891813887665029176) (lf 16712130775) (lf 16712130775))) (node (node (lf 15944059559941) (lf 918823944650850332) (lf 15944059559941) (lf 15944059559941)) (node (lf 11142328850567594852366) (lf 83567716073496) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 16644751512) (lf 1135019264605519936) (lf 16644751512) (lf 16644751512)) (node (lf 2105535) (lf 7748299118475156291592) (lf 2105535) (lf 2105535))) (node (node (lf 702645114753925252) (lf 981891933365026870) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 12416639129) (lf 8264979100320919928860) (lf 12416639129) (lf 12416639129)) (node (lf 1990891) (lf 1117012562409291866) (lf 1990891) (lf 1990891)) (node (lf 3326245) (lf 6936777489418304241676) (lf 3326245) (lf 3326245))) (node (node (lf 8043618171440365453450) (lf 837753097467133968) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1663171) (lf 123151745286190) (lf 1663171) (lf 1663171)) (node (lf 1941613) (lf 891794096455729172) (lf 1941613) (lf 1941613)) (node (lf 3440975) (lf 8560181044298291658772) (lf 3440975) (lf 3440975)))) (node (node (node (lf 1105927) (lf 107214597963792) (lf 8707709980683172020280) (lf 1105927)) (node (lf 10847144912192639614982) (lf 1008926169741606928) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 13893198023) (lf 1135043453861691444) (lf 13893198023) (lf 13893198023)) (node (lf 2040055) (lf 1044940129527726140) (lf 2040055) (lf 2040055))) (node (node (lf 918820095354028164) (lf 10939269166) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 1089971177395601554) (lf 7896125281440327368728) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 6510305357) (lf 1135043453861691456) (lf 6510305357) (lf 6510305357)) (node (lf 8658034753) (lf 6936777487219280986120) (lf 8658034753) (lf 8658034753))) (node (node (lf 12282159251) (lf 113260637044800) (lf 12282159251) (lf 12282159251)) (node (lf 138001394393267) (lf 85769423749148) (lf 138001394393267) (lf 138001394393267)) (node (lf 15638241445) (lf 860280996443275272) (lf 15638241445) (lf 15638241445)) (node (lf 3162419) (lf 8707754992490189996044) (lf 3162419) (lf 3162419))) (node (node (lf 6936696433977169445004) (lf 918820090991050768) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 98530627489893313900199942) (lf 1135020364117164078) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1957999) (lf 1004410480049553444) (lf 1957999) (lf 1957999)) (node (lf 3375457) (lf 6936804524210208047140) (lf 3375457) (lf 3375457)))) (node (node (node (lf 7305658333200028598407) (lf 107212584632344) (lf 7748515319844572790844) (lf 7305658333200028598407)) (node (lf 15637717129) (lf 83566373748760) (lf 15637717129) (lf 15637717129)) (node (lf 5839151123) (lf 7896125297933001785398) (lf 5839151123) (lf 5839151123)) (node (lf 16980599027) (lf 1044943978019749958) (lf 16980599027) (lf 16980599027))) (node (node (lf 1224996691971784712) (lf 10939662382) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 1499191) (lf 1134990677303492632) (lf 1499191) (lf 1499191)) (node (lf 1024029) (lf 1008926169741606984) (lf 1024029) (lf 1024029)) (node (lf 3326211) (lf 8560136001704948105224) (lf 3326211) (lf 3326211))) (node (node (lf 10330428900450345598984) (lf 10939662408) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 35738221977629) (lf 9298167905236374257692) (lf 35738221977629) (lf 35738221977629)) (node (lf 16577781959) (lf 1062954524547579912) (lf 16577781959) (lf 16577781959)) (node (lf 3178813) (lf 6567788569145960087572) (lf 3178813) (lf 3178813))) (node (node (lf 1319067) (lf 136347495284752) (lf 1319067) (lf 1319067)) (node (lf 1477220814650114056) (lf 1135007169977434164) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 7986896947) (lf 909832139229970470) (lf 7986896947) (lf 7986896947)) (node (lf 3195245) (lf 8707745998485074772004) (lf 3195245) (lf 3195245)))))) (node (node (node (node (node (lf 286725) (lf 3285391) (lf 8707809048879858073636) (lf 286725)) (node (lf 1269903) (lf 4832264208) (lf 1269903) (lf 1269903)) (node (lf 99740291233317385855918146) (lf 963872580610506804) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 1990867) (lf 1044926379995160614) (lf 1990867) (lf 1990867))) (node (node (lf 40133315338245) (lf 89620398735384) (lf 8707773033276978577468) (lf 40133315338245)) (node (lf 1400875) (lf 927825091356901400) (lf 1400875) (lf 1400875)) (node (lf 1089990970954113218) (lf 1116992771199991862) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16846315707) (lf 945866978798223434) (lf 16846315707) (lf 16846315707))) (node (node (lf 5570207763) (lf 100060054863924) (lf 5570207763) (lf 5570207763)) (node (lf 30239992635415) (lf 85766739181596) (lf 30239992635415) (lf 30239992635415)) (node (lf 778327) (lf 1135030259721961544) (lf 778327) (lf 778327)) (node (lf 3326217) (lf 7748524298456525225992) (lf 3326217) (lf 3326217))) (node (node (lf 10268893321) (lf 138551552344136) (lf 10268893321) (lf 10268893321)) (node (lf 11658900734477227950108) (lf 102258474123310) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 66528037642343) (lf 860278797688422412) (lf 66528037642343) (lf 66528037642343)) (node (lf 3408193) (lf 6789167512429386874900) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1204363) (lf 3219847) (lf 8560118005998136262698) (lf 1204363)) (node (lf 6510092321) (lf 1116994970222805008) (lf 6510092321) (lf 6510092321)) (node (lf 1679437) (lf 117653516124212) (lf 1679437) (lf 1679437)) (node (lf 8121147507) (lf 882803389875388466) (lf 8121147507) (lf 8121147507))) (node (node (lf 10403029131) (lf 89620667072540) (lf 10403029131) (lf 10403029131)) (node (lf 1548453) (lf 819738699360550936) (lf 1548453) (lf 1548453)) (node (lf 16577650887) (lf 113254932742208) (lf 16577650887) (lf 16577650887)) (node (lf 1056863) (lf 7231754255613330292744) (lf 1056863) (lf 1056863))) (node (node (lf 29138736029715) (lf 10939662388) (lf 29138736029715) (lf 29138736029715)) (node (lf 66524279136309) (lf 85769423585308) (lf 66524279136309) (lf 66524279136309)) (node (lf 876611) (lf 9298276018015710412876) (lf 876611) (lf 876611)) (node (lf 3391773) (lf 7231862344203410636812) (lf 3391773) (lf 3391773))) (node (node (lf 6107389979) (lf 1135026963804553306) (lf 6107389979) (lf 6107389979)) (node (lf 11806492703664705601592) (lf 918836583665713198) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 7181262891) (lf 1062926485121916940) (lf 7181262891) (lf 7181262891)) (node (lf 3342663) (lf 7305757411287486660628) (lf 3342663) (lf 3342663)))) (node (node (node (lf 4630814725) (lf 123158389325859) (lf 8560136024794692288562) (lf 4630814725)) (node (lf 1315106070263537698) (lf 138546787188752) (lf 1315106070263537698) (lf 1315106070263537698)) (node (lf 15906480325) (lf 1008923970718318644) (lf 15906480325) (lf 15906480325)) (node (lf 16577781943) (lf 1044936275599810616) (lf 16577781943) (lf 16577781943))) (node (node (lf 9887797105876965343236) (lf 1008913529384468508) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 32439284424723) (lf 83570400428056) (lf 32439284424723) (lf 32439284424723)) (node (lf 6107521051) (lf 117655261069376) (lf 6107521051) (lf 6107521051)) (node (lf 2023615) (lf 7231862342004387381256) (lf 2023615) (lf 2023615))) (node (node (lf 1237015) (lf 107214866546746) (lf 1237015) (lf 1237015)) (node (lf 1531963) (lf 918820090991345692) (lf 1531963) (lf 1531963)) (node (lf 8929278100447367282850) (lf 105014501302310) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3326247) (lf 8560117989505461846028) (lf 3326247) (lf 3326247))) (node (node (lf 33537050976269) (lf 963853888912556048) (lf 33537050976269) (lf 33537050976269)) (node (lf 4899512325) (lf 113254932742190) (lf 4899512325) (lf 4899512325)) (node (lf 68727060930637) (lf 1044916484390510612) (lf 68727060930637) (lf 68727060930637)) (node (lf 3293523) (lf 6789149506826970382372) (lf 3293523) (lf 3293523)))) (node (node (node (lf 2617434119) (lf 113260637044752) (lf 8707746009480191049784) (lf 2617434119)) (node (lf 1368229) (lf 138546787516432) (lf 1368229) (lf 1368229)) (node (lf 16040714383) (lf 918834384642506806) (lf 16040714383) (lf 16040714383)) (node (lf 2040041) (lf 909834889686761540) (lf 2040041) (lf 2040041))) (node (node (lf 5301739535) (lf 112161125400622) (lf 5301739535) (lf 5301739535)) (node (lf 31339638579221) (lf 9298077831044803428376) (lf 31339638579221) (lf 31339638579221)) (node (lf 745501) (lf 1117004865827602504) (lf 745501) (lf 745501)) (node (lf 17249050849) (lf 6936804508817045258248) (lf 17249050849) (lf 17249050849))) (node (node (lf 7896026202252887867526) (lf 10939662400) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 9224227824150620029098) (lf 8265060165114212745244) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 15369543845) (lf 828737104602660872) (lf 15369543845) (lf 15369543845)) (node (lf 3359031) (lf 6125057704176870785044) (lf 3359031) (lf 3359031))) (node (node (lf 846764701413179532) (lf 1134992876326060048) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 118211393151111) (lf 1135030259721961518) (lf 118211393151111) (lf 118211393151111)) (node (lf 16040943823) (lf 945860936114782244) (lf 16040943823) (lf 16040943823)) (node (lf 3539297) (lf 8707691955289546227748) (lf 3539297) (lf 3539297))))) (node (node (node (node (lf 155659) (lf 3457393) (lf 7231925408891845099558) (lf 155659)) (node (lf 1564823) (lf 119852807651344) (lf 1564823) (lf 1564823)) (node (lf 99740291233317385788735498) (lf 1135009369000722484) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16846315731) (lf 882810541734133802) (lf 16846315731) (lf 16846315731))) (node (node (lf 9740205143286557491204) (lf 918841536568459288) (lf 7748524331441874059332) (lf 9740205143286557491204)) (node (lf 10994736874783047434250) (lf 1134990677302951960) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 8929206034056095482002) (lf 102262098100282) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 9298289549712696230074) (lf 1062960569982378058) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 5570453523) (lf 107214866432052) (lf 5570453523) (lf 5570453523)) (node (lf 93696104730989123407855638) (lf 85769423536156) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1827031) (lf 8043708269816829296716) (lf 1827031) (lf 1827031)) (node (lf 3326221) (lf 6051198665889813790732) (lf 3326221) (lf 3326221))) (node (node (lf 10805780629) (lf 1135019269370642508) (lf 10805780629) (lf 10805780629)) (node (lf 139100906021021) (lf 113254932578350) (lf 139100906021021) (lf 139100906021021)) (node (lf 66528037642313) (lf 860290892316508172) (lf 66528037642313) (lf 66528037642313)) (node (lf 3522881) (lf 6936777493816350752788) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1597587) (lf 3539325) (lf 7305793452179133595690) (lf 1597587)) (node (lf 123156108116120) (lf 113254932676624) (lf 123156108116120) (lf 123156108116120)) (node (lf 7315497035) (lf 138546787188788) (lf 7315497035) (lf 7315497035)) (node (lf 7986896983) (lf 1044940128856637490) (lf 7986896983) (lf 7986896983))) (node (node (lf 13624270987) (lf 837759151358033948) (lf 13624270987) (lf 13624270987)) (node (lf 1941693) (lf 8264961083723387158552) (lf 1941693) (lf 1941693)) (node (lf 16711950551) (lf 7516782656) (lf 16711950551) (lf 16711950551)) (node (lf 974959) (lf 8707493781512778776584) (lf 974959) (lf 974959))) (node (node (lf 1677893637) (lf 136352529055796) (lf 1677893637) (lf 1677893637)) (node (lf 35737953542169) (lf 819740898383806492) (lf 35737953542169) (lf 35737953542169)) (node (lf 1990885) (lf 9150548944137946316878) (lf 1990885) (lf 1990885)) (node (lf 3490079) (lf 8707601870102859120652) (lf 3490079) (lf 3490079))) (node (node (lf 12550643867) (lf 1117015863829921888) (lf 12550643867) (lf 12550643867)) (node (lf 1597507) (lf 102262098051118) (lf 1597507) (lf 1597507)) (node (lf 15906726059) (lf 860280997248581652) (lf 15906726059) (lf 15906726059)) (node (lf 3195211) (lf 8707709960891962720276) (lf 3195211) (lf 3195211)))) (node (node (node (lf 10000375941) (lf 107212852920336) (lf 8560172053591711318066) (lf 10000375941)) (node (lf 1351813) (lf 963883575726948368) (lf 1351813) (lf 1351813)) (node (lf 1062962225558880396) (lf 1117012562409111604) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1693423836756623464) (lf 891817742196850748) (lf 1693423836756623464) (lf 1693423836756623464))) (node (node (lf 10537246859) (lf 1135014318951071772) (lf 10537246859) (lf 10537246859)) (node (lf 92487031319406406334308386) (lf 927825091357114392) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 138003407855771) (lf 1117012562409111616) (lf 138003407855771) (lf 138003407855771)) (node (lf 2105473) (lf 7748380183268449107976) (lf 2105473) (lf 2105473))) (node (node (lf 5838659603) (lf 1008908582051905594) (lf 5838659603) (lf 5838659603)) (node (lf 32439015923739) (lf 1116978477548437532) (lf 32439015923739) (lf 32439015923739)) (node (lf 7047258149) (lf 630578720997998600) (lf 7047258149) (lf 7047258149)) (node (lf 3260715) (lf 8560136003903971360780) (lf 3260715) (lf 3260715))) (node (node (lf 85835946946058649289785356) (lf 1116976278524854288) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 125358017388738) (lf 136347495497774) (lf 125358017388738) (lf 125358017388738)) (node (lf 13429788193594314358860) (lf 747687704472633380) (lf 13429788193594314358860) (lf 13429788193594314358860)) (node (lf 3490135) (lf 6936741473815424745508) (lf 3490135) (lf 3490135)))) (node (node (node (lf 11208302727) (lf 123156241842192) (lf 7748542339243313807416) (lf 11208302727)) (node (lf 1368201) (lf 702645109048705048) (lf 1368201) (lf 1368201)) (node (lf 1687756) (lf 100063074844726) (lf 1687756) (lf 1687756)) (node (lf 2056315) (lf 1044942878508122180) (lf 2056315) (lf 2056315))) (node (node (lf 13892706443) (lf 113262784528430) (lf 13892706443) (lf 13892706443)) (node (lf 33538930286629) (lf 927825093638864920) (lf 33538930286629) (lf 33538930286629)) (node (lf 1024097) (lf 1008919572671742024) (lf 1024097) (lf 1024097)) (node (lf 3187075) (lf 7748461248061741924360) (lf 3187075) (lf 3187075))) (node (node (lf 31337759301641) (lf 138551552344128) (lf 31337759301641) (lf 31337759301641)) (node (lf 1548349) (lf 7896134290838605381660) (lf 1548349) (lf 1548349)) (node (lf 7986798631) (lf 891817738707189768) (lf 7986798631) (lf 7986798631)) (node (lf 3178809) (lf 6936714443421567451156) (lf 3178809) (lf 3178809))) (node (node (lf 778273) (lf 4295344144) (lf 778273) (lf 778273)) (node (lf 1035941177349128326) (lf 100059853537332) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 70926084186217) (lf 1062954526426628132) (lf 70926084186217) (lf 70926084186217)) (node (lf 3309923) (lf 7748479277853414228004) (lf 3309923) (lf 3309923))))) (node (node (node (node (lf 1138821) (lf 3252619) (lf 7453331373773036159014) (lf 1138821)) (node (lf 2214830097) (lf 138546787024912) (lf 2214830097) (lf 2214830097)) (node (lf 129207314784459) (lf 117653516058676) (lf 129207314784459) (lf 129207314784459)) (node (lf 16980582629) (lf 1044940128319766570) (lf 16980582629) (lf 16980582629))) (node (node (lf 1138699) (lf 981891931351760920) (lf 8707773037675025088580) (lf 1138699)) (node (lf 1053944578863022218) (lf 83567715975192) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 565269) (lf 102262098165818) (lf 565269) (lf 565269)) (node (lf 16980599021) (lf 1062964968028889170) (lf 16980599021) (lf 16980599021))) (node (node (lf 14161191059) (lf 4832387124) (lf 14161191059) (lf 14161191059)) (node (lf 7010591510958326464662) (lf 837755296490618908) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 2105569) (lf 9150548943038434689100) (lf 2105569) (lf 2105569)) (node (lf 3490065) (lf 6936642381429482881036) (lf 3490065) (lf 3490065))) (node (node (lf 12416458905) (lf 113262784806990) (lf 12416458905) (lf 12416458905)) (node (lf 532543) (lf 136347495333934) (lf 532543) (lf 532543)) (node (lf 16712016103) (lf 891789698409218060) (lf 16712016103) (lf 16712016103)) (node (lf 3227973) (lf 6936804515414115024916) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1409359877) (lf 3506559) (lf 8707773023381373927466) (lf 1409359877)) (node (lf 352291) (lf 7516717072) (lf 352291) (lf 352291)) (node (lf 5167947789) (lf 112157702848564) (lf 5167947789) (lf 5167947789)) (node (lf 7986667575) (lf 882810542673657912) (lf 7986667575) (lf 7986667575))) (node (node (lf 7453250302387237781643) (lf 85766739353628) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 25841409253391) (lf 837753097870065688) (lf 25841409253391) (lf 25841409253391)) (node (lf 16644833494) (lf 1008918473160097856) (lf 16644833494) (lf 16644833494)) (node (lf 2105595) (lf 6936642379230459625480) (lf 2105595) (lf 2105595))) (node (node (lf 86321931657363) (lf 107214598111286) (lf 86321931657363) (lf 86321931657363)) (node (lf 11511308765289750364184) (lf 837755296893321244) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 1990887) (lf 1008926170815397978) (lf 1990887) (lf 1990887)) (node (lf 3227941) (lf 7231889365801174908940) (lf 3227941) (lf 3227941))) (node (node (lf 12550627467) (lf 83565970915344) (lf 12550627467) (lf 12550627467)) (node (lf 680003) (lf 112155286831150) (lf 680003) (lf 680003)) (node (lf 16846250155) (lf 846758100181942292) (lf 16846250155) (lf 16846250155)) (node (lf 3342667) (lf 8560172037099036901396) (lf 3342667) (lf 3342667)))) (node (node (node (lf 13221666949) (lf 4496719888) (lf 7305757431078695960632) (lf 13221666949)) (node (lf 56628540203047) (lf 117655261069328) (lf 56628540203047) (lf 56628540203047)) (node (lf 12322848423038629232654) (lf 1135030259721961524) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 13872528070710259417144) (lf 945860937725395004) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 112710479093893) (lf 107214597963822) (lf 112710479093893) (lf 112710479093893)) (node (lf 133603213631667) (lf 1116976278525247512) (lf 133603213631667) (lf 133603213631667)) (node (lf 1126021967331803290) (lf 1135030259721961536) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 8658067521) (lf 7305676339897124077576) (lf 8658067521) (lf 8658067521))) (node (node (lf 10268893319) (lf 10939334720) (lf 10268893319) (lf 10268893319)) (node (lf 94905178124558541550600218) (lf 963856087936204828) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 15906709733) (lf 738665112055087112) (lf 15906709733) (lf 15906709733)) (node (lf 3457327) (lf 8560172032700990390284) (lf 3457327) (lf 3457327))) (node (node (lf 88521223348365) (lf 837755296490422288) (lf 88521223348365) (lf 88521223348365)) (node (lf 1630279) (lf 1117004865827602478) (lf 1630279) (lf 1630279)) (node (lf 15906676941) (lf 860290893927120932) (lf 15906676941) (lf 15906676941)) (node (lf 3293533) (lf 6936777502612443775012) (lf 3293533) (lf 3293533)))) (node (node (node (lf 11208417415) (lf 138549404860432) (lf 8707908139066776682552) (lf 11208417415)) (node (lf 1515685) (lf 702645112269930520) (lf 1515685) (lf 1515685)) (node (lf 1728595) (lf 100063074910262) (lf 1728595) (lf 1728595)) (node (lf 8255332411) (lf 909835989198389318) (lf 8255332411) (lf 8255332411))) (node (node (lf 18143082815497) (lf 123156241842222) (lf 18143082815497) (lf 18143082815497)) (node (lf 11363464596172608782356) (lf 9150593950447406153752) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 8389402653) (lf 1008923970718318664) (lf 8389402653) (lf 8389402653)) (node (lf 3285391) (lf 7305757404690416893960) (lf 3285391) (lf 3285391))) (node (node (lf 10330320810210796666888) (lf 119859854393416) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 33539064504349) (lf 9298140883638609985564) (lf 33539064504349) (lf 33539064504349)) (node (lf 15638257863) (lf 945830694914506760) (lf 15638257863) (lf 15638257863)) (node (lf 3359035) (lf 7748371182666264117268) (lf 3359035) (lf 3359035))) (node (node (lf 778263) (lf 117653515911184) (lf 778263) (lf 778263)) (node (lf 57729259986953) (lf 1008906378532012084) (lf 57729259986953) (lf 57729259986953)) (node (lf 1657395039200723048) (lf 860290894061338662) (lf 1657395039200723048) (lf 1657395039200723048)) (node (lf 3309929) (lf 7453367401470543560740) (lf 3309929) (lf 3309929))))) (node (node (node (node (lf 1138823) (lf 3473785) (lf 6789203553321033809962) (lf 1138823)) (node (lf 4362346521) (lf 100063074762768) (lf 4362346521) (lf 4362346521)) (node (lf 8043708269824413548682) (lf 136347495432244) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16644980964) (lf 828760194346844210) (lf 16644980964) (lf 16644980964))) (node (node (lf 2885902347) (lf 107212585173016) (lf 8707773038774536716358) (lf 2885902347)) (node (lf 1941675) (lf 1008889885857579032) (lf 1941675) (lf 1941675)) (node (lf 12618104422856248573974) (lf 9298167921729048674362) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16980484285) (lf 6051162634893771505672) (lf 16980484285) (lf 16980484285))) (node (node (lf 14161240211) (lf 117660831105076) (lf 14161240211) (lf 14161240211)) (node (lf 9076653868811560468630) (lf 927827290380206108) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 942181) (lf 9150593979034708475980) (lf 942181) (lf 942181)) (node (lf 3375385) (lf 8707529812508821061644) (lf 3375385) (lf 3375385))) (node (node (lf 1946378259) (lf 117658683834454) (lf 1946378259) (lf 1946378259)) (node (lf 1564859) (lf 1008906378532012078) (lf 1564859) (lf 1564859)) (node (lf 7449976939) (lf 945832893937762316) (lf 7449976939) (lf 7449976939)) (node (lf 3162439) (lf 7748461254658811691028) (lf 3162439) (lf 3162439)))) (node (node (node (lf 2483134469) (lf 89620667195420) (lf 7305739413381651562546) (lf 2483134469)) (node (lf 1400995) (lf 113254932742160) (lf 1400995) (lf 1400995)) (node (lf 15906480331) (lf 1008919572671742004) (lf 15906480331) (lf 15906480331)) (node (lf 16712130743) (lf 909832140437930040) (lf 16712130743) (lf 16712130743))) (node (node (lf 42332338626565) (lf 918820090991370268) (lf 42332338626565) (lf 42332338626565)) (node (lf 11142328850567594819598) (lf 918817891968090136) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 16644833432) (lf 963883575726948416) (lf 16644833432) (lf 16644833432)) (node (lf 2056439) (lf 8559955857719852957704) (lf 2056439) (lf 2056439))) (node (node (lf 85772108734610) (lf 1008913531129298998) (lf 85772108734610) (lf 85772108734610)) (node (lf 16711622839) (lf 837755300114546716) (lf 16711622839) (lf 16711622839)) (node (lf 1925315) (lf 1117015860944175200) (lf 1925315) (lf 1925315)) (node (lf 3162407) (lf 6936804511016068513804) (lf 3162407) (lf 3162407))) (node (node (lf 1286173) (lf 83567178874896) (lf 1286173) (lf 1286173)) (node (lf 1728707) (lf 7516717102) (lf 1728707) (lf 1728707)) (node (lf 68727060930667) (lf 909832138022010900) (lf 68727060930667) (lf 68727060930667)) (node (lf 3457359) (lf 8707754996888236507156) (lf 3457359) (lf 3457359)))) (node (node (node (lf 1543577607) (lf 102265520603152) (lf 7305793459875714990136) (lf 1543577607)) (node (lf 12282290311) (lf 119854284357648) (lf 12282290311) (lf 12282290311)) (node (lf 16040714443) (lf 837769590544482358) (lf 16040714443) (lf 16040714443)) (node (lf 16712130793) (lf 1044938474623066172) (lf 16712130793) (lf 16712130793))) (node (node (lf 1171471) (lf 4832215075) (lf 1171471) (lf 1171471)) (node (lf 1089973376418857106) (lf 8043699234030272217112) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 8389402715) (lf 963882476215304264) (lf 8389402715) (lf 8389402715)) (node (lf 8657969249) (lf 7231925392399170682888) (lf 8657969249) (lf 8657969249))) (node (node (lf 14429642899) (lf 117658683621440) (lf 14429642899) (lf 14429642899)) (node (lf 102816351084699) (lf 1116978477548503068) (lf 102816351084699) (lf 102816351084699)) (node (lf 1941733) (lf 765686709819359240) (lf 1941733) (lf 1941733)) (node (lf 3227955) (lf 8560199054298754662412) (lf 3227955) (lf 3227955))) (node (node (lf 720662262378037388) (lf 981870486713761808) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 98531217785703672605851654) (lf 1008923970718318638) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7584211047) (lf 891817740586237988) (lf 7584211047) (lf 7584211047)) (node (lf 3440993) (lf 7231952429390097743908) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1122313) (lf 89620398637080) (lf 8560172059089269456956) (lf 1122313)) (node (lf 1515657) (lf 837753097467314200) (lf 1515657) (lf 1515657)) (node (lf 50033618214931) (lf 8265060179407863906358) (lf 50033618214931) (lf 50033618214931)) (node (lf 16980599019) (lf 1044943972181205062) (lf 16980599019) (lf 16980599019))) (node (node (lf 1224996691971768328) (lf 13087146030) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 31339772796967) (lf 9298275989428408090648) (lf 31339772796967) (lf 31339772796967)) (node (lf 8389238813) (lf 119854284357704) (lf 8389238813) (lf 8389238813)) (node (lf 3350935) (lf 8707709954294892953608) (lf 3350935) (lf 3350935))) (node (node (lf 10330428900450345582600) (lf 7516782659) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 68723839311925) (lf 1116978477548830748) (lf 68723839311925) (lf 68723839311925)) (node (lf 16577781927) (lf 1062924286098661384) (lf 16577781927) (lf 16577781927)) (node (lf 3244349) (lf 6789149498030877360148) (lf 3244349) (lf 3244349))) (node (node (lf 1319063) (lf 138546786975760) (lf 1319063) (lf 1319063)) (node (lf 1663051) (lf 102258876825652) (lf 1663051) (lf 1663051)) (node (lf 8255332403) (lf 909818390569893926) (lf 8255332403) (lf 8255332403)) (node (lf 3244397) (lf 7748524313849688014884) (lf 3244397) (lf 3244397)))))))
set_option maxRecDepth 524288 in
private def p30441 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xefc24551658d060d9a8a8d1511ff2124c7b845158a0614521e9c04d07a5458e1d08159062d45863ef881b903a206a8afd15f0396073474e515f9d6e0724752448b8c26122a7a6c1ad019e0772245c12109153d2e7a68f17092a3d2a1b4c39f06d145760fe820503350f5602c83d4a2b7455c114820503c1456608b848c8aff143428784868af715fc2bd86cc85a308e416851578452066a8aac3bf022e122a8a9c68306d1454624b84911eed453e65d8b6b06e6326a8a6c3bf0915452e2b580630b2a023c3fb87058fb61c12869c5f70ea7434c3a9514981ca0afa8a3c56f0bfa0c24294825d0dfe1fc21b5c39f06d545161cf868306d5450e0d781e2a28315342ca513f846e026c1484f559eaa44fc2148f58a27f10bc7aa4f6188be10927aacf61086a3d52551cab3154644fc5f7833517f544fe194832d183d2a8e5598aa315220cac54a513d80aa04ea89dc39f0c0a18241b35139846e028c148479b8fb61e6a38ec7db0e391fb621a84371d5d1d3628387b90f7e20cc40887110f9a03ec0f5849e8e2b089436f85030bc60e7407283470fba1f8441988110e561d4c4188715101e44dc15f80fb01fa17d42fb82870ada018404d80350b46152c14887510e9a1f6c40b86f90fda1d0c009852904ba053431881fb0d6a0674337836aa26f178c1ce80e50579202e2fa88291056202a89ac6d707511ed606d80cf0f6a01cc01851338aa6168c11b809b049a0a3c898d1090e6544be88f86e50d9944b6051828e8ebb20943ae439b8a8e18542ed430f87360c3a895c7030f2944361cb910ca25300ec1e551278f0a449641987528e4f20ac39351238bee448686987b8a23f19fc33e8546a23b16c42f5511b8156108288cc6810d41445e2f185f6a22702ac21151118f1a1f8e3f287e2a21b089c1d6467b8cf6069c1aa510b8c26048416e41e78c06151c31d861e83cb07940fe81e6a15b14a485685cc8497153c12551058ae201a41f05101a166023487ec7350e07209c38150f580920372878c04f03b6050a875c45108dd437e3ff8736a1bb1bbc3c950cf8a5242b63fd88250fd1091e1198246849b08cc01f824c9f97168c2e44f39879617343cb87ff902e1ffa37dc79b0df63cd639d90b29bbb013c06e48218c92059418d4747814e1d1a3d6c23304991e863d688250f251d863d688250e65092602082370aaa09223a3c01f002e029404a818b0302084238dc739100e1c6a39fc7ad104a1c22335c7230fca20820a2c68109a904fe0a28019027d197e32f866b0d99173e1de873e8b97173c28e85ca8e83168421785cc8e7f16e405a84208de7044c0888210800f00cc07380e50de6001c8718007055200ec01c90de80131654886873e800f00ec01c80350066001c7938f2f088e4382003c0350e821d1c2138009000e000c223843d1ec20a6479c85a721e11d1e01991110e8300ec01a90ea8de70394043808501ce037c79a82a90e8e1bcc224910a8de7152c01d80390012000c867803b007200dc7b88dd91bba00cc87a91010e961bcc3a087a1222643f47e58ff507761ed488247478e8e0ee4154803308921d841ea47b583a2075c0678211022242b23a3c2a9007600e4004800321ea168c88087510df61ed43a38427088243723a3c03900760aa487a91010e961bcc3a08ffb222e44643a350ad847a037401881d121594466003800104b615a42cd8475096a2a0a88bc039007615647fd50ad83ae42b2860c24121811d1e1388fca8dff1bfc3a351158e8a1e963ed87a49e6b00ec01c803500663cd487c8f269e6b039479a803321ed43b62e68749a1da1d22869c83310113cde41287ac8f3f0ee41ea46ef8dde1e7a79ac03b006a3cdc880874b0de61d048698f352227001c000856d04b544461dc856707a9443e3cf910d904a1fca885c03321c30ee48705109904a1d2286fc2b11ff9433e2138441219e168420587ad0dde1fec86f91078d26173286fc03b0072437a882c0dd2207009c0a150f38b4643ca880c0070006168c14750ff82b60842818c5a30b4240c287ec009000243962b583de8feb1bcc3fa4f3584ce3cd23b0c55d007600e4019855b21c91bde37b8760a1f71bcc3d050f98772158c1e950f78ace3cb279bc2991e6d43d614e8fd0a1e71fec2e650f1851e102c86cd0d90ea1157601d8039006a00cc2ae8f2d1e4d43be2e687ad21db20943fd50eb85563d62874c8270e81439e2ad83d187720f42872cffb21c70ee422490e18ac60f521e8c44907a1437e1568fe8a1bb102c86750db822a050a86cc6fb0f69435e3a088270e953cb61dc83d28abb1574793855b1e594356412873ea1a709ec7ab475f8ebe434640b874ca19f11247fb50cd822e050a2aec55d0ace3d5a865c7e12193204438a415f82be058c01850c782c2057401850c582ae055401850c38d0206c426a4c7181ca03f21d5c3970755188e08a82dc8c3b188c297861c95672acc6388333064e2a9a638cab318e20c945644ab386620c8c1978ab2a183045430482dca17f07fc10281e2a17b10c421b9060a17706b40d88422a17342e4838843920c142e6219842d20cd42de11e80250a72099285ac201040e078a859c233049142c611e853705ae0992857c073215b01dc10850ab809e050a854d0a9215600d401c8f0ea15742a4758803f1d3942a601b803d00863a7a853c2270751) (ReplayFast.packedGroup 6 0x8ac06d81e3035a06c437385d90d4219f433f842523f948060d79144a3fb113c8e8c5630c3d31568e88c5518b228545948b97183e47f42768c38a3fb1b7c11281bf084e47f428a51ff8d721afc35051fd8bc61f743f091252192201c89b91e50f8217d42fb809b0b4600d42a580cb23f717348fcc70f100947de14b82b4a3eb19043664401880247ce2f284588c1b183436651f18bca0af28f7c59523db1fd439a51df8082032a606c5b7052d20de3708b290456285461688370756450c1ba8c0ca39b449c89b4b299652477c8e651eb8dda1ccc3d651e981ca178c63851a5870246928f3d14701f5479607280faa3bf2ca450a91df183e316410b8c2d0dc220dc8c983730702303462e85d923c71a0c37386a0a3c30a1c89b51df89e2315287fc50f21fd47763f88786a3b704e409b8030a2f31f2c24f4c2da2f20e446168c3909f231728e9c055050930b68e98c5906de307c50a86e1044630b28ecc223183d475e04480fc985b464c41bc78b100e1e343c1871708d630b441b51d3a3a60e448bc51d58d0206c48ce517ba2f617d28e9cc5d23a313bc62a517998b245e450a51cf8bc646b28bccb2922f2473627d8c38a2f30dbc5948c1f232a1e2c403878d0f061c5c37091cd18aa085c6169178a39b316459486df04360dbc60f919523971e343f18514a393014c87051ad8dc246b28e3c7210e25471639e879ca387432c28a51c1a24a1c428dfc20d033546f6863831ca37703b422d51b98d1a13628dbc63702a6127a8dac1590635461e1ff8c438bc2461a616c46b185a310c2f091b381ce116c1fb85f6a36303948d7c3ab231e03ea8d6d19522fa17d28d5c159063946a620884d2a34f15841e751a58dae0eaa8d1c1b109ad46862f08458a33f16041f8519d8822135a8cdc553233309348cbd0df0b9917e60dd868d09ad17ce2fc86a50be5465610c91938dc20eaa8c8c0fd231f1c5c3c6518d8dc60eaa8c5c3ff089d46263f18758a30f039c22c5185a19203f28c1c8070bed460634084d6a2ff17841ec845aa2fb1e3c40a517ba2961452391c7230f1945e607e80ff01ce0304621846b1871452e3f18812a29320e407e51478f721c4289ac5e5057d44b686580fca25300648a651018f361cb2872c14b02f1429e035806d04213d8637c872c9e7307ec3f54c7181f617d441cc719102920de621883581ce03f2419c1210c260b7a418c0150042050a38ac39f0e291ed602787b490570ef47b0439b8abe0e6a414c3b11e71209e11a9146904b0fdc8a5481d8072440240bc39d229120461cb9134901f0ec489447e58b4e44b23edc3b321c9092e119824a859b08e41664245846609121d6c39707590af61ce82bc852308dc148428f846e0a3a207c3b5081d1f061118c7087b70ecc1ed43e187660f8212ec23504b9096e11a825a84b308d412c42bf873a0afa15dc39d0575102e1da840a851b08dc14642d384720b4a167c239059d1e461cb90a687530e5c1d443a7872e0e9a1d2c39707490f2e1d883ca87bb0ecc1ee43df87660f7a1f1c3b307c5120e1db848288b3142422c47258f221c923c7c7910f1d1dee3c8877a8edb1e443b6475b8f221d6a38cc7910e3107ee3f281fa8e531f9439447838fca1f0238bc7e50e2d1c8e3f2872280271e0c009473d8f061cf2387c7830e1d1c1e3c187068ec71e0c3b146f98fb61be23ebc7db0fad1c363ed870c8f8f1f6c3e348079022203a3dfc8110f7d1d5e40887568ecb20743b247cb903a1f2a3f8c82b10511de641587788fd320cc3f446fd90661bf23e4c8330f911ee641987b88eef20cc3bb476790661d9a3eac8070fa91e0640387808ee7201c3b941a9902e06a23d8c8170f611dfe40b877e8e17205c3854771904e1dc2398c8250e611bb641286ec8d6b20d435a47ef90721ad23f5c8370d691fa641886b48a531fac29447318fd214a2397c7f10a511cb63f7852883f71cbc0fd472b8e5a07ea392c73103f51bf639581fa83531c940d440138dfa004a37cc6f900251bd637a80128de31bc400946ed8dda004a8bbc45d08490d561cc835486af0e641ab449d8a0e127224dc5070935127e283849e88af142422b44558a12115222dc50908b510261da8408881b0ed42064407876a101a8b4c50d22d145961cf916487a70ee41e941458a1a05121eac3b907a9454e1cf9152a2b30efc8ac510d8dc6443289cc5a72271444e1de9112849b154c126467b873219ea88dc3bd223544161d9910487a3014c1e844698a2211a2268c50d09a10f3e1dc83ce884b0ef4212441f877a107a20ec3bd0839188e120862286330e8418c431d87420c7218fc3a1063d121e1df848686db0e7c1b64367873e0d9a1b2c39f06c9099611e826485b3090416c42dd84820b72247c3bf091d12261df848887e30eec1f844ad8a1e12b218bc3a1062d0c6e1d0831a85c3090417042db84820b6a16fc24105bd0a5e11f829687df0eec1f743eb87760faa1f6c3bb07d910861de842088470ef4211448d877e123226cc50d09b1135628684d489a7143426944d78a1a135a85dc3bd2175459e1a091668aff0efc2bf510b8482442a410c3a11041439e02990e6a2eb015c87051738fbe1c8640e8720a2e3074c108516f8a6e186a3b5c76b0f9f1f943e74769903a1da28b6c1af03b945ae15481dca2d306e40a25167874218fc0ac831a8917)) (q (ReplayFast.packedGroup 6 0x168c85987330e761cd437787310e0a4b163fa87db07c218042ff85fd011e164c2ca85e124ba1b643e787eaa587158c1e7520ba4161652960c5a30e614afe138816ca57b169c20552bb807200dc6d452b98a6a10828f7c54f23de092a87ed0fd21654ade28480ed03f54ad687d86f08f8f1f1c39d52b38df21cea958c3a1255f160403d8264a55b16b488952ab8aa61eb486f8740a4ab027492a80caa54711248ba52a1812a4a5e00f80dca50b181c496521d813a45ae39d90ed8e1a032a704c56b07b537f62508df980e20fc26fbc0a30b4e10326fac09d019537ce00c802701b937c603880949b9b181c30c4dad8ab60f3a6c3c39f07423566090861305c132762d685da8ebf01343cf400580060014148875f05a50a8640485f682db0a840b68dcd04f2356401a92aa85430a846d692a11bee32740b68dcd041e0e7c101820904f209dc6ac819b1bea05cc54a8a9306e645ac5354c9d873e0e8417592871be5303e1b98c0e85430e841cf921d1be605b46e69285254638249568df9037e4a5c64e8df10542361c0658097013a37f264ecdf7037e3824361839f0d7a0d247028d8701b61a843498c9c9c0b026c0654df982da373402a856507420e7c90e8df3027e43b41a18df5032235643338e051e5a0a9c14c8df91bee37c41fc834905c63002876c16d1b9a01540a1802725463824956856507420e7c90e8df30c3a187c29e82971be238242d1869102da37341548d8704f60a9c7028df70a9643b495352ad82da373421391751bf210e495552a382da0aac6e6528582da373494292a10e1244240b68dcd25464aae1548d86a54737dc1d0839f243a37cc95392a31be14aa63488620a54f0d24952c5a3227d4a8e0b682991b994a860b682a71b994a7e3858736a52f0e7c0df81db1b0e4a5c0658097013602746f88dfd9bfa16e414b5297884e10dc8ba8df882db4a246f9816d05da36b41728df51c030e840c9928082db05b4140816d1c0237e41d08669068a064c94b529d96322c5c1ba8b2aa537163c18252998c9a0d12700c16d07423804940c66906893806702816d02d20d0c0b88d590072092c39d871d0ac6187c796860700ae014c7008dad1b0e041c0e48134a47b0fdc2b5806307c105b6121816d247a37e4940817105094a062ad820f04064a0291ed23d252f125c6d6528b87e615ac8a0523d82da090c91e92838cce351e2ac861f152314dc2cd492d894245522c8c57707e105b66fa83a11546199c0b64301822e05020b6cdf525164a246f982431c0a0a142a7824b0e661cec39a875d0e3a1fd4948816d1b5905c62b183d282db4a0c03f83a1154619346a3839f072a05b454a8a91152629f44dc81350602039411180fd034224b20b6c39f072a0e840b68171252e0ca45f68b8505a2280429186770bfa039407e85910e22178c37087e8a52f0e7c1ca8b8917fe281407280fd0e22449437e834f05754a561d0929397e22a5c1948c10a523012c947c141251b008404a528b8066011c87c8df8a5130e7c1d092878c120b6a942c2ab1c114a0e1cf83a10202041416c8df2a5033cb493f8057033549fe2ad83d2a4fb181c8ac527b8bc617d293cc37f102149de1cc86750fd149d61008207244149ce9398c1106ea3002939c37906fe3222938c6e1235f088c8d7526f8f1e1fba306c6110c1949b60218244a4d718ac32751f381da47ca913c22501ce489c28a526983761a3426a518fa31e0eb2933c1a10cea0d52932c38d2289498e37385d9071a1a82930c6e324bd2fee1128bfaa4bf089428a525d829618ac24e525b8bc217d292cc1650959495e31586528237047c08d821098fb05240a58c7ca4ab13ac2065253843e0dfc36b832f075149461cf81af0421493e0d7836aa49b06c420b84d6925f0224497521782a6485a925c057028149261ab83ab248f1de43c35205a40a0f2a900c38f24014636113918c8d4b1a941d55245835e454a921c3231441490630491d0a47f182430f523d83260644142523b8456450a91cc223226e1b848928785075948de10b86d301822e5a91ac92d01f5470e8e180fca45b48b40da82d8a467157c30d523180c20972917c08902f948b688582db0c221352915c04b012948a60ae8316a44f11643dfc7bf0fc1489606d838b2285488e00580caa443036c0ee521f902617d290ec11505b1486e07380e517b548661df83bd09a5485e31b830ea42b10640dc84d6a2f3008409d47bda2f21ef2909c7250f85484603f80fca41f178c1298816a41b064c09f4f6180c215b47b0520b8fea14a2904c70f0f39481e14880610df21d42902c59524071fd43ca51fd8d861a82345c68b052a0daa8f3c04b214e00c28ecc04d21c14676390878907593176340919c98b306c40f14c55832204fa627c52d0a7a187a594c293165130e68f38458985b156430f4c1f8e521e325fdc0e701f52e5e2e391e896530b540184a15835606b4018492f829205f2182ca1523b231648fe8304906f181c8aa4305972e20dc61c8c59165231541158a15185a307c18281e30362138c627492da1921caa182c5e301ca0e74616892f125a02e406a80cf056231c407d85c70e22432462e91250f161b9c88c86a1102e0eb462786bf0cde094c19085050fd20c148de8bfaa3fb1b8460f4837942a476462c8c5508d62ca461680db23fa317441b8c1ea3fb) (ReplayFast.packedGroup 6 0x112c2208e731cce48d42d084c701421032968c5c9090211342a790b3090211342a782a5084e05b4958873b0f36393e96883ca8b9305b41378481007200fc02382a51ad611246a6444d82da09bc95f8d790b9211349768e6f1cfa1e7439e8e4f09014bb62e48449054911362408243257e0a9494a8553089a3a622e4d2bf0b923a6497692bf0902090c152844725294bb695f85c91d3212046bc803921664afc152873b0f3639f42238e6e9cfb120401c82a5084e39f22e4d2bf1b4212046bc8039054a109c2a98d6f0b923a2404e92ed25fb1ccc39d87371e6e1c343ff840d019613ac2e64e7d9cfa0f2a976c48121a7154c727c0392165172695f8d6f090236842a98d7900720a9421392cb1c2e42cc04d87330e761cdc884870d0ffe0a3c06385c90b9a178c36990d3102d35be2d185a11c2e4b2c744448182da09bc6b784812602355401a8d849adf4c047278481054a4bb497e4481890235bc152930125fb11246ec448182da099c2404c6b8ad6164a240d2fd1b0a37bc1528d6f1bb2109c95f8deb02da4ac46ef93071ba2168c21e8de304121b0c26b809b046e152c2b583a104de09b46aa8dd500c60fdc24087010e121fcc3fd84031c0a16543a08335065a13ac635448187661bbc39886ed07c217ec24081010932123c6f35307a57e37ac2a582a5084e4b2c6f1809d0536375c0e68693260b032c8fc8740a60701bc716530184ce05b297ec16d04ce4bf297fcd6b00c6398a97ecd6f054a111c6ec52fb9ad60fdc73152f9a54e4bde3a8870d1c0935be95f816d1ade099c6f54d6f8a9a0a94213816d256209bc6b783cb0f2a1fd43ce87070742099c1368ddf1aaa3754031856b2516100c969833518c939f695f816d25620fe41fa8e7ca5eb010c95d8d50a5e7181c8a652f18d264aaa977c3491c1d0a960b6827105494bb6023803b1aa94bae333859aa5d304140838dd31b0e379a973c09b013a383c9658e66854b05b413382a4a5a700ec3ce87950e0e1fd4047832d228135be1f983f91add0a9696182a5252b4a542a7854d1bb14a5673785551bd50a9696182a502d93a5629a85da9c9f09bc0b64e41821e1bb2716c04b032202526a2c14b24ae19ae33581788bdb49ec3a98816879316b488d42a58bda076c95882a51bb237ac6ef83f31a8a1934716816918460f2424b88251b5206446aa4e2d8bda0a946a286690bda0a940ed8dd92562377c6f583f3252a37526a2c1db0abe4ac46ef8dd91bd60fcc96d8dd3073e0e8430f861d0a6e14f434f82651bae007c6a282971ba1100e031808e854b17b40ed92d31c5a100c15283f51c82393c14f8e169c9f35141578e5c9c830fd403180470abe0e843d6873b0e6a1c143fa808f251605a432683450c3e2a8c3038e1389223902152ce2d008e076c9588e7d07f21eb439d879b07960a9470992b11a8a0abc7274d45873e0d2460042a5854a4b2c6ca842d1ced100e9588e950806351274ac26f1af1100e96983f31d2a011c1d8855f04661b0c10483a10f5a1ccc39d87350dde1e6c3fa83cb2516193430f85370bf614f430382650e62135402e801f00de0f7c21184031ae54b4e9588e631cde4b1c2b583a100720fdc03187ad0e761cd438287f5011e16540b4864d15460d1471b52998a7a186a0edd2db03b6376471282e905da0b947258db91c6e157c34f92e6a41305a494c41dba5624b4c6ef92db1ba637ac1f981db1baa38046d482eb055e375a0edc39f05ce0b8c6d48dd70d3e0e4c0df81db054636146e8843700820f2c9048e04a5a738b417482ed05ca0abc96952e78742188430e853704ca0d0c972c01500420502969ce331c0236d2962c69f0c4138b696d92b125a638bc02390b30abe1cd43fa928b0c9a187c30384911c5917b62f692e125894b8e0318173011d4b8695892d325aa4b6c6e98e31008e42cc61c92df84de358296ecc3921654b6e1cf83a125b30b6c16c853725af008413252d5873e0e849438e24a5a70e7c1d092871c514b461f983f91a894b161cf83a1250e38ba3e7c4951b8917b62f68e6f1bd63a6413787cf1af11fde05482968f9f4ac473e83f50f9d17b62f687f7258a4b1e1378d6aa58b4b141378d7ca58b011c958826f1ade0fcc859873b0f3610d41e54e95a5620e842b4856b04ca01bc6b74d4584de35ba3fbc5ed04de35522f6d2b10bda398c6ef87f71d011bee37d83ca8fef0fe43e7c04721664b1c39d45ed872a3a546ec8d451bde1f3c2f68de28f9f00ec2b583f700c60ecc11c842b0b420f2c3c9879d0f2a1bbc3988707258917b601d8d450ad60fdc03183b304720e549658dd10b464b443fb872d0b26165430085ff0bfa1b642f687eb0f9e10d41e587930f3a1bbc38383e124ba023a968c3f7258f1e6c21a880e987300ec1fb873b0f36203c21c842b18713a562b583f700c60ecc11c86c3072a082401c8e951a9639cc85992c70e66383c37792cb07c2399c24c85a10e6217ec3008e6b09ae121a74ad2d107ee3a5440752d180721bea967c73d21653a5601c8e95087210ac8598c398ad60fdc03187330e761cd437787050fea1f6c047808d0b26087407385ed18713a562b583f700c64b3437783e10932125c2488dc9106e3a52966c0390ad60fdc03183a10e021ccc3f9808f049616540b483330c9a0d1472452cb873e4b262dc80b5052d4b1e2b580630472))) (q (q (ReplayFast.packedGroup 6 0x157c9625351888e45d2960c2370a964b029a7c32f269b05e49a5c72307510b4e087860105a5480e0e680caa283480c8a053498abe1a7c9925347822a04ea9a2c3f9101d4b4e1fc92d2a687153c9675341807e4bea99bd3370795484e9098458a67f00fc859533d8c124cee08a82de87bf01a42b883dea2c3458432b533980aa050299bc79d0e1e032a99ac5a1085e130c20353338ac64cc602b8f2ca65f14f4247532d816a16e4212532b887a45d2994c60905bd4c9e08a8140a5ff182408a92fea64b182431051f181da47c2991c39103c54c861c886a0a63f1b842f08223263b4c541d6514ba29617da98dc0c726331c2c37a53178dc20e9a98ad1830f151446285851108e54c4e08a913c8aff181c2bf5311822e122220ec5ad08394c3e03883eca61b1a340dd836aa33f01ec8cf530ba2c2194a984c33d0639164e9018592a60f046c8a6530180d2096a3a0c09d08621d0279ac70d1e694bfe1c582dea5fb1a0426852fb8a9e42ca976c5ad08414b862dc84228187020406152df88a2102a0c4c1970312084296ec4bf0c7a12e21acc35905bd102e04e85a108154b6e2b583f700c60f7a968c56d24614b362b583f70b29102e219840aa263168c8599131227d4b1e21c83caa4b3192492c50ef8a5a14ac22e83ef003e10823bfc09d0b4210cc877840a8def1eb41c3877f0e6d147e1c7923a859b00fc01c8ea6800b001428f82470e6644243ae82cc800b0b3c00286f70e7209126cacd8b1b2a0b949634d958aaa011c05084911b3a181c700892d1b1a365417f857100d24b2e3d6825d21d21cd2963ce011b190b3616782cd0a4a003c14852bf8aaa011c3d652ad9046194a0b6c16d255a0ab46c852ad82da0ab424b8d80a55310ac6d24e7d85fe39226e8c555008e42ca0b6c16d1c96352624b8db4838b157c310416d9ba24a24101820902da36446c58d8103ba011c2aa82e90f5a1ccc39d873d0e3a0712397c42b0b4217320e2c1050762028490f82ff061236346a481c506921cbc6c441c5873e2ffc09681c515251cbe0508235073e0b241b98b8904ae095439786ed0b3a025c14b4d49820a0e8409a8169250105b66e8928902da36e49448e25020a010c1748d4b014208d41cf839507420a747078349121a2e1c5ff8bed056e0c1c12a926d0e661bb4501809f1cf92c5e17f833682db05b424b8db082db0ba458b849702d9350e334861e8b5f19a430e416d8aaa011c6d792cb02da16bc6df8dc90b3a14b429e842b0f5a1cdc3ff92a90b992c5e1748555008e02841cf839507420d243d68b8717fe2fb4399873b056e0c1c884871d162e350c1588a031b92088c2d18291013e48d258bc349073e0e845f680a1170e0c2418382ff056e09545ff83b1046a0e5408286ed013e2c5c6a48e7d14052c5e1cf8bff038a2a4c0968b1701b6300c1e18c00838b05a41a18135060a071494648238f1e208a6e8cdd91ba24a8624b8da8a53319342ca4dd1a51237447008dd48ec701246f842d385a61d8c397528d8dba194c411878f0759495636e83ac9ba336146e982ad1bae0b8c05082ff073e0e845f68349053a3742631c52d2531317e1cf83a118be318c1c08b2ca43f0e7c1d08bed17de0dcc58a4e7d844648d237fc6ff0f39398e86a825a9c9f14dc297859a9c5301249504c71884e03725cec5570b3517261d090c08b5f0e7c3fb44818b8e31c2229c0a104a60a12226c0711c590a96129807f0509092600c928c83b71114956416d873e16bc3fb40a182da4b6c0ed8e4f01421204226854f04860a940b68d8b08964b820edce4f0b920284240844d0a9e0a940b692b103b6114c965843f173a38a47188e251c1630e41244453814205b496d8e2a83b7393c24085c900720284226854f02da4ac40ed8b9d1c5238c496e8e2483b702741da8e4f0902172401c807f014211342a7824304664afc0b692b1072a16f40ed824b0e661cec39a86ef0e0a1e6c3fa8e7d1c4a398c6a592ff25f6361c2b583e107be100c376808d0b261654735814f0bc2114c10e810d0db207ec90f4e4f8902172401c80a1089a153c1528427088e112421e8b9d1c62362c71585a1013a4bf48594b9da5b605b22e4c16d25b617223a0c4c30819172605092df02d9042e1fc83ca81430a940508449021602842e48481089a153c152842702da4ac421e90b3173a1ccc39d87371b2a39dc79b870d0ffe1d025cec16d04de042c2e48481089a153c8598b9d1a9a1cdc3ff873b0e1a1ccc79b82a5014210f42e48481089a153c2138d730e831d042d09254973b12042e4844d0a9e42cc39a87f50e761c1439986ef0ad60fdc03184030b2a0f840b4864d093212f2085c10b0b921204226854f02da4ac41d08e810ad609bc6be83f700c64b3485986ef0e761cd41ef87050fea02342ca85930db217842f6826d173a2ed41958e488217028422382a4814302842e48481089a153c119816d25620e54727807f21661ccc39d87350dde1c143cd87f51cfa352c7318d9125fe4bec1d9856b08064b9c1f0808d0b2a08740a586ed01ea042c08787250fa24972727c5c9090211342a790b30b921204226854f054a109c0b692b10e761e6c72792c702d902862e4816d25a24b1c226816d2562398c2b58d4b017212042a782a5084e0e541fb806321661ccc39d86ef1e6e1c141f083df0806023410e814b01ce) (ReplayFast.packedGroup 6 0x2cf25a0cc9f06e62df23bdc77b06ea0e045a0477b97060dcc65146cb87224462364c6cb0d9216cc14b9429015a08423b6c3990c5a0c9c16187ef0eda1dec9c1d38303e20d527aacf55086210ec21b9096a8af494ca2ac8230ca9514e51d8383140951464199258a89f01a412e544d811205ea647c37f191d2d461bb837916a1275e1be837113ad512e9ec94070c3d512610f821513b1511e2d485daa88b137c5a44fdd9f2e40ec1768fdca887089c28a4c8f86f2323aa20c5d50a8d50cea198abca87f0484246543ba87650f6a1e8a39066626faa1ec32f0662273aa1dc305140a0cd44dc53ad86620cac5c24ba186462e82921d243275a28e2921d24306620cac5005243a4860c129f8d3f109594ec603493b0a873012404a49e793ce0dfc1c089d493cf279c1be8a16a86f0f9c03e5435803600a406e5297802a4a5aa19c333182150c621484371ebd50be1bb8c88a85b1b0435d9320a8570a4c05b5429816250521d4c6dd0751509e5a58c8d06f6335aa12c117027917c62c786d90be1508e1ba8b38a84310b47dc541f8c120b72a0ed3fb183a323c1bb8b4ca8371b6c36e8cd2a8331384667536b82664daaa0bccaf1a120cd456a54158b660a5aa09c4e719994eae9d58c1ca82315e41f554078a56501aa07ccdb169a0dec647540d94de0e0c5654cd196a213846684c758296052463a4b4386e20df41bf8b42a69b052c9a6540b866a0cc454b4c79866231e2a04c6dd0dc23422a03c52d0bd550162a8808c983f08641be93dd183e073aa01c37d06fe2e0a596c37d06e22cb2a00c37d06e22d029ffcb0107022e629fec37d06e22c0a9fdd3f9164e0dcc60553f986fa0dc459f53f786fa0dfc58953ed8d961b0436486bb27d94fd605380a504214fce00a801701e54fc603a83eea76f18ac1ec93b7093d4fbe30384d0a7db15ec13253eb94ea04cc54f53e9804e04f29f3c147063d4f969c88654a7c7052c31593cf86664f3a9d1c62d27454f863c1878ca73315e49cc53df87b214543df91baa7bb08641be83a8a7b7208c9cf53d98a6e14f42f553d7829218b433553d5865e0c129e9c1cf086247ca956c335255a494a169c23905a54f4611e82410631179e2f485e6a2e745cc0bb534d843e4d329e7c1310cd54d36095837d26994f36027813ca00340041fa8ffa8d47039c38146598c0e187a32ac6590d4619529e5c1b109194f260d881dea78f086c4ec53c5826204b458047f181da1c0e0a987028f7b206c3f887bca72f0cd49cb470387b218dc3815319a632032a335c66b0ca54f0e013802101e54f060b2831e893b054c24e53bf825a04c459347bd8d2a1aa432945f18be24e4432c47038f7a116a378c7030de14ef626b84d1036a45323b5c4790ed54eee3918178a7731b7c28a53b783ea116a9dac3f907ee3fd29d9c6f302cd4d2e10f812b06fa4d2c0bd50b9a1723d247a0842b1e894ec62b883e2a75f06ec0d9848ca71b11049c650a182ca0c723d4c45b0f721ea2731ce630e653d667b28f5907e63d72786cf0d213a0fd485053a5871e1a8237dc0470df54c062b893009e6b04749d24ee5807e3cd406447619d820bb477241eb8ec210320bfc043216505ee0bf81eb02f54eb650c832714094eae563833319b14ea603684aca2c31b6c8b0500383760db2066c0cd200610a47fe53a7886a3c9a0d4c1a90de912a603c84a907e14e961ad82dea617088431686db261614529d1c81b0ca54e8609882faa73f1b44329539d844214529cdc42b101d435e86b825a8f4b1d143d291048f23089c3c8539988c601ec1f7538f802e4e3a01bc0371d8d4e5e10f8790a72b0f6424f53938de604ea848c3f707f242423c8c6e323961e428b0d1610a293fde33484be819b10d42178ff68193033400180c8811b00ec046912ba256203a9c8c81b10194e3e00f8094a71b117c88d538b80e20fba2c9c59307954dde40c8652a60f06ac09147b5847a1ed287ec03921f90b4e1db82d28aff15fc983482b8b6220aa414c55110514dd611193749b2b4a246ca52038136480a61cc551187117b62f185ec925f087449751b1844646c29b8c11d26e14d8602193608e5f154439752b7873a4ada200c0ed0801479611191e4a61315549c5416182c24dda97ac15926110b3602382cca4cf0dec93352638d06498a8d2c24325e9430e10c91a498b308ac62c47e5846e1f923c8c6e30f21143628690c2a717011c1e553458a9a4d12061c3b5013a030c37653898de6050a9c3c04b032205029c2c5730aea1b3258bc2e5162d4e0e316830e89ab06c426a538180f20fb29bfc20503fe077a9bec5b108494dee2bc83eea6f301d4108537784be0c729bac3a526e7449c40b40058142391470b8e2f06920bfc00250fda1fa022a6cacd951b214dc6105820926df183416f4179843e05e23b5c1530c6e0c8c161849d0ed6485a44ac23d0776160488f4893912622542a3536d8432088c10f89b4a0f710d4217907aa6d704c453c5369a6d204cc0968a94a6d329bc0988b18a6cf0dc41b98b24a6cb0b0c17b51b38bc2039c3c6878b0e2e1e0c40391b301f9179e2f38546a4af039c2f0845a8acf1b6c92b43d58ace0f529b1c6090c354d8617987aca1c7014c871535f8aca350a9aed2db26b71e9439d52e3806e4b8a9acc03925f51fe69a187f8a6af43f40475355822a4d4e0278140a58b)) (q (ReplayFast.packedGroup 6 0x215c33492d51b720414712816d1bb2083c10183a1068a38d494a81c90e35215e712816d25ce4b546dc81051bb202841d08169068a0a0413f864d1cde35ac2b692b323de022442b52efa56609fc6b54e25a512389405082771c6e0bfc1cf83a1054e4bbc72582e317d94bbe1538299259b4bbc72550f7807a071c06550d7843e088c4e547f18bca1fc2731c5a30b9920468fc8e048f7b08dc04d86ec8f0f016487b44438dae0cc440887890f7a1e1a029c44300a6037228ece630a3a146c86b828e9cc742cc73187330a42442414751ed8a9e4d648f692cc9cc7398c8594767864e0b0c31686750ece20649cf47678ece1ddc9c15111a91e4444a2c54db811205daa62d245035e450c9aa81e0837306e4a6254b1809252c2a6cce4d092e36daa6bc6892986135aa6ac4911d252b4e0958ad2a9a71a242a3841b09ad5346283846b16c5533e302860709a90da60dd91b909160da2a66c1bb06d31a341b454cb8abe176aa64c5631e5a006c2a354c79cea05c46bf54c3877a157ca6154c5836a00c2a44d4890a8d4fa62bb84aca37306ec8dc46898d0a1a242a34641802e4fa22bac5750c82151a204c5090a0a1022a61c5ad0a8d530602094ad0f420f2aa5fc5090a0a028c2d3840ea97b09bc6fd54bb84f2376aa5cc2af1c9952de39e9472a96b168c8cb54b3a6b63822204c7a30dde1ec43c9840900060f2aa56c5090a0a52b2a58c0ab006152be010914c880f142428285a1080d382628485071c1152b604e8408a957045c01854a98dde48f2a53c06307b94ed6884809f05220694376408ba8ba0eac10f808aa6e3008412f82d8881b168420652d38ada01843c992d321aa48c2970c0ed26e142be30a86170bcd40ce1d0863f0d9940be05a92e09d9b01ec7665001a15e099276ad02f20660fdc76a4ec99d924ed48004ecd8b020fba764cecd1d8e0fcc76454a58c1a0b6aa51cfb908523f02305c60f0c161b32a50c4372689527e30286030d9952761119490a937159431054998d060db289ac0ed22691d5637187548c7318ec31c8546a92f1b843e08839222d52561d681f50f121c84917492f84460ca48ce892ea927178c40b54418ba251028c7c223231d0d061a091aaa31f463c07e54918c564a32917c21d245d1c8e3919458a91f1b7c92f548d8db2497c3ef87e11036201c327948b8d5e17daa44c0290845521e0ef80b902d9136624284d8a90b0cbc9a554838ab63cb2a08c3eb282252062be86cca8ff4e142cd53b7a4e64edaa3ec5e10bc62f1a3b6c26d0ed951ee1118eaca7cb163c9f29390a8ef178c9c85475896a036c115945b0dce147c1c885d90d42078c33f867d035a0a5c30f82510569517611183aaa53f51cc94f8e0493f3163c2f189f924d5516e25a861ca76f32cc1b88c98a72f088c37091b307551d4e2f182bf0ea64e4636c945aa6e317948f99477057d29862f086d90b1e17dc40688130f962982965d18f01f528762c78a1ca39705640cd471b80861eb438d81349c6b0a0c140819a9c47124c84c4a618f064eda52fc607090d28ce2f08eac944b039c9384a1da8ea17da4fcd3910bed277e197832925951ade34086b714651e4636c945c8edb09bc0cd46b78d02283c34091cb13be0e443c88a6114be1b843418a250cfa1b0435b866f0d7e0dc419883a70f0a51ec06a80cf0eda4dc499d81e1045608a452e939713911db64fc8a5f0bc60e6471a8a1d0586388c3b64e3593f2297c2f1886b10da38d48639248a8f71a0452f86e10f2229841988683144a0dc41d387890eca1e148e589df072227e42f183990cfa19bc35f90bf03ca049499d9365143a492471a51cb8d021e445308a5f0dc21a0c512866f0d7e0dcc8ca81a10f0a1ddc1aa82c1141e0cc41618a1d239627249a68a5502ca2084924c26d063d472e19e91b49c6b38d441087e90c5629523c8c68114be1b84435886d0d7e1e4430b911f141e0c8c1978a1d1392098497a47918d021a0c5128a0f06e20e9c3c487210d021a0c51283710f22297425784b514aa27240a5813102f11de636e8755844e472a0f4c6e10bc607a415e81ed03e649220f4c755224a1de43c2835703d2464aa3cd1f123e651de3c18758a56708cc03092b3048941360838105209915ce2b992eaa8e3158422385daa84f0eeca384b8186ea2e025a0cb41284d1b5636f86d519b52d2627884db16912dd627884db16e951d69c8864ea01315548045449843a5122a0dc6d9283546ee2f291ba849700e412554738aa64cfa8d1c6812345428632490a0a71b16c49c6524d8d124932922c38f2489030e01a80c2a427142490953a980e24ea29bdc46326f551c62bc8546a2e708848b9546f8ae617aa1e9c56107a551b60be8723074945f68be9458a8d715e423185ea9d5b45f48c94ea99d520fcc756517da2fa2e0a95ec0a3257945a68b492eca38b4afc8e29308a01315442a69008a8d3153c2a985552139519e25f84b702b612b2a1fc613287d51960218eb8a3f7154c3d640c78b46026c8fd80c6a62b1b8498a9194a8c7066c0ad84b6a7af0cb49eb5461843e0cd4a2c54558dba51541d6545f82361222a2ed3b90b1e452aa2dc58f0bed2266113821f1131516637083ac8df7155437d51cba39644327adc3f51eb545ee36f917aa853089c28ac6e30a2a44448c64ca3a2fa464a5c1c6e10be92d065a083750702) (ReplayFast.packedGroup 6 0x1bf439587850eae517415e836f050e4514a1554ff833a081439589a90eae53d612982be923b303c459832f06420efc1de91b907764964a75821f072e234c48f891d029653fc0ce86fd0e2253d2a7fd4fd2a0208344d4825329fd540e370892aa9ff540ca7f8758aa070afc2f1892aaa030eec1de84691256177436086e129fe1d643c682bd28ba0a1c1b7836aa9ff1c5ca7ac7c101122462607c8b3065e303a843c8d701ca21724d4c63f063925be01d896e909f00bc00e813d109d19ce33986710a51263e2f093908ca7496425b462d8c5a194a467c427131e13e44d488ce932f3d5c218909491df53d44cb88ee935348644d4498f89f613f44c75081a0f6421c21490808de31bc404754fd8a8614c430f54fb843e5162329c32b0ca553e623c849ca9ef178c42954f58bc2179447f54f38f1a1c5c3e054f1926e022442e54ef87ee127a46dc399073a236a4fcc6d913f153b6112912ca7bf17949ef54eb8a0e14144cc54e981ca23eaa73c3f7211d539636b918ea9c70f648dd54e18dc217daa6fc5e311f5265e2f18996a4cf02742d38290a48f491c93354dd84161b32a55c63f0631514686a8962a3d7041c38d448385de4afa207c5070a0a120a009c0130f6e103a119c233007e02748f54c0fa8a2234a5a1cc0f1685527e156844ea8a3039442c544f84ca0a129e4c56b22654b4e9699344a7370cc4a4e512b8aa24e6a4b7d12b011d258e2b8944e92b7153441248b3a8a225bc9e0896312b651444b793c112c64f2427388b2a793036ca28896f27921764a28896f2782258c4adc4e312b5522e11280faa8d302e407d54518d2250ae2a185310c41503e25c92dd09594f261dc83bd089e3d544ad53c1877a0efc97e484f909e22e29dfd089092241fa43cc20503fe0782427c879004a0ee400e884f012a02249d9d2f72707124c2488eb8a5ef0ee41df8ebd092e3c0a977c667185948660d89218935313e427189a8a5cf2fec8e091f0a5ab4ca4419811d02894b363078486a56708a49284c0f87022cda5a1cb371686303a94ec22927911bae33286eaa4df1b342658e6ea4db0e2c8b6521f863a15f43248df8a3eb06dca1551ef9d3210e46d051e9887210b47464e6b81661092650c43d1cd516a62d485ab0d99324e2af8d6a8baf175c2e9854697034efc53b813315412cfea078b81167e0e046504b8186e62e02222c44519260ca41928c1ca013181c2464ffba8d240247fe854b1ff5467630a86170a8d46665658379156d324e5508323158d2ac61c18c92888b2fe4558832f18dd0f2622283c89fb73de41758fdaa2e301141e545938a9a15b42c9514b8c0e530a3dfc7bf291d450632493c0a2670fe48a09344a1df4bdc95250ed884e11d2739c45d1d9939be305848c883f02bc230841e9cd743bc22e879f002a005c95c83ee9ccf11741f74e4b8ac6188271bc42725850d0631f83409c6b085c06091e89c4b0dcc8ca4e0f865245f23a4c5cd0e9244e26ecd451104136e6296853d0c4136562e694b710092cde94e8b4316a22cda6c8c09d039a10c40654d6b8c0e18826a5c5570bb52e1e29e848c970b1444a4f450f8a1e47d2240c6d3090124a629785da92271bcc0a08143030a45c207fc04b295503e607c81ed01fd195e36c87890f16206c403948b0cad243629585370c411d9e1bc8766920f06c488c82b103c5223e2f188578dbe452ca4747efa87e4962392c95b12b200c2381c88f111a00c22fec5fd27aa2b922fec331066a2a622d2c21f2339166655f8c67064a304a2b7c5e10e05148e2cb85990a8d0e566ca8d8486974ecc10842d1847e08ec15a42cb8a7614cc2cd420f8aaa153c83241a58a8214cc2ed41098a6a14b42cd408b86620dfc17b40678c7e0c6a032ca1503b900367128dd9014208d46a5839f072a0e8496a800d00ca392c1748b8717da2ffc48682ff06120c1c12a8e37050209fc94a8d6b1406302c123803904460394a2c85e324721b84399878d0f0a07ec3f485a5276901960068e251bb20a6c15682af1c1e36447398011a54a44243999472801b4b547128dd9073e00446c8803f001a0ba4725829b055e383c739855328e61cec39b870d0ffe01941c986910876398a032c2af1ce60a6c7078e251bb200fc0df843b1c09004614e82ad2599003696a8e251bb20e7c00683491c1e4b2414f829d1cce39cc6c885a10866154c12692e723321cec1bd90ec801b00441d083950142352c7128dd925aa003471b82351c960a6c15682af1c1e3644739835125ce093489987330e760ae43828065061209543768913050209fc7378d6b125217bc937808a80cb38946ec82ad1b224b9c05083a1120e4bba008c3a1072a02846a58e251bb24b540068e3700ca08d400882c705962e140338e4b05360ab41578e0f1b2239cc1458553049a1ccc398856d050239ba033d2d5021e39ac1d082c717de0e7c1a48375243e383c5fe92c9234649f2006c2ff048a2e145f7873321aa1d745008bf9044603942f186e100ce0b4400681a5021209740fd87250ade1e343f7834b28b9019e07282230a4619dc2fe825d0d6a1fa43f7806710ad019696a8e251bb2028411a8d4b072a0e846dc816d020a4b9c1078e3705fe49b45c28bef120e1ccc376875d00ce01945008bf905a2088c2f186e10cee17f43f486b50fde215e3c287570e4a51741a682bc841f)))) (q (q (q (ReplayFast.packedGroup 6 0x1b3423484a707e1210e46e8241047e0dbc8b2884711b120f647e883d108623da423c37111a1210e468821311ba210c452822910f6214419791109087090411f81fd2932236446e885109ea138471288e711e61e343408c5d09ae1e0c8c388ea907b090411f81fd2932236446e88fd0dc208f4116822b10f622941b98e250f121d9409688d1065e4d9446a9141269a23c21b6c1bb06d91f7e36e918e8e070f643dc87c908b61abc9ca43c7878e49822c6c4a1233d150e32e86650d9914fe6838b5b09d633f229cc56d0a9e1652298c63b0b0511f61bf8b6c877f139c27e84f11a750ef61bd8c208777086c10c821714690db6120823f0d1a0db21dcc219042e21821d7d36d0749020e370931c805f00bc77a83f720fd00be1fa83f31df900768d99458802711f445986e1075e007400994fd124a246442c88d3096a0394440802b8112463a012c21f0e4605e200ed4fd004a007404184b5012a020ca7e84b5095e0ef490c802b003a00bc0a0801329fa0efc4b9888b12ee04c423c86691f3d00ae00e802f028200ac1dc813107764e0c044886908f221b21ddc3b907760efc97b8fbb07ea3ed2015d4fd0a8614c429f85391126225c23c866900550ef600e94fd005e12d40a085430a62213c1de870309ce163444b4703825653f4257942b27821c0c27389988e0713ec1dd84e7131221b4235808913260f6475d43bda9fa12d442784e712ee4f0427e898681070ebc4bd801329fa150c29883b907760ef41df87df026204cc44d88c70966267438181990cce18848d189a308f241a404190628fbf25ec23e94fd07760efc3ef899d24b212cc49f889b116621c4370892e8fbf25ec00994fd07720eec24c84b90e0606640c88f9b1f32199c1f98fa08e07126425c897b29fa0d0c2a18531005611e44d1858da78218821d7c3af116516261fb905e88fb11f40b48025003a02544c08875011200bc1dc8141276511f645994fd113e12d423e45159e8e0fcc7a1447d935a0ebe009875482eb3bac1f98ef0810f0fd41fc906a81070fcc839402b80260ee41dd83bf20d2418c1fa8eee802753f432683b9077605d443188b3005612d400989ad044e23fc43a92610fc2145486487c100fe021c0418943068209c41338ec905de22a41224083802622cc191892a802722cc3708013044e4ee43f08807075e23bc04185f6875f004c43188b3044e4ee43f0880721921454370802b29fa0ee41dd83bd010617dc2ee85e329ee11a406f80fd00fe0ebc46b834104ce09c476482ef11a50ebe4598013044e4ee43f088070dc2020c2fb85e30646234a041c08310c616342c280131166089c28a817529fa19341dc83bb04de099c85b8ec905fa0bbc45c4083a9fa00ac1a080131166089c28a836f27720ebc04188d710ba210c484871506e224ca041c01310c622cc11393b90fc243243ef87cb29fa00ac259832311a6247c42c87c102a618dca774013802653f401584b529be12cc4ce88b30dc223ec4389117101a202438187cb224a268c40b8253068224fc31b94f8802753f401584b529be211c1df84b3133a22cc37088630c9a0ebc1dc83bb077a162447d8871044653a4239847508a2109c41e8253057e23943ac8087010644cc1fb8717211e423407d847908fa027400985a10bd920f6a7e802b096a22cc1a0893f06462492381c8150f1e53f401584b5135a22cc1de83bf237225447129219118d00ae012801d012a22cc0ba889f0dc20c8443e884b0bc600ac239889111b61d644099135170617dc12985bd0b0a0a14154891c805705d4017802500560074228883d08d61c0c46784e32782225a41ec8b302ea212c111889f10fa178c370883d10c653f432683af07720eec1de889b08ea1454a21888f22f6109c1b787e10b12163438a90c911061f048f2837522660fdc3bf908c923b0ee41de890f889e11ba46dc0e729fa12bc43181750a8614c429f85390f0645fc25a88929173091c454c771066d218e0ba888b116653f425a897b10c6089428a88a9130e0dfc48c48a9877e136c4bb850d09e222e2429d25909711a962f194f4878b039c8e14175a9fa22a41e283210a8600bc0ba82df00cd05d6429817511520f1446d86a491cb1f048e088168d4b051c1dd83bf24b20f1419094fd0a8600bc16f94ab04a622cc10f832f10b2243c48f80e50f82141c38890c9224a1bf43c582bb057e0d3435247718ee21cd2429c8d3065e22ca0bac17510a60224472417582ea0224459832f10b122b61fc903482eb22b4129816f02ea0eec1df88a924b20f1446d894710c625cc283898101ca178c15f875903f6069c0d08977243222e2456c543078a00bca7e832111520b7ca5548a991660f1446d8329126653c442e88d7210e1f0410f94fd0e2243243f09261127e12bc49d850702961bf40d381a1127a486445643c591660ca4454885d11ae0f1449f86e329e2497c1e3d0cb0f810f164598329115253f4257893b29e20efc1de91b9127a009429c826502d20ee400e83bb126e025423c8ecf1e0e3c0c034857107e60f1c1e289df1e1609ec76548a991660cbc42c891d181e22cc197832111a6540ca7e8397043e0efc1de91b907764964a7585e5123e052ca7f892102d254040d188a92a0a47c43ac91250fc61e1492f945d124a0dbc11594c5285554161439201285554062f2821f072e) (ReplayFast.packedGroup 6 0x53415886a10d02139c4b0414d842e0964003823b047e0ad42de85d912b238d406086a70db219e44b5886d126903a6120823f04b245940a680e9128905361b9814c81d70ba47be405381d622c40298241047e09648b28945029b0ddc48840eb80a6090411f825922ca03ac4578371114d03ae120823f04b24594029837301d30df44854053834607b402988ab126a1b8c12c8007047608fc27a89390bb20ad405c91b110b5014e0f6821b0cee090411f825922ca014c457814d128a001c07482b70dc6090411f825922ca08ec27a89490bb20ad405c91af10bd03a6120823f04b24594003918d09ea095c3c6894903e6039407580e90e5221a20a6c241047e09648b280070bc6254a029c007048208f40a6900d0586014c2f1892680a7090411e814d201a0b0c33b8351069e001c14581ed0436140c1ce828900a60afc35587590eae07ec18586b480a707b412c800701ca014c2ec895909ea2132029c23d000e19dc076823b1f9209643488029047e0ad480d8553057217343fd88051e6e1cf495e92bf202e014c80a42b9847608fc15a8029003631c2144c241047a053480682c7059219dc1a8834f000e0a2414581ed0a060e7411d8029047e006c371918d04ae1e343c280e501d61ca43f4863505720ad480d8c71047a08ec7e4855303da086c33b82590d2208c4856883f10d2211215cc23d04763f2412c82310b7a176415888191e6600fc27a88452635095e8c69127057d053633b800705120a2c0f6821b0a060964348839d048208ec11882b9056e095c4418fd711161b8c8c68785029a159c0d08353084e176441f87e9209218c42a990ac829b46343c6824104763f5c00382550436140c12c839d046207ec0a4814d060640ec44885bd0bb20ac479e828104fe00fc8238edd0a9e4d6487e873310fa21143764891848208ec7eb90490aa608fc15a80b90dc609fc76e91af21f9222e27888b09107001c15b82b90a060e741a786ab0611086e113821b11611aae37186df12cd07b646281ed000e259443789ab01ca49c20f6c259047608fc05c82b50bb2262c060886e8347068c43781a312ca23140f6898b048208fc12c9165129e19dc003823d018250d479982b91356209c71241ed848208f48a0899b0a0e086411f825922ca253c0d080070bb221bc07281ed0f1a51741d286dd064252ac4d741ed84b2001c1ce8241047a07ec0a386aa8347090411f825922ca08ec0f6819d1102159c2ec82b5017246343c68717034622bc42681a717f6230c62e88c083470674120823f04b245940d081a310be25345fd8c5d1295159e120823f04b245942b38949034222f22b3c241047e09648b288810dc607cc2b391af018210ec40c4881928a0684458487d8dc646bc06088188acf159c0d0884c8acf090411f825922ca13d445741ed800e159c0728861000e159c072884d000e19dc2b3918d0f1a1ca415b80e901d603940f6886909ea001c072886490d308f411d8fc90482403412c8691046208fc21385d9056a406c05c85a30aa6073c41d85cd020a010c3ff86f49033089c43e80068acf09642b385d90b7a001c40c822710d221f642e88c890d3001c27a91cf1319206645884f512b1159e4368503048208f48a08259000e0e748ff831f06324bd40a3832110d21bf43c28819231a257c2b3896a90bb178c75646aba3fe0c7a33cc00701ca0e74120823d1e663cf418392348cef220433b8965118a001c43789ab226e449c71246779102001c11d823f0cee2184458896701ca085c36f91370eb2449438b880901f6217493d4677800e08ec11f82270cee213446480e50bc644dc3ac91250e2e202407d885d170519de12c8007048208f411f83730342402c810918d0f0a44943bb83570d5619e433b82bd01ca03ac074883b10fa13d4811886505fe176442d91ff06312206120823f04b2459400388af129e251410d885f01ca254c2f191370eb2209c38b918d039a03ea43ec23f04763f3c1209021047a402c118828104fe40ac769856d0a9e00e439685290df243a4163923090f7178c4134875926221b44aa48278f16201c3c68717000e08ec11f8b8310ba47921aac355104e0d5a438c667012a0a12436c241047a0cfca55486991322594110888690c70104702485d8b7a02e415a48278516209a42cc14103c90c261a8830706123ce2428c2230105213e073918e9097218442f83731099211e42389a109ce2312423c4f109b6230a00ec2230dc20072421c6e1044646cc86148418446516241ed14109791d462a0802908421d42417c22314651d46299801b0f3e3d522e0c37528b91476120823f071a4592003c00704b10b46417878f218509662a285330c41001e47e8007114a096427888f684b3234446e86e1051e21ec12c88e0851f151429984b50c3d096646e832f26960224428400791fa20f41c880070417176406d82d0800f237442888430dc251743c687170482491446c8391108208ec118823d047e239c10582d1017249c407c80e101c6001c28e85c50b82211c39990b31f923f3c7eb828f0ea21d2c37c90e904b1211e1208231047a08fc88490d50dda0a3c805902104b30b1c12c451d847608f411f901b1fe61474816420b90a2237442186e128ba1e2c40382230722008c2a0853b0b7a1a5c158869b146617d40f190b511d61774104820b2176)) (q (ReplayFast.packedGroup 6 0x8f41dc886107561e343c292b7224a49dc0a382bf0c4a0c3418f885a811f068441d81bf000e178c029836f048208ec11886910772218442a8289262a1b848e783ab0266152c3c687850e521e0c89281cf27a647cc8dd91f10b4e15ac06390ad007e0b147b54029800e03941d785e300a60dbc1208023047608f429d851d0d2200a498a86e128f649c4a2e85850a96030405e878d0f0a1c5c89287c1226e0afc03f80610b46398c2b682850ff6200c40287fd22124354382873d0fea44fc12e947305fa00b49cb83f707de246c1618fd8805b1654904808e8053014c15682af042e0db40df802d004600a400d896511021e943a887248f4b25741d7800701ca178c1ce85450a66006c30f8f2d096a21b42278887126a0ffc0a492128a3b0db40df839300a50db61b684e70a390db61d7836d0f4a13ac43547a586da014c1b784eb12c226449cb89748a3b0db428e89a6875f0ebc3d288c9135621cc27789b290e70e4402947a5875e13c44d543af917a0ebc4d988c900a60e4c1b684eb13490ebe4ca88bd119221cc029838d12a6249c4b381a1075e12d44d884b1066252744cf43af90e6232410b80070bca014c1b7889d065e0ebc9ba878d0e2e1e0c95b87c12376052c0a480890f4922f6029839108de001ca3a889d10e626cc493896701ca1b5c197918f011225f245cc2090406521a459c5590c4101e603c937890a30cc442848af90b2077a455c1db084616d435048a9845245740ee48a7a0b2124482a457b8a2215ea452c0f10061227e0fa817c91372e246088c1517de1fc460b48999bb23b34850489785de091a449c131065e052c9dd83a49123087404491492721222e1c881e49107015c18047a58f4a258a2bcc579290121fe19893db24f1004e009919c8baf004c2eb487d8026510207fc01301fd148e009852290f7004ca6448758026535a437c013296121a600994d28d13004c3444575802615d20dcc01303710196009806490b3004c50a4639802618e2425c0132379211600990ae907f004c59445e78026179a413c01323b5206600991e68f6b004c3da46d5802644ba1cdc0130735079e00981e68d6b004c88f46ab8026431a33dc0132189057e009815e8063004c01845478026151a33cc58f24d519de10f946c8c6b0824a6e45f38da62e5a2e0c223075915ce36b85c08acf178ca70454181422e12216c42d298113d6113911089b315642b9428f8dba0a3a1a8c6e328850c5e2a793608617089c86b4307836a1362181c6e30da90ae619393a2851f0cd49a6420b8dae4ab20f6c3332741069e303857e83470dc45a8414d86664c2a029c20b029a219402984ed10dd014e0098007029a21cc2f1820b10ca21840f6805304b2151429985410a7608ac373890729120a3c424821f1d5a16f483d83d106050536105805304b205340d1898d034e08ac373890709c62692145c02d003605020d3c4ed1355068e11181ed034505361058967029a089410e8965034e221a105c053041609620a6c95905160c2c1a8823b047e0ad42de82b903da014c1158c59217e078c4b0819d029a20243bb83070cf505362f9858502990c1e00385e301ca0e74120823d224a1bf440b8307126a21b418b895712d60c849f2435180a6140c282896518b22582145c959000e039412c80b9056203ec388877706a20a2c281850512ca086c4b04351857207b412c867b12c2086c185c4ed12c90a2e00385e3224a205c89b80e505720e741a786fd060e0a2c49a4303884e07940f190bb22ea3d5215bd125102d0a2e00380e504b20e74120823d23fe4f9c91a41ed84b20a2c120823f22ca001c15b81ed0516001c120823d06e2215449382230bc6209ca2c8321060624144369163060a518443f430386520cac43f82c7896a0c120f6c28b05720dc4491885503da249a15cc28b048208fc12c9165000e0ade42f89531216088c2f1882728b20cc419188748517259c299853b25d6053643081ed12ca069c0a641ed844a07b20d3c007096a12c44b5895713f2257a0a6c861048208fc12c9165128a014c016823b047a006c443821d029a0a140f6896504561b9c48389610a0a069c14582b110b10a2e00380e504b20e74120823b047a08fc15a91ff017219a491a93e7068907b600385e301ca08ec11f948f22f61f842de90c928d20ad20a6c02300360252074c3350ea9014e029884d01d2001c46485e31162088c0f640e9848208fc12c916500a622bc45383711161014e0298241047e09648b2885f10e621847128785000e1b8442585e301d2068441d823b10aa04cc144814d1f1e3dbc13f82e51fb90a26016801b028505363bb8007073a090411d823d047e3e246db8f8f1f023dbc7d68eb706a2153c03083550fd103a6074800700a621cc2f18585262a2182074c053048208fc12c91651095014e003814d01d2085c0728259048208fc8b2839d047a014c8a0828912a6267c0d0850705161bf43c282b68517090411e91410516267a15bd45d074a1b7419094ab13610a2e0a3814b062e0cf444e41ed904e464a029c14d01d20964120823f22ca00b400d80530b7a07b44a989410286249c16181331f1d07b68e7800680a7014c12c821b03da139c4d241ed83da0532144c2170345086e373911883db085c07481a3a32621ec003414d81d2096402986e7048208fc8b2888112ce) (ReplayFast.packedGroup 6 0x4d9c1be8c0895632d2c9b38b3c8f7f10c43df43bd877a2ffa0d1c1a315612ca61b98c98952302c414b4a33963630441c08c2e90e3046c4384a15801a10dc0b6450f8a1e1b324efc21f08870dfc22149b39d9224f417a891a93630d7416d49af84320eb24d6cb85185926ae36086a0934f1b741d349a5a4d2122c4ae457b814215ea4d1c57912b1224e10f8892933f1b5c34a91dd24a5267602981e303ca012c42c499b840a02dc3554395872a05b2469c3a10d5600c4108811d063d06e60dc88d29333101468d84e716cd101627684048ebf011478746458c8a160a242c485028915862b0875e932b0e7c1084993826a0f0c82648c7809e212229fc53f118e13c45b0499189b62dda4c6c52b22dd262e85084bc9313417479f843920a9261e6718ce909ee2d4a4c0cf55093925f603e885892f718f40b34977927646d24bac02108ca03ca4b9cb9517f231043f88c4892d74f14534813314f9259e2ac869910c1257e35f895e92cb242c9c7496189ee51124afc5bb12752576346900292b301e41f84957804e03ca325cb850c3e14ac32549558af621524a9d2d705b9254649d86cc8d0f1a1c75483f91eb5253e372884c929b055c03e46879ea63d5c1fb8ea689c3306c2708ac48b5716ac34385468a1f143c322854691ef23dc66a494b940a26e41948a00929332b40448ac4844308844df44ab897a14642558210928f3f147dc83f91d81251678e8e9d07f23c624a1c60b0afd2506a108fc0927f3c6478f842b1e3524f649e8fb71d7e0fd47de493d927a0fe41f98eba927b3ae41fb8fb09277191c32185468b6b16d43664939a2e64e7249bcfdf1fca0fcc7f0417b826205ea336cfdf092e3db2330c6610cda1b3249acc65064e32c2499c0ad01e524c611481dc925700346b483f91cb9249e78690911e0a0fcc78448ad9daa249c4568ed6924f0fcc1fa8ed8924b06140c78210923700bc48d907892473e94490c49320f9247e103820103c124767fa84911ffd246e84183f91ded246611490fe8c7318e436a49138d362e12488cb850a8d242e0c381950421242642c8210920b045401848ff8ac635aa47ec8fd137204cc4da48fd825a04c44ea48fb8926401247bc32718d923ce195830491e302cc10848ef8d121342475c2fd28a1239e01e81c9013a0bcc470d16b048923762f08bb886bf305c54e832917e907ae2d081ea86b70d6c1af82b491b7183416e46358b6a1092267c4cf0c69236634985ca8e93168c3a448d78d12135a46acf2303923db2463c4f709be2d620dbc1b7036600c20c5c04f0302062c42f88c701ba07443fe48d38166108a468c201237d233e1d0815904212326986943e85431c0c15048c7800e217c027882701b9231603b80730421230e850848a9183009c0a048bd909222c60e88210913b4abc19f8820910f02c410846198e7a4d82288ca910c3101e628880788af314442bc45438a22150a440c511294921de28893928b5314442d448738a2249ba438c5111cdd21b628892b2869714441a5486b8a22244a0c4c5110311219e288945e90cb14449b748618a2251fa42fc51127e9182e288860a90b71444a0848558a224002426c511206521262889388908f14449c2460d8a22183241dc51124a1046e288811a9033144440c47fd8a22429a3dac5110f691b5628886d48cbf144432f47478a221d1a379c5110de51b3628886cc8423144410847bf9e0210dc75547a58876032a3a8c51103a24e4a394c03f007a3db21acc60906b11c962b887308e0b1cd43fa8c6a8de314dc30f4625a59e1e9a2fec4390df5151600a91788a7726ec19189be8a3b0fd437d450ba2124a92270c32518d904ee025813a898f4cbc212436d86da2d8202fc05f0de113161338582893b17f465d8abf0666304a202c4f109b62d92200c39f0a161b9c3418578878b0b7c18f43b981b607921d7c33328ad0db6a118b44861b18dc24e4289a21646e212ec6d30b8e49ea12cc7091c09023e9ac80390e661cec39a90d50e0a00b63fa92d105fa00b2014c43b296a51ca011d1410689001e29985450c3e014c15780070a66006c011802904b23cb41568391089e1044423402988ea008e011823b047a006c33484b510e1001e029836f075e00a412e87bf28520ebc047825d12ba00a411280070bc6310c92b8289080245ec003830d044a138426284c706da2fec86487e127710db61da8225000e039436f85030bc6014c1b7839d111e4ee41e2854b0fba00d403191250eee1fa48778355057d0c36202822501ca1b7c2f1913725ce1d6489287171012138407e927b0bee00d42a59304851309741d7808f12ba310c01480070dbe178c1448759102644dc93d85f70a960b0e21780c685131f8ca47425d90c2023c43b88670052001c1d785e300a60dbc8c682271d5a1e343c2878b0f06449440391f323e2159c217854b10e6213427080c79bee3cdc879408f89de00a612c802900a6023c1c888c0811f023c1d7802900a60dbc43988b1272e22d2047c029075e014c4268867011e0e4443b408f90c21b4c00385e30a66006c42a808f0f1a1e2c3c1880723e62e0c1ff85bd0b8e219406d8f2d089d023e029836f048208f41d3925306420c8c424916310b500a600383af0bc60db4014886710be023c43b86d3018d08c63158333273d031e0d0800701da1424029836f0482))) (q (q (ReplayFast.packedGroup 6 0x3ac2494c9291d2a157ca61944708d12aee06780d5006126662da861e91af3004608837316351016202899889774554988853711ad008e01184ba9257081c10081dc8d5702bc976431f918205043558115063d0db61b68b291256322250ac39f034524ae1a3837b06d90ef68cc837106fe2aea0d1c3bd166e2d0c0d143bd96860ef459b48a5a18e1b32077c0ef114917c62d4946b0d990dde6098b4706ee322a2efc371167106ce8b292650366507a2a0cca506fa2d4a12dc6690abe187c30382af053e48fc30e91650bb20a04136827f05560ac41908edd08ea11bc41e84b1032645440f285370d3616f4782846307e2244c2a0805d001a24ac50a8dd1283a453c39985f121aa178c2ef825a9e0b246c343893d283a0bd40e383051602178c2f84edd8abe187c303861d0bb20a04136923f04fe0aac15782b10b7a0c8423a846f218a114441e84b1032628f485491511a764bec399873b0dde1e6c76e8463142a244a76ecfb11e963c141768edd2942410a7d8c2f505d23acc7d88f13a9423c4a41ec83d068910768b4841ca1b30f9432250d78af621f2862cb8b1856281c8628c10860f0c1c16c48c1802e2302863c57b0bd5431611190aca17b1844927436384220d8c7dd50b989423c6a85bc68125993e3e0af81bd006212b403a821092eb009c4ba4945839607344a24b29965232ca7adc4db09de314264fcf8f1eb60dfc1b88c9ea12308a48484a9395262a941ba8a949f1f3e3c60d460fa61a50fc30750afa15e13b427884ef163a176459550af964a13f427d8c570bb230d2307c36706ca183c9d750ad8bc645f24ccc99909c613ec5b950a78362134a5becb7d09ca2dca848c1e522864cea847c3f90df5258e88a89629f633e0c1ef8fb09fa73814065809d1fa5421e35f86c50d8e143a4cac99505b923264648d58a0fb3dbc0e48f249e0b3e041ef8fa6944f289c1b989e49d4f2e245e0833315011fb63f68f0508763a9a83dc2e305de374a49ac9351151339e6528ce70662308a83ccd05066232b2835c8f7060a306c1958bf6a0d302b44924c85845a472a47bc8f706460cc46424bf5927646aa51ecca5147a339c66f939b184524d606a80cf0cf6455a06bc93501ad2fc665d8bf51825221e056888681af0c145f8832b1821034606b80d10cf525661f88959003e06f229dc53b12951626493843b0d0d05d625783ec810f16240438174955f50a45574c65804203cc5b64b77a5262ddc55e832518c9413634c8542a09337541748e1ca08f0f9425c5041a05e42e281dc089044a44b49ce45b786c216da0b1c4410b62444a078c16301e140d685084b895af40d4a058ad7060903c6078943693cf279ca2989d894672d845194b3d967a3a8a81ad4331961162683285891dd1266e106899a95ef40d457b8ac4a06b0ccc1978cd4a017402c819c437086a3d2257bc33115ed406e8198435203540ce833842920e140b66f993cca0430354067884aa03710bc830501790be0372805d06708763d0278dc60b090d0a5614a85468ef71dec78d50058b8e249a2dbc5b70d1d3ffe7668ffea0071a64325c64b0d99196e11f865aa003178c12b44cf899e08427ffd0a107d64e042be831c9feb24ec18c465f8a9a154483b45b38b6616dc32f4fd980ae520a7e7d25b2242495a7e0c8950d99196e331865b0daa2e144594fbd8bc645ea7ddcb6d05bd3ee6a2c83ad283634fa4c8c3bf09de26427c7cc0906ea315a78dcf1b19220dec66e4b6196c232cc1c18b4499570bb48214b6186fe0df45b044df996632b426f8caa9efb257414d94cc9eb732341bc8cd69ea749cc9db8c2e9e8b47d40184f39826604c4539447d88fa304c58e8381187511f623e8cbd07062d1a23ec37d08f93cce69d8ff09e3307340e58f189e371dec5a74ce9840a33a24afc6c512bd3c3616f93d910c92db608c8b6c9e171bcc0a04f098d2e15ec1cd4f078dd21b9c30e4ebba17a3aec2148f4492833e847f282ed208124fe49f8941086610e47d948718d0218d422744cf899e21c2780d41f0c12265608e8119132a0b6a778c5b108453bae31085b5a7b22e122d8c5b10b693b660e492228ff318d49be884c8a731fe429c4ed79b72532a76ac33527a93b4e30b86d49d9f16dc2d986609d2b14ac74a4ebf9b1a10e47244ebba17a3d02737c0471cdd3ab622e92b927153aae100846892a30e844a84ea989e213bc5b0475f80821d7a737c03f00863c6271ac54f1dc932261c08c889c4b080c0ee4e0fa21e4a2a6dbd05720b60fcc82a4d6b8d7e1b042c149298a7a24a269dcd3b05ea0ba47ca4d3ba08e0bb47d647e58fca43646fb4ce983fe07721e2c1590789326610f8c9880cb014c03249b1843e52420bdc33302f518b636e862c8cf31b6433c46858c2226c2183c685060d32de00380308af7094c2bd4233876a08ca64cc5e31c1d31e611b93b498e3087c9a74c6b871e531241fc241107d303e7c182ed201d2ffe5ff8c0f06fe0e045924c4186364f443554c0f98360e0c5a54bff96fa335c1be8c5697f7184c9d7883290974f444254ad7865e2b5a49ac935064631e25fac331064e319a5cbcd1f186a0cc465b44e189c22abe5cb8a9f06462aba5cbc329065e2fda5bbd29306460cbc5544b6d823a08425b2c435086e36925a8d08105de033259ecee908723bca558cab1167a306c1bb8c8c967b) (ReplayFast.packedGroup 6 0xe4435e810901b64e1c0c58248821305041c880530a321b9c28f81e3035a042435086f1189e1ad42b291f682130e4428c81e3035606b485a90bf0a3e05049248053037e4d442ec810902720644258882708de044c8e5846909b21b2486b81531d76265c06b83c30d0e1efc21883f72119054e51e808712361a1c4568bf10556026c63088e11d91044e2ec839108de12c42ea85d10a32078c10480530dce2fd40a983e908c61ad432541098722468c28c927d0282492408992e5217e014c89f899d097a0154084828482270e442ea85d1234614640f1927d041242fc0a080530dce044c00a84bd210e12b49bd8fc082270e4428c8112866f03c4237415380a625f20a0c87d0282036c92841418dce0e4443e86a10cfe185c32e86bd00a650b436a84b50a3231ac333933311824b94257864d24921a440a0889504c20a5c0a9913f00aa0ad20a9c125037e02e40e894390696037c1548ffb0afe420480d80cd16ee2d4444b88ad12960d7c39c85070ee61e041c3838907320d341d192350296054c19b457f8afe32546308a99186e43f463e8024992b16640438ca498c30dc46308c950646021a2bfc91b0afd050625a92e50a3214c40ba84650de638b48e9814090fb12d428c86150cce4b941c8924900a61b9c34b887d0af60ac489f899d23a5492633481930722146492e81e301b6013c8ba825b23fe05049938111249149760c983910dce08240d681d1035e06ac925825b285a313c5c2935f23ed4926924834495533ffc92c457f984633945548acd0afe329290ec03f243a4cfa928d333089d493e334923ea48f38148fc8e62a45b442c934922ca44712d423a51859f760b7c0139036a007094c050823d1da525ee426897a9123195c42044c98fc207d48c24353a00618720d4c0e50bc622420bec3350db218ac2f180e5043a0e740a5850728c248e43c4878d0f0a1c843e581fb0fd205f492e809f099204341a98081010a06a290cc21d01121b7419a9495231d47a607388350e061c428c6d3d1063218242a351618b460a42651c041266d1d7e737875e8aeb491c86145579946159a165d1e925523662084c2cb0212155c5ce857527d143f6194832f17e526ae35d89aa90db11a42c8c59110d943163668311110141a601c9356847f04e409b823f0062216483448c98cce1442461c8c3119140de03580f28c8b12843224b7d840e4312344cb7d0d11174e2e990fc98eb178c9f24b498d5e45824a9c52b0a5e254a306cb49231915fe3708c70894b12942bf45b78c1a16dc3664ad1813a026c81b4aa998ea2b440a98aa8a3fb30bc61585c7184536562a98d94a3eb28cc8a988d691f723ec7bc4fdb8af20fc246bc8d70bbf3f6c1be85dea3e301847734997a862265a2a0c5411845174e12d85d30bb251c28f3c09d081947762c786548fdf1fbc4104d3d89ce34f2490c4971241476e14291cb847a01ec01845ab80a616aa8e1ccaf2852340a8e0cd07285232ca781d4e71e0546fe12980a12396457442a51bda1420d0425b46f18a561bc28ddc93d05e2246a8d7c681277946765ad94291689466622391a6a31b504c5a55187a10e12b208ec60902393f6ea178b448d7b1af48fe4cab99563fa2643c3230662321a479c8f317f13cce69d8fdb1e65427684e8f57086a3d9284ec43b086e4272263c11f098d45fe104820716da507a263c0b3099a131a8bdcfa103923d1a8bcc5370a5e166ca27486da33e0a120eac86d03aa07841048fba83ab075446782da8caf163c32b430ba8322d3a110c30b044133461858cd1043a28d2862c20d024603ba668c30b04422b124b0c96119a10886112822091b7431446d5173814a03ca8b7c3b1076642328b5d36d14dd45a624990629a57140c28385091a55435e34d86970ba2157c4bb8bf50c12435a8b2c57b04c9453e1928c72a29304dc3da50d9a1b2450e62b84f91869436627684ef187518e62e886389e7b41f40e482ed1e79023e2a7808ea0f704fc41891b527d93d6e7ad8c5709ca3132824c5fb090d1d46104875094b34a5c52c49b1a0f64122242c335136106d60da848496fb17a486c4905848224121aac6a906a90c261cc8308895712ac96e42a18bc20a82014c5530051259e34e8966917b013c45e45118ab214423a8c1fd0ea122ae05588aa90eb157c43a499f86fe267a4c8c99116f912ee25d852f22a944be89781cd03963c52470c03f11c144fe42c81e2a25f3e5c0e48f3e8c47045431190bd05b144b61158064a24f036402d512193360c6a08ec2dd05b604748a2511f867a472a88ad33b0c460564436497da16a42fc4be81e28f6b094c05087b4a1ff43fc18250878d72421a888c225278d16ae2d5836aa21f015442450ff9d4e0cd453e50fda34e096a64cca9917e6304c5c68c99186d12ee98881b10975289e5138a38967f163c59f50f383b2074c3fe50c7839236a2267c4a50946133a862c39f05b13ec6038937a9e973edc176904e94a7294c59347df81ca1f7a52cc0071be621ba529cb01163229ac64c8b14944327f45108a530fe22962770c3f31dc13c1623583ec9dbb044c0f2428985120b6a645c07501e5322634b869b10c117d636c85f489c7138c5a984e719c1138e27184fb16b1255e418884912ae050a5a1c22b24492cde1158a9183c6450c548428d86920a32089c1410226078a594c03b008a)) (q (ReplayFast.packedGroup 6 0x258e4b183de94370c8c50d4d3f80a608a489f4d1d80ae433210ac215042e08644df45418a82329467286c916a616f48e78bc48a83329467285bd0a82004c67182271f7a2f12688c2ef238932f665e86db0dba32b265ecd050dc632c22c9c5930dc21b5c692459399721b4c65e408d80c200ec2a8934507f215b43c98593011a25bc89990d50bde08749eb92d08dff0fd498086ff101d326e2d18c78992b11749c544c38966467a161c4c3058507ae219809d28e607ac2d08433243a13ac6ca4c89a6861eda40ec3f7060d18d634981cd248d0f5621e83d4860f018c01c9069216620748f68635043a1ccc36c8d4529510a26885828923720c1a640c063256a48f2344c6890a1d2a4e1de8a92913b081c10081de847b157c03d858107e2129c958823d0cca16a42a38609113931f60c98ff7027e004c2d74c6b887a36b2252c60709493186261840c967708e47204795865e2742016c7930f3a1e5486a870700590d9659d8364986747fc4d586d498071ae435f86c501912d461548e0116a206446014c279ade3a62601c0a104a6300a5a8c0a104a62d44601c2850d7b0ab415886bd11912d46027928e801300249684b3b873e07f410381af221d2a461308bf494c7015499e8565264e436c0a0923e949b157c6444623835e188c1b24141a44606bc1cf8007135a050411481af071648824d6c4b508e5196e0778472828304dc09c81408b6716cc32d846328dd266e8f8901092fb0ba48e2497b8b46433c7e54539807e14e2478c23d16da23c47a28fba91e308f45b6831311e200c24afc1b7228922ae45585da86ef1b1435f86b9002a00644bd43118d720c4446d42a58b1e0394a4b82a50ea507560ea8ca486e70ddc1b98b3b06e22c721b9c37306fa300a483c0b9050e0ad23ccc18f030a405a1f7c6f107dd1cbe4cd895f06391c2e21c94048e0b15dc367c55925d51b2e21a91068cbf012c0c894248c6b153c9ac83f70e09172e2a783f700c641a22cfc7970a43026c868870b0ffe4a94065837b1cc502ce05989648a1b1d3c3c0838681931b342a18c4f03cd025e04b84270d91025e10983c50ed60acc04b90671e9201040df80c90f3a1c3c39e886320520a646e88fe681930acc2cb876b078a025c833865f1c9241dc1c8805300264d141e58ef307e641b496e84bf08e63ec48238ed2812f032415983c504263d040df869107221dac2cb90650a96148414c8fdf007e004c286873b0e6e1c343ff80cb0b9a025c04e859d20c2167c23a45219e820ad481282790a42491a2cfc47303ca47fc85f91d50d95148601a8ee88a1b0f1414c933f1fbd0326064821381b61b22064c2b30b2e1dac1c88013019226ac0f28e45092241cc25f927d0d02150a064c2b30b2e1dac32f8691037e03242e68803100a1e6c39e9345042618d47518dd104f23c8a109c0c905661dac1c88053002647fc4d586bd217e0794460821324fa12fc30b86d50a6a1b2c248906e84274b9446082b3078a165c1c880530d221434a67830101fe24b40198087105103262cf85a10b3a148415985970ed6197c1e2839100a6004c34881bf23fe42fc0f288c125ca124439786cb098214340d89119299e20dc18080ff03c61b3c496849900660154043821307961e4c3ce87990f2e1bbc387873d0faa1ffc28085cb27721f8486480c91e8648f475140c99946032400580e101fa489c1f193591fc11cbe8d1927d20dd1b2e93e9177095a12e231ac09d0e5e47e48ef44c591823d32159c2b307221dac4be8aa30cfe265a159c9070d061b041c8876b12fa2a8c30b805303ce18542a386e50d960f142cb86c901b6079422782b3118218d422e84c4920f25f44838aa2932f1b943504993a1fe3a9c198832f151925f600984bf0722014c30b89070d6a0984488c63f204242fc4d449078dca1dac99048e1a31244da45ccf6d1fbe12547f148ab8dca3c221e2c8ab0ac60f12455c3912666079244bc609222a4c9a43ec137260d1efe69f8cd514c648e45f245979a8e1b943b583910ab2014c2cb86b50d411e7e06d84748a471854291476b8bb21b2600984748ca3306c26d8c1887cf082471243c581b603543cf434b8dba1942159c1e5056a2a4414b82291181042634193a480270424009888a83ab28b45db8cbb197206a455f41138de2159448840138696001c2358113021214643738691037e438c15986cb072250b406a887903c21a848ff88ab170a081c0d781ab10b219fc23483e907ce01ec6fc80130d6a4b3425e85490ab215940b483c50336075419086c90f7e3ccc51e876b0b1e293468a939b19711dae64d8d1d1a2e32ec3b58c808f7f0c146118c33186e30c423c858f2132125c7e146c98746420406682f500861eb4182873b0e721c743c089930712309ca4e8a068567044c15986bc8c9704c44df457f9546406a28fc6a10de2159435a44d9941229244e1889314590e8ea518435085e3eca1afc5070a0a34421a5c10907220ee423742b382120acc45c411382120e4415881e482130424089843f0b5a42ec28c82b1264506b6252821082a740bc235932c822704241c885190dce241c35e86a123fe058c33f81e3217611ac735410982120ac4089414181de2492089c109019e0744027814124920e4402985190dce50b435e86a123fe1bc44d68b850d061ad499d85651882044c42a82848227) (q (ReplayFast.packedGroup 6 0x35cc1798cd0842b10f40024107838e077435e80051b1a041c7ec8d80820f05b435e8d4d0072154c00282f302e6041c38d84fd18d64aac6cc4107820a041c6c58d871b39078e7ec800483bb071c35e80050ab60a040ee8da51c924cc46358dad1b923a3421388e683bb00142238dac838f05b435e858504f635542ae80a102da355403086bd1b0a00142ad8235266231ac6d68da9218e378c21392e9076a027498c416da4fe001209ec215289245aa014c091012600c2006c555008204f48594005a506071c0148d7904f200140b68b511b4100169418005038e00a46bc8279252a37ac00681dd1b8a172413f8e2f1c8a0b9495f873b0e6e1c343ff82cb1d320a6c7af8e1683bb125c0064029805209fc0ee81c7001a125c6a841dd98fa00a60f1802903ba078c0148dd5038e359400682cb1c9217f41f98e3b00e238b424b8db285970abc0024029800a0abc0f1839503c60b2c226800d03224a8416581e3089a003402080a1000a0ab4169819105360b3c0b492fb0df61ccc39d87390b1e44243868773162e0bfc94480a1162e382c6d880290136458470282f30aea0cea17fc39f07424a1c71842d396ca0032167c0410a9a064495092fb0e761cdc38687ff05a601047e58e0503923722165d28303c602841298285001a00141ca80b905360abc9488b6505960b3c04d82d3892e36ba167c0410a9a032c386873b267e4a82165c39f037e0e4c34881c91b5237246d7828d8b46365212ac54d2409078e1538004838f00141538395001a4a0c94a8005038e01fc22680a107f215b403083a1055e078c6f78439226648244b741e381420fe4047c56d00c2023a0e3cdeb05360abc99f8e171d3204f639d87370e1a1ffc7af4005801a4a0c09e81c7053e001412d82b1053e37547228e0d1c66363402392fb0e664424377875d03c6361c70941e38136028470e89b106920a3493382911c7e149421f82cf08de0954228845d1c760fcc3ed41dd82da2d446c64005838e4a0c94a800d03ba39746f5804721661ccc3ae8005250600346c38e910b921f3a002c2ef1c2e0c840508e2f000a0bfc1a48525059d07760e38321027a0034165844d03c6114c1ca81690322010405c8321040608241d081dd06da035c1f3858f060a26c416943e781420e7c1d0941d1bae388417282ff17f10db66c38203041202e40ee839f07ce0db42ec843706e50db61cf877b167e0db2229c2cb03c6071c190844d027a00341cf820304120e841ca8191017201040ee92870c9a05a41698a150bb2488a0f1c1c70642113409e85bd001a0e7c10182090742114c1ca80b903c607742908a53018232642ec81a31a9114864d88d4883c738b405c82030412078c2a24453838e0c84226839f0742092416c42cb873e0e8494382ca87cf36d424a8e56859704f40e38395001a010405c832107420b2c0b4844d0322490c32684b507ce0b4a226d28308a50f9e4d8839f040608240ee8ab109e22752169c0a11bae388497d8771162d0b2e2de80a107420b2c71082ff1376287c50c89eb043e2172165c321074226c44a541c7855604f6941800d0762028411a813d0596397474c8d790aa200ec03082d305520a649448da123de385c717809b25f214840df81c70dea3714080805502850b4e0068e99184e39741ca8deb08721a4c6ca42cb827a4a0c00680a104a60b4c142800d027a0b4c1ca80b9073e0ad496482cb1c0215341bd83f9268a1bec3ce8dd71b52378c387809d21ed0dee6aa8d691aa211346b942d3a51209dc14c82a901420e7c1d082d31b1e362c6c483e71b190b4e14c82a90a9a0b4c1bd897d1f5635924bec0a1073e0e849698d5d1ad235841f3c2e306920bfc5f6437b814235f49698e4885a70e7c1d08ebf0872398470d8e3106f60b8c1a48bec827b09e41ca839f01720ad4964813d05a6398209ec00d25064a541ca839f01720ad4964813d0596113c1f3444d838e48721bdc0a11cfa38c209ec0b905960e7c99e813d1d3237bc7308e3112fa0fcc2268e80827b04f4169cdd703d6394a09ec27f073e4cf405089b1032204f41698d6f1bd63a24722919b243a0bfc34881bf06f6317a09ec04b1ba638ac90e81bf049204f2169c0a10ada01041d882351be2378c04e85a11cee0f2c4148ca30f260dec79b873105a610342fd8de70982456273bc3f3089a377a6f8c04b12fa0fcc0c88df1243a06fc2a28e2c9be337c473b4395872a2d440b64fab88720104050934525a61e5c13b8e330a4238327afc4391ea3218c27e8e6287cf0dbc1f383729e9b128497949af8dc226ba7a2cfa51e3f12447d54f099f7e07247ae4ed39da63ebc0e68f1e9da7072c0e48f509d4f072c0e48f4e9cd7086492a4b87835613345c390ba9c830d243a4472587661c92712d13d2626044403342bf8bc60afa6a2c5470d6a16a43504b3b885e2cec21d8f5e96772cec21a909499a305cc09a4b3b884e472245ecb511179257e029895e876f0edc59d41eb8aa607aa1b1c6c306c5062e5a8818a8ea3081c3a8474796a21d1a2a0c5d90a810c46362831090fb055443e42b386420aca3afc3c10ebd24ce0fe917e844333442898220925301cc49948b1876a45ba438c1d716a222c21a7c22722210c261a783088d8f44347dc44ab8d8e12aa18fd3d122410a2e145831e834b069449446118d2e21c21b1c61106c5) (ReplayFast.packedGroup 6 0x1d047ba40a39e42294c0518f28900b2cd459888050aa6152c7f248058b9a200c402870d0e7a42cc7e98f22969319a44ab4b3f8aa6465c8594b398cfe1a648fb4583a3fe160c00248fb8a9623ea59ad07509263e8a598c8d522f6153c97d87330e6e3cdc3ff85cd20ea3d243a0907092af11ac2b186e712ad2c5e0e48f7694a73ca46308f2a949b4d647e64a1f940e30446158a251849285676081c91d5d27ae7c68493207100160028d44894b001425249b1800a300a2d9c0050b651a26002868892cb00144b248f1800a23c24d1c005186526660028a4c8f3300143cc4991800a43ca059c0050165221e0028886822700140894353800a0d4a064c005019125f6002918492cf00148624959800a3f6a11fc005047d255e0028998918f00144634955800a443a2dbc0050b6d18e60028638899f001426748a5800a22924a1c005217124960028f8e923300144ab45f1800a17c2489c0052099242e0028f1a82c700140b14909800a2562473c0051de123160028b6c916f00147674881800a3c322d8c0050b6116d600285b48a1f00142874877800a268a439c00512cd21ae002892490cf00144854865800a2552330c0050cc12186002891290bf001448c485b800a231203cc00500f115e600285788a8700142a14855800a2202424c00510ed16a600285a8908f00144394819800a21aa0c4c00503111ff600288668fb7001443247cf800a21823d6c00510bd1df60028b848ef7001442d4773800a21523b8c00510911d760028846834f00140d3411b800a046a391c00510311c7600287fc8dab001436a46f3800a1bca366c0050d99084600282108def00144a141ad800a06b21dfc3bf13210a367648687115a0a34493460b800a4f6430546c385ca0bcc7ca8f9107e63e4a35ec93d05e6021a2e4c2e505e63e520dac027189e187c0da84248b4b0014786802718c915d686e93448abb08349f8455b800a221c14b4525843a475a290c01722051446137834088a708043b6444d800a4b940798f0a88931e442c78b4887530cd41d443e7842e086451643a195320c8c555439fa1fa16621cac005045224221bdc16d00610db60df812d1e722a621a4c7bd04b10cee00c82d518810bfe0028eea85a7001425081a6859f4ffc5c442c983260c02001c34905d2154c34985a3070e1df43c091090e720a4400187ac84670bd402186f683c7436c848932683bb08cc7d681e31f4a439c78b81e31f4a08cc7d681dd1f5e08247b781eb18d63ea2119c2091ede078c7d281dd1f5e08cc75b82c91e2e51cc0f587331f521bbc21e8ca11f4e0b2e87592da8593078c8718fa4846708cc1048f6f03c63e940ee8faf089210f478b81eb1f5108ce0f191d91f4908260f187871f49078e0f18eb704de078c75b827903ba3ebc7b78209086a1bea104c1e31d6e08241418fac84133dbc0f18eb703ba3ebc2a883f31f4e08241198f890b46374439b87ff0b9a1a4478f890d1bf908ce0f18eb707e63e9c7d88585008e08cc9c5930f0c8a3c7a119c45108ba3ea464481dd1f5e102c14e8f16842b12bc23941e383c60852101c6d32305078e0ee8faf04663c5c21c820303c63dba119c20305523dba10acfad040609ec7b7420384063eb41fc81dd1f5e4d6437d8c3904123e9a101c20303ba3ebc2a882811f2e156433382710b363e042bb80611f4e0fd498491c512de1e4c1929450841307747d782031f4a32847d4843321c63c5a101c1dd086a3eba0f1c27704ce3e5c9698f8083bb07747d682ab1ede078c75b93590e761e6c15891991e2e52847d241e3800a07747d682ab1ede153c1588f17053e3e2404d8237007e09bc8598f810e660f4c7d283b103c6040401382490dda06547a2806902363e9c232903683c70aac7b782b11e2e07747d68fa5086e1bec7a283f30c0e45342508fa683bb00143338a4d0a21071e17782e305e23daa0b6c091033504d6552838114d5041e083813517de0e045fe413587060df46394107965e2c541bf8b3481870874391922e801315b400440a18122024c0db400581421e1c00240a1800a4a240618dd302e200140508def088e05b2050c1351b0a00149998d55257636a497481071bd6158c05082350d86080c104854b218e077c21d81c707ee377c6508f2d1bc6135c00c83b5013a16848048f610c02379a0e3c1071bd6152c00280a1046a0e7c1d08b53166222dc59c843d0592378c04e85a11ec104d687180048187030c94480052666158c083839f02e20f449618d79234a35446b08d4d084e153c17687ad0e761c3409a8d5d25920a6c1bd4135800a4ccc6a881c91c09030e94480050ac60f4496180c326b21cec3868039266604d46c082151b7e071c6c88dc9055e36d209ac0050ac60f4496180c326b21cec386854f084e00e41cf81351b160724702921d1c164b247154135800a4b0c09a843d000a158c1e88f2d00321b0c10484d72012124c6ce4135820a0bb42a780050ac63cb400c92c30142018436182090466085426b900909263a12061c427007202840029333020e08d41cf8dc51c5e36841768105048a1ccc39d871d0e1a072470281350186385c9648e88838f0b3c6c041798b4a05e20b6d2c30009041e14081c703ba154c0b68005020e51cc39d871d0e1a078c6d68427042a0b2c0e482cf83d636fa165c03f019648740078e3f1b7e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x128c1578e7489471b3c1388dfb0aee399463084a30f4d0e6e0298e4d073639d421d841d0fb2128e39e84a28737156421f85ad18e63274331839b0d2e1d72062c18d018a39d421d854b0a723934349841d0fb21f5439e88011cc63844a3982991bb514e60628e75031a14e439c85790aea35b22bcc73926b2317a29cc7d50af239a40628e75034a06343208d6d0a72399413c8ddb0ad6152c21d85090a0e00fc97d8b490e661cec6fd86ef0e1a4c0c1f18ed91b7514e606285388c83161403f83f71cca39cc03c8e6d092636ec63e85e9854e0a122bcc18d018a39d421d850908162cd43d98ddb0faa107461c40c5834a06340628d6d006a0fdc2f48e6487fb480ca5c40c5831a06940628e6504f2376c01f854f169252f2062c07f07ae01c47d883fd0f561c642bc8641032236ec01e81c91dae07bc0fc8427087e309c73487b7013a1c3c07e80c48c8301c47d885791dae190473684a11e0a12e2320c4931c5a36ea2bcc69b0d2e256425386cc8aeb51cca5d4539831a39d421d841d1c9a14e464a85750d321a742bc4539831a14e473a4575921a325229cd4bb08372cd473442c58a0a141c5b8835f018229520d2c2c5031a142428285070a06069467a8cf719d611ac66f8a4101822d5c1f2c1b1065b08ac0ef41a5858a14e46dd818d0a12141428381a503920cb45aa8b59116a2d4c218843b1cd239d420d855f193a1a6c3408574834b14e40c685090a0a140c0d2864119fa33bc4bc94cf036211741f28e6910ea10c42278ce28c8314e4162818d0a12141411581df036233b4235845d19c210c473441a58a720b140c685090a0a1904009822b03be081c0d88ced08d633840d2843b1ce9190629c8e65058a4dfc0c685090a0a140c67e8cef12f2533c0d8929d03be0804320855f0ab2159473a8e711bb652cca39464190d2179c29a8469230e12fc26585428a730b1428485050a0e140c2b185390c821aac67e8cef19ee25e4a6781b110d2179c0ef83e51d551aae29c822b03be06c42b185090a0a33b423583ce8c8310f49614635a95a1cfc6fa4539831a4b0c29c81c9065914e621e84470a12372c6e0832d0f0e13f46d585530efd0cb6284850316aa11ac5ad42c5831a18d419693330c8239d46ed85530876049428481ef0d4e51cc0f587330e7639a43eb845d1ce610744b88ca7178e33c46fd8e4d0756155c14d87890a7215b46128e110eca0cc49608b31058a0bda31ac18d2666190473a843b04f209ec15382991ada39c47268e11006a152c31a4641a6661aac01f832d266617a62f48e6908ba10fc23745e9886252b43db870f1b2252e2196c32d2666399220ec5050a0607343498500865b4ccc1968559125a1e9c39e85e91cea1904734843f193a1a5c34f869b00a61d748a594c3083a117c430492d98c231ac5fe45e9a666128e13d8c64865b4ccc2848e710ad638243d386ef0e0e1cf43f985e91cea152c2518d6d006a4d646ed826704ee100c2ca8dfb1c720cb44b145e9a66639c470486410bd239a2355c2ab1bb519063d187b10c0310c4a5645e98b5a10fc2af8507193a1a5c34f869b00a639340e6857588ea11bc009845f0a1e2d5a251ce711c121e9c39e854b04f230ca12dce0918d635ea0c6c18d1b06096c9998d92881f1a4430e410f8c02043c207425b8946096c21a8da6894706346c183c10922367c3038117125a4bbc9c38d971b461a1c6a785751c11096e0c68d830abe096c2f486970d3e1a6c02984911b3e20dc303892d0946365c002875d1b460fcc2a045e98abe06346c188c91b4612446cf86071b9a24b43268bef1b2d096e2138ed7084e157c0c68d8307821a5c34f869b00a610a42488d9b1b3e16b48a5883724fa143c2f484cd0d561084435825b012e1902639c5ad1332352a0c6c18d2506368a0c6c18d1b2e31cc24b8d9298e714240b892c31a9e109c223843d25b6369c6cd87a30f62101a0c6c493092e367c6c98607094244a487c418381ba060c0c687ac98d7142428394a690e301b4035887098070aa46f640a9815602a46014c65a8e6376a630c5090a0e4ec262fc2a71bb5131e9818d6c80f3128422e83ed1a56131c28c807898730a9c7264c33a67e376a613c427087e52b47344c039c2252fc7344bfd9bf609d46b64bf99ce20fdc6b64bef87e6383c7044beda1ba38225c2c3f31c112db62208eac96cb01042a892c696a31424283806307ea0f72215c42b080d02ce05780b2969315ac284850700d242cc9ad83e2966b142420594b70f6d2cc601f91308d7f1afc1b1831a962f022429291c702ed247e48f880495a320148ae4a53896a167250ac2ab0509255e42093e124ad23ee11192ca8303001c09c818107292016003809301220e52401c00708ca01c41ca4741868618722e6c07907d91676009861c876f07d429242458bf20efa051d2830145059e69e8b7e8147158c4ab933307a205c43c38f2d00322d2425792f3087a12bc00c8017002a185425a92630bb2004c3738427235e11ac28c81bd02ea001c4d880192652005c00a90a90c9a1a449f98b39042203240b39415295622942ce8805014609147bd8493200d09162e68ad1076e091497d82f31f890ede2e687330e761c340658a151e1247b403190a5076e414a2e6cf5d1d5e47b47b240a3a1522cfc85488fb0b9a1fec4018f370e1a028c7e98b170392) (ReplayFast.packedGroup 6 0xb4e062854d031a01041f98bed07950b460ba80c50922370c0fbc60725dd06960ba80c5034a125c6e041a5834a14640c6835f295a3cdc3c98175018a0b4c2488dc303ee371c2a69345085a354c1f982c51b7907de1af81a5018a0f04464866703ee266452f844f05a212c41cd42d3892e0312162c4a1261e119416941f78a2e156446486670d021f3a0d2c38f0a0614140fb81a516e6031467e83c31a3605d41e082c5089e0abca6c438f83ee141428181a516e606340e481f70a0a140c0628cfd0786346c0ba83c1034a2dcc16294d90a1234cc209845d134236f41f983bf1b8e148c43942d182ea03140c68dc11b96154421642c5839a06320fbc47503ee104423941f7834a03141e086ad0d4e140c22785f90b7a17645a081f7058a350466982d10d290b1635991ad0d661ab4353850319ae202c34a41f78d66140c4f08b7928f62d2a0d2c175058a11d406283c1089e14140d284750a06104469b8cfd084e0e3c22e846108be05d49bf86b30d621a9c0fb81ab0832287469c44198c7a199442384ac83ef14142818a5d19fa05d40f2836f03ee1a9c42f8af3199a0224497867719060c843f742c5855e07920f7c3f31d35069628185090a0a34cc0ba8cc1253a2bb40f2836f03ee1a9c0d28c71187d069628185090a0a34cc0ba929d15da04c461f417586be0b140d281ef02ea03141e08c93089d0b160d28175018a0f042ec844e834b069423a41f990be04e407741ef82ea06940f781f90a064bf48538d2109fa2d9a0fcc17503de03141e092fd09a2113c30281c483df141428181a5058a2bcc09281ef03ee07e467e8b1714b90b160d285050a06141c69a86b30d621a9c2598d3919fa287469b41a58a12141428381a5058a10642588d288833069420c841d8c0e12c48aa441982ea06941628a5325fa12c420c42c5858a11ac0d28a5302ea0d7c258883725fa141ca6884fd1a310b1623581a514a6063425882c4834b10742358175018a0f0428485050a0e113c210869f034a04fc30e90a7095e34a2210c41d08d60494284850503de07dc0fc842115d633b458b8a508843316409f441d818a063421b841d0a0a3384283842119bd1076092839b02ea04fc85394cf083a4552210c175027e10768d184af0c390e6e28281ef03ee07e456f8b17149505d61af839b02ea11ac20e812503de07dc0fc85070842004c30e84af19be2b7458b8a4888430d7c1cd817508d604fc20ec6b30d621a9c28384b1096a337c68a8a1d1a2d1066284850716de13f46984175873614242838175027e12c425a8a4f19d630f46978d2d197e078e198889082eb0e6c1f7817503c603141e085090a0e004c529861d1b7212bc63e88c915d223042128ceb187a533c9158a4f2936021c0448ec905ca358a1f7c83114a64b920bac3ef02ea18721f7c013027e12d41f7439b88e60d7c1c781e30a0a140c22f846108ba0e6c20c927d24b2320a20cc38f024a1ac40f781f70d4e140c2088c7f24b2208426584cd0a8621ac1908d1f0cd62b821cdc46108be0d7c1cd927d09961334208812503de1a9c281854310d6347c9eb8ae087370e6c1fec41108e90e6e22e835f071e0494062850503de07dc0fc85031a36104c67e8a5d1a6e0e6c256815b162e2bca1cdc5050a0633f44d0863d210e34e42ac858f29a90e3e28285070a0634ac68984111a690d662af869b0bb5078e860933d06b2141428381e3002e0e3c9348419073633d21c7c6090d6214240f781f70d4e140c8aa927d07fa10446778c25096212bc56793cf19e50d7e062843703190d661ac80c507824cf430490c10482078c00a801700960d7c31f838f0c421a0c372894f0b62117ca13842128de10fc493438f8abe156474d83f91afd0d7e304923f185a1bc42af8e67124d078e99e860921b6078c993838f028218721acc0c5031a10e41af933d21821414283850306b249a420e841b002e1064235845d24b234d220cc5090a0a141c2818418883b142428285070a0611840578419884a34cc69484af189d0d66062818d08720d7c99e83470c120454120804124fa2fec2088419083a08043918431037e42d48778359071e357c45983f91c3110c608a93f302851076860860922aa05945fd8211083a063c09f441d97f64304304915502ca0844115847286bf4cf4860835f07fb0ff400b80af0837225c86d43fd8c120454860915517f619240b283fd08be118442382110a2e063c33284be87fb11b42108f070b610d7e284850524d20d7c687839b88ba49620d2c607258903160c681a5018a0e6c1fe843d088e106c0b89333083a37046e58b350f0e36aa20ec5630f0e3cb400c8493083a128c303914d094210c41fb94c7166a35d2251ce87166a3a5a218ce83166a39e220ecd571bd20fdc303914d0942378220dce8b1d362cd43c38dec87fb4b0c062439b818a158c1cd843d079d0e6e0629333031a0e6c1fe841b1b963a3c769803d086218d220dd19901890ff61cd80c5031a158c999841b0f0e0ff220dc2711b8239546ff803d039610ec20e87d30fb21bbc3878c611c0a39e470a85770b66166a1fec5090a0a140c219840b166a1ecc6d587d50392140434888c88737199c43988c8818b06340628e710ab209c46fd839b1cd210c430087b70f5e1c3c87d8c611cca15dc13d859b1bb616cc01f841b1c220ff473a439b8736)) (q (ReplayFast.packedGroup 6 0x1b3203ac21300a6185430b86e504e607444d58597012e033c8a4886b104e01d42c1427384e609bc109827484e7084c139827580a624d404b427384261b9488c80530092025c0678229068212cc33d928714be21f41bd421384ee0d0c10982b5116e0a5c46081e484d7456c43c891e800300041844269800249da12dc0010e5507ee00081fa8497000437e420180021faa0f7c0010fd1063634e86990d9905d64228660819b03341d182f52101047e4828c40821f08a40ef937f040e2b42016c0610ada00b206ec139072902ae02a80ab219a08ec2b289b1040209ec133891901ba1994087862108ce1df2087c8450daa03fe232853081bb08ec2b289b10c3a313c06e846702250376373846528cd02ae055823b00aa04dc062c0ef14a611ca055cc7d0aca04fc05580970cca18843be84670b6902ae30e80a9802612fa03ccea91a0e13f45ad405d8ab21df42a3400180ba1c14000805d0cce156403c86591cf501e6000805d018a439c2488e6480bb0004062805d00f2438c73240798002017406280a9092e36f402782c900f102a6000805d0152125c6de40a9800201740548e3d1cfe03fc1fc818d1bc201fc0628837022e001c06e91c5084e10a473c80ab02e903760c6800100ba378406282ef21e23942054c00100ba01e62488e7a80bb017406e8e93092202a202ec0dd015201e407f807f031a043c1fc849100b9043e739828480bb3a1c0f7805c81bb01e407f807f031a0372054c07901fe01fc0c6835f015239b406ec58d050902a61af8e7101fe06346ed80791c72124c6dd80a9022a389c172810f0f8e092a054c35f1b7601e471c818d1bb6031405482ef21e23932054c35f1b7603140278e7101fe06346ed807900fe092c3998f370152476a03cc0dd0cd20d7c63e8dbb00f2124c73640798c0e12847a68079090e008408f9181131a0fc206ecc7d04b631f433480ff07f209a406285090a0e12847a68ceb096e12f400c802708d6294c06e40ff81fe00041358d710922125c6bb92851aa509ae07f8001018a09ac1398dbd1c5a0644438854484e7125c07f426b818a01c43b18e2d032a0b14134c4970922370a12dc4971b8d03fe0c68001018a096c0b88e651bb601c43b180ff1c5a06643db8dbb1c721cf418b8e7084b703148718d6c83ef02ac5b640ff818a001c3b18049015203fc33d90f514a6200c23641efa2561e8421541db90e248aa0c6c2a9018905d608b804f02ea0cdc0184175822e1ed46ee400182ea181c9778001018a0634158835f03dd06360ed835f031a39a416887a30f6210bc203418d8002096c0ed83f30aa22cec74584070f6e1ebc39e90fb031a3184703827304d2391c9b08dec83b705d400081db03ee096e12d83f307ea35ea12dc35f17f1076e062844102ea00041af8a59035a096c0ed81ef83de39d20edc0c5088229645c3938d03b616b41e484cb06b211842a186cd10ce12aa12dc17506be096c062844114b206fc00382a9053a0ab413f8ddb1c2239340018e270242230c037886e84b703142208a59035a00041f9855105520a74156827f1bda386472f8e470b46120c86f86ca82eb00041af826b018a39b41f983f51d2635dc0ba82751d2e380c63087a30f6210ac7438441035a296202ec0c505623a5a000c26b06be000473680c5055237a402e8d7705620ab413f8e971cb2390c21a8d1080bb09ac1af80011cda03141548de9008e15543128b5080030d7c062800100ba35b463587a70e7a096c73a82a921a6376a12dc2b1018903fe06284270896110473a84071cd10176000835f018a0174213844b088239d473484070f5e43ec6308e0905a637ea02ec0c5034a012430380dd00ba1464529943904924f2c38e405d80ba140c67184f91a0d01760628049034a1b2406e4001818a000421380ff0092069406e805d035b165c46441a5814a029c4b2405d80ba03fc13c8ded1ba21ccc3778c61092e069207fc05d01fe181c062861f0cd2199c723825b1af61e9c01d870708064b8c0b48dc7009e0c0202ec0ff0c0e0172000c0ff0c0e000402ec54d0ad62e1437787f32532187a000c0c500021bbc3c9930903ee300a000c5090a0e2d4463083dd07b6000402e851b07961e7439e818d071e06b41cd826904fa381a1cdcded04ea373a1c7cc6104b609c46ad41ad818a0124a1c80070332061c0ca87ad238a4d8401882ed0242387a07fc5490a6615642b281ad01fe31845c2825b1c0e37b40d2930904e61e7430c8e4681ff031428186ef08121e4c984880f22e2355c6f28dab0e8e197c07f844103a2338c115871c835b109c2af852d0c0e031421a84291d1e02ac889911b099a118424b81ad1b96075c6ee435f8ac60f44062426b818a438c13542d198c237ec2848e7125b609bc6b6426b89220b44249826a85a3124423b83d705a2043c3e290fb18c237ec26385090a0e018c91e83e31ce215a436742d1818a013c09285050a0e140c71390c1022a4cf486d925905a249a45298d3485a709d473842d1818a4d4c135c0c521c636ea0c6cb8518c2063414181a59b8e4c0c703418d98c22d446ad8d53031a35ec1f9825a831b1564333817504d631f491f8d7f1aae359c6b1804705ca47ea0bac667018a2e7422589991d2900ae194802a818b031424b8175018a063421b84911b8606946de82d305a2371a0d2c0790349) (ReplayFast.packedGroup 6 0x3d5415a8593085e0dbc22584d926e6517213ec015049e012c1908475095e164431f828504c2094c02b804f00661b048018ed71ff619bc25784b5024a04fc21581bf0862164c217844b08a60ad41b784d9236251740728785224a0afc15d8d25186e2b8c13e899e88a70a6c59b444b957e28b465a8ca5043a039421fc14b162d10c6237851906423d5423086bf028e10c42c48bb5195e28ac65985c70da617b2218c431087e0cbc2c48ad515b21b842e385ed138110fe225843f152e0b14493444b940e284c8028a16887f087c0728b17185647f437085ec886310c41978b8b13d202243f6443189f22a3a217cb8d176e0cbc54243a18432088c4ea439f8b320e7c1d0442d8efa071201dc03b059a3b1c01a8f26885704fc00f8db88087023439480431e4510a63e08b8e884b39bc793803d1ee110861b681dc8413095c09f836d0411107e31f884a804b052c01244198c16123208dd3c302350f261e48730882710ec12b4409a1163d3c842840783d63fc2202c1dd1fba0bcc1738fd687f7182402e862080eb045c3038074866f1a5c19b43e383ca457c12b43dd80a649d41ca43db827e09d404643d7827e4da404643d3869e0eec5a543c98c4e19c436881ef26ed0f1624b9168808b011c5944037808a010c01b43c38c1645521c7c4ef18b50dee9bf915685b30b6485e82dc86bf1b341ae87da86b31dcc14242cb80860bd497842c59542171c55242a381ca03f48a391f284fb20447e5408d811a3c541518f99008209f41628fa107860d62162c27b04f90a8e3c3827d858a3e6c382808d1e2a09f47cc84371eda3e841e482c51f3609f47cc82cb05463e8c0468f151eda07ac7ce42cb9ce60dea162c08d1e2a09f47cc84371eda0b2c75a82a3058a3e8a165cf990a3a3db2162c08d1e2a17f41fa83f3071e3ad213ec08d1e2a3db48cc8fa303d63e7421e91991f463db40468f1503d63e746508f9b28e61ccc3778dad1f420d7c1658eb4811b0ac40468f6d21c63e647d18435078a438c7cc84911f3e02341e9827d1f361d8c0ca82c484fb09f47d043d39f423db48718f991f4610d41e4d08f1d6909f61f9827c878b1b3c2bb8f9b0506147475a408da1c63e647d1843504f63e8413382791efe023475a43c387f209e475a43378d361b32151c2a307a63e62151c3c1054611d42b08f9905063e841e18279055e0ac47b686fb07e63e6c0388336878715847cc82b1086e3c521cdc0070a5614d4548438f85063e82151c427089610fc7ce82791eda3c547cc85551ba24874399912f09ce3cdc6fb82a31f0d09f67d18f6d04fa1bea1bdcfb100e2117464a83ed0c8a12447cf435f9f46476421e8f9d03d609e47b6435985560a9c15482991f463e5c78a8f870aa20d6421c859e86b315441e5827d9c6e10d47cc403b808200ec0238e9e84eb09d413e8a70866f14644ce8335a25e095a184d4f307550b6e560832518d10b463b591fe8593052c10e808923d1095e5a382d116c60b2412b949d13b90b265a382c904ad0b4e14382ba85a3095c5a382d3066a0b4453942d384ae0b4c5b38779168d0b4e5a38257096229cc19a86dd043e0eb45a9865716d1095e12b8a7305b62d1c169875484af2da416d8b6b117622fc4ee830906822d1c1298b090bc6039412b836f06e60c5e38a948e86132d1c599830906462c72184cb6905b613d44ee42db96ce2dac5b489dd16a612d45398b47095e2d8c0a580c305a70cbc58e42d189662dac164c331163909f60968133152d09d60968131163501d602a8565293601d40a1427387b21ea41fd41db909a19848b282848307013c0c1902c8317062c0ed8e28807300e4a32424181aa016a109c4ad08ca15720dac461206d057602781150f6a4d1a08cd3a928710406095837d03b9032601382d5052d01a6124828480bb0a6c153869f0c120e3416f80c925aa01cc0ae869d0d32090403481ab118a107c1248101031a259c2dd83150c8e0174142410188ce1692034c29b054e1a7c304838d01924b5499e81b5055a01cc0ae8f35067a084c911833d05be046408088330d22219c0ca828304de25f490f8461214211447aa8a3d1eaa3fec8a88e6f21661ccc39d87371e6e1c343ff8069167e27ac7ac8e05257a3c2484b83f3214501a67aa88b104e627ac7ac85a70f7a4074034909e84e7398c2d09031092e3e2a109cc85080906ae28c822e819303240aec38d250d03260648617036a0ab422786091e6a057462e846b08ba50fc329415d836a0ab4227838d0d3a182416f92d5035503260da82ad089e1a7434c8609048203240ae84730a320e342d240c9836a0ab422786090d3a1a6412082dd245a009c41580c8836b18241c682df003243e20d5c027084a1fe429681b482bb179c209895080e70e44139860900e60b6c16f815d03564cf400f8229119e114c009833d214212da039d201035e01cc139833d2182084a139c01f0151033e49081dc80e706bc90080cf0aca156404b8609048208a41098115222a04e405689050e4601cc1424213853a24c2084d0cb291d033e00f923e80eb187c00fc76b07221b94084821300ea007c9bf809712562014454401f80ea084c372911900a6185430b8013019e09ec02a83c5012e099c4d586a1134634fc2c1867f003e45dc1f4844f08e1033e32e8213012e08a403a82b50dca061444394151672))) (q (q (ReplayFast.packedGroup 6 0x196c0c040f181e204dc09c8a53000e46f425b825f10b208fc0fc9201113103c609b813914a6001c25b82d101e207e423940f1896e001c42c80f108e50b4652984b7255e14ac0e981b105a249f4a33452ba55e0614114800710d6216c3b988270a5614d429b80af230e468c8ac452f8de20fc2296c0ef10d5148e1a08852890f14bc243442b8856313a0b6c15702d9109611a8724808f1d7c2124039808e00e219dc02706750ea610f83a88a3f158c32c451d809e1d421cdc33d0735146e0b889208a1323c44ca4507846e25ea11dc23b0a3d1416362907a8a07049479e450187663202089c23b022513661b791f489a3175431c44cf899e1bda252c20d0949133602787988997236c18a835e898f14c425983ec895712ac7db84911f8512ae24b8e22890f14f43048976890709742f98809017244948f082b481870224a7281f5018505d6104817515ce13bc570447785823df2210c42104ad0a2e31381ee84132b3455f89c304462b8c0ba8ae7150a082424185568413270c54280e5157e088c571820901fa43243c584872325082623b8ae30b1e2b9403f839f150a11dc1908ae313862afc0ba8ae70da618fc0b08487236210fc05c824f054e099c104828b2259121e0ba8ae709070dfc54c447795c6270c55f817515ce1b4c42087890f1a1e2c3e58717100e2a1493d87c128ee445c1fc8ae508ee4b0c34988410f1a1c5c3e0807f087e0a9c82a4477950a2afc1118ae302ea2b9c19f8aab15320dfc2ab83f7236e12bc56e4175957e05d404b89c304132b8c12b8a9906fa46543c588070f0a44943c687170dc22a142f18817222e1f04129858500fe0a14153820882eb05d41a289c302ea2b9455f8ae3064211dc0098257135e1e1489287890eca2a641be836d27360bdc56e82c12282483c542417588ee2b3455f832115c6270c00e8adb0026095c44684e715be1a040ba4477957e0c843aa8ae0884304fc210446d8ac6493a225ced515fe0cc455240a78642090c1778404814b43d405280a710ce38a21e1cb8b25c23092150ca1b145503b609c82b301da0f0c22582a117320cbc5e1444b89de2a3a1e1c24f0096006c09c846d08ee03b415984ef06420f0c2258795142d112e1908200878728ec100c0e504010a8627780ec8403223ca47858507861f72076c24f009e012c00d813908da11dc159832104021b8407682a101ca112c21f84830a4a121c1b784a3a4763d4a243c201049e012c190804f003604e4236847701da0acc150843f0dc2039422584830a4a0cbc614448386de2a4c91d8af906fe2a7a21fc0e504461b84a2e85570f0a16141e1d1250d4a0a12150c2230dc20a8453e8a89151e0dfc235945d150646cc54342a1865e2e4c257846b17222e2c1648b8e81db080409c80ed13d20cbc4db40ed8402006c09c846d08ee0c8400c82a11372272c19186e9045612bc23589bb244a271c4e08881138a52aca7180ed04a61f0c3ad82be8543093c02780570096006c00a813908da11dc37081bf084e0c8400c832f0652284450086e9045612bc235863f244a16445068a0711020f0c50582a106310806127804f00ae012c00d8015027211b423b82b3037e109c19080190402281451d8a35137e27bc19286d30dd208ac257846b143248942c88a31145622041e18a2f29560a860a583d901da0a84138891d1c6a1a1a100c46d0272006c1008a81177a2ed4257846b17760b245dc4201849e015c025801b002a04e423684770c9a0acc190839d0bc610fc4428acb11122b1455e86d30dd208ac257846b244a16445618ac107862adc1ec87f129c619d448e8fcf06721e0c10085530b7e1dbc31786330e6110fe072824f009e015c025801b027211b423b82b30642049400c821d0906112c3698cd7196612bc21f8cca89070874072832101fa14944a48b770dd208ac2359225194e2204a55806704a642fc97082af2315112e2f187110e2e4494409844b057d11de159812508ee2b1c5df8a3719b6087407284ef19a612bc657843f198d11de1598477065e087c5ca8a1301ca120c1c78c52890712bc615843f189111de4e68afd15422a2c36b837f28ba1e343c18477095e11ac56a8af129c62bba23bc4ef15e911c69d58ed515420cc457d446d82720acc30e444b84a60a142c285f68863178c07285f301f61c5c40985670bee1b6466e427da2c6190c99d41db83b609f2217c38d0c390c9e19393ad17420c12193cb9b17120c9c5e0427d98de30741938cd883b7321c479401b83b6351c0ed83210096015c127801b002a09f4217843108ea112c09c84b10c3a339c2c8891b21ae478c1b9444b8862076c24e443188ea09f4218842f0642076c30e8057009e093c00d90d7056a086c8178f54886310c4159813e885f10bc218c1db0c3910be14d82af03b60c840258057009e093c00a8691072204fc21784b10b2210c41468ce68863162421884fb168910c627d8b1b06622d7a217c42f086213ec5a58b7b06622c92218c4ed085f095c2788b9684fb0c84025824f050a005413286f103b70c840ed866704fa0054025824f050a099431d853527da013c00b86e5066e06348b2868323ed09f600a81db0642012c1278667050a243413241db8cce18fc190804b00ae013c092824f002a0a14129866508ea12d4257827d03b6177409f842b0566532c452845f08a6) (ReplayFast.packedGroup 6 0x45c9c3400d9e9e3fc484585ab001a40ac05a85b9265641fc2fe85b3009638b4010806b277e47dc804841b1ef916ce48d9285277d003600685ada65641fa2d5c1eb2109169e13b905a8b4b4ca4202459fa5e60f122cdc51b03b916667aa839e8227313c089441980ae10620fdcd0303be2d7400f84ef1a15077e2788d02833b02e407a81df033a07ea236c22301ca11b22bed19f07e215f48d545798dae088c1d5878d0f061c5c2f08a25105e20d492b9315017a170c412444d918211321bdc07d06f514b62e98284880b1014175c1c7011a0bd41758fd488db14b4a2e4469831e00c61a1933302e212cc01887870336055c2c8403188da12d42398475087a15e43c39167000e11a435d86c1250600c487c457982e22342236c46d00ae01f486d446d8af212d400384b324461e1c239843d08da43e42b1860902e200542f3886c8af308341a18171033500c600a8017003200c213ac27503b915de1c981a303b90b3e9fb82ce8a2b2b4c5ad43fb95f250a456542df9e5e10dc7fe42bf81120afa14bc56307f50a5614b829505bd12ee4d38789103618b2029d00b084e3aec155846f08a2117494184bb00a610dc7918f431e8e3a8c9ae8dd08977109c2378ebb20161174141804d097610dc28a44bba0160abc75d900b084e16b423a80b308463164141845d08be001c03f84bb18aa15da25dc4bb299515de0f2912f13b62d145af87df160d014e75d900b084e3ba4832846f00a61e9c39e935905563f7a026c2b11e820aac7ef829f204a0abc82a804d1dd21664399873b0dde1c342bb8427250615e48324599a6824a0c832457988de3aec029c45108ba4b6c82f404d855e41541588f41053e0aac141906504de40947ef93410e761c342bb8579084e014c2af804d1d7611bc23a85ad0166118428c851708461a240d383c48af3109c02581911c5a3aec9c7806b08ea16b4211851918b22122026c2b11e824a0c832855f055e415414f82ab204a3f7c0269447084e15dc386873b268115de01f9202809b0ac47a082af20aa17643b581cd04ae3aec22f846e80634594018804d05090b161628174865315d458c8a6b06522c522bac57514de0c8c5364575865e0c94597455da6c6318c2ae45718d0248522b3c8450da914ae07285c111f614ac3c24561a7d604b40988b2486970d2c4119254878b0f14046455d9fea2a8a2a9c2230432278a2a6c0e70a8f178489191a0806f00dc7b845459a0a13c45af45279d720bb476f450da0160cd2285c5e30db217da264c13f031e1bca1f5c38d23c50e1e422818c869b036c44542bf844a4e742648938852304fc5c0808c851f01f48ab41e783ce0cda12dc88300fa347212ac4a107d50706009920c821b15b412a40bf8efa350a032c07d045205b4454809300c9027e09f88fd011900063708001065202fc3c5945d0296088c1cb80e504b60d3404f40bf81ca1b848648757100e14943e082bf24f6159c2e28008813f0004197828f017e1f24389809e817f000437087210f96027c86487170f16204c0e0945c813f0e5c11180e502960cbc147824b013e449415f87b9046e0ca429291e50f8202fc040838724621d143a190d1052244e42938c430df2258c086849a870f18cc2b8849e83830e5c11180e502960004197828f0496027c89282bf06521b8493d825d0ace45843a7874b0f0243a41c392d1038205da147c6e10e221e1440491e528ba49ec12e80c10a1a4a92000c0e50dc2178c111884122fa48e447d918f01061e243c285c501121da489282bf0ada00242ca92170fe60004285417d851e05f229cc38d22a5093605680b508d1048e0aa8122801f1554126871b0e76003c386843923bd0fd61fa8ee11dc50fd61fa83f920a114d62b293248a671104234453181ca085c86183810a5b1e3421f8717242110c610b80c1086114ae892890705790826529820889a3178436f9226897717542e884d1115614c216bc55f05fd0a5e29e82d7052d04ee124922b132204ea1f6c36b1ad616aa1f5c3eb07da14dca574419822a492c03e81428237046c20c41e180fa08a40f04395902e481c15e42d180fa24d213eca530f3e09f4087c07d021d09f613e8a5318360b4466b833d18da0d0c66a876707163232168c39104fb01f40f2423f991e0b4209cc13900fa19a425e41ad88ca11ba09cc07d02721e7c257826d107904e603e9354826f41fc80a808f1de903c625d90a680fb064c03e40dd84fa0c7203ec1ad01e2007c11f81410c9a05a40c8807d26a20ac450a80dd055e0aac01d80c51ea604e409b90571dce416c107882482733fa47f88ec512b63faa09bc1ad047e06440789351142a037406282b105ca064409c81ad142a4d440a09223084e34fc37d9371208503161ca891a80fb01f41148007026e04e40628818872b3b24177808680fb03c40a08229030a007c6dc855b0cca064409c80070a56526c055877d072a099ca35807c8a5706440d6828522920ad211fc0f1047e12cc00f81370272294c0038c5718422e646178c4b0dc6089c9ef84db188a314407781b110d508fe277823e85a330741ba8c0a847f294c60d869101e2050464f8a11026e04e40038c2909ca314c6269397036214b461f41f986621d52078c0f10c39060622e844e81bb467c0ad81370272001c03d8ecd01de0372078c1370272294c00380f10122)) (q (ReplayFast.packedGroup 6 0x11fc649847501220644049847f0dd612ec0c382af07ba09bc1a084b3053e065414180ff10ce02842bb81a30a3503fe2af84090c120c1c170826b01fd0b8610385cd27860fb4170440988120b5a25dc47f0c39121ea76948e88ff176423a4325929614ec1978325143111de0208fe888b34ccc261891a88af090c082444791fa15849b4896b06a21f84a14875521920bc43e08173026910e606d822e882705c422743678026086c2714139946604e2188c22313c101164d584128073178c2954037808a00e401b42dd855a174c4d5826d055a10e41b380731be60c4430482dd25ea1a0c33086cd0dce12fa1b3c683053a0d9a21cc6c908ea12c46f9932904da450494041d185d23e42003c00703a10e1e0038386852b001c14a4437800e157221ac0070acd00a6003802883cf001c0f34425800e121a078c00701e1106e0038aba8827001c2c142d1800e0b42050c007014100160038004836f001c0db440d800e26c2205c0070e5d10260038b7c880f001c86b43f5800e3fd2077c00701dd0f7e003892481a3001c06843d5800e2fd21e4c0070a1d0ed600388d28373001c0dc43a9800e22ba1a5c00712750c3e00388ee860f001c2eb42f7800e216213ac007108909ae00385e684ab001c36a4239800e1ad210ac0070cf5057e003815e841724f4176817883f72d6c5839001168907c6303940e83a3157c91985e7066d00be0e88ef5005e466477f402f83a23bd43c381d11dea07c421e8ef9005e3a940f58ec483e300bc752843b03a23bd48ba83e283bf050c05584c883a30744762849703ba01d42488efa83a30f0494181d1084e1bec48d8491092e077a0e8c02f25060f04752843709220f8c37d81d11df500be8718ef505623bfc1548ec5250610d437d8497092200bc0efc1dd250a3bea0ebc3b122022d92017cef721c600ba0cec7ed07c505e61fa904f20960fdc76f4139827e09d2054ccaf0272342c615819d15aa05e4054837f03ad04e665781790026067456a813918560cbc148419d82f212d4054417983f602a60548b5d033a05e40ef419d815204e4a0b829082f330ac6578a431a124e6c2588cf8815302a45298179033a340a0bcc0d70152294c09c822900fa05643b691bc8153505c68480a91a1612f425f8caf02f20dfc61541798272269c25d878518ee449485084f904a633942358cf1226a2f3209cc13906de470c657817903e212d456a41f1827205e41b78c2b03af224c2578cf882f334240eb8d0b0da230ac09c836f064225fc10a8a5307162b546578c970262087c1d484f90cea082c0bc945513be1e14314862703e2152c3bb850706ad08560eb8d09185604e41b7832116ba04cc6578393134e139c3c48cff0eca11dc17b41d79a1230ac09c836f0ba60c840098b5d02660e346578c972812269c10c81a10f121e3460f84fb0eca1e0c05c8ce505f621cc051846b0486290c7fd844f19e20ffc073884f08ae116418386af069506763aa8cae82730c840ce8b5d195e04e452987551a0504e656a8caf185604c40ce8b5d042a077409c81d6842b0dc41bf8c970306342a0ebc21f033a2d7419083a50f1a1f8c0eb8d030dc64e720ebcc59002633fc2728d0a833b30ac0ce837d195d06760df8c2b026648340ee418380e649120b7c12502d60672082d283050903de0a4863103de17fc187409d8b7e0f22025c07d04d5010602090e31e490106999804b088e10f421381711d8a02e40ee804109263fba025d17523323fcc05c81e520fa104a020cff31fda3c9404e804b08161034020845109820034a418019091a122410a8e4e809703dc7928fed013a00d43d787b121f6012c0828fd7091612642508feb247a4a0c00640f780c2018c7e4858d1fd5012e7f683b50dea08d411c8fc91fae16342458feb093248f4138800c8083168404e83b50a9600d4205840d08a2130412a943f1fd63f5c031856b0472041437c85010e5a1264824400d8306010482d80f703ba012c05c800c81ef03dc0b741838082169a07bc04b01ee10f405c804120b6174c13b8408801b174c00640f781ee012c05c804120b6174c13b800c81ef077402580b90082416c2e9908b1d4e0794209404b9e9e012c871907e80d704e40c1404b892e0774154804120b6174c845804b00d5010607b907f0082125c0ee416f892e41fa07bc0f72332422a07bd0e3008207747a78ea703ca10ec12b843d210a1e1c203404183ae1e1c20d908b01ee2cec842804103ae099c80c82a91e9e05bc487846508c60f54227847487ab145c28c84cf277d05be83f85510b4202741da8efd00c208d401a908312362d943c986ef1e6e1bb42129105081a11fc2fd849922aa422207bc0411dfa075c20d908b04ce406403082a91e9e00d472d83ff0aaa03d407b83d520fe0ec42a884390b562d944b7879302d205bc37785ad21061bfc1ef85e528f2326c90945ad864211747ff8b768b5701042d983d587aa075a2aac5ad00823bf40eb841b2116099c80c806105523d3c1e085b30e15106e15581d780823fc40eb8f4f001a466483f84370b661bea0ebc2b10082422c03592a320fd01ae1e084350b6601aa0e8d28512350106020817120fe197c2489088808301040eb81d10e3a38b2020c27902e241fc7f885551e9e01040df800d053e4cfc815873b0e1a10dc702406b8df63fc2025c3c1277e) (ReplayFast.packedGroup 6 0x14bc0c241df84ae0fbc8ba842f03be0fc4200898c81bb067c529825707de45d425a8191096215f406e81df04ae45d40969283010e13f4198838d1a4d077e096837d030b4a0c48d40dd832212c41f7857d033e45d40c28a5301ba077c1b982711235077e0c280dd032212c41f7857d033e0f748ba8a5307261a440eac271055e0a6c153828c83570b940bc419f896a12c451e414981ae014a096c12d196a32940a48cbb176e27e465c4149994a11d425a8bb7145a04b465a81750296067a096c475095e32940968649145a32ec0ea92f504a62edc0728753197104b66528c6708ea04b41048149145a2edc0cfc0e5077604c4068412d945a2edc0728c6708ea329412b84b102ea052409683ba824f31e412c80e50342067c1ca4123800a4742068c0d11632048c27e8c208247034458c8127140a077c6088005060a037c60e86d90b1e02e409184510356039c051844f07fe151a0efc1f11822077c0688b1901be11440d58c1d09ce124427e84971832308410d800510e60c142c782ad1ec63c7420e813e83e330440ef812301a22c6406f8451035630742f08a0501ce139c27e8c191842086c051800510e60c142c78f5704e6110460b91810962147417041df81a22c64093c4f11835048e87580de81a3034454a8123024e305c257859c824f034454a80df140a0b2460840df982a067400281df01a2037c50280d1163200146108c1d08d6049c60941df800a077c610846b09f2304a0efca95024728146088c1b0112048c60e419d982a30441828c1d140a2e2407285e328ee06a44098a950e2e034458c82170f2203ec60d80c108d6304a068ca5301a1049e91b8b8881a3049c03f80d108e9049e60e8c1b140a048e24380e517110346188807d0452066c068837a81bf2c6460d84f7184102de2c4893d0d0e072412b40a1831e246202cc01b0ee101160938348800b4a0c00240398dc200e2002c61701be08e434c8059096a01140028255003e19a425780a1216e0f14082826304c2164405b8b7681bf037c21681aa81bf016425a8045000a095430b801f0dca1a8402e865d0cd212bc2a183870ef60ab414d81050af64474050805b089e07c47aa831f073d028605183ce80b311cc00282550c2e09d433485430d060164050824d1819028644a810480b309d448982d7000a0954334865d07da0ad42a186810d06011430b801f020a094c44a826125b2028406f820711a20f4402c81f1016f246c49e81cb065102862998474808b0954002801f027e12d416b846910620d0c259810504a6164402286990d061a0433f933d030a063c2ad82b5118e037c1038059018a0fd422c4059815213640fd84e709e233f2022c00504aa007c09f8343020a12d416b88310dca1a8402e916722c900163c382a70c2e095430a86e50cba001402286a10af608f2022c2a70dca185c30a865d000a19a402c8255003e1b043418681008a02dc0508123216e250c25781f109c213c419441238d821b9434186690c2e0a9c30a865d000a007c12a80590d02011405b80a1078a0ca45bb82a900a102de334865d0fb612341e282a904ce0c641948b7700a3251406740458d2e1a0c36082a70dca185c30a865d000a19a402c805104aa12d48ae88d109660e6c85b88550552099c14c8045024602dc1f48472816f131c65b845d016d0166028801f03bd014615386150c2e1974028833704d606aa028c6e50c2e185400b801900b20154028865d000a15a412a801f0c9a1a84340848d095610d40ce88e71eaa44cc12b8f19124510d602c86150dca1a8400b80510c2e113c308845d04ce01121fac651086a2ac212ac453003e315422385430cfe1a04341865d066e05c433486170dca095425a84af08d609249c7826f1c52239c3ed859f07ea166212ac279003e315422385430d021a0c48986690dca095425990b704de0d0442a84050ca210d4558859a84ab114c22386170cba0954489833725061854372904704de0112229c4471226197419b92830c2a185c3728473095e09bc9878044888f05c433492830cba185430b801f04d606ac4d5836f00ba111c09f8fb1049209e423984af04de4bcc2cf831922a211141928b770d86226c370846d272e2e3a223c6170c2a09ac4d64085810a43ba21ac4f12852007c3aa83510fba4494223851309b62c8c340836f0869111e19089d706462cb431f91ab27fa094ca4993f8886b0b5c4cb442d84ea150a204c22914a6518a203c9491469001e00381aa87db185c21a411d80ba04720dac5d3080d02be05781b487bb01f426643d383fe12921ddc21d162d0ee634b8b3886cb0a742294213841a084a1a7ca6306c90d2e1a5918c8623294c23a834300fa0d3430e4307869a11d2173c0a325850b869b48fb685af11d42ec807082130424a45429f87760d3c18883d280e301c430e423d855614b2038c1ab0cca19742d494cb08d6174c03882ab020a08f42af82d7264a0b8415782b100e2324c332865d0b52532c14f90bf281d0b8615582af0ba6141420290ae85af1994216429f8ba601f4114819b01a20abc674409fa876027a0f8c08707b5071606b81db127a05e425582e7253506ae239851708de176416b40ff83560842050c6470032009c130884a80e3028423f8475055e01c491583b9038a0a7c89d84470aed01c623f80a100da01c40f881c48143)))) (q (q (q (ReplayFast.packedGroup 6 0x284079809f027a264c23880e50bc6205c3ac91250e2e1e1407e919300fe4da41f8893d15ad03ce050822d0ed9028631f864904be07dc2b18565007615642a4831504a60dbc009813f106e14840a18169045a064402c857d01e6028445e8427089e00cc14d83ff0376094c34881d5078506ee0d580a9042e08f4a3e81bb16be276c4288b44835706ac764423d815251f410b81bb262a329c9708bb4842f085c17286fb1dbd085e76384911d9506ee0dd891d0766018c2b58403104a25bc38083311ff23ff47e892c108f632a20ddc2e50df6172c825403b83ee15942b185590a92097c324836f042e004c348813f0a4205a41168191028601642be80f3117a001c2138087053600ec06381bb07963f7c2e5905e842f18fc009808d04de321404f829107ae10fc4b541f78c7e190c30f41cf88764e9a0ddc79d0f2e1cf43ff81bb1cc641dc9ac8fe68377293481341a18cae29da080c01304ae0f9c0968df3215605d41b6849d011a0684156878902021c8487282dd1861068692a94591a4505463d690f4828b014c19a41218242335451c8cd9028a05445a791d5234633141ff84d082a304842788cd4828b11d4090c1211976051427d8b4e829f016409f41458242004c66e84f919750486090840f19b9048666c846b198a178451c80e7024232441cc868100262d3c10b81a10bb2086c1b780d1028a0ffc62192130f761f0c3938719026628e40098b4f042e028c3738cd9198a1784073896d12d2073c05e80bb196207dc0dd8169096233243bd86a3029e054437c877501fa01fc49e83390326021a0ddca3901ce149456441458bb2086c051949e82430484931812103761a3426b83ff068e33745a1823d169e257412a82fd2459048666c812119ba32ec0dd868d14722f042f180e5246e09745a78809224a0af4143838b06d504860dd868d028a1b9c8c083eb0a7249942e885d50c2604842e7826b07924bca12aca39042e33643698bc101ca48dc096846b198a310c2a682a325c251e43e187b925a21c64404874301f6496c86892a4847b28e466c8287178244dc3ac91250f062024621825d198a08e6235812c84671a741a9420f8622012a0bec22323220e9207bc20f1a0e03dc56c817d096a34320becc2f1966291c1078d0701ee2b64258939b19f503de07b8239196503de07b8a47015232cc37081fa81ef32cc0548bd10bc6291c4208785224a205c3c4876924721b841ce821d130a260c041917d0a9615b42d1817d0c9a002407b920a82fb30bc52380a90dc221043c48d0d057231ec5e885e30f0a449440b8253130a260c0be8cfb22820b04850881b0eca04c432a808f05f1083e659820f15b208cc11cc32f185d08ce3aa8cb2841f144c03c84db1a0206c428991c106de07820fdc21f075a1e24390889f231d0096098832f004907de2ac87ce83973ddc7b48f7505863dea001cec9123624f4456892702f2072c00141f198ae171c62941eb800a1b9c11d41dfa276187a0e4c4612785028603e80a081ff062407f41ad88ee3fbc24a81dc81c7038c07e419f844603e407d91e50112039c543418b958a09f45a54185950209f4582417f845a061208bcf3105da3c42063d0651fca41dc2fe8f4681330764226404d807e0a0c003403f807a001c0cf8fdf041e0134833803f037e02647a08053039a415414d90250b4613f46ca4099853a0ab4052902520aa109c220906105961a4c04682c31c821d240639063207a0d1c26081171ab2184c13790a1091d00fe01e8007033e00fc7a082ad20aa0a74812804d20ce3f7c1078693000640f41379013013207dc220905f03160234119849302fe0d1c831873311d6356204cd05520ce1a4c7ef906120360b2c3a4808d068e4cf201fc03d033e02e402981ad0536415401e819f009a419c3498fdf007e083c832933f1dca1cec39c87370e1a1e043ff80cb11b202642f7918f07120e1417a82e9068e023499e903c835b02e40298fdf007e0134833929f2049067e13c8006807b05c4003c0071dd200f48cc8ef2807b001c774803d0f0e3b0a01ec0071dd200f48718ea2807b001c77481ad21c251cc39d870d033e3b440038ee900ae023421d803c833f001c774829b053a3a8c0d6819f00ae10ec1f1419f9d46067c0d6c0071dd210f40f58eec833f001c8708ee8833b10cc8f3403d839200f4702414388d60162003c1431de6157c2068071000a001c24886071ddd050e0d6814300ea12447774143878206740d6804f07821244777819f022e1ed40a141ad87823ba424b808c833f4a0c14282a9050a0a6477484971dd23a8c76885510b7a2cf40cf87090ff63d420cfd109011a3b44751809b22c20d1c99e8edb254e00bc153819d9d8604147518ee90bfa51cc3998f3704e2021c7398ecd25be3bb20c2c15900b2066a06ec835263e172c4ab4059832606148ba83dd01ba014c25a846f045a294c30e819d1eaa118402c419d836a035a0c2d17507ba037402984b5032206140ce8d470c3a162434f85d5123648fc1718178833b0fbc25a84b10a5d0616529822d032212d41ee80dd22ea014c0ce846f08a2351c30e85890d0e06d40c2419d835a01620c2c305033a490c19580c11629037625a84b101ba0c146188c23186e27e45c640dd94a6064425884b50a2e0fbc0cf80dd03be06146a3835327da17a20c2d17506e6) (ReplayFast.packedGroup 6 0x1e2c4038059000a02841824059a286019c190805900ed029e4d494ab050a02965318ce88013178c11186e1075621742ab87850a96002415b405980b2027e1828067013e41aa051d2f5050a1ae43628112813f28445c980e518a6019c1908c290ea6094c8de40599422314c03780d10dc230a49cb8c3f00ce0c840028c570966311c2728c4d08222e4c2f1846d00b214d48b3406f800a2ffc0a08c9e80c3205c030809b006a049a033c06f18a6284406886e100ce463a037cc2900de314c5088089153e0d0c04f830480df314c508806f000e2e4c2f180d10446210404187850b0a449440b8253050a0a9c3c38c29005622441fc8a9f060a4154168800517fd027e068884101461e2a037c0a5013e01bc62340a59852314c18291dd103e028e40380a1a8ee2e4a04fc4b300ef00ac54f406f80fe013424c84b9096e0644046849500de0c342888bf680df314c50887d10f1e2104068402b942230a40688c530dc201bc5fb8067005501be5c98a111852314c068808902d2178c4728253206901665fb828900b1019e0728b9280b318dc24c86d300ce0164604406781a21b4c508836912ba0dbc143945d239a2e4a02cc2690f0a28442b980d0804f0344370922301ca178c013800100b247f481d81f11869016606880591852308c279800501ed0006013821d01ca178c001807101a21b840008059185e308c91b848128f645f42f68b1b01720dbc7a9832116ee094c115916d0906298ca5540598a4a20e45c1400181a21b8400180270c9a03942f191fd01121494015918f11ca1c44864832104a644943c584af226e51741b7800108fa24445f940018b8e0004625402782ea03942f180d1000a088c0388aa5058a1204279923728f602e454f8a6b06de2a4c115848322da0a641a7402188ea000c03885e3060a1b6401385f51026202440a8717224a1e3c06891370b825184a2e802123ca0a1c24e844b06de04d454980b9090600ee115834f22d9009e16281a923f900861d0822314a626e2009c1a709164bcc1e982070492019c1ac40038dce004c01d8005004201bc10d86a123c619fc33e8059050201dc11d861f0de2158c0138df305ba1fdc13f9329013e08b41b389090005027e037803b0dce1a840138005047619f430f856300ee004c02c821b23fe058c05c8321013e03341d18305170223f44b586d901ca23ec068409f800a009c0108100804f00ec03780050dce1a8433e861f0ac608ec03b80590502478c10d802100260ee415a8027016a02c405690091eaa095c8a8827f0312014421086fb1e3101de0e0805980260164258813f0dce0164258803b00de478c010801300ee1a8433e80050476187c1dc82b50ac602d44c0850c80ef1b9c02c84b1007601bc8f191ff0436008400280131be647240b19329020220842bf40598042027c02c806f05ce004c03b8df30076086c37382a923c61a8433f87f7250608b400286f106ce4ca448480a5000501de010809f00de1b9c01d86a10cfe478c4d5800500ee08ec15a407788de08b42ad8c0d02ae061c12682990b2101be2ea806f000a187a037c0a1004200ec8d385d3000a1b9c009867d1c9e180c304806f0be2028c25e87ef00ed028e0da807788de11442e9800505620aac03b8145080a0c9c92181db01be0a9418240a1804211bc2ea86810142117c9f7826a814317542e881e680ef174c0a48540804300ec2ec81eb0146176401d821b00ee1b9c4d580210962242c28c91ff24c611ac00982b501a6036405080a70326235c06740a7842a001448c876d2356035c1e240a18042028c2ec803b043601dc15a80d901a6085405c86e7135612c448592830a3247fc931846b000a004c0508321123205b43b68cb722e646ac46280a7080a25ca053d1510956029c94d40a1814202dc0798b4f09ce333a079cc7511ba4f9205bc6e1016e31d432b88911cd6274a05bc0b7144e288419e88a6816f486c47d40a18142154c0b39255251a1e34315871717c2479452b40a1977e331c51b8cc319b20394a7183d90c561d32010c03b0a3217648ff86e70436498c2358005002612f405080d301b20aa40af80b7023612b408c83df1916041401083b5250102de766811b0959028605185d90076086c03b81eb056901de0a9829d089d00ee157803b04da001401d807700ba20f203bc6e700760664258822d03824a0c03b846b055a4b0c05b80a104ee016a05bc463223e0d4a050c46b033212c462781c1002602dc51e8f5508c206244a681b880ef00ec258833d289608ca01dc6e7007601dc25a84b101e60284235944b06a603ce02e91628143004c0508077045a1b9c02c82e7096212d41a9818702a209e4237836f08ce117c0d38f55078a076c9218bf1064e1b8423640a180ee016417386e7096208b425a817f22ba23440cd81550d32017494181a710ee07142cf4077800a01dc01d898b154501de009836f05220f5c09e83a50f16201c09f808d07b600144b5947701e501be009814e80770b9c01d800510e6028437386990af6004c03b814300de01ec04383db045a46fa0a1c03b0dce1a648b240f3a6d60c12050c6e70d3215ec009883104c901de37386990af600ec132803b00ee01bc002851903362a8a01dc03b02ca056404fc005097900ee01d805d063500ee32486470c7e094c1b7801304be07dc2ac85630076)) (q (ReplayFast.packedGroup 6 0x41cc419894081bf43e49618517000611ac1e682fe81a70b5c04240d1969a02e458240cd99b62f0c05cc0e5090d02de0d881e080bf03d4125816b0206017a05ac0e1263102c610e83b729b502b6470948e81472c44050c9e5119a232c18b8b7e80eb000c03a409f801a0fe43c3905481332764a1489e0810b11cc0c084748107012c25f408188d62f6a03bc2f303b901d601585f880cb000ca2d4059880a0002015c3fd08e5009e002930d077d007601389b5003a000c27e89d0803b272c00e89d1004e13dc4da401d8006272c002801c804f00ac00289d1004e0162015c0271396007600e89ce804f000c4e88027095e103a013c065139a171c0ba80db138e00ac4df846b138227141ec85e109ca272462c802707ca0ffc22a87c30f1e0264076931680cb01944de8675005627343698695105a201c03a925b138901d623584f902e9019602c8b4302ea019427489c880cb06bc1c5868b06ca4c3202cc4ef139500ae4df837f0001009e07883e480430cc427a401d8c9a144c25f400181a20194015800300b20084000807514a611ac00e8a9b272e2d0c549401d800200ac00e830500ea12bc23580270042019403b837501020b245a18c06810300ac5a18c0480ef0004015806500b20084370808908d6020a03ac02100b21b8403280770102022403a8083a72e51743c68717085101d60408077004e008400e830500ca01640158381163e0b242578074810300ac00e8305096a01dc010805900ca00ac0018a9b026a4e5a03bc0770001009e000802b0006009c2358c44804f019400e8305004200ac00184b5154a0b242578c4a800300ac00e830500b2000c01384b500022e62013c01d060a0164015800300ca02040138b8d09fe2c02040c059003a0c140158a530102000603280010055020627c8b8c80430074182806500b200ac0018081004201dc61240218056000c02c86e100ca088c2f080e7004217dc40988150e2e1e3c07d945d01720dbc2518a328043008454b8915122e00ac0018c2f003a0c1402c86e100ca0184a2e8a331ea62d0c040c0271715018607385e10dc2088c1cb878d0f0a1e2c38b8783100e20d422d925b010215ac2e185bf2416165433887f303de1bbc31783e0804300ac163801d80ca0164111802b00060084030801d184a1784073808302d2294c58d8a33218620bc50f878d017a1c5c3c188352342116c20187011e6e13ac0ce408380ca008400e8c2500b2178448a891700c219343708223072e2b5c54b8841109e020c4ab917d0f0a162c2c385bf090a48f487d8673051614a200ec0210c9a019402c802b000648640428a9b003a4e5c530832115460dbc09a8a93153a2aa40b2822b2142183c494883a810b00ac529805900c201942c78021044612c403a8a61163e0e042ab8b8e80eb019461e884316410186010806500b200ac00180f7188a48645308aa50962312a010c64d00ca01640158003004203dc90c858f154a294c5958061059e10c42358c3a80c300ac001802100b2019407b858f0446155c5cc402180b21b84032802128ba1e243c5881b100e01842c793910d5e193a030c02b00c2294c58d84ff08d6308a030c4fd152e245448b80590dc20194010945d0f16201c3c28777224a1e3438b8075180219d45c585e30a1649ec12e87c1236207a440b82690b1616fc040806106a901d654b805900ca00841a38b8b0dc251743c588070f0a44943c6871724f609743e091b1010a44da010c64d00ca0164111802b00060e040108b1b1ea6294c5a18ad723fa42b45c540218702193403280590056000c90c858f0042294c167850b101a206c2588679164100861c0806500b200ac0018a6b15262d0c0108a7c80b301d402c407788d600aa03ac02b096a00ac0018c5b00ea2c9c1c0806501522a8404486d704460c245ca407580ca02a455080890056000c62d86d7045601d419084450c7e2e540b087c121921e2ca2e836f047e131419d841b196e03b49364075815200ac55080650112000c62d86d703f501960158003142e019427c8a0880cb01d4032802b01a2000c50b83751686280a032ca13005601642358a0b0bc2281c2578a0d07b201940a5842701a2087c0018a170da60eac3c4878d0f0a1f2c3c187770e06127c24d94e308aa07cc5a186a908f21f941ab8a0280eb00ac0018a1709fa2752033c0030b5d019602c802b096a26e202cc02b0097000c30e402b805613bc03a8067160200ac03280d106a21f9c3c7822705ae012c86c8a171eb6036ca14836f00b20ffc20884d11889012e068800507220c1492a832100960aca03ac02b09b613b4277806700ca034403a80e5044e178c1a8848710ae3ef408487dd006a152c8929247226d01d616b89d5142e282450786b70722060c1a680db09aa49342b8807523ed01be19082d1050a50ec19282a9014d019e278802a80cb0344015838f00de019c550802b0dc6284c11282d728520dbc1a887dd0fc21f9c89290c90f1e0eb419081db07362e5407291e50f8202e403f806527f601dc0fe820722ba4a0c051895504a60b4c15a407794262e54072926522a61a2c143829301920a5415d825104a60412037c02b09de001462d406780561b8c5098b9501ca40ec054405983620794269825b089d00ae033832100562a7c02c806f013d01666148a1101a2088c62986e10756) (ReplayFast.packedGroup 6 0x18405540578006003c000812b003e3b5407694fb0f121c8427e89ff289a2f42007c00f00ae000c167808100e6086402f4073800203b44e981e3160d017e007805700060b3c02f84fb17b2000c4ff80ed08d62f749cb80f680bf03b4007805700060b3c000808109fe017c4f981e31789017e07686e106620e9c3c5880708d6017c4fa898f13e1017e07686e106620e9c235878d0e2e1e243b28785072e078c46f88e3178e289441a80dd00e6017a040c003003e03b44fe8b1117d613fc5eb85790101015e00f805701572f9406280aa80af000400f80ed066202dc27a8056816f0004007806180c22f2a02fc0bb017a017c17d407383e60cc437081c311f5018619880ed0dc201849ee878d0fc60d4444889fa80c31de4586400f8002007c076806114a601cc058859701860cc405b858f001d030e0638be4816f007c529807301620e4405b807d069a2f145e484dd179502c60558be680e7294c000801f01da13bc5f289fb03c62f2a030c001003e03b400e8a8d03c62a0a02ac0730155007e02a84ef00c2015400f80d502822a3c079875480c30154002806109de2c4a030c4f100ab03fc0df80ed01fa03ec07c864d00aa2f2c5e288df11c6294c5a1846b15060084071947d0ae60184101878a80ab03fc0df80ed01fa03ec07c805511f223d406d8a89016203c205ac1bf01da15cc058c78d0e2e1e243908223016202d406140db81fe03ec5e980db0686043a02ac0ff01fa03ec07c80ed14a603d4104846b16862a1c02a802081eb03b407e86e1011203d207fc0ed01fa03ec002800127ee03fc0808257160e4e5c2358b0a820313f407c40ff81f213f458640fd800227ec07c84b5003a087c19792530f121c8425789f70262439207dc4f901f300145f3800501ee27fc25a8a8f011203b437080f583f603ce197800081e3494c00040ed81da2fa40018be301e213c458740f181e22a2c0768be900062f8c03e834d09da2f52078c0ed17d2000c5f18169000a01ca076c6910c3a19a40768a8b000204c4197807081db1a4407680ab17c6294c27e8b0e81db12d434880ed161e13dc5f140ed8282294c06a8be281c700842b9878d0e2e1e24390846b161611ac47488ed178e088c21381bf14a62a1c0cf8525018602d407140d5804213bc5e180d506e2000206ac4ef28522f0a055c0ab01a903a62358bc6804303a45d8802101562eb40768b0314a629fc4f68ba324322e92076c9ed175e00845d98ba309fe2e9c1c080e9176202ac0788bac80432ebc0748bb113da000c5d68021174503a607680e881c707d407a8176816b05cc094812f01fa03e407180b481db000c5d980f3160603b400040f397462ebc4f6838109fe2e9c078cba5272e11ac5d440ed81da03a60748005176503b65d1800314a62ecc53f837f112612bc5d540e989de2eb206ac4ef17d5031e00280c581aa01cc03e834d09da2f5a039c001018a015c11280c70db62a040a68b9b00e613c45824073812e09b4540800127c62eec0399140818f2f04062c0c5018e03562788b10818b0314063c2b30ea9031607484f114d102ae02b84ef17862fa4010c021000101ee000812b066601c6008808c80af27f400081f913dd01561ba9396809f171c07b401b88ca11ca008d3330022006c16b808508e611d423280db027e063c463401b8006004403d861c8023006c02781110022015418082a7055204fc76e822b281d013e00893390037004409f801b072216bc00d838b03a607641c8801102760abc1568125020a4a0c30e890d267a216c460864d0cba099462080ed00ae001c0298087009d006e63e801100020494941842b027e230497280970c3a2434038864d0cba38b408282650156047c20c815d01da006c0038053009d02ae0928c4101aa03b402b82b523ee001c0438f7d009e109c820404f818e013c7f093c91fbd028e039802280eb27fc1bf89ee8033006416b404f9ff6031c37d881d20bd006e06292ff014500469998011015601d425a82d70326099c03e88310a421974002890d04ca459c08f933d009e0d6c43593f301c2261c00d805281c30b5c230844e80eb064c055807d1062019430e86f1096e09943f780751bb100460008193032202ac13880e1022a01f453190ab018a3b24343829b26924ca44568927068e0042070c08702f2028c15382e3123502ae0c8819325060a1403e818f0156255206cc54b12dd028e0d5808680f712bc00183ef121a0fc2028c0170096016425b91510962005c941807b08e6114416b8ffb050a091c3998f37014601444a3893d1f6a39cc99a8fb280a305a400b84b1250600dc03d82d71ff6028c06c847508e645740ad828f2352014422083bf09261a4484d92ab21250146069805123d63c0a06cce231f6d028e05183f90955028e24b93831d7901ee258847502b60a3c1428017018a1874739807b01a64bf414e80d921b6257c30680a306620f12051d401019d00660018070802f012c99992c3087a083c0709283096e056c00084b721f2006400b87870ac6147c378861f081a0c3c30482131e660bac0e380ff037a077c14380a306fa1832051c0f10b1e028c3df40f196ea2de2070d3330f0e01040ee800105da147c2b1923f0926411201fd24100b1003e0df82d702d208a403e831108ea41dc06d926d1e8e1024046807f04f200fc7f28495001e))) (q (q (ReplayFast.packedGroup 6 0x6c121803300223cca019c001006601540358427011e1bec02e405580aa0002019c01b07f231f40194073855a008a02fc01100ed0176000801b00ba0ba48074023850209b400580110ba6000400d80290102008c04580730bfa017a045c01b0052149a040c029059a174c1218ffb0002006c03990b30e761e6c040808f181e528408b408180363d2c84e86fa80e7000403980670ba60212039c01b0052082a005d0e300150156047801b00aa0bd407540558036015202fce9d05da3a82011c01b00521d82005c26d0502000400d80110cd216bc001802300e634ec00b8001002201dc2a78669003616bc001802302d200a412190a90ba64bec39d870d011e41a408b800b2586109c02f80cb05ea140a03bc01b005200bc17a82e91d6501ce02380490a7a180c2d78003031a0186334946b28cd006e30480490035017e0ee8f111f0a07343d240498246392a015c00308e9006e024828104da00042e9802b0022006c33485af00c2507c499910b023a0a741a28189019e0bd402f86fb039224fa02fc02900bd018602485af00060cf47fb405f9f063edc0478eb880bb00a409b401b802201241408001005600a412189b300ba18240cb833d00ca006c4ca405d809219a40414049802200ac0008077011a0bd424b90548057004402e85af055a090c014810500b6182479a805d005611d4237832d0a2e14641c9885b06ba142443282d501dd00ae9a486091e6a0124054824300520414129805d01ee003c22783ff25c200ac196846b16aa28fc2988ca68057017423986eb0056118422f84cb118a017c087853e80bf01743758609045e0e2c02f84be80934a0c3048f3500024d240248061055a015a030c02908ad015e2c6919f0b0212a4253821304221464042404980521af2023c51f000a23fa019c24300ad00a60b880110066000403f8243033200a414e82ad04de01644618077009a023417a849520b100a6019826f0052019423a402980660664023806502d2000403f8029011a0bd4099861d001e0d3404c80e502fa03440c540298066066400c8047050601940ca800101a6113c059847308c200a446292290d86035a023c0330332090c25a804700920a74156826f034a107c02c92870282009a023c033096a43b41418033096a09bc23a8243008e00647fd90b30e761c3401984b3096a0664000807f237a00144868df900e6013404686fb05ea36dc14d8061010101ce2598005121a37e4121804700323fec85987350fea19340cc800105de0b9417981dd00c201b47c8928b1f2501860028db9121a12d40ca8f010d0a150c07085ea806705c49488083006609bc9c7824904fe090c0308049053a0ab4714841f05b20162030c03300320a0c1218ffb04de092413f800100fe011c859873b0e1a001448680731352507c202829b012a11d42578df900c2022a04ac39f010101ce00c82431ff6011c85980051b72243439a87f50c9a4e3c124800100fe07fc10683d3095201cca55932924da02547aa9269084502560ba8257025a164ca42408ba0660132019c083006607fc137824904fe090c4d4808b055a507c02c403384de092413f8243006602541568059283e26a44c5407785de01da04ac0330106022e00c828304863fec02390b30e761c34213800f04de092413f800100fe26a4002941f121a101414d808100c201d42578df88103000403f804d011a0bb40998f3b10c6407a03ac445064a02e4270406d848617244a0403384de092413f80190002090c102820d00da50e401985a500b20ad43458f0106c2428425e80050a86243425c846b0bd500ce141826f04fe020c00c82431ff601b404a803321661cd43fa820d049219341bb8665000a0f4c4868db9095201cca55852306960d7c235940680e7000403f82431e020184026808d12820bb4945903e80c300043618b7680bf19742a185b10d1d015602a81dc80af015c17a8caa80af07440ee405585da403200fd1bb010d003e0078055025a007c00184f9178501560078bb5003e000c02a800f1786103c4f784af096a2eec540814b043a536c38f805f01ce1c0a02ac057001e007c289805480bf11ac5dc40578262000202ac18502660002010c63f067e058419d841a803f0084277801e8043003c5e1801f000a003c06289ef177e52342c78bb4803f2ef4007c01f001e015c01089d316224864583402180be109c02a8003001e007c03a80611202240c5f58bcf168602d4010406180ea015402f8427045601840018057003e003c76a80ed29f61e343c187170f121d9410f8001072e48645e880e9105e289462188350b8601ca03ac01f001e3b54076807529f5017e00f800f1daa03b4a7d805f00eb27f432b89f080bf0154001800f003e01d427c805e80eb007c5eb9219178901ce0b7921d05f5018602a8003003e003c000837f00ea017e5f5921917a1015602b801f001e3b5407694fb0f121c840b48055000202ac586817b00be1e240308073003e003c0b48081016209b40514081803e003c0b4805501da02ac47a88f90eca3b5410f8001072e21fc1d784430d5e18a42c5809d0e664d640f64073803e003c0b480550156206c3b28001012e2f9c1188bdf10420b04098808a80c3007c007816900aa03b405580010dc20ae45cf405f86e20dfc01081830161015e00f8057001e05a402a8001037e) (ReplayFast.packedGroup 6 0x4e002827900260064017801507f500664f38bff016a0bc418182be8027001413c80130032279c04480b4803309e40028013002a006456284f714dd006600e82210dae50a455791b128ba2bd420f840b005246cc20a8aec802b02240b983251c4a0772009c02f06fe279c5ff838301a1002e0058083005a004c941801100b2008c00a8003001612bc24593250272010400c941f12a601a200cc0211ea600ca009c02705360ab400c8023001600b4023801315ae0254045807700fa026c2a88ca3037e0f6a009c011002a000c005802d095e4a0c4868519002602aa011c023004f037c00a4023805a0044013802304de002c0008011005a017c4c58ab280470a0c0008011002a00b4257802b016600c401182f100d6028c1f9806c8063005428c84af0016092400882ad053600c444e832d03621ff405540318022000c1c989a5091202aa015c003121a37e2013d283050a02b42c680aa80470184033800c802b005400584be802b0054005802d00020044011928300b20a14304802712a600e2013c01100b21824024865d25060a1400282d702c2009c01582410f3e004415a8db900b900ae07b8b61233a077427b8514804f004402c83130c120124941800505ae02b47668475273211946dc91270a8601741b184390569008e000864d002a003c005802d055a0a6c013802b250601dc045807101020b5c03e801121520a1495780bd011e02642a580230766209403180b1008900ae270832504021112013c00b005a009c25c88210c120122013c02d055a002c013838b0972034c6ec4027804e001403c4027a50618fc0168161002a0b5c0058285004e0e2c25c88211bb20a5c156801100b60bdc02b4027802a00b4142863f02c20ab400584b91042009c002839321620122013c2d7010a02b200fc47115ee02e4a1e4015802a002c137802d0492004402c9035283d0056005813b04de01fc007802d002a01d40b8805e802b002c01690348017002c25a800b000a00b400a8011003e01e41148105121a46fa00ac00b096a005200fc00b096a002c01680110966005400f928300b200141428db9121a18248cf887b0159007e94184b3050a007c8cf8229006202b200fc4b3050a467c0569223000a10f41228392802b002c008802d04de06541a0801500b20014332865d283e3c04943910b27860504013846724d216da00ac00b032a024c0488011055a00141d482ad0016024c0488019072606dc4339223015e104a005c04b0002004400f8015050601fc016826f005600fc8de80592216002a015c0a9001e178c1ce8cbd003200b41b782ad053602ec015807d011e01340398043011601dc011858b0b0e0ec45b282350b461e4c04e8828805702a483c8331017228aa00fc065003e0054137800f050601fc000802d032a00f402c803f237a00ac780941f12ea02ca01ec01504de003c03f8001005a014401e91bd00550146156801504de003c141807f0002006401691bd00560214059402b91ee076c05c9242803f064400ac011250600b4000802b050a005401f801f0b1a014200ac02d00560a148ae8019055a005402b80ac802b43e48e88015084a45e2015c065005a000400c800f00aa0b4405b808d026600aa05bc0a920f202dc1008a4480ab019465e800f005a00041b780bb016e02342048054816f02a483c8331016d02f6047800707ee026205dc0a9196211b4522400b81ae002a033c3f300cd02de1008a2a805b174c140802c80bb017402c40b5a81a0dfc1be8a7a80a709e43c380528017002c45c40b3801624da058c00b11a902b60058ec88157002c8a840a380163dc204cc00b1fc102560058fde811f002c7f2408b80163c8a040c00b1d8501f60058fe680ef002c7e6407380163f1a036c00b1ee501ae0058f7880cf002c7f54061801611da02fc00b0cd90176064883f0b490026191800880a7001c006905d131241544cd80d8807f004401f404f95820c8c55640478016073c16f402d84fe00b2020c01103c900b63348067097e0d0c0168a5300fa0c1c30e402d8cd2020c00880470002010401683430016017413b89b3096e12848a8402d84ee00040238041064209b419e800f0b5e00ac09981dd005a177c14e81b280830c840208343002d010600587870082013c05490e3056a0a1c007802b06fa28ac0568cac808f00441a1800b00a609dc0238ec900ca11d4239845d293d011e025861d008e158c34e8c4f017e1034030405380ba014c13b836f000209b4156805500590176001874080a70d0c0058053015209dc1b780010c3a1a448ce829b026615147bc858b008e4b0c21e81ca80ab04cc8ce4053800608b4018861c809f000c1168a330062005a01cc61f000a188201bc37f06e228a2016c00b1ff642a47588f671ef63de47878f71005a2d92019c00b035900ae05489db00722d12014c01d02ea030453d84f314e9008e213802b0037013c054400b8002002c011801100364a0c03640238016006c121805500220004005802900460ab401b40298066006c014800705e63aca01bc243005200dc97d873b0f3600040198243005200dc2a7801b00a60bcc7898f9080a740f4029810a80ab004402c403385ca0bb404640238486002c0149283050a006c02490f90a6e180c00a8265104246d406f84b8801709b414080010016008c039805f0002)) (q (ReplayFast.packedGroup 5 0x47fc97a401980160a9c002800304f200b400382d1001e0004198837d280202845bd400d8006002c15482ab054e09e40064013801609e4153802d000e0b44133800105320aa4155801303464c3400c8065003725845ff401986620c8ca018341020d004e032827b04f21e1c006c0851235001e005802d00260064003809707b5001e016800b054e0004009801904a209ec133829905520aac0038f5316c200ec00d400781ee02a479f800d20ba408c80880070f0e162c2df82370ada193482a81d70bf6186a00dc0f70016000414c82a71ea60dfc98684de800f09e40038f3f001a41748088787006a006c086905480332ddc56b80050039004e005827b00020a6415482a704f200b400c80030026001c00a801f011202d401d83bc803f000c4f3803b006e28ec1bc8a2280270064001801300160944133802d086d0066009800b04f600041538279005a088400f8007002a006404b80210046101c5648449158d008e1be86c7034229e2010c2210112008451c807b13b100861be86c713ca195c4f14019801609e40168019003f0884009800f001600041538471003e50f457b85e301121e4456488a111460c5ca1483711571004e005824f001e09ec000829905520a9c13c802d000a004c257801d0042001c00a80230112009c51d8a67004a296a011c0b500460ef2013c37906fe279c51180238456188c8b64021800a0084011832f229d008e56583231569008622285e3064a039413c8021005e003404483f700462a9c561856f236e0b6c3e6880704ba08e2011c32504f200bc0448445272e51ec02785c708d605d2010c3830aea08ac76e401d84ce14d4a5540138016001413c802d002600660038019003a2b2c3aa8af8803b0224532875514750066016800b054e09ec00a8279000e003c000837f00320ef42038ac7110a222418b801c80330dfc044864b00e1005613c809f000d004e00582a7000a093c007825104f6099c000829905520aac13c802d0026005400c802115960c8c0538ab4804302241978a3a8033005400582a7000a003c0008019003a00841bf83bd080e2b1c4428889062d008600a800f005a002c15382ab05520a64000826704a2093c009802109de101a010c00b054e09ec13382a904f200b40538aae80330054016800b054e0aac15482990002099c13d8251001e093c0098279011201ba00ac001001e001400a8019003a2b2c1e38af880330cbc66b80cd147500560058001054e09e401782f1005a0aac154829904ce0944007824f002600141bf80150606006400e80b9158d006649c8147135201d200ac00b04ce0aa4153802d09c218fc18e80a52955) (q (ReplayFast.packedGroup 3 0x99c13d800702d20b44001800500a62d842ef926500224572002c00300160a9c016800704ce0aac0068009000a007406b400d84f212d406b80111909002600582a704f200b400382d10002000c5b0802f01ee003c127825104ce0a6415482ab001241e406b84f308160f544c384170a7d0026054864d06820a840048cad09ee2d12001c00b04f20a9c016800704f60aa4155800300ca00340028017010a021a006c00b054e0a64016827b0006005413c800705a2068c9868bff0eaa006a001c00b04f20a9c016800705a2003c13d826700020aac0098003000a0a7c00b800d0032007447b81db0bc61e44090830a803b) (ReplayFast.packedGroup 0 0x2c14c82a905560a9c13c802d0002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30441 : (runProg 6 (evenMask 217) (s30441,get4 s30441 0) p30441).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1.H2 := by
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
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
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
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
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
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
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
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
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
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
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
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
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
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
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
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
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
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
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
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2519 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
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
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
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
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3898 := (m.poolC true [11] [16, 32] 0 1 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3922 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3939 := (m.poolC true [37] [16, 32] 1 0 (by decide))
  have Z3958 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4113 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4115 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4181 := (m.poolC true [13, 59] [16] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4329 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4337 := (m.poolC true [22, 38] [16] 0 0 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4339 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4353 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4361 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4363 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4371 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [25, 28] [32] 0 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4381 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4383 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4545 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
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
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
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
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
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
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 20] [46] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6171 := (m.poolC false [17, 18] [46] 0 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6263 := (m.poolC false [18, 36] [46] 0 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6403 := (m.poolC false [24, 27] [46] 0 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6451 := (m.poolC false [27, 29] [46] 0 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6471 := (m.poolC false [27, 40] [46] 0 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6521 := (m.poolC false [29, 51] [30] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6606 := (m.poolC false [36, 40] [30] 1 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  intro h42 h46 h84 h86 h88 h90 h100 h104 h106 h108 h122
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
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
  have u40 := (R u104 Z2030 104)
  have u44 := (R u108 Z2242 108)
  have u110 := (R u46 Z2348 46)
  have u49 := Z2507
  have u113 := Z2508
  have u58 := (R u122 Z2965 122)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s30441 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3814,Z7262,(R u1 Z3 1)⟩,⟨(R u79 Z744 79),(R (R Z4813 u72 72) u90 90),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1873,(R (R Z5522 u90 90) u100 100),Z1873,Z1873⟩,⟨(R u49 Z2932 49),Z6270,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z146,(R Z4068 u90 90),Z7695,Z146⟩,⟨(R u88 (R u84 Z1014 84) 88),(R (R Z4955 u87 87) u96 96),(R u88 (R u84 Z1014 84) 88),(R u88 (R u84 Z1014 84) 88)⟩,⟨Z2099,Z5623,Z2099,Z2099⟩,⟨(R u127 Z3153 127),Z6594,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z406,(R Z4361 u87 87),Z406,Z406⟩,⟨Z1344,(R (R Z5088 u87 87) u90 90),Z1344,Z1344⟩,⟨(R u46 Z2372 46),(R Z5782 u100 100),(R u46 Z2372 46),(R u46 Z2372 46)⟩,⟨Z3351,Z6840,Z3351,Z3351⟩⟩,⟨⟨Z593,(R (R Z4580 u100 100) u120 120),Z593,Z593⟩,⟨Z1516,(R Z5191 u120 120),Z1516,Z1516⟩,⟨(R u113 Z2636 113),Z6030,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3602,Z7057,Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3863,Z7412,(R u65 Z25 65)⟩,⟨(R u15 Z765 15),(R Z4836 u72 72),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1920,(R (R Z5541 u90 90) u96 96),Z1920,Z1920⟩,⟨(R u122 (R (R Z3016 u90 90) u106 106) 122),Z6406,(R u122 (R (R Z3016 u90 90) u106 106) 122),(R u122 (R (R Z3016 u90 90) u106 106) 122)⟩⟩,⟨⟨(R u1 Z212 1),Z4113,Z7794,(R u1 Z212 1)⟩,⟨(R u86 Z1108 86),(R (R Z4976 u90 90) u120 120),(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨(R u108 Z2217 108),(R Z5706 u120 120),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R Z3227 u110 110),Z6718,(R Z3227 u110 110),(R Z3227 u110 110)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4404 u90 90),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1394,(R Z5109 u90 90),Z1394,Z1394⟩,⟨(R u49 Z2514 49),Z5813,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3434,Z6902,Z3434,Z3434⟩⟩,⟨⟨(R u15 Z621 15),Z4694,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5441 u87 87),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2706 49),Z6090,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3644,Z7115,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z3915 u87 87),Z7575,(R u1 Z42 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R Z4862 u72 72) u100 100),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u104 Z1954 104),(R (R Z5563 u90 90) u120 120),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u127 Z3056 127),Z6470,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z262,Z4158,Z262,Z262⟩,⟨Z1235,(R Z5004 u96 96),Z1235,Z1235⟩,⟨Z2295,(R Z5728 u96 96),Z2295,Z2295⟩,⟨(R u127 Z3254 127),Z6746,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R (R Z509 u90 90) u106 106),(R Z4458 u120 120),(R (R Z509 u90 90) u106 106),(R (R Z509 u90 90) u106 106)⟩,⟨Z1430,Z5136,Z1430,Z1430⟩,⟨(R u113 Z2536 113),(R Z5870 u120 120),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3500,Z6972,Z3500,Z3500⟩⟩,⟨⟨Z677,(R (R Z4741 u72 72) u100 100),Z677,Z677⟩,⟨Z1712,(R (R Z5462 u87 87) u96 96),Z1712,Z1712⟩,⟨Z2756,Z6139,Z2756,Z2756⟩,⟨Z3686,Z7150,Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4006 u72 72) u96 96),Z7644,(R u1 Z91 1)⟩,⟨(R u84 Z952 84),(R Z4896 u72 72),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u104 Z2007 104),Z5589,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u108 Z3107 108),Z6526,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u15 Z302 15),(R (R Z4330 u87 87) u100 100),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1287,Z5025,Z1287,Z1287⟩,⟨(R u46 Z2352 46),(R Z5756 u100 100),(R u46 Z2352 46),(R u46 Z2352 46)⟩,⟨(R u63 Z3273 63),Z6809,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4534 u96 96),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1491,(R Z5156 u100 100),Z1491,Z1491⟩,⟨(R u113 Z2573 113),Z5978,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3559,Z7014,Z3559,Z3559⟩⟩,⟨⟨(R Z720 u110 110),(R Z4764 u72 72),(R Z720 u110 110),(R Z720 u110 110)⟩,⟨Z1789,(R (R Z5496 u87 87) u120 120),Z1789,Z1789⟩,⟨(R u63 Z2814 63),Z6199,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3761,Z7229,Z3761,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3826,Z7290,(R u1 Z7 1)⟩,⟨(R u79 Z749 79),(R (R Z4817 u72 72) u90 90),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1893,(R Z5528 u90 90),Z1893,Z1893⟩,⟨(R u122 (R u113 Z2947 113) 122),Z6286,(R u122 (R u113 Z2947 113) 122),(R u122 (R u113 Z2947 113) 122)⟩⟩,⟨⟨Z159,(R Z4079 u96 96),Z7720,Z159⟩,⟨Z1037,(R Z4962 u87 87),Z1037,Z1037⟩,⟨(R Z2131 u106 106),(R (R Z5653 u96 96) u100 100),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u127 Z3164 127),Z6618,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u1 Z420 1),(R Z4372 u90 90),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1356,(R Z5093 u87 87),Z1356,Z1356⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z5786 u100 100) u120 120),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3372,Z6854,Z3372,Z3372⟩⟩,⟨⟨(R u108 Z601 108),Z4604,(R u108 Z601 108),(R u108 Z601 108)⟩,⟨(R Z1526 u22 22),(R (R (R Z5420 u87 87) u90 90) u96 96),(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨Z2653,Z6042,Z2653,Z2653⟩,⟨Z3616,Z7071,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3874,Z7432,(R u65 Z29 65)⟩,⟨(R u79 Z785 79),(R Z4848 u72 72),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u46 Z1929 46),(R (R Z5547 u90 90) u100 100),(R u46 Z1929 46),(R u46 Z1929 46)⟩,⟨(R u63 Z3023 63),Z6414,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4136 u90 90),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u88 (R u86 Z1114 86) 88),(R Z4981 u100 100),(R u88 (R u86 Z1114 86) 88),(R u88 (R u86 Z1114 86) 88)⟩,⟨(R u108 Z2224 108),(R (R Z5711 u96 96) u100 100),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u63 Z3237 63),Z6722,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u42 Z463 42),(R (R Z4411 u90 90) u120 120),(R u42 Z463 42),(R u42 Z463 42)⟩,⟨Z1400,(R Z5113 u90 90),Z1400,Z1400⟩,⟨(R u49 Z2524 49),Z5823,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3456,Z6909,Z3456,Z3456⟩⟩,⟨⟨Z643,Z4708,Z643,Z643⟩,⟨Z1629,(R Z5446 u87 87),Z1629,Z1629⟩,⟨(R u113 Z2727 113),Z6102,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3652,Z7120,Z3652,Z3652⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z3974 u72 72),Z7586,(R u65 Z62 65)⟩,⟨(R (R Z887 u20 20) u22 22),(R Z4870 u72 72),(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨(R u104 Z1963 104),(R (R Z5574 u90 90) u120 120),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u127 Z3063 127),Z6486,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R Z271 u22 22),(R Z4178 u120 120),(R Z271 u22 22),(R Z271 u22 22)⟩,⟨Z1248,(R Z5010 u96 96),Z1248,Z1248⟩,⟨Z2314,(R Z5741 u96 96),Z2314,Z2314⟩,⟨(R u127 Z3260 127),Z6755,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z518 15),Z4478,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1452,(R Z5143 u96 96),Z1452,Z1452⟩,⟨Z2541,Z5907,Z2541,Z2541⟩,⟨Z3517,Z6980,Z3517,Z3517⟩⟩,⟨⟨(R u46 Z689 46),(R Z4746 u72 72),(R u46 Z689 46),(R u46 Z689 46)⟩,⟨(R u42 Z1730 42),(R (R Z5468 u87 87) u100 100),(R u42 Z1730 42),(R u42 Z1730 42)⟩,⟨(R Z2776 u22 22),Z6162,(R Z2776 u22 22),(R Z2776 u22 22)⟩,⟨Z3716,Z7177,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4028 u72 72),Z7654,(R u1 Z104 1)⟩,⟨(R u84 Z999 84),(R Z4906 u87 87),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z2029,(R Z5600 u96 96),Z2029,Z2029⟩,⟨(R u122 (R u108 Z3113 108) 122),Z6539,(R u122 (R u108 Z3113 108) 122),(R u122 (R u108 Z3113 108) 122)⟩⟩,⟨⟨(R u15 Z314 15),(R Z4337 u87 87),(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1293,Z5030,Z1293,Z1293⟩,⟨(R u46 Z2356 46),(R Z5760 u100 100),(R u46 Z2356 46),(R u46 Z2356 46)⟩,⟨(R u127 Z3296 127),Z6819,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨Z565,(R Z4545 u96 96),Z565,Z565⟩,⟨Z1496,(R Z5162 u120 120),Z1496,Z1496⟩,⟨Z2594,Z5986,Z2594,Z2594⟩,⟨Z3575,Z7038,Z3575,Z3575⟩⟩,⟨⟨(R u15 Z726 15),(R (R (R Z4799 u72 72) u87 87) u90 90),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1810,(R (R Z5507 u87 87) u120 120),Z1810,Z1810⟩,⟨(R u127 Z2849 127),Z6211,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3765,Z7238,Z3765,Z3765⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3830,Z7332,(R u1 Z16 1)⟩,⟨(R u79 Z757 79),(R (R Z4822 u72 72) u90 90),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1899,(R (R (R Z5532 u90 90) u96 96) u100 100),Z1899,Z1899⟩,⟨(R u113 Z2956 113),Z6311,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u84 Z175 84),Z4092,Z7739,(R u84 Z175 84)⟩,⟨(R Z1048 u22 22),(R Z4966 u90 90),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u46 (R u42 Z2141 42) 46),(R Z5661 u96 96),(R u46 (R u42 Z2141 42) 46),(R u46 (R u42 Z2141 42) 46)⟩,⟨Z3177,Z6662,Z3177,Z3177⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4378 u90 90) u96 96),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1371,(R Z5100 u87 87),Z1371,Z1371⟩,⟨(R u127 (R u79 Z2447 79) 127),Z5802,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3392,Z6885,Z3392,Z3392⟩⟩,⟨⟨(R u108 Z606 108),Z4630,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u86 Z1546 86),(R (R Z5425 u87 87) u90 90),(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R Z2669 u20 20),Z6062,(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3620,Z7097,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3880,Z7445,(R u65 Z34 65)⟩,⟨Z811,(R (R Z4853 u72 72) u96 96),Z811,Z811⟩,⟨(R u46 Z1933 46),(R Z5553 u90 90),(R u46 Z1933 46),(R u46 Z1933 46)⟩,⟨(R u63 Z3031 63),Z6442,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4146 u96 96),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u88 (R u86 Z1118 86) 88),(R Z4988 u120 120),(R u88 (R u86 Z1118 86) 88),(R u88 (R u86 Z1118 86) 88)⟩,⟨(R u108 Z2275 108),(R (R Z5715 u96 96) u100 100),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u63 Z3242 63),Z6731,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u42 Z475 42),Z4422,(R u42 Z475 42),(R u42 Z475 42)⟩,⟨Z1407,(R Z5117 u100 100),Z1407,Z1407⟩,⟨(R u113 Z2528 113),Z5827,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3467,Z6919,Z3467,Z3467⟩⟩,⟨⟨(R u79 Z648 79),(R Z4722 u120 120),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5452 u87 87),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2738 113),Z6118,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3665,Z7128,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z3990 u72 72) u87 87),Z7602,(R u65 Z67 65)⟩,⟨(R u86 (R u84 Z903 84) 86),(R Z4878 u72 72),(R u86 (R u84 Z903 84) 86),(R u86 (R u84 Z903 84) 86)⟩,⟨Z1977,(R Z5580 u90 90),Z1977,Z1977⟩,⟨(R Z3093 u58 58),Z6499,(R Z3093 u58 58),(R Z3093 u58 58)⟩⟩,⟨⟨Z282,(R (R Z4314 u87 87) u90 90),Z282,Z282⟩,⟨Z1259,(R Z5015 u100 100),Z1259,Z1259⟩,⟨(R Z2342 u110 110),(R Z5746 u96 96),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R u63 Z3265 63),Z6781,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z530 15),Z4500,(R u15 Z530 15),(R u15 Z530 15)⟩,⟨Z1465,(R Z5147 u96 96),Z1465,Z1465⟩,⟨(R u49 Z2547 49),Z5958,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3524,Z6990,Z3524,Z3524⟩⟩,⟨⟨Z702,(R Z4750 u72 72),Z702,Z702⟩,⟨(R Z1761 u100 100),(R (R Z5472 u87 87) u100 100),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u86 Z2788 86),Z6174,(R u86 Z2788 86),(R u86 Z2788 86)⟩,⟨Z3724,Z7192,Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4036 u72 72),Z7665,(R u65 Z118 65)⟩,⟨(R u88 (R u84 Z1003 84) 88),(R Z4911 u100 100),(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨(R (R u104 (R Z2080 u72 72) 104) u120 120),(R Z5606 u96 96),(R (R u104 (R Z2080 u72 72) 104) u120 120),(R (R u104 (R Z2080 u72 72) 104) u120 120)⟩,⟨(R u63 Z3125 63),Z6559,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4346 u87 87),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1300,(R Z5044 u120 120),Z1300,Z1300⟩,⟨(R u46 (R u42 Z2361 42) 46),(R (R Z5765 u100 100) u120 120),(R u46 (R u42 Z2361 42) 46),(R u46 (R u42 Z2361 42) 46)⟩,⟨Z3319,Z6826,Z3319,Z3319⟩⟩,⟨⟨Z577,(R Z4559 u100 100),Z577,Z577⟩,⟨Z1501,Z5178,Z1501,Z1501⟩,⟨(R u49 Z2610 49),Z5995,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3582,Z7043,Z3582,Z3582⟩⟩,⟨⟨(R u15 Z731 15),(R (R (R Z4803 u72 72) u87 87) u100 100),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1815 u100 100),(R (R Z5511 u90 90) u100 100),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R Z2880 u40 40),Z6234,(R Z2880 u40 40),(R Z2880 u40 40)⟩,⟨Z3774,Z7245,Z3774,Z3774⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3858,Z7350,(R u65 Z21 65)⟩,⟨(R u15 Z761 15),(R (R Z4827 u72 72) u96 96),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1906,(R (R Z5537 u90 90) u96 96),Z1906,Z1906⟩,⟨(R u122 (R Z3012 u106 106) 122),Z6339,(R u122 (R Z3012 u106 106) 122),(R u122 (R Z3012 u106 106) 122)⟩⟩,⟨⟨(R u1 Z195 1),Z4106,Z7756,(R u1 Z195 1)⟩,⟨(R u88 (R u86 Z1103 86) 88),(R Z4970 u90 90),(R u88 (R u86 Z1103 86) 88),(R u88 (R u86 Z1103 86) 88)⟩,⟨Z2189,(R Z5671 u100 100),Z2189,Z2189⟩,⟨(R u122 Z3210 122),Z6702,(R u122 Z3210 122),(R u122 Z3210 122)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4384 u90 90) u100 100),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1389,(R (R Z5104 u90 90) u96 96),Z1389,Z1389⟩,⟨(R u108 (R u104 Z2498 104) 108),Z5806,(R u108 (R u104 Z2498 104) 108),(R u108 (R u104 Z2498 104) 108)⟩,⟨Z3399,Z6891,Z3399,Z3399⟩⟩,⟨⟨(R u108 Z611 108),Z4676,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5430 u87 87) u90 90),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u84 Z2688 84),Z6070,(R u84 Z2688 84),(R u84 Z2688 84)⟩,⟨Z3637,Z7108,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3886,Z7477,(R u1 Z38 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R Z4857 u72 72) u96 96),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1943,(R Z5557 u90 90),Z1943,Z1943⟩,⟨(R u127 Z3045 127),Z6455,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z247,(R Z4152 u100 100),Z247,Z247⟩,⟨Z1142,Z5000,Z1142,Z1142⟩,⟨(R u108 (R (R Z2290 u100 100) u106 106) 108),(R (R Z5722 u96 96) u120 120),(R u108 (R (R Z2290 u100 100) u106 106) 108),(R u108 (R (R Z2290 u100 100) u106 106) 108)⟩,⟨(R u127 Z3249 127),Z6738,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z496,Z4434,Z496,Z496⟩,⟨(R Z1419 u20 20),(R Z5128 u100 100),(R Z1419 u20 20),(R Z1419 u20 20)⟩,⟨(R u113 Z2532 113),Z5864,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3493,Z6944,Z3493,Z3493⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4737 u72 72) u90 90),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5456 u87 87) u96 96),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2745 113),Z6130,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3680,Z7135,Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z3996 u72 72) u90 90),Z7637,(R u65 Z71 65)⟩,⟨(R Z938 u20 20),(R Z4892 u72 72),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R Z2001 u40 40),(R (R Z5584 u90 90) u120 120),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R (R Z3097 u44 44) u58 58),Z6511,(R (R Z3097 u44 44) u58 58),(R (R Z3097 u44 44) u58 58)⟩⟩,⟨⟨(R u86 Z292 86),(R Z4322 u87 87),(R u86 Z292 86),(R u86 Z292 86)⟩,⟨(R Z1282 u90 90),(R Z5020 u100 100),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2347,(R (R Z5750 u96 96) u120 120),Z2347,Z2347⟩,⟨(R u63 Z3269 63),Z6790,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z544 79),(R Z4518 u96 96),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1478,(R Z5152 u100 100),Z1478,Z1478⟩,⟨(R u122 (R u113 Z2569 113) 122),Z5966,(R u122 (R u113 Z2569 113) 122),(R u122 (R u113 Z2569 113) 122)⟩,⟨Z3542,Z6999,Z3542,Z3542⟩⟩,⟨⟨Z709,(R (R Z4757 u72 72) u96 96),Z709,Z709⟩,⟨Z1770,(R Z5480 u87 87),Z1770,Z1770⟩,⟨(R u86 Z2799 86),Z6194,(R u86 Z2799 86),(R u86 Z2799 86)⟩,⟨Z3749,Z7218,Z3749,Z3749⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4052,Z7688,(R u65 Z129 65)⟩,⟨(R u88 (R u84 Z1008 84) 88),Z4919,(R u88 (R u84 Z1008 84) 88),(R u88 (R u84 Z1008 84) 88)⟩,⟨(R u42 Z2084 42),(R Z5615 u100 100),(R u42 Z2084 42),(R u42 Z2084 42)⟩,⟨(R u63 Z3139 63),Z6571,(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R Z4355 u87 87),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨(R Z1312 u58 58),Z5053,(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨(R u46 (R u42 Z2365 42) 46),(R (R Z5776 u100 100) u120 120),(R u46 (R u42 Z2365 42) 46),(R u46 (R u42 Z2365 42) 46)⟩,⟨Z3325,Z6831,Z3325,Z3325⟩⟩,⟨⟨(R Z588 u44 44),(R Z4574 u100 100),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1507,(R Z5187 u120 120),Z1507,Z1507⟩,⟨(R u113 Z2632 113),Z6018,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3591,Z7050,Z3591,Z3591⟩⟩,⟨⟨(R u15 Z739 15),(R (R Z4808 u72 72) u87 87),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1834,(R (R Z5518 u90 90) u120 120),Z1834,Z1834⟩,⟨(R (R Z2885 u24 24) u40 40),Z6254,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,⟨Z3800,Z7251,Z3800,Z3800⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3816,Z7270,(R u1 Z4 1)⟩,⟨(R u79 Z745 79),(R (R Z4814 u72 72) u90 90),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1874,(R Z5523 u90 90),Z1874,Z1874⟩,⟨(R u122 (R u113 Z2940 113) 122),Z6271,(R u122 (R u113 Z2940 113) 122),(R u122 (R u113 Z2940 113) 122)⟩⟩,⟨⟨Z148,Z4076,Z7702,Z148⟩,⟨(R u88 (R u84 Z1015 84) 88),(R (R Z4956 u87 87) u100 100),(R u88 (R u84 Z1015 84) 88),(R u88 (R u84 Z1015 84) 88)⟩,⟨Z2109,Z5643,Z2109,Z2109⟩,⟨(R u127 Z3154 127),Z6595,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4363 u87 87),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1349,(R Z5090 u87 87),Z1349,Z1349⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z5783 u100 100) u120 120),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3352,Z6842,Z3352,Z3352⟩⟩,⟨⟨Z594,(R Z4585 u100 100),Z594,Z594⟩,⟨Z1519,Z5192,Z1519,Z1519⟩,⟨Z2645,Z6031,Z2645,Z2645⟩,⟨Z3613,Z7058,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3864,Z7423,(R u65 Z26 65)⟩,⟨(R u15 Z766 15),(R (R Z4838 u72 72) u96 96),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1922,(R (R Z5542 u90 90) u100 100),Z1922,Z1922⟩,⟨(R u122 (R (R Z3017 u90 90) u106 106) 122),Z6407,(R u122 (R (R Z3017 u90 90) u106 106) 122),(R u122 (R (R Z3017 u90 90) u106 106) 122)⟩⟩,⟨⟨(R u1 Z213 1),Z4115,Z7815,(R u1 Z213 1)⟩,⟨(R u86 Z1111 86),(R Z4977 u90 90),(R u86 Z1111 86),(R u86 Z1111 86)⟩,⟨(R u108 Z2218 108),Z5707,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u63 Z3233 63),Z6719,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z455,(R Z4406 u90 90),Z455,Z455⟩,⟨Z1395,(R Z5110 u90 90),Z1395,Z1395⟩,⟨(R u49 Z2515 49),(R Z5814 u120 120),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3437,Z6905,Z3437,Z3437⟩⟩,⟨⟨(R u15 Z622 15),Z4696,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1618,(R (R Z5443 u87 87) u96 96),Z1618,Z1618⟩,⟨(R u49 Z2707 49),Z6091,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3645,Z7116,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3922,Z7578,(R u1 Z43 1)⟩,⟨Z864,(R (R (R Z4865 u72 72) u100 100) u120 120),Z864,Z864⟩,⟨Z1957,(R Z5564 u90 90),Z1957,Z1957⟩,⟨(R u127 Z3057 127),Z6471,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R Z268 u22 22),Z4170,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1236,(R Z5006 u96 96),Z1236,Z1236⟩,⟨(R u46 Z2300 46),(R (R Z5729 u96 96) u120 120),(R u46 Z2300 46),(R u46 Z2300 46)⟩,⟨(R u127 Z3256 127),Z6752,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),(R Z4460 u120 120),(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,⟨(R u84 Z1440 84),Z5137,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u113 Z2537 113),Z5883,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3501,Z6973,Z3501,Z3501⟩⟩,⟨⟨(R u46 Z680 46),(R Z4742 u72 72),(R u46 Z680 46),(R u46 Z680 46)⟩,⟨(R u42 Z1723 42),(R (R Z5463 u87 87) u96 96),(R u42 Z1723 42),(R u42 Z1723 42)⟩,⟨Z2764,Z6147,Z2764,Z2764⟩,⟨Z3688,Z7160,Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4012 u72 72) u100 100),Z7646,(R u1 Z92 1)⟩,⟨(R u84 Z953 84),(R Z4899 u72 72),(R u84 Z953 84),(R u84 Z953 84)⟩,⟨(R u104 Z2009 104),Z5597,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u122 Z3108 122),Z6534,(R u122 Z3108 122),(R u122 Z3108 122)⟩⟩,⟨⟨(R u15 Z305 15),(R (R Z4331 u87 87) u100 100),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1289,(R Z5026 u120 120),Z1289,Z1289⟩,⟨(R u46 (R u42 Z2353 42) 46),(R Z5757 u100 100),(R u46 (R u42 Z2353 42) 46),(R u46 (R u42 Z2353 42) 46)⟩,⟨(R u63 Z3274 63),Z6815,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4536 u96 96),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1492,Z5159,Z1492,Z1492⟩,⟨(R u122 (R u113 Z2575 113) 122),Z5979,(R u122 (R u113 Z2575 113) 122),(R u122 (R u113 Z2575 113) 122)⟩,⟨Z3561,Z7024,Z3561,Z3561⟩⟩,⟨⟨(R Z721 u110 110),(R (R Z4765 u72 72) u120 120),(R Z721 u110 110),(R Z721 u110 110)⟩,⟨Z1791,(R (R Z5503 u87 87) u120 120),Z1791,Z1791⟩,⟨(R u63 Z2815 63),Z6202,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3762,Z7232,Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3827,Z7296,(R u1 Z8 1)⟩,⟨(R u79 Z750 79),(R (R Z4818 u72 72) u90 90),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1894,(R (R Z5529 u90 90) u120 120),Z1894,Z1894⟩,⟨(R u113 Z2952 113),Z6298,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R Z162 u20 20),(R Z4084 u100 100),Z7730,(R Z162 u20 20)⟩,⟨Z1038,(R (R Z4963 u87 87) u120 120),Z1038,Z1038⟩,⟨(R Z2133 u106 106),(R Z5654 u96 96),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u127 Z3165 127),Z6619,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u1 Z423 1),(R Z4374 u90 90),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1357,(R Z5094 u87 87),Z1357,Z1357⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z5787 u100 100) u120 120),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3375,Z6871,Z3375,Z3375⟩⟩,⟨⟨Z602,Z4606,Z602,Z602⟩,⟨(R u86 Z1534 86),(R (R (R Z5421 u87 87) u90 90) u100 100),(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨Z2658,Z6050,Z2658,Z2658⟩,⟨Z3617,Z7074,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3875,Z7441,(R u65 Z30 65)⟩,⟨(R u79 Z788 79),(R (R (R Z4849 u72 72) u96 96) u100 100),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1930,(R (R (R Z5548 u90 90) u100 100) u120 120),Z1930,Z1930⟩,⟨(R u63 Z3024 63),Z6418,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u65 Z227 65),Z4138,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u88 (R u86 Z1115 86) 88),Z4982,(R u88 (R u86 Z1115 86) 88),(R u88 (R u86 Z1115 86) 88)⟩,⟨(R u108 Z2225 108),(R (R Z5712 u96 96) u100 100),(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u63 Z3238 63),Z6723,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z471,(R (R Z4412 u90 90) u120 120),Z471,Z471⟩,⟨Z1401,(R Z5114 u90 90),Z1401,Z1401⟩,⟨(R u113 Z2525 113),Z5824,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3460,Z6911,Z3460,Z3460⟩⟩,⟨⟨(R u79 Z645 79),(R Z4710 u120 120),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1630 u24 24),(R Z5448 u87 87),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2731 113),Z6103,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3660,Z7122,Z3660,Z3660⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z3976 u72 72),Z7588,(R u65 Z63 65)⟩,⟨(R Z888 u20 20),(R Z4871 u72 72),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u104 Z1966 104),(R Z5576 u90 90),(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨Z3068,Z6494,Z3068,Z3068⟩⟩,⟨⟨(R Z272 u22 22),Z4181,(R Z272 u22 22),(R Z272 u22 22)⟩,⟨Z1254,(R Z5011 u96 96),Z1254,Z1254⟩,⟨Z2338,(R Z5742 u96 96),Z2338,Z2338⟩,⟨(R u127 Z3261 127),Z6758,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z519 15),Z4482,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1454,(R Z5144 u96 96),Z1454,Z1454⟩,⟨(R u49 Z2542 49),Z5915,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3519,Z6982,Z3519,Z3519⟩⟩,⟨⟨(R u46 Z690 46),(R Z4747 u72 72),(R u46 Z690 46),(R u46 Z690 46)⟩,⟨Z1735,(R (R Z5469 u87 87) u100 100),Z1735,Z1735⟩,⟨(R Z2777 u22 22),Z6163,(R Z2777 u22 22),(R Z2777 u22 22)⟩,⟨Z3719,Z7178,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4030 u72 72),Z7657,(R u65 Z115 65)⟩,⟨(R u84 Z1000 84),(R Z4907 u90 90),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R u104 Z2058 104),(R Z5603 u96 96),(R u104 Z2058 104),(R u104 Z2058 104)⟩,⟨(R u108 Z3114 108),Z6546,(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R u15 Z317 15),(R Z4338 u87 87),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1294,Z5031,Z1294,Z1294⟩,⟨(R u46 Z2358 46),(R Z5762 u100 100),(R u46 Z2358 46),(R u46 Z2358 46)⟩,⟨(R (R Z3316 u96 96) u120 120),Z6820,(R (R Z3316 u96 96) u120 120),(R (R Z3316 u96 96) u120 120)⟩⟩,⟨⟨Z567,(R Z4546 u96 96),Z567,Z567⟩,⟨Z1497,Z5163,Z1497,Z1497⟩,⟨(R u49 Z2597 49),Z5990,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3578,Z7040,Z3578,Z3578⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z4800 u72 72) u87 87),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z1812 u100 100),(R Z5508 u87 87),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R (R Z2855 u87 87) u120 120),Z6222,(R (R Z2855 u87 87) u120 120),(R (R Z2855 u87 87) u120 120)⟩,⟨Z3767,Z7239,Z3767,Z3767⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3831,Z7333,(R u1 Z18 1)⟩,⟨Z758,(R (R (R Z4823 u72 72) u90 90) u120 120),Z758,Z758⟩,⟨Z1900,(R (R Z5533 u90 90) u96 96),Z1900,Z1900⟩,⟨(R u113 Z2958 113),Z6314,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u84 Z181 84),Z4098,Z7742,(R u84 Z181 84)⟩,⟨(R u86 Z1057 86),(R Z4967 u90 90),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R u46 (R u42 Z2143 42) 46),(R Z5662 u96 96),(R u46 (R u42 Z2143 42) 46),(R u46 (R u42 Z2143 42) 46)⟩,⟨(R u46 Z3197 46),Z6663,(R u46 Z3197 46),(R u46 Z3197 46)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4379 u90 90) u96 96),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1381,(R Z5101 u87 87),Z1381,Z1381⟩,⟨Z2454,Z5803,Z2454,Z2454⟩,⟨Z3394,Z6888,Z3394,Z3394⟩⟩,⟨⟨(R u108 Z607 108),Z4632,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R (R Z1549 u90 90) u96 96),(R (R Z5427 u87 87) u90 90),(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨(R Z2670 u20 20),Z6063,(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨Z3632,Z7098,Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z35,Z3881,Z7450,Z35⟩,⟨(R u49 (R u1 Z821 1) 49),(R (R Z4854 u72 72) u96 96),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1934,(R Z5554 u90 90),Z1934,Z1934⟩,⟨(R u63 Z3035 63),Z6450,(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R u65 Z238 65),(R Z4148 u96 96),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u86 Z1119 86),Z4989,(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨(R u108 Z2278 108),(R (R Z5716 u96 96) u100 100),(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨(R u63 Z3244 63),Z6735,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u42 Z478 42),Z4424,(R u42 Z478 42),(R u42 Z478 42)⟩,⟨Z1410,Z5118,Z1410,Z1410⟩,⟨(R u113 Z2529 113),Z5828,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3488,Z6921,Z3488,Z3488⟩⟩,⟨⟨(R u79 Z656 79),(R Z4726 u120 120),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5453 u87 87),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2739 113),Z6122,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3666,Z7129,Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z3992 u72 72) u87 87),Z7630,(R u65 Z68 65)⟩,⟨Z917,(R Z4881 u72 72),Z917,Z917⟩,⟨Z1990,(R (R Z5581 u90 90) u120 120),Z1990,Z1990⟩,⟨(R (R Z3094 u44 44) u58 58),Z6502,(R (R Z3094 u44 44) u58 58),(R (R Z3094 u44 44) u58 58)⟩⟩,⟨⟨(R u86 Z283 86),(R (R Z4316 u87 87) u90 90),(R u86 Z283 86),(R u86 Z283 86)⟩,⟨Z1260,(R Z5017 u100 100),Z1260,Z1260⟩,⟨(R Z2343 u110 110),(R (R Z5747 u96 96) u120 120),(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨(R u63 Z3266 63),Z6782,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4502 u120 120),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1467,(R Z5148 u100 100),Z1467,Z1467⟩,⟨(R u49 Z2548 49),Z5959,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3536,Z6992,Z3536,Z3536⟩⟩,⟨⟨Z703,(R (R Z4753 u72 72) u87 87),Z703,Z703⟩,⟨(R (R Z1762 u100 100) u106 106),(R Z5477 u87 87),(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨(R u86 Z2789 86),Z6182,(R u86 Z2789 86),(R u86 Z2789 86)⟩,⟨Z3742,Z7194,Z3742,Z3742⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4038 u72 72) u120 120),Z7675,(R u65 Z126 65)⟩,⟨(R u84 Z1004 84),Z4912,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R (R u104 (R (R Z2081 u72 72) u100 100) 104) u120 120),(R Z5607 u96 96),(R (R u104 (R (R Z2081 u72 72) u100 100) 104) u120 120),(R (R u104 (R (R Z2081 u72 72) u100 100) 104) u120 120)⟩,⟨(R u63 Z3126 63),Z6562,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),(R Z4350 u87 87),(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨Z1302,Z5047,Z1302,Z1302⟩,⟨(R u46 Z2362 46),(R Z5766 u100 100),(R u46 Z2362 46),(R u46 Z2362 46)⟩,⟨Z3320,Z6827,Z3320,Z3320⟩⟩,⟨⟨Z579,(R Z4568 u100 100),Z579,Z579⟩,⟨Z1503,Z5183,Z1503,Z1503⟩,⟨(R u113 Z2621 113),Z5998,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3585,Z7044,Z3585,Z3585⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z4804 u72 72) u87 87),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1821,(R Z5512 u90 90),Z1821,Z1821⟩,⟨(R (R Z2882 u24 24) u40 40),Z6242,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,⟨Z3793,Z7246,Z3793,Z3793⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3860,Z7351,(R u65 Z22 65)⟩,⟨(R u15 Z762 15),(R (R Z4828 u72 72) u100 100),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1911,(R (R Z5538 u90 90) u96 96),Z1911,Z1911⟩,⟨(R u122 (R Z3013 u90 90) 122),Z6342,(R u122 (R Z3013 u90 90) 122),(R u122 (R Z3013 u90 90) 122)⟩⟩,⟨⟨(R u1 Z200 1),Z4108,Z7757,(R u1 Z200 1)⟩,⟨(R u88 (R u86 Z1104 86) 88),(R Z4971 u90 90),(R u88 (R u86 Z1104 86) 88),(R u88 (R u86 Z1104 86) 88)⟩,⟨(R Z2211 u44 44),Z5678,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u122 Z3214 122),Z6703,(R u122 Z3214 122),(R u122 Z3214 122)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4390 u90 90),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1390,(R (R Z5105 u90 90) u100 100),Z1390,Z1390⟩,⟨(R u49 Z2509 49),Z5807,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3417,Z6893,Z3417,Z3417⟩⟩,⟨⟨Z612,Z4678,Z612,Z612⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5432 u87 87) u96 96),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R (R Z2694 u100 100) u120 120),Z6071,(R (R Z2694 u100 100) u120 120),(R (R Z2694 u100 100) u120 120)⟩,⟨Z3639,Z7109,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z3895 u72 72),Z7567,(R u1 Z39 1)⟩,⟨(R u113 (R u65 Z847 65) 113),(R (R Z4858 u72 72) u96 96),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u46 Z1944 46),(R Z5558 u90 90),(R u46 Z1944 46),(R u46 Z1944 46)⟩,⟨(R u127 Z3049 127),Z6458,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z249,Z4153,Z249,Z249⟩,⟨(R Z1150 u24 24),Z5001,(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R u108 (R Z2291 u106 106) 108),(R Z5723 u96 96),(R u108 (R Z2291 u106 106) 108),(R u108 (R Z2291 u106 106) 108)⟩,⟨(R u127 Z3250 127),Z6739,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R Z506 u90 90),Z4448,(R Z506 u90 90),(R Z506 u90 90)⟩,⟨(R Z1420 u20 20),Z5129,(R Z1420 u20 20),(R Z1420 u20 20)⟩,⟨(R u113 Z2533 113),Z5865,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3495,Z6959,Z3495,Z3495⟩⟩,⟨⟨(R u79 Z660 79),(R Z4738 u72 72),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5458 u87 87) u96 96),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2750,Z6131,Z2750,Z2750⟩,⟨Z3682,Z7139,Z3682,Z3682⟩⟩⟩,⟨⟨⟨Z87,(R Z3998 u72 72),Z7640,Z87⟩,⟨(R Z940 u20 20),(R Z4893 u72 72),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z2002 u40 40),(R (R Z5585 u90 90) u120 120),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u122 Z3099 122),Z6521,(R u122 Z3099 122),(R u122 Z3099 122)⟩⟩,⟨⟨(R u86 Z293 86),(R Z4324 u87 87),(R u86 Z293 86),(R u86 Z293 86)⟩,⟨(R Z1283 u90 90),Z5021,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R u46 (R u42 Z2349 42) 46),(R (R Z5751 u96 96) u120 120),(R u46 (R u42 Z2349 42) 46),(R u46 (R u42 Z2349 42) 46)⟩,⟨(R u63 Z3270 63),Z6806,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z545 79),(R Z4520 u96 96),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1479,(R Z5153 u100 100),Z1479,Z1479⟩,⟨(R u113 Z2570 113),Z5967,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3543,Z7006,Z3543,Z3543⟩⟩,⟨⟨Z714,(R (R Z4758 u72 72) u100 100),Z714,Z714⟩,⟨Z1786,(R Z5486 u87 87),Z1786,Z1786⟩,⟨(R Z2800 u120 120),Z6195,(R Z2800 u120 120),(R Z2800 u120 120)⟩,⟨Z3756,Z7224,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4062 u87 87),Z7689,(R u65 Z130 65)⟩,⟨(R u88 (R u84 Z1009 84) 88),Z4920,(R u88 (R u84 Z1009 84) 88),(R u88 (R u84 Z1009 84) 88)⟩,⟨(R u42 Z2086 42),(R Z5616 u100 100),(R u42 Z2086 42),(R u42 Z2086 42)⟩,⟨(R u63 Z3140 63),Z6579,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R Z4356 u87 87),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨(R Z1314 u58 58),(R Z5054 u120 120),(R Z1314 u58 58),(R Z1314 u58 58)⟩,⟨(R u46 (R u42 Z2366 42) 46),(R Z5778 u100 100),(R u46 (R u42 Z2366 42) 46),(R u46 (R u42 Z2366 42) 46)⟩,⟨Z3326,Z6833,Z3326,Z3326⟩⟩,⟨⟨(R Z589 u44 44),(R Z4576 u100 100),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1510,Z5188,Z1510,Z1510⟩,⟨(R u113 Z2633 113),Z6019,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3596,Z7051,Z3596,Z3596⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z4809 u72 72) u87 87),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R (R Z1839 u40 40) u44 44),(R Z5519 u90 90),(R (R Z1839 u40 40) u44 44),(R (R Z1839 u40 40) u44 44)⟩,⟨Z2912,Z6255,Z2912,Z2912⟩,⟨Z3810,Z7254,Z3810,Z3810⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3817,Z7280,(R u1 Z5 1)⟩,⟨(R u79 Z747 79),(R (R (R Z4815 u72 72) u90 90) u96 96),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1886,(R Z5524 u90 90),Z1886,Z1886⟩,⟨(R u122 (R u113 Z2943 113) 122),Z6282,(R u122 (R u113 Z2943 113) 122),(R u122 (R u113 Z2943 113) 122)⟩⟩,⟨⟨Z152,(R Z4077 u96 96),Z7709,Z152⟩,⟨(R u84 Z1020 84),(R Z4957 u87 87),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z2128,Z5648,Z2128,Z2128⟩,⟨(R u127 Z3162 127),Z6606,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4370 u90 90),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1350,(R (R Z5091 u87 87) u96 96),Z1350,Z1350⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z5784 u100 100),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3357,Z6846,Z3357,Z3357⟩⟩,⟨⟨(R u108 Z595 108),(R Z4587 u100 100),(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R Z1524 u22 22),(R (R Z5418 u87 87) u90 90),(R Z1524 u22 22),(R Z1524 u22 22)⟩,⟨Z2647,Z6034,Z2647,Z2647⟩,⟨Z3614,Z7066,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3866,Z7424,(R u65 Z27 65)⟩,⟨(R u15 Z767 15),(R Z4844 u72 72),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1923,(R (R Z5543 u90 90) u100 100),Z1923,Z1923⟩,⟨Z3018,Z6410,Z3018,Z3018⟩⟩,⟨⟨(R u65 Z221 65),(R Z4130 u87 87),Z7840,(R u65 Z221 65)⟩,⟨(R u86 Z1112 86),(R Z4978 u90 90),(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨(R u108 Z2219 108),(R (R Z5708 u96 96) u100 100),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u63 Z3234 63),Z6720,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z459,(R Z4408 u90 90),Z459,Z459⟩,⟨Z1397,(R Z5111 u90 90),Z1397,Z1397⟩,⟨(R u49 Z2518 49),(R Z5815 u120 120),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3445,Z6906,Z3445,Z3445⟩⟩,⟨⟨(R u15 Z630 15),(R Z4698 u120 120),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R Z1627 u24 24),(R (R Z5444 u87 87) u100 100),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u49 Z2718 49),Z6094,(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3649,Z7118,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3939,Z7582,(R u1 Z44 1)⟩,⟨(R (R Z885 u20 20) u22 22),(R (R Z4866 u72 72) u100 100),(R (R Z885 u20 20) u22 22),(R (R Z885 u20 20) u22 22)⟩,⟨Z1960,(R Z5565 u90 90),Z1960,Z1960⟩,⟨(R u127 Z3061 127),Z6482,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z269,Z4174,Z269,Z269⟩,⟨Z1242,(R Z5008 u96 96),Z1242,Z1242⟩,⟨(R u46 Z2303 46),(R Z5730 u96 96),(R u46 Z2303 46),(R u46 Z2303 46)⟩,⟨(R u127 Z3257 127),Z6753,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R (R Z511 u90 90) u106 106),(R Z4470 u96 96),(R (R Z511 u90 90) u106 106),(R (R Z511 u90 90) u106 106)⟩,⟨(R (R Z1443 u90 90) u96 96),(R (R Z5138 u96 96) u100 100),(R (R Z1443 u90 90) u96 96),(R (R Z1443 u90 90) u96 96)⟩,⟨(R u113 Z2538 113),Z5887,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3505,Z6974,Z3505,Z3505⟩⟩,⟨⟨Z683,(R Z4743 u72 72),Z683,Z683⟩,⟨(R u42 Z1726 42),(R (R Z5464 u87 87) u100 100),(R u42 Z1726 42),(R u42 Z1726 42)⟩,⟨Z2765,Z6158,Z2765,Z2765⟩,⟨Z3699,Z7170,Z3699,Z3699⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4014 u72 72),Z7649,(R u1 Z100 1)⟩,⟨(R Z969 u87 87),(R Z4900 u72 72),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R u104 Z2010 104),(R (R Z5598 u96 96) u100 100),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u122 (R u108 Z3109 108) 122),Z6535,(R u122 (R u108 Z3109 108) 122),(R u122 (R u108 Z3109 108) 122)⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z4332 u87 87) u100 100),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1290,Z5027,Z1290,Z1290⟩,⟨(R u46 (R u42 Z2354 42) 46),(R (R Z5758 u100 100) u120 120),(R u46 (R u42 Z2354 42) 46),(R u46 (R u42 Z2354 42) 46)⟩,⟨(R u127 Z3291 127),Z6816,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4538 u96 96),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1494,Z5160,Z1494,Z1494⟩,⟨(R u122 (R u113 Z2576 113) 122),Z5982,(R u122 (R u113 Z2576 113) 122),(R u122 (R u113 Z2576 113) 122)⟩,⟨Z3566,Z7034,Z3566,Z3566⟩⟩,⟨⟨(R Z722 u110 110),(R Z4766 u72 72),(R Z722 u110 110),(R Z722 u110 110)⟩,⟨Z1808,(R Z5504 u87 87),Z1808,Z1808⟩,⟨(R u63 Z2826 63),Z6203,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3763,Z7235,Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3828,Z7321,(R u1 Z9 1)⟩,⟨(R u79 Z751 79),(R (R Z4820 u72 72) u90 90),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1896,(R Z5530 u90 90),Z1896,Z1896⟩,⟨(R u113 Z2953 113),Z6302,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R Z164 u20 20),Z4086,Z7733,(R Z164 u20 20)⟩,⟨(R Z1044 u22 22),(R Z4964 u87 87),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R Z2134 u106 106),(R Z5659 u96 96),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u127 Z3166 127),Z6622,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u1 Z424 1),(R Z4375 u90 90),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1361,(R Z5098 u87 87),Z1361,Z1361⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z5788 u100 100),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3378,Z6881,Z3378,Z3378⟩⟩,⟨⟨Z603,(R Z4610 u120 120),Z603,Z603⟩,⟨(R u86 Z1535 86),(R (R Z5422 u87 87) u90 90),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨Z2659,Z6054,Z2659,Z2659⟩,⟨Z3618,Z7080,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3877,Z7442,(R u65 Z31 65)⟩,⟨(R u79 Z791 79),(R (R Z4850 u72 72) u96 96),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1931,(R (R Z5549 u90 90) u100 100),Z1931,Z1931⟩,⟨(R u63 Z3025 63),Z6426,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u65 Z232 65),Z4140,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u88 (R u86 Z1116 86) 88),Z4983,(R u88 (R u86 Z1116 86) 88),(R u88 (R u86 Z1116 86) 88)⟩,⟨Z2241,(R (R Z5713 u96 96) u100 100),Z2241,Z2241⟩,⟨(R u63 Z3239 63),Z6728,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u42 Z472 42),(R Z4414 u90 90),(R u42 Z472 42),(R u42 Z472 42)⟩,⟨Z1404,Z5115,Z1404,Z1404⟩,⟨(R u113 Z2526 113),(R Z5825 u120 120),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3464,Z6914,Z3464,Z3464⟩⟩,⟨⟨(R u79 Z646 79),(R Z4712 u120 120),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R Z1631 u24 24),(R Z5450 u87 87),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2732 113),Z6106,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3661,Z7125,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z3978 u72 72),Z7591,(R u65 Z65 65)⟩,⟨(R Z889 u22 22),(R (R Z4873 u72 72) u120 120),(R Z889 u22 22),(R Z889 u22 22)⟩,⟨Z1969,(R Z5577 u90 90),Z1969,Z1969⟩,⟨Z3071,Z6495,Z3071,Z3071⟩⟩,⟨⟨(R Z273 u22 22),Z4183,(R Z273 u22 22),(R Z273 u22 22)⟩,⟨Z1256,(R Z5012 u100 100),Z1256,Z1256⟩,⟨Z2339,(R Z5743 u96 96),Z2339,Z2339⟩,⟨(R u127 Z3263 127),Z6761,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z524 15),Z4494,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1455,(R (R Z5145 u96 96) u120 120),Z1455,Z1455⟩,⟨(R u49 Z2544 49),Z5954,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3521,Z6986,Z3521,Z3521⟩⟩,⟨⟨(R u46 Z691 46),(R (R Z4748 u72 72) u120 120),(R u46 Z691 46),(R u46 Z691 46)⟩,⟨Z1757,(R (R (R Z5470 u87 87) u100 100) u120 120),Z1757,Z1757⟩,⟨(R Z2778 u22 22),Z6170,(R Z2778 u22 22),(R Z2778 u22 22)⟩,⟨Z3721,Z7190,Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4032 u72 72),Z7658,(R u65 Z116 65)⟩,⟨(R u88 (R u84 Z1001 84) 88),Z4908,(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,⟨(R u104 (R (R Z2078 u72 72) u100 100) 104),(R Z5604 u96 96),(R u104 (R (R Z2078 u72 72) u100 100) 104),(R u104 (R (R Z2078 u72 72) u100 100) 104)⟩,⟨(R u108 Z3116 108),Z6547,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4339 u87 87),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1296,Z5032,Z1296,Z1296⟩,⟨(R u46 (R u42 Z2359 42) 46),(R Z5763 u100 100),(R u46 (R u42 Z2359 42) 46),(R u46 (R u42 Z2359 42) 46)⟩,⟨Z3317,Z6821,Z3317,Z3317⟩⟩,⟨⟨Z568,(R Z4547 u96 96),Z568,Z568⟩,⟨Z1499,Z5164,Z1499,Z1499⟩,⟨(R u49 Z2598 49),Z5991,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3579,Z7041,Z3579,Z3579⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z4801 u72 72) u87 87),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1813 u100 100),(R Z5509 u90 90),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2860,Z6223,Z2860,Z2860⟩,⟨Z3769,Z7240,Z3769,Z3769⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3832,Z7343,(R u65 Z19 65)⟩,⟨(R u15 Z759 15),(R (R Z4824 u72 72) u90 90),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1901,(R (R Z5534 u90 90) u96 96),Z1901,Z1901⟩,⟨(R u122 Z2992 122),Z6319,(R u122 Z2992 122),(R u122 Z2992 122)⟩⟩,⟨⟨(R (R Z189 u72 72) u100 100),Z4100,Z7745,(R (R Z189 u72 72) u100 100)⟩,⟨(R u86 Z1058 86),(R (R Z4968 u90 90) u96 96),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R u42 Z2145 42),(R Z5663 u100 100),(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨(R Z3199 u58 58),Z6666,(R Z3199 u58 58),(R Z3199 u58 58)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4381 u90 90) u100 100),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1382,(R Z5102 u90 90),Z1382,Z1382⟩,⟨(R (R Z2479 u40 40) u44 44),(R Z5804 u120 120),(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨Z3395,Z6889,Z3395,Z3395⟩⟩,⟨⟨(R u108 Z609 108),(R Z4638 u120 120),(R u108 Z609 108),(R u108 Z609 108)⟩,⟨Z1553,(R (R (R Z5428 u87 87) u90 90) u120 120),Z1553,Z1553⟩,⟨(R Z2671 u20 20),Z6066,(R Z2671 u20 20),(R Z2671 u20 20)⟩,⟨Z3633,Z7104,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3884,Z7458,(R u1 Z36 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R Z4855 u72 72) u96 96),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u46 Z1941 46),(R Z5555 u90 90),(R u46 Z1941 46),(R u46 Z1941 46)⟩,⟨(R u63 Z3036 63),Z6451,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4150 u100 100),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u86 Z1127 86),Z4990,(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨(R u108 Z2287 108),(R Z5719 u96 96),(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨(R u63 Z3247 63),Z6736,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z480,(R Z4426 u96 96),Z480,Z480⟩,⟨Z1413,Z5126,Z1413,Z1413⟩,⟨(R u113 Z2530 113),Z5853,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3489,Z6922,Z3489,Z3489⟩⟩,⟨⟨(R u79 Z657 79),(R Z4733 u72 72),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R (R Z5454 u87 87) u96 96) u100 100),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2743 113),Z6126,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3668,Z7131,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z3994 u72 72) u90 90),Z7633,(R u65 Z69 65)⟩,⟨Z934,(R Z4889 u72 72),Z934,Z934⟩,⟨(R Z1998 u40 40),(R Z5582 u90 90),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R (R Z3095 u44 44) u58 58),Z6503,(R (R Z3095 u44 44) u58 58),(R (R Z3095 u44 44) u58 58)⟩⟩,⟨⟨(R u86 Z290 86),(R Z4318 u87 87),(R u86 Z290 86),(R u86 Z290 86)⟩,⟨Z1273,(R (R Z5018 u100 100) u120 120),Z1273,Z1273⟩,⟨(R Z2344 u110 110),(R Z5748 u96 96),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R u63 Z3267 63),Z6783,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z539 79),Z4506,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1470,(R Z5149 u100 100),Z1470,Z1470⟩,⟨(R u49 Z2551 49),Z5962,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3538,Z6993,Z3538,Z3538⟩⟩,⟨⟨Z705,(R (R Z4754 u72 72) u90 90),Z705,Z705⟩,⟨(R Z1763 u106 106),(R (R Z5478 u87 87) u120 120),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u86 Z2797 86),Z6186,(R u86 Z2797 86),(R u86 Z2797 86)⟩,⟨Z3746,Z7215,Z3746,Z3746⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4040 u72 72) u120 120),Z7676,(R u65 Z127 65)⟩,⟨(R u84 Z1006 84),Z4917,(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R (R u104 (R (R Z2082 u72 72) u100 100) 104) u120 120),(R Z5611 u100 100),(R (R u104 (R (R Z2082 u72 72) u100 100) 104) u120 120),(R (R u104 (R (R Z2082 u72 72) u100 100) 104) u120 120)⟩,⟨(R u63 Z3128 63),Z6563,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z354,(R Z4353 u87 87),Z354,Z354⟩,⟨Z1305,(R Z5051 u120 120),Z1305,Z1305⟩,⟨(R u46 Z2363 46),(R Z5774 u100 100),(R u46 Z2363 46),(R u46 Z2363 46)⟩,⟨Z3321,Z6829,Z3321,Z3321⟩⟩,⟨⟨Z582,(R Z4570 u100 100),Z582,Z582⟩,⟨Z1504,(R Z5184 u120 120),Z1504,Z1504⟩,⟨(R u113 Z2622 113),Z5999,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3586,Z7045,Z3586,Z3586⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z4805 u72 72) u87 87),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1822,(R Z5515 u90 90),Z1822,Z1822⟩,⟨(R (R Z2883 u24 24) u40 40),Z6246,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,⟨Z3794,Z7248,Z3794,Z3794⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3861,Z7375,(R u65 Z23 65)⟩,⟨(R u15 Z763 15),(R Z4833 u72 72),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1918,(R (R (R Z5539 u90 90) u96 96) u120 120),Z1918,Z1918⟩,⟨(R u122 (R (R Z3014 u90 90) u106 106) 122),Z6402,(R u122 (R (R Z3014 u90 90) u106 106) 122),(R u122 (R (R Z3014 u90 90) u106 106) 122)⟩⟩,⟨⟨(R u1 Z201 1),(R Z4110 u120 120),Z7766,(R u1 Z201 1)⟩,⟨(R u88 (R u86 Z1105 86) 88),(R Z4973 u90 90),(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨(R Z2212 u44 44),Z5679,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u122 Z3216 122),Z6713,(R u122 Z3216 122),(R u122 Z3216 122)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4392 u90 90),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1392,(R Z5106 u90 90),Z1392,Z1392⟩,⟨(R u49 Z2510 49),Z5809,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3418,Z6898,Z3418,Z3418⟩⟩,⟨⟨Z618,Z4680,Z618,Z618⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5433 u87 87) u100 100),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2700,Z6078,Z2700,Z2700⟩,⟨Z3641,Z7110,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3898,Z7568,(R u1 Z40 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R Z4859 u72 72) u100 100),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u104 Z1951 104),(R Z5560 u90 90),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u127 Z3050 127),Z6459,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z258,Z4154,Z258,Z258⟩,⟨(R Z1153 u24 24),(R (R Z5002 u96 96) u100 100),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u108 (R (R Z2292 u100 100) u106 106) 108),(R Z5724 u96 96),(R u108 (R (R Z2292 u100 100) u106 106) 108),(R u108 (R (R Z2292 u100 100) u106 106) 108)⟩,⟨(R u127 Z3252 127),Z6742,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R Z507 u106 106),Z4452,(R Z507 u106 106),(R Z507 u106 106)⟩,⟨(R u84 Z1428 84),Z5134,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u113 Z2534 113),(R Z5866 u120 120),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3496,Z6960,Z3496,Z3496⟩⟩,⟨⟨Z669,(R Z4739 u72 72),Z669,Z669⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5460 u87 87) u96 96),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2753,Z6135,Z2753,Z2753⟩,⟨Z3683,Z7142,Z3683,Z3683⟩⟩⟩,⟨⟨⟨Z88,(R Z4000 u72 72),Z7641,Z88⟩,⟨(R Z941 u20 20),(R Z4894 u72 72),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u104 Z2004 104),(R Z5586 u90 90),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u122 (R u108 Z3100 108) 122),Z6522,(R u122 (R u108 Z3100 108) 122),(R u122 (R u108 Z3100 108) 122)⟩⟩,⟨⟨(R Z295 u72 72),(R (R Z4326 u87 87) u96 96),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R Z1285 u90 90),Z5023,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R u46 Z2350 46),(R Z5752 u96 96),(R u46 Z2350 46),(R u46 Z2350 46)⟩,⟨(R u63 Z3271 63),Z6807,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4522 u96 96),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1480,(R (R Z5154 u100 100) u120 120),Z1480,Z1480⟩,⟨(R u113 Z2571 113),Z5970,(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3553,Z7007,Z3553,Z3553⟩⟩,⟨⟨Z718,(R Z4759 u72 72),Z718,Z718⟩,⟨Z1787,(R Z5487 u87 87),Z1787,Z1787⟩,⟨Z2806,Z6196,Z2806,Z2806⟩,⟨Z3758,Z7227,Z3758,Z3758⟩⟩⟩,⟨⟨⟨Z139,(R Z4064 u87 87),Z7691,Z139⟩,⟨(R u84 Z1012 84),(R (R Z4952 u87 87) u90 90),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨(R u42 Z2087 42),Z5619,(R u42 Z2087 42),(R u42 Z2087 42)⟩,⟨(R u127 Z3151 127),Z6590,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R (R Z4358 u87 87) u120 120),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1341,(R Z5055 u120 120),Z1341,Z1341⟩,⟨(R u46 (R u42 Z2367 42) 46),(R Z5779 u100 100),(R u46 (R u42 Z2367 42) 46),(R u46 (R u42 Z2367 42) 46)⟩,⟨Z3327,Z6836,Z3327,Z3327⟩⟩,⟨⟨(R Z590 u44 44),(R (R Z4578 u100 100) u120 120),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1512,Z5189,Z1512,Z1512⟩,⟨(R u113 Z2634 113),Z6022,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3598,Z7055,Z3598,Z3598⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4811 u72 72) u87 87),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R (R Z1840 u40 40) u44 44),(R Z5520 u90 90),(R (R Z1840 u40 40) u44 44),(R (R Z1840 u40 40) u44 44)⟩,⟨(R u49 Z2927 49),Z6262,(R u49 Z2927 49),(R u49 Z2927 49)⟩,⟨Z3811,Z7255,Z3811,Z3811⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3823,Z7281,(R u1 Z6 1)⟩,⟨(R u79 Z748 79),(R (R (R Z4816 u72 72) u90 90) u100 100),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1892,(R Z5526 u90 90),Z1892,Z1892⟩,⟨(R u122 (R u113 Z2946 113) 122),Z6283,(R u122 (R u113 Z2946 113) 122),(R u122 (R u113 Z2946 113) 122)⟩⟩,⟨⟨Z154,(R Z4078 u96 96),Z7710,Z154⟩,⟨Z1023,(R Z4958 u87 87),Z1023,Z1023⟩,⟨(R Z2130 u106 106),(R Z5650 u120 120),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u127 Z3163 127),Z6607,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4371 u90 90),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1355,(R (R Z5092 u87 87) u100 100),Z1355,Z1355⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z5785 u100 100),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3359,Z6850,Z3359,Z3359⟩⟩,⟨⟨(R u108 Z600 108),(R Z4588 u100 100),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R Z1525 u22 22),(R (R Z5419 u87 87) u90 90),(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨Z2652,Z6038,Z2652,Z2652⟩,⟨Z3615,Z7070,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3868,Z7431,(R u65 Z28 65)⟩,⟨(R u15 Z768 15),(R Z4847 u72 72),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1924,(R (R Z5545 u90 90) u100 100),Z1924,Z1924⟩,⟨(R u63 Z3019 63),Z6411,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u65 Z225 65),(R Z4134 u90 90),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u88 (R u86 Z1113 86) 88),(R Z4980 u96 96),(R u88 (R u86 Z1113 86) 88),(R u88 (R u86 Z1113 86) 88)⟩,⟨(R u108 Z2223 108),(R (R Z5709 u96 96) u100 100),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u63 Z3235 63),Z6721,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z462,(R (R Z4410 u90 90) u120 120),Z462,Z462⟩,⟨Z1398,(R (R Z5112 u90 90) u120 120),Z1398,Z1398⟩,⟨(R u49 Z2519 49),Z5816,(R u49 Z2519 49),(R u49 Z2519 49)⟩,⟨Z3452,Z6907,Z3452,Z3452⟩⟩,⟨⟨(R u15 Z634 15),Z4706,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1628 u24 24),(R Z5445 u87 87),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u49 Z2719 49),Z6095,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3651,Z7119,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3958,Z7585,(R u1 Z45 1)⟩,⟨(R (R Z886 u20 20) u22 22),(R (R Z4867 u72 72) u100 100),(R (R Z886 u20 20) u22 22),(R (R Z886 u20 20) u22 22)⟩,⟨(R u104 Z1962 104),(R Z5573 u90 90),(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R u127 Z3062 127),Z6483,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R Z270 u22 22),Z4176,(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1247,(R (R Z5009 u96 96) u120 120),Z1247,Z1247⟩,⟨(R u46 Z2304 46),(R (R Z5740 u96 96) u120 120),(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨(R u127 Z3259 127),Z6754,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z512,(R Z4476 u100 100),Z512,Z512⟩,⟨Z1447,(R Z5139 u96 96),Z1447,Z1447⟩,⟨(R u113 Z2540 113),Z5891,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3506,Z6979,Z3506,Z3506⟩⟩,⟨⟨Z688,(R Z4745 u72 72),Z688,Z688⟩,⟨(R u42 Z1727 42),(R (R Z5465 u87 87) u100 100),(R u42 Z1727 42),(R u42 Z1727 42)⟩,⟨Z2767,Z6159,Z2767,Z2767⟩,⟨Z3704,Z7176,Z3704,Z3704⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4018 u72 72),Z7650,(R u1 Z102 1)⟩,⟨(R u88 (R u84 Z997 84) 88),(R (R Z4902 u72 72) u120 120),(R u88 (R u84 Z997 84) 88),(R u88 (R u84 Z997 84) 88)⟩,⟨(R u104 Z2013 104),(R Z5599 u96 96),(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u122 (R u108 Z3111 108) 122),Z6538,(R u122 (R u108 Z3111 108) 122),(R u122 (R u108 Z3111 108) 122)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4334 u87 87),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1291,Z5028,Z1291,Z1291⟩,⟨(R u46 (R u42 Z2355 42) 46),(R Z5759 u100 100),(R u46 (R u42 Z2355 42) 46),(R u46 (R u42 Z2355 42) 46)⟩,⟨(R u127 Z3293 127),Z6818,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z562,(R (R Z4542 u96 96) u120 120),Z562,Z562⟩,⟨Z1495,Z5161,Z1495,Z1495⟩,⟨(R u113 Z2577 113),Z5983,(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3572,Z7037,Z3572,Z3572⟩⟩,⟨⟨(R Z723 u110 110),(R Z4767 u72 72),(R Z723 u110 110),(R Z723 u110 110)⟩,⟨Z1809,(R Z5505 u87 87),Z1809,Z1809⟩,⟨(R u127 Z2846 127),Z6210,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3764,Z7236,Z3764,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3829,Z7322,(R u1 Z12 1)⟩,⟨(R u79 Z752 79),(R (R Z4821 u72 72) u90 90),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1897,(R Z5531 u90 90),Z1897,Z1897⟩,⟨(R u113 Z2955 113),Z6310,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R Z165 u20 20),Z4088,Z7735,(R Z165 u20 20)⟩,⟨(R Z1046 u22 22),(R Z4965 u87 87),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2135,(R (R Z5660 u96 96) u120 120),Z2135,Z2135⟩,⟨Z3175,Z6623,Z3175,Z3175⟩⟩,⟨⟨(R u1 Z426 1),(R Z4376 u90 90),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1364,(R (R Z5099 u87 87) u120 120),Z1364,Z1364⟩,⟨(R u127 (R u79 Z2446 79) 127),Z5791,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3380,Z6884,Z3380,Z3380⟩⟩,⟨⟨(R u108 Z604 108),Z4620,(R u108 Z604 108),(R u108 Z604 108)⟩,⟨Z1536,(R (R Z5423 u87 87) u90 90),Z1536,Z1536⟩,⟨Z2664,Z6058,Z2664,Z2664⟩,⟨Z3619,Z7096,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3879,Z7444,(R u65 Z32 65)⟩,⟨(R (R Z810 u72 72) u96 96),(R (R Z4851 u72 72) u96 96),(R (R Z810 u72 72) u96 96),(R (R Z810 u72 72) u96 96)⟩,⟨(R u46 Z1932 46),(R (R Z5550 u90 90) u100 100),(R u46 Z1932 46),(R u46 Z1932 46)⟩,⟨(R u63 Z3030 63),Z6438,(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u65 Z233 65),Z4142,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u88 (R u86 Z1117 86) 88),Z4987,(R u88 (R u86 Z1117 86) 88),(R u88 (R u86 Z1117 86) 88)⟩,⟨(R u108 Z2274 108),(R (R (R Z5714 u96 96) u100 100) u120 120),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u63 Z3241 63),Z6729,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u42 Z474 42),(R Z4416 u90 90),(R u42 Z474 42),(R u42 Z474 42)⟩,⟨Z1406,(R Z5116 u96 96),Z1406,Z1406⟩,⟨(R u113 Z2527 113),Z5826,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3465,Z6915,Z3465,Z3465⟩⟩,⟨⟨(R u79 Z647 79),Z4714,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1659,(R (R Z5451 u87 87) u120 120),Z1659,Z1659⟩,⟨(R u113 Z2733 113),Z6110,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3663,Z7126,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z3980 u72 72),Z7594,(R u65 Z66 65)⟩,⟨(R u86 (R u84 Z902 84) 86),(R Z4877 u72 72),(R u86 (R u84 Z902 84) 86),(R u86 (R u84 Z902 84) 86)⟩,⟨(R Z1975 u110 110),(R Z5579 u90 90),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R (R Z3092 u44 44) u58 58),Z6498,(R (R Z3092 u44 44) u58 58),(R (R Z3092 u44 44) u58 58)⟩⟩,⟨⟨(R u86 Z281 86),Z4188,(R u86 Z281 86),(R u86 Z281 86)⟩,⟨Z1257,(R Z5013 u100 100),Z1257,Z1257⟩,⟨Z2340,(R Z5745 u96 96),Z2340,Z2340⟩,⟨Z3264,Z6773,Z3264,Z3264⟩⟩,⟨⟨(R u15 Z525 15),Z4498,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1464,(R Z5146 u96 96),Z1464,Z1464⟩,⟨(R u49 Z2545 49),Z5955,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3522,Z6989,Z3522,Z3522⟩⟩,⟨⟨Z692,(R Z4749 u72 72),Z692,Z692⟩,⟨(R (R Z1759 u100 100) u106 106),(R (R Z5471 u87 87) u100 100),(R (R Z1759 u100 100) u106 106),(R (R Z1759 u100 100) u106 106)⟩,⟨(R Z2779 u22 22),Z6171,(R Z2779 u22 22),(R Z2779 u22 22)⟩,⟨Z3722,Z7191,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4034 u72 72),Z7661,(R u65 Z117 65)⟩,⟨(R u88 (R u84 Z1002 84) 88),(R Z4910 u96 96),(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,⟨(R (R u104 (R (R Z2079 u72 72) u100 100) 104) u120 120),(R (R Z5605 u96 96) u120 120),(R (R u104 (R (R Z2079 u72 72) u100 100) 104) u120 120),(R (R u104 (R (R Z2079 u72 72) u100 100) 104) u120 120)⟩,⟨Z3124,Z6558,Z3124,Z3124⟩⟩,⟨⟨(R u79 Z341 79),(R Z4340 u87 87),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1299,(R Z5033 u120 120),Z1299,Z1299⟩,⟨(R u46 (R u42 Z2360 42) 46),(R Z5764 u100 100),(R u46 (R u42 Z2360 42) 46),(R u46 (R u42 Z2360 42) 46)⟩,⟨Z3318,Z6823,Z3318,Z3318⟩⟩,⟨⟨Z573,(R Z4552 u96 96),Z573,Z573⟩,⟨Z1500,Z5166,Z1500,Z1500⟩,⟨(R u49 Z2609 49),Z5994,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3581,Z7042,Z3581,Z3581⟩⟩,⟨⟨(R u15 Z730 15),(R (R (R Z4802 u72 72) u87 87) u96 96),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z1814 u100 100),(R (R Z5510 u90 90) u96 96),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2870,Z6226,Z2870,Z2870⟩,⟨Z3773,Z7242,Z3773,Z3773⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3854,Z7345,(R u65 Z20 65)⟩,⟨(R u15 Z760 15),(R (R Z4825 u72 72) u90 90),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1905,(R (R Z5536 u90 90) u96 96),Z1905,Z1905⟩,⟨(R u122 Z3002 122),Z6338,(R u122 Z3002 122),(R u122 Z3002 122)⟩⟩,⟨⟨Z194,Z4104,Z7746,Z194⟩,⟨(R Z1075 u87 87),(R (R Z4969 u90 90) u100 100),(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨(R u46 (R u42 Z2154 42) 46),(R (R Z5669 u100 100) u120 120),(R u46 (R u42 Z2154 42) 46),(R u46 (R u42 Z2154 42) 46)⟩,⟨(R u122 Z3208 122),Z6667,(R u122 Z3208 122),(R u122 Z3208 122)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4383 u90 90) u100 100),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1388,(R Z5103 u90 90),Z1388,Z1388⟩,⟨(R u108 (R u104 Z2497 104) 108),Z5805,(R u108 (R u104 Z2497 104) 108),(R u108 (R u104 Z2497 104) 108)⟩,⟨Z3397,Z6890,Z3397,Z3397⟩⟩,⟨⟨(R u108 Z610 108),(R Z4640 u120 120),(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5429 u87 87) u90 90),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u84 Z2682 84),Z6067,(R u84 Z2682 84),(R u84 Z2682 84)⟩,⟨Z3635,Z7107,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3885,Z7466,(R u1 Z37 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R (R Z4856 u72 72) u96 96) u120 120),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u46 Z1942 46),(R (R Z5556 u90 90) u120 120),(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨(R u63 Z3037 63),Z6454,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z244,(R Z4151 u100 100),Z244,Z244⟩,⟨Z1141,(R Z4991 u96 96),Z1141,Z1141⟩,⟨(R u108 (R (R Z2289 u100 100) u106 106) 108),(R Z5721 u96 96),(R u108 (R (R Z2289 u100 100) u106 106) 108),(R u108 (R (R Z2289 u100 100) u106 106) 108)⟩,⟨(R u127 Z3248 127),Z6737,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z486,(R Z4432 u100 100),Z486,Z486⟩,⟨(R Z1418 u20 20),(R Z5127 u96 96),(R Z1418 u20 20),(R Z1418 u20 20)⟩,⟨(R u113 Z2531 113),(R Z5863 u120 120),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3491,Z6936,Z3491,Z3491⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4736 u72 72) u87 87),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5455 u87 87) u96 96),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2744 113),Z6127,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3670,Z7134,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z3995 u72 72) u90 90),Z7634,(R u65 Z70 65)⟩,⟨Z935,(R (R Z4891 u72 72) u120 120),Z935,Z935⟩,⟨(R Z1999 u40 40),(R Z5583 u90 90),(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R Z3096 u44 44),Z6510,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨Z291,(R Z4320 u87 87),Z291,Z291⟩,⟨Z1274,(R Z5019 u100 100),Z1274,Z1274⟩,⟨(R Z2345 u110 110),(R Z5749 u96 96),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R u63 Z3268 63),Z6784,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z543 79),(R (R Z4514 u96 96) u100 100),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1471,(R Z5151 u100 100),Z1471,Z1471⟩,⟨(R u113 Z2568 113),Z5963,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3540,Z6998,Z3540,Z3540⟩⟩,⟨⟨Z708,(R Z4756 u72 72),Z708,Z708⟩,⟨Z1765,(R Z5479 u87 87),Z1765,Z1765⟩,⟨(R u86 Z2798 86),Z6190,(R u86 Z2798 86),(R u86 Z2798 86)⟩,⟨Z3747,Z7216,Z3747,Z3747⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4046 u72 72),Z7685,(R u65 Z128 65)⟩,⟨(R u88 (R u84 Z1007 84) 88),(R Z4918 u120 120),(R u88 (R u84 Z1007 84) 88),(R u88 (R u84 Z1007 84) 88)⟩,⟨Z2083,(R (R Z5614 u100 100) u120 120),Z2083,Z2083⟩,⟨(R u63 Z3137 63),Z6570,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨Z364,(R Z4354 u87 87),Z364,Z364⟩,⟨(R Z1311 u58 58),Z5052,(R Z1311 u58 58),(R Z1311 u58 58)⟩,⟨(R u46 Z2364 46),(R Z5775 u100 100),(R u46 Z2364 46),(R u46 Z2364 46)⟩,⟨Z3324,Z6830,Z3324,Z3324⟩⟩,⟨⟨(R Z587 u44 44),(R Z4572 u100 100),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1506,Z5186,Z1506,Z1506⟩,⟨(R u113 Z2623 113),Z6007,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3589,Z7047,Z3589,Z3589⟩⟩,⟨⟨(R u15 Z737 15),(R (R Z4807 u72 72) u87 87),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1828,(R Z5517 u90 90),Z1828,Z1828⟩,⟨(R (R Z2884 u24 24) u40 40),Z6250,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,⟨Z3799,Z7249,Z3799,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3862,Z7411,(R u65 Z24 65)⟩,⟨(R u15 Z764 15),(R (R Z4835 u72 72) u120 120),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1919,(R (R Z5540 u90 90) u96 96),Z1919,Z1919⟩,⟨(R u122 (R (R Z3015 u90 90) u106 106) 122),Z6403,(R u122 (R (R Z3015 u90 90) u106 106) 122),(R u122 (R (R Z3015 u90 90) u106 106) 122)⟩⟩,⟨⟨(R u1 Z211 1),(R Z4112 u120 120),Z7774,(R u1 Z211 1)⟩,⟨(R u88 (R u86 Z1106 86) 88),(R Z4975 u90 90),(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,⟨(R Z2214 u44 44),Z5704,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u122 Z3221 122),Z6714,(R u122 Z3221 122),(R u122 Z3221 122)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4400 u90 90),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1393,(R Z5107 u90 90),Z1393,Z1393⟩,⟨(R u49 Z2511 49),Z5812,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3432,Z6899,Z3432,Z3432⟩⟩,⟨⟨(R u15 Z619 15),(R Z4682 u120 120),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5439 u87 87),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2701 49),Z6079,(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3642,Z7112,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3903,Z7569,(R u1 Z41 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R Z4860 u72 72) u100 100),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u104 Z1953 104),(R Z5562 u90 90),(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨(R u127 Z3051 127),Z6462,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z260,Z4155,Z260,Z260⟩,⟨(R Z1154 u24 24),(R Z5003 u96 96),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u108 (R (R Z2294 u100 100) u106 106) 108),(R Z5726 u96 96),(R u108 (R (R Z2294 u100 100) u106 106) 108),(R u108 (R (R Z2294 u100 100) u106 106) 108)⟩,⟨(R u127 Z3253 127),Z6745,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R (R Z508 u90 90) u106 106),Z4456,(R (R Z508 u90 90) u106 106),(R (R Z508 u90 90) u106 106)⟩,⟨(R u84 Z1429 84),(R Z5135 u120 120),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u113 Z2535 113),(R Z5869 u120 120),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3498,Z6971,Z3498,Z3498⟩⟩,⟨⟨Z671,(R (R Z4740 u72 72) u96 96),Z671,Z671⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R (R Z5461 u87 87) u96 96) u120 120),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2755,Z6138,Z2755,Z2755⟩,⟨Z3684,Z7143,Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4002 u72 72),Z7643,(R u1 Z90 1)⟩,⟨(R u84 Z951 84),(R (R Z4895 u72 72) u120 120),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨(R u104 Z2006 104),(R Z5587 u96 96),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u108 Z3105 108),Z6523,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨Z300,(R (R Z4329 u87 87) u100 100),Z300,Z300⟩,⟨(R Z1286 u90 90),Z5024,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u46 Z2351 46),(R Z5755 u100 100),(R u46 Z2351 46),(R u46 Z2351 46)⟩,⟨(R u63 Z3272 63),Z6808,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4530 u96 96),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1490,(R Z5155 u100 100),Z1490,Z1490⟩,⟨(R u122 (R u113 Z2572 113) 122),Z5971,(R u122 (R u113 Z2572 113) 122),(R u122 (R u113 Z2572 113) 122)⟩,⟨Z3557,Z7013,Z3557,Z3557⟩⟩,⟨⟨(R Z719 u110 110),(R Z4763 u72 72),(R Z719 u110 110),(R Z719 u110 110)⟩,⟨Z1788,(R Z5495 u87 87),Z1788,Z1788⟩,⟨(R u63 Z2811 63),Z6198,(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3760,Z7228,Z3760,Z3760⟩⟩⟩,⟨⟨⟨Z141,(R Z4066 u90 90),Z7694,Z141⟩,⟨(R u88 (R u84 Z1013 84) 88),(R Z4954 u87 87),(R u88 (R u84 Z1013 84) 88),(R u88 (R u84 Z1013 84) 88)⟩,⟨Z2096,Z5621,Z2096,Z2096⟩,⟨(R u127 Z3152 127),Z6591,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R (R Z4360 u87 87) u120 120),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1343,Z5056,Z1343,Z1343⟩,⟨(R u46 Z2368 46),(R (R Z5780 u100 100) u120 120),(R u46 Z2368 46),(R u46 Z2368 46)⟩,⟨Z3328,Z6837,Z3328,Z3328⟩⟩,⟨⟨(R Z591 u44 44),(R (R Z4579 u100 100) u120 120),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1513,(R Z5190 u120 120),Z1513,Z1513⟩,⟨(R u113 Z2635 113),Z6023,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3601,Z7056,Z3601,Z3601⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4812 u72 72) u87 87),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1871,(R (R Z5521 u90 90) u96 96),Z1871,Z1871⟩,⟨(R u49 Z2930 49),Z6263,(R u49 Z2930 49),(R u49 Z2930 49)⟩,⟨Z3813,Z7259,Z3813,Z3813⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30441 ok30441)
