import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1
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
private def s34138 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178845) (lf 972875381952888880) (lf 57349)) (node (lf 86441664369572614215221262) (lf 1117012562409111587) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 139101174472891) (lf 1117012565630582874) (lf 139101174472891) (lf 139101174472891)) (node (lf 7584194661) (lf 828737101985349640) (lf 7584194661) (lf 7584194661))) (node (node (lf 92919001325701) (lf 95668450738192) (lf 120958225186866) (lf 92919001325701)) (node (lf 8486322021408760414342) (lf 105557411659792) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1053962173196812426) (lf 837769593765707830) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 136905708208312) (lf 990868890009862156) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 7748434236364146507923) (lf 963877533110681628) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 62125695688721) (lf 783709904489005080) (lf 62125695688721) (lf 62125695688721)) (node (lf 1777753) (lf 1004400582565707784) (lf 1777753) (lf 1777753)) (node (lf 8658034785) (lf 1062930883168501780) (lf 8658034785) (lf 8658034785))) (node (node (lf 7969822186296669536392) (lf 13087146036) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 66524279136281) (lf 837755299040804892) (lf 66524279136281) (lf 66524279136281)) (node (lf 942183) (lf 1564720) (lf 942183) (lf 942183)) (node (lf 3522863) (lf 129753378816036) (lf 3522863) (lf 3522863)))) (node (node (node (lf 1597579) (lf 3342691) (lf 909830483788398640) (lf 1597579)) (node (lf 2214830105) (lf 138549404860528) (lf 2214830105) (lf 2214830105)) (node (lf 1581121) (lf 9150422825756193669166) (lf 1581121) (lf 1581121)) (node (lf 70926084153393) (lf 1062924286098735112) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 11476885643) (lf 119857706909712) (lf 120958627840056) (lf 11476885643)) (node (lf 102816082649227) (lf 1116994970222805008) (lf 102816082649227) (lf 102816082649227)) (node (lf 1728595) (lf 1116994970222968890) (lf 1728595) (lf 1728595)) (node (lf 16846119099) (lf 846753702739410956) (lf 16846119099) (lf 16846119099))) (node (node (lf 10537312389) (lf 11275624526) (lf 10537312389) (lf 10537312389)) (node (lf 133603213598867) (lf 9150422813661565763608) (lf 133603213598867) (lf 133603213598867)) (node (lf 16711884953) (lf 105012756250636) (lf 16711884953) (lf 16711884953)) (node (lf 3326211) (lf 765702103586127908) (lf 3326211) (lf 3326211))) (node (node (lf 14698111115) (lf 107214598438966) (lf 14698111115) (lf 14698111115)) (node (lf 864792845495894168) (lf 9150566931048665137180) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 8929278100447367282850) (lf 122610042732612) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3211577) (lf 7453331373773036159014) (lf 3211577) (lf 3211577)))) (node (node (node (lf 11074084997) (lf 3309943) (lf 1062960569982206000) (lf 11074084997)) (node (lf 319523) (lf 1116976278524854288) (lf 319523) (lf 319523)) (node (lf 565315) (lf 100063074762804) (lf 565315) (lf 565315)) (node (lf 1126035163082014898) (lf 6567779557548658819084) (lf 1126035163082014898) (lf 1126035163082014898))) (node (node (lf 5301739535) (lf 878297595049787416) (lf 118759872987196) (lf 5301739535)) (node (lf 7315218445) (lf 1117012562409111568) (lf 7315218445) (lf 7315218445)) (node (lf 14564352149) (lf 9150566950839874437184) (lf 14564352149) (lf 14564352149)) (node (lf 1153060609606910172) (lf 1062926485121990668) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 14429905047) (lf 837765199141748782) (lf 14429905047) (lf 14429905047)) (node (lf 93089501971846011145191444) (lf 1134990677303361560) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 68725987057755) (lf 1004400584444756004) (lf 68725987057755) (lf 68725987057755)) (node (lf 3326229) (lf 7748434241857140441124) (lf 3326229) (lf 3326229))) (node (node (lf 85837127663781805736230924) (lf 1135014320964337722) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 103916399583387) (lf 11274928180) (lf 103916399583387) (lf 103916399583387)) (node (lf 7986798631) (lf 14497079384) (lf 7986798631) (lf 7986798631)) (node (lf 3195205) (lf 93465468076074) (lf 3195205) (lf 3195205)))) (node (node (node (lf 11208351879) (lf 3359103) (lf 8117396152626348228658) (lf 11208351879)) (node (lf 125355399856260) (lf 11274928144) (lf 125355399856260) (lf 125355399856260)) (node (lf 15503909063) (lf 7516831796) (lf 15503909063) (lf 15503909063)) (node (lf 16577781943) (lf 765688905688498188) (lf 16577781943) (lf 16577781943))) (node (node (lf 1543675923) (lf 1116999920173121560) (lf 972892975212986450) (lf 1543675923)) (node (lf 91277957943850287122169870) (lf 9297861658262689251352) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 65426781003799) (lf 119854284406874) (lf 65426781003799) (lf 65426781003799)) (node (lf 2105535) (lf 828743699055116308) (lf 2105535) (lf 2105535))) (node (node (lf 101715094462613) (lf 1135002774548742190) (lf 101715094462613) (lf 101715094462613)) (node (lf 101717107859607) (lf 819740897712701468) (lf 101717107859607) (lf 101717107859607)) (node (lf 16980353181) (lf 14966636582) (lf 16980353181) (lf 16980353181)) (node (lf 3490079) (lf 1062939679261229092) (lf 3490079) (lf 3490079))) (node (node (lf 121508719730829) (lf 13087014990) (lf 121508719730829) (lf 121508719730829)) (node (lf 33539064504349) (lf 981890283158061120) (lf 33539064504349) (lf 33539064504349)) (node (lf 7449960523) (lf 76974940848136) (lf 7449960523) (lf 7449960523)) (node (lf 3440975) (lf 103365502009386) (lf 3440975) (lf 3440975))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3318163) (lf 846777889042399280) (lf 77978150488493595035746308)) (node (lf 1564833) (lf 1135026963804553306) (lf 1564833) (lf 1564833)) (node (lf 138551351550138) (lf 138549740404832) (lf 138551351550138) (lf 138551351550138)) (node (lf 16980484325) (lf 909801896485978120) (lf 16980484325) (lf 16980484325))) (node (node (lf 756688309476966532) (lf 100066497314832) (lf 7969840217733447778360) (lf 756688309476966532)) (node (lf 101716168335497) (lf 136347495333904) (lf 101716168335497) (lf 101716168335497)) (node (lf 15906611403) (lf 100063074959414) (lf 15906611403) (lf 15906611403)) (node (lf 8389615731) (lf 6936804511016068513804) (lf 8389615731) (lf 8389615731))) (node (node (lf 29138736029701) (lf 89620667564060) (lf 29138736029701) (lf 29138736029701)) (node (lf 62126769446929) (lf 819738698689445912) (lf 62126769446929) (lf 62126769446929)) (node (lf 66526963769369) (lf 1004423672310235144) (lf 66526963769369) (lf 66526963769369)) (node (lf 8657838145) (lf 747687701318516772) (lf 8657838145) (lf 8657838145))) (node (node (lf 3959660571) (lf 136352529055796) (lf 3959660571) (lf 3959660571)) (node (lf 66524816023577) (lf 7896071240443822080028) (lf 66524816023577) (lf 66524816023577)) (node (lf 1892581) (lf 12819251250) (lf 1892581) (lf 1892581)) (node (lf 3195187) (lf 8707628905994274553894) (lf 3195187) (lf 3195187)))) (node (node (node (lf 1089541) (lf 3309929) (lf 12616958000) (lf 1089541)) (node (lf 2214797329) (lf 702645106632753168) (lf 2214797329) (lf 2214797329)) (node (lf 96718788228421268288241696) (lf 1116988373153202222) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 13577380161132323209264) (lf 6272559594774731063308) (lf 13577380161132323209264) (lf 13577380161132323209264))) (node (node (lf 1155085) (lf 10939662352) (lf 945859281344299068) (lf 1155085)) (node (lf 1053937981793255562) (lf 105559559241744) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 12470404365078690807826) (lf 1116994970223116346) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 68726792364093) (lf 76972793823244) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 3691192343) (lf 119859855032410) (lf 3691192343) (lf 3691192343)) (node (lf 1089973376418857106) (lf 9298023787849274884120) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 67626206978123) (lf 1062972117002059788) (lf 67626206978123) (lf 67626206978123)) (node (lf 3260681) (lf 828752495148138532) (lf 3260681) (lf 3260681))) (node (node (lf 15944730714125) (lf 1135014320695902262) (lf 15944730714125) (lf 15944730714125)) (node (lf 9150449853405433495704) (lf 1116978477548830748) (lf 9150449853405433495704) (lf 9150449853405433495704)) (node (lf 7047258149) (lf 129757338239044) (lf 7047258149) (lf 7047258149)) (node (lf 3473723) (lf 103365233573926) (lf 3473723) (lf 3473723)))) (node (node (node (lf 738671712145571973) (lf 3449251) (lf 14093533232) (lf 738671712145571973)) (node (lf 1368227) (lf 819740897712504848) (lf 1368227) (lf 1368227)) (node (lf 1630403) (lf 102261024309300) (lf 1630403) (lf 1630403)) (node (lf 8121147479) (lf 7305649320498383061004) (lf 8121147479) (lf 8121147479))) (node (node (lf 11745222795) (lf 878301993096364056) (lf 129754989428796) (lf 11745222795)) (node (lf 4094042125) (lf 136347495825424) (lf 4094042125) (lf 4094042125)) (node (lf 120960776290452) (lf 1116998268758130752) (lf 120960776290452) (lf 120960776290452)) (node (lf 1139548160517701820) (lf 738671709728833556) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 48929945346069) (lf 107214061289518) (lf 48929945346069) (lf 48929945346069)) (node (lf 1499191) (lf 92369446141980) (lf 1499191) (lf 1499191)) (node (lf 1567305453124927516) (lf 891817740586237988) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 3473689) (lf 7969822192339821985828) (lf 3473689) (lf 3473689))) (node (node (lf 103914386186381) (lf 963877535526600768) (lf 103914386186381) (lf 103914386186381)) (node (lf 138001260109979) (lf 11275206708) (lf 138001260109979) (lf 138001260109979)) (node (lf 16577781959) (lf 129755190755432) (lf 16577781959) (lf 16577781959)) (node (lf 3342661) (lf 6936777505910978658346) (lf 3342661) (lf 3342661)))) (node (node (node (lf 13356032135) (lf 3473791) (lf 945853783786160178) (lf 13356032135)) (node (lf 10847144912192639614982) (lf 11275206672) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1630345) (lf 117655261069364) (lf 1630345) (lf 1630345)) (node (lf 66528440295513) (lf 7305676342096147333132) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 3422773267) (lf 783715955829489692) (lf 15838576744) (lf 3422773267)) (node (lf 131403384971407) (lf 92369177919512) (lf 131403384971407) (lf 131403384971407)) (node (lf 135804250415315) (lf 9298276025712291807322) (lf 135804250415315) (lf 135804250415315)) (node (lf 2023663) (lf 990873288056373268) (lf 2023663) (lf 2023663))) (node (node (lf 88520954912905) (lf 107214866432052) (lf 88520954912905) (lf 88520954912905)) (node (lf 135801968320663) (lf 963856087936040988) (lf 135801968320663) (lf 135801968320663)) (node (lf 778327) (lf 891817740988891178) (lf 778327) (lf 778327)) (node (lf 3260709) (lf 7969885242734605287460) (lf 3260709) (lf 3260709))) (node (node (lf 8117414157133615939724) (lf 138549404860494) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 68723570860061) (lf 119858042454094) (lf 68723570860061) (lf 68723570860061)) (node (lf 16846266603) (lf 8707529810309797806088) (lf 16846266603) (lf 16846266603)) (node (lf 3162451) (lf 108863060230186) (lf 3162451) (lf 3162451))))) (node (node (node (node (lf 1335429) (lf 3473761) (lf 945857082320945200) (lf 1335429)) (node (lf 1564827) (lf 7516979267) (lf 1564827) (lf 1564827)) (node (lf 532543) (lf 864786790262145070) (lf 532543) (lf 532543)) (node (lf 7584210991) (lf 97865662087176) (lf 7584210991) (lf 7584210991))) (node (node (lf 5033385995) (lf 105557411520528) (lf 972878680487919672) (lf 5033385995)) (node (lf 92919873962120) (lf 100060793061392) (lf 92919873962120) (lf 92919873962120)) (node (lf 1941645) (lf 1116992771199860790) (lf 1941645) (lf 1941645)) (node (lf 8255135803) (lf 828739304229896204) (lf 8255135803) (lf 8255135803))) (node (node (lf 10182836931262867980292) (lf 1135014318951071772) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 63225610018867) (lf 83569326587928) (lf 63225610018867) (lf 63225610018867)) (node (lf 1777879) (lf 14966390792) (lf 1777879) (lf 1777879)) (node (lf 141304157634752) (lf 8707610890496253411364) (lf 141304157634752) (lf 141304157634752))) (node (node (lf 85232590957988797898440714) (lf 864791194952532022) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 136902151184567) (lf 9298023790048298139676) (lf 136902151184567) (lf 136902151184567)) (node (lf 1876131) (lf 105015709335608) (lf 1876131) (lf 1876131)) (node (lf 3391797) (lf 990883183661023270) (lf 3391797) (lf 3391797)))) (node (node (node (lf 4630585349) (lf 3375473) (lf 6979878960) (lf 4630585349)) (node (lf 6509830161) (lf 819738698689216528) (lf 6509830161) (lf 6509830161)) (node (lf 141300197728441) (lf 9298140893534214635566) (lf 141300197728441) (lf 141300197728441)) (node (lf 8255332435) (lf 666609715228344332) (lf 8255332435) (lf 8255332435))) (node (node (lf 1946296333) (lf 136347495456784) (lf 12617023548) (lf 1946296333)) (node (lf 4094042155) (lf 6443089936) (lf 4094042155) (lf 4094042155)) (node (lf 16309215443) (lf 981890277923471424) (lf 16309215443) (lf 16309215443)) (node (lf 114852675792889672121417788) (lf 108861046964236) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 10268893331) (lf 136350717468792) (lf 10268893331) (lf 10268893331)) (node (lf 31339638579221) (lf 963853889584152600) (lf 31339638579221) (lf 31339638579221)) (node (lf 104576584825608357357895706) (lf 122605479002132) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3326221) (lf 945846087204601892) (lf 3326221) (lf 3326221))) (node (node (lf 33537050976269) (lf 963877535123947578) (lf 33537050976269) (lf 33537050976269)) (node (lf 67623924949019) (lf 864786797241565230) (lf 67623924949019) (lf 67623924949019)) (node (lf 15906676901) (lf 1062958376529264710) (lf 15906676901) (lf 15906676901)) (node (lf 3375425) (lf 1062940778773151782) (lf 3375425) (lf 3375425)))) (node (node (node (lf 2617319431) (lf 3219847) (lf 14496235568) (lf 2617319431)) (node (lf 3557072901) (lf 85768349646864) (lf 3557072901) (lf 3557072901)) (node (lf 178125514752004) (lf 963875879145439284) (lf 178125514752004) (lf 178125514752004)) (node (lf 113038991888536552793096246) (lf 8707601870102859120652) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 26939175854089) (lf 107212584894488) (lf 14496235588) (lf 26939175854089)) (node (lf 7315365925) (lf 702645108243398680) (lf 7315365925) (lf 7315365925)) (node (lf 14765719700) (lf 1117012562409111630) (lf 14765719700) (lf 14765719700)) (node (lf 1007727) (lf 8707610881700160389140) (lf 1007727) (lf 1007727))) (node (node (lf 48929945329673) (lf 95668451147822) (lf 48929945329673) (lf 48929945329673)) (node (lf 65424633258007) (lf 92369446502428) (lf 65424633258007) (lf 65424633258007)) (node (lf 16980353243) (lf 972882533879054372) (lf 16980353243) (lf 16980353243)) (node (lf 3391773) (lf 7305757420083579682852) (lf 3391773) (lf 3391773))) (node (node (lf 103914654638229) (lf 105564055928896) (lf 103914654638229) (lf 103914654638229)) (node (lf 9224227824150619963546) (lf 963870387090407478) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 66528037642341) (lf 5460866824533992112136) (lf 66528037642341) (lf 66528037642341)) (node (lf 3293511) (lf 7969822195638356869162) (lf 3293511) (lf 3293511)))) (node (node (node (lf 13745036271621) (lf 107215269134371) (lf 108863597101106) (lf 13745036271621)) (node (lf 127005338443943) (lf 819750793317302288) (lf 127005338443943) (lf 127005338443943)) (node (lf 1663051) (lf 1117012562409111604) (lf 1663051) (lf 1663051)) (node (lf 13872528070710259417144) (lf 8707628891700623392780) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 10403094675) (lf 819744752848519196) (lf 10403094675) (lf 10403094675)) (node (lf 1071961176664260750) (lf 92369178198040) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 135804116164807) (lf 1135043453861691504) (lf 135804116164807) (lf 135804116164807)) (node (lf 1958079) (lf 6936804515414115024916) (lf 1958079) (lf 1958079))) (node (node (lf 119307280490633) (lf 117660831105076) (lf 119307280490633) (lf 119307280490633)) (node (lf 9076653869361651826838) (lf 1116978477548339228) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 70925010313305) (lf 103360468844592) (lf 70925010313305) (lf 70925010313305)) (node (lf 3309863) (lf 7969939285930133831716) (lf 3309863) (lf 3309863))) (node (node (lf 270359) (lf 117658683834454) (lf 270359) (lf 270359)) (node (lf 4362575901) (lf 138549740404814) (lf 4362575901) (lf 4362575901)) (node (lf 16040943787) (lf 738665110243147784) (lf 16040943787) (lf 16040943787)) (node (lf 3424599) (lf 972870984980430890) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 1335431) (lf 3162467) (lf 1062950674377408560) (lf 1335431)) (node (lf 1564815) (lf 138549404860512) (lf 1564815) (lf 1564815)) (node (lf 1581247) (lf 7084369475098456277038) (lf 1581247) (lf 1581247)) (node (lf 131407344877742) (lf 8707709954294892953608) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 11476770955) (lf 10939383824) (lf 7969939296925250109496) (lf 11476770955)) (node (lf 1400875) (lf 1116992771199516688) (lf 1400875) (lf 1400875)) (node (lf 12322920488879339946054) (lf 7896071256936496496698) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 16980598971) (lf 7305757406889440149516) (lf 16980598971) (lf 16980598971))) (node (node (lf 10537312403) (lf 102265857007674) (lf 10537312403) (lf 10537312403)) (node (lf 92487031319405306755432466) (lf 7084369463003828371480) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 14564384921) (lf 1004396184787566604) (lf 14564384921) (lf 14564384921)) (node (lf 3227907) (lf 6936741473815424745508) (lf 3227907) (lf 3227907))) (node (node (lf 14698127515) (lf 981891933365026870) (lf 14698127515) (lf 14698127515)) (node (lf 106115288604825) (lf 9150548916650155622428) (lf 106115288604825) (lf 106115288604825)) (node (lf 1990891) (lf 14966816828) (lf 1990891) (lf 1990891)) (node (lf 3424567) (lf 7969795171841569341478) (lf 3424567) (lf 3424567)))) (node (node (node (lf 4630683653) (lf 3506545) (lf 972886377069330480) (lf 4630683653)) (node (lf 12953329817) (lf 963853888912556048) (lf 12953329817) (lf 12953329817)) (node (lf 9445602264933595545760) (lf 1135002771931398190) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 16577880243) (lf 81373255860236) (lf 16577880243) (lf 16577880243))) (node (node (lf 85771370446980) (lf 734172511369134104) (lf 7748542341442337062972) (lf 85771370446980)) (node (lf 2885984269) (lf 117655261069328) (lf 2885984269) (lf 2885984269)) (node (lf 16309182611) (lf 963875880890449984) (lf 16309182611) (lf 16309182611)) (node (lf 141304224653533) (lf 8117540246923703418892) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 12282159251) (lf 95668450787374) (lf 12282159251) (lf 12282159251)) (node (lf 33538930286629) (lf 9150566928849641881624) (lf 33538930286629) (lf 33538930286629)) (node (lf 9224371956933029675162) (lf 14966489108) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3490065) (lf 1062939679261065252) (lf 3490065) (lf 3490065))) (node (node (lf 85835946946058649289785356) (lf 107214866874426) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 94905178124558541550600218) (lf 1116988376374771758) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 7986815079) (lf 14966931530) (lf 7986815079) (lf 7986815079)) (node (lf 3506497) (lf 846770192460939306) (lf 3506497) (lf 3506497)))) (node (node (node (lf 9597689991) (lf 3441021) (lf 852016) (lf 9597689991)) (node (lf 92370051022980) (lf 11274715152) (lf 92370051022980) (lf 92370051022980)) (node (lf 1630279) (lf 1116998268757737524) (lf 1630279) (lf 1630279)) (node (lf 16712130743) (lf 6789149493632830849036) (lf 16712130743) (lf 16712130743))) (node (node (lf 10035244966473436872716) (lf 107212585041944) (lf 7969939304621831503942) (lf 10035244966473436872716)) (node (lf 1433647) (lf 8043483061248158040088) (lf 1433647) (lf 1433647)) (node (lf 48934106587159) (lf 1135043453861691470) (lf 48934106587159) (lf 48934106587159)) (node (lf 2105595) (lf 765693305077186580) (lf 2105595) (lf 2105595))) (node (node (lf 84628054252200188107210772) (lf 1116988373152940067) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 93696104730989123407757334) (lf 7895990175650529263644) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 139103053766813) (lf 12819136548) (lf 139103053766813) (lf 139103053766813)) (node (lf 3359007) (lf 103365099356196) (lf 3359007) (lf 3359007))) (node (node (lf 121508719763613) (lf 1135012670153392192) (lf 121508719763613) (lf 121508719763613)) (node (lf 4362575931) (lf 864793394311331898) (lf 4362575931) (lf 4362575931)) (node (lf 1621361844068098148) (lf 6789032397843495747592) (lf 1621361844068098148) (lf 1621361844068098148)) (node (lf 3260747) (lf 846770192997908522) (lf 3260747) (lf 3260747)))) (node (node (node (lf 1188963496839159812) (lf 89620666875920) (lf 8117540267814424346674) (lf 1188963496839159812)) (node (lf 127005875364007) (lf 95665028186128) (lf 127005875364007) (lf 127005875364007)) (node (lf 12175328513094792527882) (lf 138546787385396) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 141303956054201) (lf 846753699786522636) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 14161207443) (lf 864780749122306076) (lf 14161207443) (lf 14161207443)) (node (lf 3288719377) (lf 6715398552731947221016) (lf 3288719377) (lf 3288719377)) (node (lf 8191327264458147414166) (lf 860277697908342792) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 8658067569) (lf 1062930883168206868) (lf 8658067569) (lf 8658067569))) (node (node (lf 119309428007049) (lf 13087014964) (lf 119309428007049) (lf 119309428007049)) (node (lf 31339772813337) (lf 819740901605031964) (lf 31339772813337) (lf 31339772813337)) (node (lf 12987084341976450695200) (lf 12818645040) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3408175) (lf 118758262374436) (lf 3408175) (lf 3408175))) (node (node (lf 778267) (lf 1135024766928781398) (lf 778267) (lf 778267)) (node (lf 8389107765) (lf 1117010366607327318) (lf 8389107765) (lf 8389107765)) (node (lf 1941613) (lf 765686706665242632) (lf 1941613) (lf 1941613)) (node (lf 3342681) (lf 1062942977796407338) (lf 3342681) (lf 3342681)))))) (node (node (node (node (node (lf 155653) (lf 3244381) (lf 990889780730806320) (lf 155653)) (node (lf 1319067) (lf 1117012565295038554) (lf 1319067) (lf 1319067)) (node (lf 139100906021021) (lf 1135026964140097626) (lf 139100906021021) (lf 139100906021021)) (node (lf 8389533805) (lf 846751500763267080) (lf 8389533805) (lf 8389533805))) (node (node (lf 10268778629) (lf 107214061027344) (lf 11946229810) (lf 10268778629)) (node (lf 8486322024707295297670) (lf 117653515960336) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1810635) (lf 7896071254737473241142) (lf 1810635) (lf 1810635)) (node (lf 1153058410315055288) (lf 76972793659404) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 1220629) (lf 981891931620196380) (lf 1220629) (lf 1220629)) (node (lf 4362477585) (lf 783709905562746904) (lf 4362477585) (lf 4362477585)) (node (lf 66526963769431) (lf 1004403881100640264) (lf 66526963769431) (lf 66526963769431)) (node (lf 8658034753) (lf 9932963860) (lf 8658034753) (lf 8658034753))) (node (node (lf 7969822190145161576584) (lf 136347495333923) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 35737953542169) (lf 9150422815860589019164) (lf 35737953542169) (lf 35737953542169)) (node (lf 942187) (lf 778288) (lf 942187) (lf 942187)) (node (lf 3178801) (lf 765703199339659302) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1335443) (lf 3178857) (lf 990895278289027120) (lf 1335443)) (node (lf 2214830097) (lf 138551552344176) (lf 2214830097) (lf 2214830097)) (node (lf 35738222010417) (lf 864786793483468846) (lf 35738222010417) (lf 35738222010417)) (node (lf 13577380161132323242088) (lf 129751499767816) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 13624369291) (lf 119859854393360) (lf 1062950674377801784) (lf 13624369291)) (node (lf 129205167055019) (lf 105558351282192) (lf 129205167055019) (lf 129205167055019)) (node (lf 63228026216531) (lf 9150548933142830039098) (lf 63228026216531) (lf 63228026216531)) (node (lf 9298289549712696230074) (lf 8707709956493916209164) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 702645114753925252) (lf 13087604814) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 837769598262853778) (lf 864774697781821464) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 16711884953) (lf 122604942295052) (lf 16711884953) (lf 16711884953)) (node (lf 3350935) (lf 8707628904894762926116) (lf 3350935) (lf 3350935))) (node (node (lf 14698373275) (lf 1116992774085738550) (lf 14698373275) (lf 14698373275)) (node (lf 1116998273120780456) (lf 85769423945756) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 1876069) (lf 122610311200836) (lf 1876069) (lf 1876069)) (node (lf 3359035) (lf 8117414160427787976742) (lf 3359035) (lf 3359035)))) (node (node (node (lf 10000375941) (lf 3375481) (lf 13556596784) (lf 10000375941)) (node (lf 352291) (lf 1134990677302771728) (lf 352291) (lf 352291)) (node (lf 581699) (lf 1116992771199516724) (lf 581699) (lf 581699)) (node (lf 2023543) (lf 6789140486433576091660) (lf 2023543) (lf 2023543))) (node (node (lf 5301723147) (lf 89620398637080) (lf 120958896275516) (lf 5301723147)) (node (lf 4094042149) (lf 7516979216) (lf 4094042149) (lf 4094042149)) (node (lf 14832787605) (lf 105560633245760) (lf 14832787605) (lf 14832787605)) (node (lf 1153060609606910140) (lf 9396092940) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 7896026202252887867526) (lf 864786796906020910) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 11363464596172608782372) (lf 1116976278525575192) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 53332555816989) (lf 860288694903832612) (lf 53332555816989) (lf 53332555816989)) (node (lf 3375385) (lf 97867541135396) (lf 3375385) (lf 3375385))) (node (node (lf 86322065875085) (lf 105564055650368) (lf 86322065875085) (lf 86322065875085)) (node (lf 138001394393259) (lf 117659019165748) (lf 138001394393259) (lf 138001394393259)) (node (lf 6912794663) (lf 14967046232) (lf 6912794663) (lf 6912794663)) (node (lf 3227973) (lf 1062942977795948586) (lf 3227973) (lf 3227973)))) (node (node (node (lf 13355835527) (lf 3383707) (lf 101167015591986) (lf 13355835527)) (node (lf 1368103) (lf 117659019165712) (lf 1368103) (lf 1368103)) (node (lf 14430036103) (lf 136347495546932) (lf 14430036103) (lf 14430036103)) (node (lf 16577650871) (lf 6789167508031340363788) (lf 16577650871) (lf 16577650871))) (node (node (lf 1812111379) (lf 1134996726496591896) (lf 118761349382226) (lf 1812111379)) (node (lf 91277957943850287122137102) (lf 92369177706520) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 65426780905495) (lf 1117012562409160794) (lf 65426780905495) (lf 65426780905495)) (node (lf 2056439) (lf 846758097833033748) (lf 2056439) (lf 2056439))) (node (node (lf 119307280507029) (lf 1135014320159031342) (lf 119307280507029) (lf 119307280507029)) (node (lf 135802102669479) (lf 837755296490618908) (lf 135802102669479) (lf 135802102669479)) (node (lf 1826911) (lf 105014769352746) (lf 1826911) (lf 1826911)) (node (lf 3522847) (lf 11006410788) (lf 3522847) (lf 3522847))) (node (node (lf 6936696433977169445004) (lf 10939662414) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 68723570860085) (lf 105564391473216) (lf 68723570860085) (lf 68723570860085)) (node (lf 8255266891) (lf 666607514862911496) (lf 8255266891) (lf 8255266891)) (node (lf 3457359) (lf 972870983906525226) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 1106053) (lf 3375457) (lf 101159633616944) (lf 1106053)) (node (lf 1826977) (lf 1135026965952036954) (lf 1826977) (lf 1826977)) (node (lf 1135012671898730652) (lf 136350717116528) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 138554371817700) (lf 972852292208689160) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 1138699) (lf 107214597963792) (lf 846777891995222072) (lf 1138699)) (node (lf 101716168319113) (lf 138546787024912) (lf 101716168319113) (lf 101716168319113)) (node (lf 15906463885) (lf 963870383332311094) (lf 15906463885) (lf 15906463885)) (node (lf 8389615723) (lf 828739301813977100) (lf 8389615723) (lf 8389615723))) (node (node (lf 10182728842672787832836) (lf 107212853608476) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 11216124835161333678096) (lf 864774695634239512) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 1549304248956297302) (lf 105012488110088) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 17249050873) (lf 6789149506826970382372) (lf 17249050873) (lf 17249050873))) (node (node (lf 6107144219) (lf 138549404860468) (lf 6107144219) (lf 6107144219)) (node (lf 11511308769138242404404) (lf 864776896805077020) (lf 11511308769138242404404) (lf 11511308769138242404404)) (node (lf 1925349) (lf 14966734898) (lf 1925349) (lf 1925349)) (node (lf 3277107) (lf 828753594659766310) (lf 3277107) (lf 3277107)))) (node (node (node (lf 872488965) (lf 3342697) (lf 108856349327408) (lf 872488965)) (node (lf 4362346521) (lf 92369177477136) (lf 4362346521) (lf 4362346521)) (node (lf 96718788228421268288176160) (lf 963865984212058158) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 1990771) (lf 666609713886167052) (lf 1990771) (lf 1990771))) (node (node (lf 15944059559947) (lf 13087146000) (lf 990895278289092668) (lf 15944059559947)) (node (lf 1053944578863022218) (lf 105560632983568) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 12470512451469747699730) (lf 1135009369001033786) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 14020102025499227553884) (lf 1062926485121695756) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 5838675991) (lf 13087604832) (lf 5838675991) (lf 5838675991)) (node (lf 8929061901273685835922) (lf 963853888912998424) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 51133398212635) (lf 14966423564) (lf 51133398212635) (lf 51133398212635)) (node (lf 3293449) (lf 846766893926055972) (lf 3293449) (lf 3293449))) (node (node (lf 33537051025421) (lf 864793393975787578) (lf 33537051025421) (lf 33537051025421)) (node (lf 1116998273120665752) (lf 1134992876326748188) (lf 1116998273120665752) (lf 1116998273120665752)) (node (lf 7315693637) (lf 1564740) (lf 7315693637) (lf 7315693637)) (node (lf 3506491) (lf 972868784883269670) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1105927) (lf 3506553) (lf 990910671452045360) (lf 1105927)) (node (lf 1400995) (lf 864776894657298448) (lf 1400995) (lf 1400995)) (node (lf 1663171) (lf 1116994970222805044) (lf 1663171) (lf 1663171)) (node (lf 8121147447) (lf 7748371178268217606156) (lf 8121147447) (lf 8121147447))) (node (node (lf 11745222791) (lf 837759151089598488) (lf 972886377069330500) (lf 11745222791)) (node (lf 7315365937) (lf 138546787516432) (lf 7315365937) (lf 7315365937)) (node (lf 120960776290452) (lf 1135012667536048192) (lf 120960776290452) (lf 120960776290452)) (node (lf 1153060608667254972) (lf 8707601874500905631764) (lf 1153060608667254972) (lf 1153060608667254972))) (node (node (lf 48929945346057) (lf 963877534318641198) (lf 48929945346057) (lf 48929945346057)) (node (lf 31339772796967) (lf 92369446354972) (lf 31339772796967) (lf 31339772796967)) (node (lf 1567320846287716380) (lf 1004411579561197604) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 3490073) (lf 828752498369429540) (lf 3490073) (lf 3490073))) (node (node (lf 121506572230797) (lf 981891934036115520) (lf 121506572230797) (lf 121506572230797)) (node (lf 7010609527555859234970) (lf 136350717116468) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 16577781927) (lf 1564776) (lf 16577781927) (lf 16577781927)) (node (lf 3162439) (lf 6936804527508742930474) (lf 3162439) (lf 3162439)))) (node (node (node (lf 7305658333200028598407) (lf 3506559) (lf 972875381953036338) (lf 7305658333200028598407)) (node (lf 88859811120685952352403462) (lf 136350717116432) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14564253833) (lf 1117010363385823284) (lf 14564253833) (lf 14564253833)) (node (lf 66528440295481) (lf 7748398199865981878284) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 5570453523) (lf 878297595318222876) (lf 5570453523) (lf 5570453523)) (node (lf 131403384938639) (lf 963862689435271192) (lf 131403384938639) (lf 131403384938639)) (node (lf 119311441748119) (lf 136347495825504) (lf 119311441748119) (lf 119311441748119)) (node (lf 2023647) (lf 81370840170516) (lf 2023647) (lf 2023647))) (node (node (lf 101715631349909) (lf 105564055535668) (lf 101715631349909) (lf 101715631349909)) (node (lf 7010591510958326464662) (lf 981870486713958428) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 778319) (lf 105014769811498) (lf 778319) (lf 778319)) (node (lf 3309861) (lf 8707755005684329529380) (lf 3309861) (lf 3309861))) (node (node (lf 8117414155484147122316) (lf 138551552344142) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 4362575925) (lf 11275075662) (lf 4362575925) (lf 4362575925)) (node (lf 15906726091) (lf 81372987424776) (lf 15906726091) (lf 15906726091)) (node (lf 3227987) (lf 111062083518506) (lf 3227987) (lf 3227987))))) (node (node (node (node (lf 1597573) (lf 3490145) (lf 972878680487821360) (lf 1597573)) (node (lf 1826971) (lf 13087146080) (lf 1826971) (lf 1826971)) (node (lf 516155) (lf 95663954493486) (lf 516155) (lf 516155)) (node (lf 7449731119) (lf 6936804508817045258248) (lf 7449731119) (lf 7449731119))) (node (node (lf 5033517067) (lf 105564055535632) (lf 1062950674377506872) (lf 5033517067)) (node (lf 828755251310133384) (lf 963870381587218448) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 15906611341) (lf 1116992771199991862) (lf 15906611341) (lf 15906611341)) (node (lf 16980599027) (lf 8707691942095406694412) (lf 16980599027) (lf 16980599027))) (node (node (lf 10182836931263069331460) (lf 95668787241006) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 63225878454323) (lf 83570400329752) (lf 63225878454323) (lf 63225878454323)) (node (lf 16711885015) (lf 1004384090159480844) (lf 16711885015) (lf 16711885015)) (node (lf 3162371) (lf 765702099828031524) (lf 3162371) (lf 3162371))) (node (node (lf 10537361555) (lf 878307492667850806) (lf 10537361555) (lf 10537361555)) (node (lf 101717107875993) (lf 85768350056476) (lf 101717107875993) (lf 101717107875993)) (node (lf 1925351) (lf 1062954527768805432) (lf 1925351) (lf 1925351)) (node (lf 3424565) (lf 91266444820518) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1409392645) (lf 3408241) (lf 129749620391984) (lf 1409392645)) (node (lf 6510092321) (lf 837753097467133968) (lf 6510092321) (lf 6510092321)) (node (lf 141300197728417) (lf 95665028595758) (lf 141300197728417) (lf 141300197728417)) (node (lf 8255332403) (lf 7969660049559096819724) (lf 8255332403) (lf 8255332403))) (node (node (lf 9887580933094851559428) (lf 136352529055760) (lf 7453376421863937851452) (lf 9887580933094851559428)) (node (lf 3288686605) (lf 7516831760) (lf 3288686605) (lf 3288686605)) (node (lf 14430134419) (lf 105560633098304) (lf 14430134419) (lf 14430134419)) (node (lf 14020102025498287898684) (lf 7969903243938975268876) (lf 14020102025498287898684) (lf 14020102025498287898684))) (node (node (lf 10268893319) (lf 136352529449080) (lf 10268893319) (lf 10268893319)) (node (lf 33538661834789) (lf 963853890657894424) (lf 33538661834789) (lf 33538661834789)) (node (lf 120410684874907) (lf 122605479165972) (lf 120410684874907) (lf 120410684874907)) (node (lf 3375377) (lf 972867685371478052) (lf 3375377) (lf 3375377))) (node (node (lf 51129237020685) (lf 102265520914490) (lf 51129237020685) (lf 51129237020685)) (node (lf 94902964506261946789871642) (lf 95668786544686) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 15839568036) (lf 13289119814) (lf 15839568036) (lf 15839568036)) (node (lf 3408193) (lf 129753513033766) (lf 3408193) (lf 3408193)))) (node (node (node (lf 4764803079) (lf 3375485) (lf 1062970465587003440) (lf 4764803079)) (node (lf 6778429477) (lf 85769423388688) (lf 6778429477) (lf 6778429477)) (node (lf 1459221259480481796) (lf 981890277923356724) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16712130803) (lf 90169349013516) (lf 16712130803) (lf 16712130803))) (node (node (lf 18143082815497) (lf 963859940656201752) (lf 129749620686916) (lf 18143082815497)) (node (lf 7315169293) (lf 6862891440528599253016) (lf 7315169293) (lf 7315169293)) (node (lf 1761367) (lf 7516979278) (lf 1761367) (lf 1761367)) (node (lf 1007679) (lf 765693303735009300) (lf 1007679) (lf 1007679))) (node (node (lf 48932092846101) (lf 107214061436974) (lf 48932092846101) (lf 48932092846101)) (node (lf 65424633159703) (lf 92369446633500) (lf 65424633159703) (lf 65424633159703)) (node (lf 14832853149) (lf 1004421475165995044) (lf 14832853149) (lf 14832853149)) (node (lf 3440925) (lf 7969840206738331500580) (lf 3440925) (lf 3440925))) (node (node (lf 121506840682645) (lf 107215269527616) (lf 121506840682645) (lf 121506840682645)) (node (lf 9224227823600260169882) (lf 100066833203254) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 13282196226605860044900) (lf 6051162634893771505672) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3342663) (lf 828755796904312874) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1188959098322862084) (lf 13087014947) (lf 7969903264829696196658) (lf 1188959098322862084)) (node (lf 100616656707719) (lf 837765192095219728) (lf 100616656707719) (lf 100616656707719)) (node (lf 58829979639883) (lf 1135026961187029044) (lf 58829979639883) (lf 58829979639883)) (node (lf 13872528070710259286072) (lf 93467883945996) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 12013707411) (lf 878301993364799516) (lf 12013707411) (lf 12013707411)) (node (lf 1071961176664227982) (lf 1116985076766146584) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 118211661586583) (lf 1826879) (lf 118211661586583) (lf 118211661586583)) (node (lf 9445859000902036996286) (lf 8707691946493453205524) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 119309428007061) (lf 119857706909748) (lf 119309428007061) (lf 119309428007061)) (node (lf 9076653868811560468630) (lf 1134992876326256668) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332555800609) (lf 12818350128) (lf 53332555800609) (lf 53332555800609)) (node (lf 3326247) (lf 115459727441956) (lf 3326247) (lf 3326247))) (node (node (lf 270351) (lf 117660831318102) (lf 270351) (lf 270351)) (node (lf 8389140541) (lf 981902377785966678) (lf 8389140541) (lf 8389140541)) (node (lf 16846250187) (lf 8707601867903835865096) (lf 16846250187) (lf 16846250187)) (node (lf 3490135) (lf 8707836073776157229098) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 1597575) (lf 3195235) (lf 12348489776) (lf 1597575)) (node (lf 1826959) (lf 138551552344160) (lf 1826959) (lf 1826959)) (node (lf 1564859) (lf 819750797209681966) (lf 1564859) (lf 1564859)) (node (lf 62129856946281) (lf 103363220307976) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 13624254603) (lf 13086867472) (lf 8117540271112959230008) (lf 13624254603)) (node (lf 3959808043) (lf 1135007169977434128) (lf 3959808043) (lf 3959808043)) (node (lf 12322848423038629232654) (lf 864793389479493690) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 16846315739) (lf 7748479264659274694668) (lf 16846315739) (lf 16846315739))) (node (node (lf 86321931657349) (lf 107214867333178) (lf 86321931657349) (lf 86321931657349)) (node (lf 92487031319406406267060242) (lf 819738702581776408) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 136903762043033) (lf 105012756086796) (lf 136903762043033) (lf 136903762043033)) (node (lf 3285391) (lf 765702101170208804) (lf 3285391) (lf 3285391))) (node (node (lf 12550627475) (lf 100066497658934) (lf 12550627475) (lf 12550627475)) (node (lf 136902151184553) (lf 9298122869240100470812) (lf 136902151184553) (lf 136902151184553)) (node (lf 1925315) (lf 108864469516356) (lf 1925315) (lf 1925315)) (node (lf 3506487) (lf 6936804525309719674918) (lf 3506487) (lf 3506487)))) (node (node (node (lf 4630814725) (lf 3539313) (lf 108858631045168) (lf 4630814725)) (node (lf 105563922071704) (lf 981868287690473488) (lf 105563922071704) (lf 105563922071704)) (node (lf 1153027620231151776) (lf 864791188308672564) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 16846315731) (lf 6125057699778824273932) (lf 16846315731) (lf 16846315731))) (node (node (lf 1171471) (lf 878287699444989976) (lf 8707809062073997606972) (lf 1171471)) (node (lf 7315218469) (lf 1117010363385823248) (lf 7315218469) (lf 7315218469)) (node (lf 133605361377491) (lf 9150548936441364922432) (lf 133605361377491) (lf 133605361377491)) (node (lf 141304224653501) (lf 8707836057283482812428) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 14429642899) (lf 107214061076526) (lf 14429642899) (lf 14429642899)) (node (lf 33538930286613) (lf 9298140881439586730008) (lf 33538930286613) (lf 33538930286613)) (node (lf 9224371956933029609626) (lf 1004396186398179364) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3522833) (lf 11006246948) (lf 3522833) (lf 3522833))) (node (node (lf 85837127663781805736280084) (lf 1116994973108994106) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 103916399648939) (lf 100066832859188) (lf 103916399648939) (lf 103916399648939)) (node (lf 7047274567) (lf 1062972121699680338) (lf 7047274567) (lf 7047274567)) (node (lf 3522881) (lf 93463052156970) (lf 3522881) (lf 3522881)))) (node (node (node (lf 10134560903) (lf 3473789) (lf 15838576688) (lf 10134560903)) (node (lf 125355601207458) (lf 100066832859152) (lf 125355601207458) (lf 125355601207458)) (node (lf 47834057990151) (lf 1135012667535654964) (lf 47834057990151) (lf 47834057990151)) (node (lf 16577880279) (lf 6936723446222775697420) (lf 16577880279) (lf 16577880279))) (node (node (lf 10035244966473436872712) (lf 89620399128600) (lf 118760544075846) (lf 10035244966473436872712)) (node (lf 26941189349415) (lf 702645111196188696) (lf 26941189349415) (lf 26941189349415)) (node (lf 65426915254343) (lf 117655261151318) (lf 65426915254343) (lf 65426915254343)) (node (lf 2105591) (lf 765693307493105684) (lf 2105591) (lf 2105591))) (node (node (lf 84628054252200188107210760) (lf 1116988376039227438) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 101717107957927) (lf 783712103512260636) (lf 101717107957927) (lf 101717107957927)) (node (lf 2072797) (lf 14966620196) (lf 2072797) (lf 2072797)) (node (lf 3408159) (lf 945846087204765732) (lf 3408159) (lf 3408159))) (node (node (lf 103914386137229) (lf 1135014321366990912) (lf 103914386137229) (lf 103914386137229)) (node (lf 35738222026781) (lf 102265856458810) (lf 35738222026781) (lf 35738222026781)) (node (lf 1925227) (lf 6936606350433440595976) (lf 1925227) (lf 1925227)) (node (lf 3293515) (lf 7969840210036866383914) (lf 3293515) (lf 3293515)))) (node (node (node (lf 92919001325703) (lf 107212852920336) (lf 972875383026942002) (lf 92919001325703)) (node (lf 6715398561535624495238) (lf 1116988373152940048) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 12175328519691862294538) (lf 136347495825460) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 140754200477912) (lf 76970377740300) (lf 140754200477912) (lf 140754200477912))) (node (node (lf 12013756563) (lf 878307490923020316) (lf 12013756563) (lf 12013756563)) (node (lf 7583703087) (lf 6862972505321892069400) (lf 7583703087) (lf 7583703087)) (node (lf 9076798002144061571222) (lf 860280996443275272) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8658067553) (lf 9932668948) (lf 8658067553) (lf 8658067553))) (node (node (lf 6789122479188201341064) (lf 7516618787) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 66524279136309) (lf 9150404801462079504412) (lf 66524279136309) (lf 66524279136309)) (node (lf 12987084341976450662432) (lf 129755190755376) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 3440943) (lf 120957285662756) (lf 3440943) (lf 3440943))) (node (node (lf 188431) (lf 119859854442586) (lf 188431) (lf 188431)) (node (lf 68723570810909) (lf 1135024765116842070) (lf 68723570810909) (lf 68723570810909)) (node (lf 68727060930667) (lf 6789167505832317108232) (lf 68727060930667) (lf 68727060930667)) (node (lf 3359067) (lf 828760191729549360) (lf 3359067) (lf 3359067)))))) (node (node (node (node (node (lf 286725) (lf 3277149) (lf 1062947375842476080) (lf 286725)) (node (lf 1319063) (lf 1117012562409111619) (lf 1319063) (lf 1319063)) (node (lf 139101174472861) (lf 11275206752) (lf 139101174472861) (lf 139101174472861)) (node (lf 13429788193594314408036) (lf 74771354484744) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 11342520453) (lf 10939170832) (lf 846777889579302968) (lf 11342520453)) (node (lf 101716168335525) (lf 6442876944) (lf 101716168335525) (lf 101716168335525)) (node (lf 1941707) (lf 864791191529979958) (lf 1941707) (lf 1941707)) (node (lf 140754200232120) (lf 1062926485121531916) (lf 140754200232120) (lf 140754200232120))) (node (node (lf 29138736029715) (lf 89620667432988) (lf 29138736029715) (lf 29138736029715)) (node (lf 7583834161) (lf 9150368770466037219352) (lf 7583834161) (lf 7583834161)) (node (lf 53332287348761) (lf 105012487815176) (lf 53332287348761) (lf 53332287348761)) (node (lf 8657969249) (lf 129752305074196) (lf 8657969249) (lf 8657969249))) (node (node (lf 7969822190145161560200) (lf 136350381572148) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 66524816023605) (lf 9297996768450533867548) (lf 66524816023605) (lf 66524816023605)) (node (lf 876579) (lf 1826864) (lf 876579) (lf 876579)) (node (lf 3309873) (lf 6936741474914936373286) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1597587) (lf 3211625) (lf 103361072824368) (lf 1597587)) (node (lf 4362346525) (lf 1135043456478969976) (lf 4362346525) (lf 4362346525)) (node (lf 96716463925156082222497824) (lf 9150449847353957941294) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 111225898279995991999184944) (lf 6051198665889813790732) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 13624500363) (lf 10939531280) (lf 129754720993336) (lf 13624500363)) (node (lf 837765199679471754) (lf 963875879145439248) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 50033618214931) (lf 9150566947541339553850) (lf 50033618214931) (lf 50033618214931)) (node (lf 2072701) (lf 103363488743436) (lf 2072701) (lf 2072701))) (node (node (lf 1237015) (lf 117660831776854) (lf 1237015) (lf 1237015)) (node (lf 1089973376620322978) (lf 864774698855563288) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 1794139) (lf 891817738975625228) (lf 1794139) (lf 1794139)) (node (lf 3178761) (lf 93469494558756) (lf 3178761) (lf 3178761))) (node (node (lf 8043618171440365453450) (lf 1116999922186387510) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1116998273120780440) (lf 1116978477548699676) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 7315726437) (lf 12818645060) (lf 7315726437) (lf 7315726437)) (node (lf 3391803) (lf 846767996390572070) (lf 3391803) (lf 3391803)))) (node (node (node (lf 11074117765) (lf 3408249) (lf 972892974139195440) (lf 11074117765)) (node (lf 417827) (lf 92369445945360) (lf 417827) (lf 417827)) (node (lf 614467) (lf 1135007169977434164) (lf 614467) (lf 614467)) (node (lf 8121147507) (lf 6936714439023520940044) (lf 8121147507) (lf 8121147507))) (node (node (lf 5301723143) (lf 107212584681496) (lf 1062952873401057340) (lf 5301723143)) (node (lf 3288637453) (lf 136347495694352) (lf 3288637453) (lf 3288637453)) (node (lf 14832836757) (lf 1116998268757999680) (lf 14832836757) (lf 14832836757)) (node (lf 1153060609606779068) (lf 129751768203276) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 1253401) (lf 878307492130979886) (lf 1253401) (lf 1253401)) (node (lf 11363464596172608782356) (lf 1134990677303492632) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 68725718605853) (lf 105014366863396) (lf 68725718605853) (lf 68725718605853)) (node (lf 3408153) (lf 6936804524210208047140) (lf 3408153) (lf 3408153))) (node (node (lf 103914386186389) (lf 107215269249088) (lf 103914386186389) (lf 103914386186389)) (node (lf 138001394393243) (lf 119858042454068) (lf 138001394393243) (lf 138001394393243)) (node (lf 16040911047) (lf 1062972122370768988) (lf 16040911047) (lf 16040911047)) (node (lf 3260741) (lf 11408900138) (lf 3260741) (lf 3260741)))) (node (node (node (lf 11208417415) (lf 3408255) (lf 103366038880306) (lf 11208417415)) (node (lf 10847144912193109418018) (lf 119858042454032) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 1035945575395639430) (lf 981902372551442484) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 9150697582724241866934) (lf 6936741460621285212172) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 3422724115) (lf 1135014318682636312) (lf 14496366680) (lf 3422724115)) (node (lf 96218744414351) (lf 819747501359153176) (lf 96218744414351) (lf 96218744414351)) (node (lf 103367511432038939215151126) (lf 1117012562409291866) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2056431) (lf 81368424251412) (lf 2056431) (lf 2056431))) (node (node (lf 101715094462601) (lf 107214597963828) (lf 101715094462601) (lf 101715094462601)) (node (lf 100617327796375) (lf 864776894657495068) (lf 100617327796375) (lf 100617327796375)) (node (lf 794719) (lf 122606955397162) (lf 794719) (lf 794719)) (node (lf 3178789) (lf 7453376408669798318116) (lf 3178789) (lf 3178789))) (node (node (lf 8117288054694580748428) (lf 13087146062) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 4094124061) (lf 1116998271979421760) (lf 4094124061) (lf 4094124061)) (node (lf 7181262891) (lf 6936642379230459625480) (lf 7181262891) (lf 7181262891)) (node (lf 3490127) (lf 1062942977796112426) (lf 3490127) (lf 3490127))))) (node (node (node (node (lf 1138821) (lf 3408225) (lf 891813885987192880) (lf 1138821)) (node (lf 1269911) (lf 7516979235) (lf 1269911) (lf 1269911)) (node (lf 138551150198940) (lf 138549740404848) (lf 138551150198940) (lf 138551150198940)) (node (lf 1957999) (lf 1062924286098276360) (lf 1957999) (lf 1957999))) (node (node (lf 2885787659) (lf 102265520603152) (lf 8707709980683172020280) (lf 2885787659)) (node (lf 828755251310133384) (lf 837769590141796368) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 1941725) (lf 9150566945342316298294) (lf 1941725) (lf 1941725)) (node (lf 8389615707) (lf 7305739392490930634764) (lf 8389615707) (lf 8389615707))) (node (node (lf 10182836931263069331474) (lf 1116999920441557020) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 1466419) (lf 963853888912785432) (lf 1466419) (lf 1466419)) (node (lf 1549291054346977304) (lf 1062954524547579912) (lf 1549291054346977304) (lf 1549291054346977304)) (node (lf 17249050817) (lf 6936723459416915230756) (lf 17249050817) (lf 17249050817))) (node (node (lf 3959644179) (lf 138551552344116) (lf 3959644179) (lf 3959644179)) (node (lf 106115288719529) (lf 864776897878818844) (lf 106115288719529) (lf 106115288719529)) (node (lf 1990885) (lf 105015709040696) (lf 1990885) (lf 1990885)) (node (lf 3326259) (lf 846767993437683750) (lf 3326259) (lf 3326259)))) (node (node (node (lf 1409359877) (lf 3244397) (lf 118753161936944) (lf 1409359877)) (node (lf 6509830169) (lf 783709901133381648) (lf 6509830169) (lf 6509830169)) (node (lf 96718788228421268019740704) (lf 9150548926545760272430) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 7986896979) (lf 6789068428839538032652) (lf 7986896979) (lf 7986896979))) (node (node (lf 1140957195) (lf 136347495194640) (lf 103361072889916) (lf 1140957195)) (node (lf 8633913991695749628042) (lf 1116998268757737488) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 12470512453668770955282) (lf 1116994970223247418) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 14020102025499227553852) (lf 9395798028) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 3691175955) (lf 11275624560) (lf 3691175955) (lf 3691175955)) (node (lf 33538930286643) (lf 83570400542744) (lf 33538930286643) (lf 33538930286643)) (node (lf 67626206978075) (lf 1004392886789505044) (lf 67626206978075) (lf 67626206978075)) (node (lf 3326217) (lf 90164517273636) (lf 3326217) (lf 3326217))) (node (node (lf 51129237069837) (lf 878307492936286266) (lf 51129237069837) (lf 51129237069837)) (node (lf 1531963) (lf 9298275991627431346204) (lf 1531963) (lf 1531963)) (node (lf 7315693605) (lf 1826884) (lf 7315693605) (lf 7315693605)) (node (lf 3522875) (lf 8707755006783841157158) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1006706695) (lf 3539321) (lf 118754235842608) (lf 1006706695)) (node (lf 1466531) (lf 85767141687312) (lf 1466531) (lf 1466531)) (node (lf 1728707) (lf 1135009369000722484) (lf 1728707) (lf 1728707)) (node (lf 7986798647) (lf 7969732107153134878732) (lf 7986798647) (lf 7986798647))) (node (node (lf 95667109314694) (lf 864780748853870616) (lf 972892974139195460) (lf 95667109314694)) (node (lf 7315267597) (lf 1135043453861691408) (lf 7315267597) (lf 7315267597)) (node (lf 14497235092) (lf 117654187327566) (lf 14497235092) (lf 14497235092)) (node (lf 1056879) (lf 90169885884436) (lf 1056879) (lf 1056879))) (node (node (lf 18143619751945) (lf 981880387217866798) (lf 18143619751945) (lf 18143619751945)) (node (lf 30239992635415) (lf 963862689703706652) (lf 30239992635415) (lf 30239992635415)) (node (lf 1567320846489067548) (lf 1004413778584485924) (lf 1567320846489067548) (lf 1567320846489067548)) (node (lf 3244315) (lf 8707691955289546227748) (lf 3244315) (lf 3244315))) (node (node (lf 121508719730843) (lf 105564055797824) (lf 121508719730843) (lf 121508719730843)) (node (lf 9224227824150620029098) (lf 138549740404788) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 15503777959) (lf 1826920) (lf 15503777959) (lf 15503777959)) (node (lf 3211591) (lf 828755794488393770) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1122313) (lf 3539327) (lf 11945934898) (lf 1122313)) (node (lf 100617059377319) (lf 138549740404752) (lf 100617059377319) (lf 100617059377319)) (node (lf 1777801) (lf 1135024762163740724) (lf 1777801) (lf 1777801)) (node (lf 70926621024345) (lf 7969759128750899150860) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 82814444134824463330082835) (lf 89620667072540) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 855780147877691534) (lf 981877087944785944) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 119311441649815) (lf 138546787516512) (lf 119311441649815) (lf 119311441649815)) (node (lf 2023615) (lf 9932505108) (lf 2023615) (lf 2023615))) (node (node (lf 119307817394325) (lf 107215269134388) (lf 119307817394325) (lf 119307817394325)) (node (lf 9076653869361651925158) (lf 85768349843484) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1827035) (lf 14966669354) (lf 1827035) (lf 1827035)) (node (lf 3326245) (lf 108862657576996) (lf 3326245) (lf 3326245))) (node (node (lf 8117414157133615890572) (lf 981902379597906006) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 35738221977629) (lf 11275206734) (lf 35738221977629) (lf 35738221977629)) (node (lf 15906726059) (lf 6272631650169745866760) (lf 15906726059) (lf 15906726059)) (node (lf 3277139) (lf 7969939289228668715050) (lf 3277139) (lf 3277139))))) (node (node (node (node (lf 1138823) (lf 3514795) (lf 990893079265738800) (lf 1138823)) (node (lf 1237135) (lf 136350381572192) (lf 1237135) (lf 1237135)) (node (lf 516151) (lf 95665028235310) (lf 516151) (lf 516151)) (node (lf 16040943791) (lf 8707691939896383438856) (lf 16040943791) (lf 16040943791))) (node (node (lf 9597722763) (lf 105557613084688) (lf 8707755016679445807160) (lf 9597722763)) (node (lf 101166412513416) (lf 100062001020944) (lf 101166412513416) (lf 101166412513416)) (node (lf 129757137682572) (lf 1135007169977909302) (lf 129757137682572) (lf 129757137682572)) (node (lf 16980599019) (lf 101164465455116) (lf 16980599019) (lf 16980599019))) (node (node (lf 86321931657363) (lf 13087604788) (lf 86321931657363) (lf 86321931657363)) (node (lf 63225610002451) (lf 1116976278525083672) (lf 63225610002451) (lf 63225610002451)) (node (lf 14564384921) (lf 860277698176778252) (lf 14564384921) (lf 14564384921)) (node (lf 3187075) (lf 6567806592340562624548) (lf 3187075) (lf 3187075))) (node (node (lf 10537361547) (lf 963870386754863158) (lf 10537361547) (lf 10537361547)) (node (lf 136901614297257) (lf 1116978477548552220) (lf 136901614297257) (lf 136901614297257)) (node (lf 1990887) (lf 12819300408) (lf 1990887) (lf 1990887)) (node (lf 3359031) (lf 1062940778772693030) (lf 3359031) (lf 3359031)))) (node (node (node (lf 4630618117) (lf 3457393) (lf 557104) (lf 4630618117)) (node (lf 10805813401) (lf 864774695634010128) (lf 10805813401) (lf 10805813401)) (node (lf 869299194305118368) (lf 1116988373153349678) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 7718199347) (lf 666609717644263436) (lf 7718199347) (lf 7718199347))) (node (node (lf 10537246859) (lf 138549404860432) (lf 7748524327043827548220) (lf 10537246859)) (node (lf 7315267627) (lf 136347495546896) (lf 7315267627) (lf 7315267627)) (node (lf 16309248211) (lf 1116998268757852224) (lf 16309248211) (lf 16309248211)) (node (lf 139105067180221) (lf 7969939272735994298380) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 12282175639) (lf 138549740724348) (lf 12282175639) (lf 12282175639)) (node (lf 33538661834773) (lf 981868288093667352) (lf 33538661834773) (lf 33538661834773)) (node (lf 9224371956933029675210) (lf 1062972117538930708) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3408145) (lf 990882084149395492) (lf 3408145) (lf 3408145))) (node (node (lf 51131384569877) (lf 107214866743354) (lf 51131384569877) (lf 51131384569877)) (node (lf 94905178124558541550665770) (lf 981880387553411118) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1892455) (lf 14966898758) (lf 1892455) (lf 1892455)) (node (lf 3440961) (lf 801734195516145706) (lf 3440961) (lf 3440961)))) (node (node (node (lf 4764917767) (lf 3391869) (lf 14764703792) (lf 4764917767)) (node (lf 10773348927598900822020) (lf 1116978477548142608) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1459221259480481796) (lf 105559559241780) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16712130791) (lf 6272640659568023879692) (lf 16712130791) (lf 16712130791))) (node (node (lf 26939175837705) (lf 963877532842246168) (lf 852036) (lf 26939175837705)) (node (lf 7315365901) (lf 7084252369413516525592) (lf 7315365901) (lf 7315365901)) (node (lf 48934106587207) (lf 136347495694414) (lf 48934106587207) (lf 48934106587207)) (node (lf 974959) (lf 6789167512429386874900) (lf 974959) (lf 974959))) (node (node (lf 48932092846089) (lf 95668451278894) (lf 48932092846089) (lf 48932092846089)) (node (lf 93696104730989123407855654) (lf 1116985077034582044) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 16980353243) (lf 105014367158308) (lf 16980353243) (lf 16980353243)) (node (lf 3490077) (lf 8117414159328276348964) (lf 3490077) (lf 3490077))) (node (node (lf 103914654638221) (lf 1116998271643877440) (lf 103914654638221) (lf 103914654638221)) (node (lf 1548349) (lf 100066833334326) (lf 1548349) (lf 1548349)) (node (lf 1621357445551800420) (lf 6272523563778688778248) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3162443) (lf 8707691958588081111082) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1188963496369373188) (lf 89620398407696) (lf 7969939293626715226162) (lf 1188963496369373188)) (node (lf 127005875314855) (lf 864786790262095888) (lf 127005875314855) (lf 127005875314855)) (node (lf 50033081278475) (lf 7516979252) (lf 50033081278475) (lf 50033081278475)) (node (lf 113643749955258445145505848) (lf 801717702841729036) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 14161191059) (lf 837759151358033948) (lf 14161191059) (lf 14161191059)) (node (lf 8781505959233624260750) (lf 1134999475275661336) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 135804116066455) (lf 860264503768612872) (lf 135804116066455) (lf 135804116066455)) (node (lf 2105473) (lf 101165002326036) (lf 2105473) (lf 2105473))) (node (node (lf 101715631349897) (lf 119859854393396) (lf 101715631349897) (lf 101715631349897)) (node (lf 1515577) (lf 6863008536317934354460) (lf 1515577) (lf 1515577)) (node (lf 12987084341976450695256) (lf 108864469516336) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 3391789) (lf 972867686445547556) (lf 3391789) (lf 3391789))) (node (node (lf 221207) (lf 1117010366271782998) (lf 221207) (lf 221207)) (node (lf 68723839311901) (lf 117659019247702) (lf 68723839311901) (lf 68723839311901)) (node (lf 16846250155) (lf 90169080578056) (lf 16846250155) (lf 16846250155)) (node (lf 3211609) (lf 118758665027626) (lf 3211609) (lf 3211609))))) (node (node (node (node (lf 1204363) (lf 3260771) (lf 103358656905264) (lf 1204363)) (node (lf 8191210140627507527822) (lf 136350381572208) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1564855) (lf 9150404811357684154414) (lf 1564855) (lf 1564855)) (node (lf 70926084186217) (lf 8707754990291166740488) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 11476787339) (lf 117658683621392) (lf 8707836081472738623544) (lf 11476787339)) (node (lf 3154468875) (lf 102261024309264) (lf 3154468875) (lf 3154468875)) (node (lf 12322920488879339945998) (lf 864793390553235514) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16846315707) (lf 7969840193544191967244) (lf 16846315707) (lf 16846315707))) (node (node (lf 10537345173) (lf 105564391891008) (lf 10537345173) (lf 10537345173)) (node (lf 102816619585683) (lf 9150404799263056248856) (lf 102816619585683) (lf 102816619585683)) (node (lf 2040025) (lf 122604942131212) (lf 2040025) (lf 2040025)) (node (lf 3293443) (lf 7305676355290286866468) (lf 3293443) (lf 3293443))) (node (node (lf 14698111123) (lf 107214598307894) (lf 14698111123) (lf 14698111123)) (node (lf 136902151184537) (lf 981870487116922908) (lf 136902151184537) (lf 136902151184537)) (node (lf 1925283) (lf 122609103093828) (lf 1925283) (lf 1925283)) (node (lf 3522871) (lf 8707691956389057855526) (lf 3522871) (lf 3522871)))) (node (node (node (lf 9463472261) (lf 3252619) (lf 13288128560) (lf 9463472261)) (node (lf 1335331) (lf 83569326358544) (lf 1335331) (lf 1335331)) (node (lf 1153027620231119008) (lf 963870381587218484) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 16846315699) (lf 6272631652368769122316) (lf 16846315699) (lf 16846315699))) (node (node (lf 1140973579) (lf 107213659242520) (lf 115461338054716) (lf 1140973579)) (node (lf 4093992973) (lf 119853210615824) (lf 4093992973) (lf 4093992973)) (node (lf 8929206034056095482002) (lf 9298122889031309770816) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 141304224522429) (lf 118756651761676) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 12282159239) (lf 819750800632234030) (lf 12282159239) (lf 12282159239)) (node (lf 31339638464533) (lf 83570400690200) (lf 31339638464533) (lf 31339638464533)) (node (lf 9224371956382669815962) (lf 105014366699556) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3391763) (lf 6936777502612443775012) (lf 3391763) (lf 3391763))) (node (node (lf 85837127663781805736280076) (lf 1116999922454822970) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 103916399648923) (lf 102265856147508) (lf 103916399648923) (lf 103916399648923)) (node (lf 7047274535) (lf 14093533247) (lf 7047274535) (lf 7047274535)) (node (lf 3547567) (lf 891806189405732906) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11208302727) (lf 3506557) (lf 6936804531906789441586) (lf 11208302727)) (node (lf 1026913085091496068) (lf 102265856147472) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 12027736546106338197510) (lf 117653516173364) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16577880247) (lf 8707610877302113878028) (lf 16577880247) (lf 16577880247))) (node (node (lf 10035244966473436856328) (lf 107212585173016) (lf 129755660517446) (lf 10035244966473436856328)) (node (lf 25841409253391) (lf 702645112269930520) (lf 25841409253391) (lf 25841409253391)) (node (lf 48934106488855) (lf 1117010363385905238) (lf 48934106488855) (lf 48934106488855)) (node (lf 2105583) (lf 8707628896098669903892) (lf 2105583) (lf 2105583))) (node (node (lf 84628054252200188107194376) (lf 1116988373153112110) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 101717107957911) (lf 783712104586002460) (lf 101717107957911) (lf 101717107957911)) (node (lf 1810589) (lf 1004423674323501094) (lf 1810589) (lf 1810589)) (node (lf 3440927) (lf 972867685371641892) (lf 3440927) (lf 3440927))) (node (node (lf 121506572181645) (lf 117660831105102) (lf 121506572181645) (lf 121506572181645)) (node (lf 68723839311931) (lf 102265856589882) (lf 68723839311931) (lf 68723839311931)) (node (lf 7315742795) (lf 8117197971152999383048) (lf 7315742795) (lf 7315742795)) (node (lf 3359055) (lf 846770195413827626) (lf 3359055) (lf 3359055)))) (node (node (node (lf 10268778631) (lf 11275624464) (lf 8707836078174203740210) (lf 10268778631)) (node (lf 8486322024707362447522) (lf 1135002771930857488) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 15772377291) (lf 138546787516468) (lf 15772377291) (lf 15772377291)) (node (lf 140754200477880) (lf 891789696731316236) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 14161240211) (lf 89620667285532) (lf 14161240211) (lf 14161240211)) (node (lf 35737416622097) (lf 7084333434206809341976) (lf 35737416622097) (lf 35737416622097)) (node (lf 9076798002144061472918) (lf 105012487651336) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 8658067521) (lf 108861583835156) (lf 8658067521) (lf 8658067521))) (node (node (lf 7969714099905612644488) (lf 10939662388) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 35737953558553) (lf 9297978754052024352796) (lf 35737953558553) (lf 35737953558553)) (node (lf 843877) (lf 129757338239024) (lf 843877) (lf 843877)) (node (lf 3457327) (lf 1062939679261524004) (lf 3457327) (lf 3457327))) (node (node (lf 516119) (lf 119857707090010) (lf 516119) (lf 516119)) (node (lf 8389107741) (lf 119858042503258) (lf 8389107741) (lf 8389107741)) (node (lf 7584194667) (lf 6936741458422261956616) (lf 7584194667) (lf 7584194667)) (node (lf 3391835) (lf 846774590507466800) (lf 3391835) (lf 3391835)))))) (node (node (node (node (node (lf 155655) (lf 3342685) (lf 11945787440) (lf 155655)) (node (lf 1319055) (lf 1117012567442522202) (lf 1319055) (lf 1319055)) (node (lf 105565801365660) (lf 136350717116512) (lf 105565801365660) (lf 105565801365660)) (node (lf 16980484331) (lf 891787497708060680) (lf 16980484331) (lf 16980484331))) (node (node (lf 11342651529) (lf 13086654480) (lf 7305757431078695960632) (lf 11342651529)) (node (lf 92919941079177) (lf 7516618768) (lf 92919941079177) (lf 92919941079177)) (node (lf 1663117) (lf 9150449851752004452406) (lf 1663117) (lf 1663117)) (node (lf 2056315) (lf 9395634188) (lf 2056315) (lf 2056315))) (node (node (lf 29139004497941) (lf 107212853477404) (lf 29139004497941) (lf 29139004497941)) (node (lf 7583703057) (lf 9297942723055982067736) (lf 7583703057) (lf 7583703057)) (node (lf 66526426882073) (lf 891817738707189768) (lf 66526426882073) (lf 66526426882073)) (node (lf 8657969217) (lf 6272640672762163413028) (lf 8657969217) (lf 8657969217))) (node (node (lf 1269787) (lf 136347495456820) (lf 1269787) (lf 1269787)) (node (lf 66524279119897) (lf 864776895597117468) (lf 66524279119897) (lf 66524279119897)) (node (lf 106994141370981130044981282) (lf 122607492431922) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3162419) (lf 7969759143044550311974) (lf 3162419) (lf 3162419)))) (node (node (node (lf 7158066364012550996100) (lf 3260777) (lf 1062952873400696880) (lf 7158066364012550996100)) (node (lf 6509830173) (lf 1135043458626453624) (lf 6509830173) (lf 6509830173)) (node (lf 96718788228421268288241712) (lf 9298023799943902789678) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 13577380161132323242032) (lf 6124985642184786214924) (lf 13577380161132323242032) (lf 13577380161132323242032))) (node (node (lf 7453250302387237781643) (lf 13087014928) (lf 891816085010546748) (lf 7453250302387237781643)) (node (lf 1053944579064422562) (lf 981890277923356688) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 12470512453668972421186) (lf 102262098362426) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 68727732019293) (lf 972854491232108556) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 1677910035) (lf 119858043052122) (lf 1677910035) (lf 1677910035)) (node (lf 1089971177395601554) (lf 9150449835259330035736) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 51133398278219) (lf 105012756545548) (lf 51133398278219) (lf 51133398278219)) (node (lf 3211529) (lf 801730896981262372) (lf 3211529) (lf 3211529))) (node (node (lf 1286173) (lf 1135007172595253302) (lf 1286173) (lf 1286173)) (node (lf 1116994424628641944) (lf 1134992876326617116) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 7047258181) (lf 129755190755396) (lf 7047258181) (lf 7047258181)) (node (lf 3440955) (lf 8707709970787567370278) (lf 3440955) (lf 3440955)))) (node (node (node (lf 11074183301) (lf 3424633) (lf 1062964968028782640) (lf 11074183301)) (node (lf 1351843) (lf 783712100156669968) (lf 1351843) (lf 1351843)) (node (lf 680003) (lf 864793387331960884) (lf 680003) (lf 680003)) (node (lf 8121147495) (lf 738667309266403340) (lf 8121147495) (lf 8121147495))) (node (node (lf 5301985295) (lf 819744752580083736) (lf 12617318460) (lf 5301985295)) (node (lf 7315267621) (lf 138546787385360) (lf 7315267621) (lf 7315267621)) (node (lf 14765719762) (lf 1135012667535917120) (lf 14765719762) (lf 14765719762)) (node (lf 9445872513899808129212) (lf 6272631656766815633428) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 13745439023113) (lf 95668451000366) (lf 13745439023113) (lf 13745439023113)) (node (lf 11363464596172608667668) (lf 9298275989428408090648) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 68725987057693) (lf 122606552907812) (lf 68725987057693) (lf 68725987057693)) (node (lf 3424537) (lf 828752495953510436) (lf 3424537) (lf 3424537))) (node (node (lf 121506572230805) (lf 963875884313002048) (lf 121506572230805) (lf 121506572230805)) (node (lf 138001260109995) (lf 11275075636) (lf 138001260109995) (lf 138001260109995)) (node (lf 16040911015) (lf 14967079004) (lf 16040911015) (lf 16040911015)) (node (lf 3293509) (lf 6789203553321033809962) (lf 3293509) (lf 3293509)))) (node (node (node (lf 13355901063) (lf 3441023) (lf 891810587452407858) (lf 13355901063)) (node (lf 10847144907794593103878) (lf 11275075600) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1777863) (lf 117654187327540) (lf 1777863) (lf 1777863)) (node (lf 2039929) (lf 765688907030675468) (lf 2039929) (lf 2039929))) (node (node (lf 5570207763) (lf 107213659275292) (lf 129756868477016) (lf 5570207763)) (node (lf 131403384971431) (lf 864783497632940056) (lf 131403384971431) (lf 131403384971431)) (node (lf 103367511432038939215052822) (lf 1135026961187209306) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 2056415) (lf 972858889278455828) (lf 2056415) (lf 2056415))) (node (node (lf 119309428007063) (lf 102265520603188) (lf 119309428007063) (lf 119309428007063)) (node (lf 135801968418983) (lf 85767141883932) (lf 135801968418983) (lf 135801968418983)) (node (lf 778331) (lf 105014769516586) (lf 778331) (lf 778331)) (node (lf 3195173) (lf 7748524313849688014884) (lf 3195173) (lf 3195173))) (node (node (lf 8117414157133615939732) (lf 136352529055822) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 8389107771) (lf 1135012670488936512) (lf 8389107771) (lf 8389107771)) (node (lf 16040960235) (lf 8117233999950018412552) (lf 16040960235) (lf 16040960235)) (node (lf 3539279) (lf 7969885246033140170794) (lf 3539279) (lf 3539279))))) (node (node (node (node (lf 1204357) (lf 3440993) (lf 909828284765110320) (lf 1204357)) (node (lf 1269903) (lf 10939662432) (lf 1269903) (lf 1269903)) (node (lf 138551351550108) (lf 1135043456814514296) (lf 138551351550108) (lf 138551351550108)) (node (lf 7584211023) (lf 9127198728) (lf 7584211023) (lf 7584211023))) (node (node (lf 5033271307) (lf 107214866432016) (lf 103366441533496) (lf 5033271307)) (node (lf 101166412513444) (lf 864791188308672528) (lf 101166412513444) (lf 101166412513444)) (node (lf 1810573) (lf 100063075106870) (lf 1810573) (lf 1810573)) (node (lf 8389615675) (lf 7969822179145682452492) (lf 8389615675) (lf 8389615675))) (node (node (lf 10182836929063844724740) (lf 1134996726765027356) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 32439284441139) (lf 981868287690702872) (lf 32439284441139) (lf 32439284441139)) (node (lf 1549304248486510616) (lf 12818907144) (lf 1549304248486510616) (lf 1549304248486510616)) (node (lf 17249018049) (lf 7969741127546529169444) (lf 17249018049) (lf 17249018049))) (node (node (lf 6107389979) (lf 837769597188259894) (lf 6107389979) (lf 6107389979)) (node (lf 106115288719513) (lf 9150449837458353291292) (lf 106115288719513) (lf 106115288719513)) (node (lf 1876163) (lf 891817741928415288) (lf 1876163) (lf 1876163)) (node (lf 3375413) (lf 891803990382477350) (lf 3375413) (lf 3375413)))) (node (node (node (lf 2483101701) (lf 3285391) (lf 120952453627952) (lf 2483101701)) (node (lf 4362346513) (lf 83566373568528) (lf 4362346513) (lf 4362346513)) (node (lf 106115557171361) (lf 9150566940944269787182) (lf 106115557171361) (lf 106115557171361)) (node (lf 7986896947) (lf 6936642381429482881036) (lf 7986896947) (lf 7986896947))) (node (node (lf 1140957189) (lf 136350381572112) (lf 1062952873400762428) (lf 1140957189)) (node (lf 3288686629) (lf 1135012667535654928) (lf 3288686629) (lf 3288686629)) (node (lf 14698602707) (lf 9298276008120105762874) (lf 14698602707) (lf 14698602707)) (node (lf 14020102025499227422780) (lf 7748524300655548481548) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 5838921751) (lf 13087604848) (lf 5838921751) (lf 5838921751)) (node (lf 31339638579237) (lf 1116976278525296664) (lf 31339638579237) (lf 31339638579237)) (node (lf 104576584825608357357961242) (lf 1004396185324437524) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3195149) (lf 909817289648767012) (lf 3195149) (lf 3195149))) (node (node (lf 51129505521677) (lf 102265520767034) (lf 51129505521677) (lf 51129505521677)) (node (lf 32439015923739) (lf 95668786331694) (lf 32439015923739) (lf 32439015923739)) (node (lf 6778560549) (lf 108864469794886) (lf 6778560549) (lf 6778560549)) (node (lf 3350935) (lf 118758396592166) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1543577607) (lf 3187075) (lf 1062968266563715120) (lf 1543577607)) (node (lf 1351717) (lf 963856087935844368) (lf 1351717) (lf 1351717)) (node (lf 178127595151426) (lf 105558351282228) (lf 178127595151426) (lf 178127595151426)) (node (lf 7986667575) (lf 738667311682322444) (lf 7986667575) (lf 7986667575))) (node (node (lf 26939175854093) (lf 878307490654584856) (lf 118754235842628) (lf 26939175854093)) (node (lf 4093943821) (lf 756690509505986584) (lf 4093943821) (lf 4093943821)) (node (lf 14765670548) (lf 1117010363385823310) (lf 14765670548) (lf 14765670548)) (node (lf 1007735) (lf 6936723450620822208532) (lf 1007735) (lf 1007735))) (node (node (lf 31337759285257) (lf 981891932828155950) (lf 31337759285257) (lf 31337759285257)) (node (lf 65424633258023) (lf 981877088213221404) (lf 65424633258023) (lf 65424633258023)) (node (lf 1810651) (lf 1004418176631062564) (lf 1810651) (lf 1810651)) (node (lf 3375389) (lf 101166076067876) (lf 3375389) (lf 3375389))) (node (node (lf 88521223348365) (lf 107215269396544) (lf 88521223348365) (lf 88521223348365)) (node (lf 9224227824150620029082) (lf 864791195288076342) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1108016365720617126) (lf 15839518828) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3260743) (lf 7305739408983605051434) (lf 3260743) (lf 3260743)))) (node (node (node (lf 13745036271623) (lf 11275624515) (lf 7969885250431186681906) (lf 13745036271623)) (node (lf 96218610196615) (lf 95661001654288) (lf 96218610196615) (lf 96218610196615)) (node (lf 14497136776) (lf 119853210615860) (lf 14497136776) (lf 14497136776)) (node (lf 66527500640313) (lf 765688909446594572) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 10134659219) (lf 107212853116956) (lf 10134659219) (lf 10134659219)) (node (lf 1071961176664260774) (lf 92369178066968) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 135804250415255) (lf 1135043453861691488) (lf 135804250415255) (lf 135804250415255)) (node (lf 1958111) (lf 97866467393556) (lf 1958111) (lf 1958111))) (node (node (lf 101715094446217) (lf 13086867508) (lf 101715094446217) (lf 101715094446217)) (node (lf 9076653869361651925142) (lf 85769423585308) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1827031) (lf 105015708942384) (lf 1827031) (lf 1827031)) (node (lf 3162407) (lf 7748542328248197529636) (lf 3162407) (lf 3162407))) (node (node (lf 270363) (lf 117660831187030) (lf 270363) (lf 270363)) (node (lf 68723839311925) (lf 136350717116494) (lf 68723839311925) (lf 68723839311925)) (node (lf 16040943819) (lf 6789140484234552836104) (lf 16040943819) (lf 16040943819)) (node (lf 3359063) (lf 115460130095146) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 1204359) (lf 3539297) (lf 101162049536048) (lf 1204359)) (node (lf 1826967) (lf 136352529055840) (lf 1826967) (lf 1826967)) (node (lf 516143) (lf 1116988373152989230) (lf 516143) (lf 516143)) (node (lf 16040911023) (lf 8117414143935113560072) (lf 16040911023) (lf 16040911023))) (node (node (lf 10403029131) (lf 107215269134352) (lf 7969903268128231079992) (lf 10403029131)) (node (lf 101166412497032) (lf 100063074762768) (lf 101166412497032) (lf 101166412497032)) (node (lf 43435743043599) (lf 9298276005921082507318) (lf 43435743043599) (lf 43435743043599)) (node (lf 16980599003) (lf 846753700323491852) (lf 16980599003) (lf 16980599003))) (node (node (lf 10268876947) (lf 107214598897718) (lf 10268876947) (lf 10268876947)) (node (lf 92487031301390908245950482) (lf 1134990677303001112) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 16711885015) (lf 1004392886252634124) (lf 16711885015) (lf 16711885015)) (node (lf 3219847) (lf 6789167521225479897124) (lf 3219847) (lf 3219847))) (node (node (lf 12550643867) (lf 963877534855512118) (lf 12550643867) (lf 12550643867)) (node (lf 136901614297241) (lf 963856089681149980) (lf 136901614297241) (lf 136901614297241)) (node (lf 1892547) (lf 14966784056) (lf 1892547) (lf 1892547)) (node (lf 3408183) (lf 11140464678) (lf 3408183) (lf 3408183)))) (node (node (node (lf 2483200005) (lf 3482023) (lf 909835981346619440) (lf 2483200005)) (node (lf 12953329821) (lf 83568118398992) (lf 12953329821) (lf 12953329821)) (node (lf 1153027620231151800) (lf 1116988373153480750) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16577880275) (lf 8707529812508821061644) (lf 16577880275) (lf 16577880275))) (node (node (lf 10537246853) (lf 138551552344080) (lf 108864268189756) (lf 10537246853)) (node (lf 4093992997) (lf 117654187327504) (lf 4093992997) (lf 4093992997)) (node (lf 14698569875) (lf 963875879816708160) (lf 14698569875) (lf 14698569875)) (node (lf 139105067049149) (lf 115458116829196) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 14429659287) (lf 138551552704636) (lf 14429659287) (lf 14429659287)) (node (lf 29140480991253) (lf 981868289167409176) (lf 29140480991253) (lf 29140480991253)) (node (lf 8191345281055680184474) (lf 12819005460) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3457297) (lf 90166933192740) (lf 3457297) (lf 3457297))) (node (node (lf 51131384569869) (lf 102265521045562) (lf 51131384569869) (lf 51131384569869)) (node (lf 94905178124558541550665754) (lf 95668786823214) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 7449944167) (lf 1062972121162809418) (lf 7449944167) (lf 7449944167)) (node (lf 3473729) (lf 828755793683021866) (lf 3473729) (lf 3473729)))) (node (node (node (lf 4765048839) (lf 3416479) (lf 129749620686896) (lf 4765048839)) (node (lf 125905424130181) (lf 95668786282512) (lf 125905424130181) (lf 125905424130181)) (node (lf 1459221259480481796) (lf 105560632983604) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16712130775) (lf 747674507178983436) (lf 16712130775) (lf 16712130775))) (node (node (lf 10035172900632860393480) (lf 981891931351760920) (lf 15838576708) (lf 10035172900632860393480)) (node (lf 11068532865973654683660) (lf 7895909108658213191704) (lf 11068532865973654683660) (lf 11068532865973654683660)) (node (lf 65426915254355) (lf 136347495825486) (lf 65426915254355) (lf 65426915254355)) (node (lf 115457138689183988937637950) (lf 6936741465019331723284) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 84626873552489231146975240) (lf 107214061568046) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 93696104730989123407855638) (lf 783712102304301084) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14832853149) (lf 1062954526426628132) (lf 14832853149) (lf 14832853149)) (node (lf 3522845) (lf 8707709969688055742500) (lf 3522845) (lf 3522845))) (node (node (lf 121506840682637) (lf 1116999922857476160) (lf 121506840682637) (lf 121506840682637)) (node (lf 35738222026805) (lf 1116992774421282870) (lf 35738222026805) (lf 35738222026805)) (node (lf 1621361843598311524) (lf 630578717843881992) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3195211) (lf 101166478721066) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1188963496839159814) (lf 107212584452112) (lf 115460666966066) (lf 1188963496839159814)) (node (lf 100617059360903) (lf 95663954444304) (lf 100617059360903) (lf 100617059360903)) (node (lf 12175256455500754599946) (lf 136347495694388) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 136905775325369) (lf 828739301008605196) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 12013723795) (lf 878304192388087836) (lf 12013723795) (lf 12013723795)) (node (lf 4362477615) (lf 783709901536215064) (lf 4362477615) (lf 4362477615)) (node (lf 9076798002144061571270) (lf 1004379691844468744) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8658067577) (lf 103364025614356) (lf 8658067577) (lf 8658067577))) (node (node (lf 119309428072601) (lf 10939531316) (lf 119309428072601) (lf 119309428072601)) (node (lf 35737953558581) (lf 819740900531290140) (lf 35737953558581) (lf 35737953558581)) (node (lf 106390194929471084095537184) (lf 122610311200816) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 3359023) (lf 8707836070477622345764) (lf 3359023) (lf 3359023))) (node (node (lf 221199) (lf 1117010368419266646) (lf 221199) (lf 221199)) (node (lf 4094074909) (lf 117659019378774) (lf 4094074909) (lf 4094074909)) (node (lf 15772246187) (lf 6936723444023752441864) (lf 15772246187) (lf 15772246187)) (node (lf 3277145) (lf 120957688315946) (lf 3277145) (lf 3277145))))) (node (node (node (node (lf 1335435) (lf 3309923) (lf 891816085010481200) (lf 1335435)) (node (lf 1318945) (lf 136352529055856) (lf 1318945) (lf 1318945)) (node (lf 1564847) (lf 837765195719196718) (lf 1564847) (lf 1564847)) (node (lf 62129722695729) (lf 118756383326216) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 13624270987) (lf 117660831105040) (lf 118759604551736) (lf 13624270987)) (node (lf 7181033515) (lf 102262098051088) (lf 7181033515) (lf 7181033515)) (node (lf 12322920488879339913230) (lf 9298023806540972556346) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16846250203) (lf 8117414146134136815628) (lf 16846250203) (lf 16846250203))) (node (node (lf 10268876933) (lf 107215269986368) (lf 10268876933) (lf 10268876933)) (node (lf 133603213631667) (lf 7084387477402337886232) (lf 133603213631667) (lf 133603213631667)) (node (lf 1777817) (lf 860288693293219852) (lf 1777817) (lf 1777817)) (node (lf 3318163) (lf 7969759141945038684196) (lf 3318163) (lf 3318163))) (node (node (lf 12550627467) (lf 100066497790006) (lf 12550627467) (lf 12550627467)) (node (lf 136901614182553) (lf 981870488190664732) (lf 136901614182553) (lf 136901614182553)) (node (lf 1990851) (lf 122609640030276) (lf 1990851) (lf 1990851)) (node (lf 3178809) (lf 846767993974652966) (lf 3178809) (lf 3178809)))) (node (node (node (lf 10000343173) (lf 3277175) (lf 972888576092618800) (lf 10000343173)) (node (lf 303139) (lf 83570400100368) (lf 303139) (lf 303139)) (node (lf 1597507) (lf 100062001020980) (lf 1597507) (lf 1597507)) (node (lf 16309182643) (lf 738667307924226060) (lf 16309182643) (lf 16309182643))) (node (node (lf 3154255887) (lf 783715955561054232) (lf 8117540273311982485564) (lf 3154255887)) (node (lf 7315365931) (lf 119854284357648) (lf 7315365931) (lf 7315365931)) (node (lf 14832836819) (lf 981890279399964736) (lf 14832836819) (lf 14832836819)) (node (lf 139104127525053) (lf 120955675049996) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 14429642887) (lf 878301994572759086) (lf 14429642887) (lf 14429642887)) (node (lf 33538661720085) (lf 1116976278525444120) (lf 33538661720085) (lf 33538661720085)) (node (lf 1810525) (lf 122606552743972) (lf 1810525) (lf 1810525)) (node (lf 3277077) (lf 7305712384087305895972) (lf 3277077) (lf 3277077))) (node (node (lf 85837127663780156267462668) (lf 1135009371618508858) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 138001394393267) (lf 105564391079988) (lf 138001394393267) (lf 138001394393267)) (node (lf 7986798663) (lf 14966997074) (lf 7986798663) (lf 7986798663)) (node (lf 3178821) (lf 972870983906361386) (lf 3178821) (lf 3178821)))) (node (node (node (lf 13355786375) (lf 3539325) (lf 7969822200036403380274) (lf 13355786375)) (node (lf 1026913085091496068) (lf 105564391079952) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 12027736550504384708614) (lf 6443089972) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16577781975) (lf 91268860657676) (lf 16577781975) (lf 16577781975))) (node (node (lf 1204243) (lf 1116982327987077144) (lf 118760812511306) (lf 1204243)) (node (lf 61026049810471) (lf 9150287705672744402968) (lf 61026049810471) (lf 61026049810471)) (node (lf 65426915254295) (lf 1117010363386036310) (lf 65426915254295) (lf 65426915254295)) (node (lf 2105567) (lf 93468420816916) (lf 2105567) (lf 2105567))) (node (node (lf 84122774184073) (lf 1116999921649516590) (lf 84122774184073) (lf 84122774184073)) (node (lf 135802102669491) (lf 9150368772665060474908) (lf 135802102669491) (lf 135802102669491)) (node (lf 16980353181) (lf 12819152934) (lf 16980353181) (lf 16980353181)) (node (lf 3473695) (lf 90166933356580) (lf 3473695) (lf 3473695))) (node (node (lf 121508719730837) (lf 10939531342) (lf 121508719730837) (lf 121508719730837)) (node (lf 4094124085) (lf 1116994973444538426) (lf 4094124085) (lf 4094124085)) (node (lf 7315742763) (lf 8707493781512778776584) (lf 7315742763) (lf 7315742763)) (node (lf 3408207) (lf 8707709972986590625834) (lf 3408207) (lf 3408207)))) (node (node (node (lf 11342520455) (lf 13087604752) (lf 118759201898546) (lf 11342520455)) (node (lf 8486285992611741450374) (lf 100059182432272) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14698504331) (lf 1135043453861691444) (lf 14698504331) (lf 14698504331)) (node (lf 1153058410315055288) (lf 972854491231944716) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 14161436819) (lf 107212853329948) (lf 14161436819) (lf 14161436819)) (node (lf 62126769446959) (lf 7895990173451506008088) (lf 62126769446959) (lf 62126769446959)) (node (lf 9076798001593970114710) (lf 122604673695752) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8658034801) (lf 118757188632596) (lf 8658034801) (lf 8658034801))) (node (node (lf 7969822190145161576596) (lf 7516741684) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 66524816023607) (lf 7084387479601361141788) (lf 66524816023607) (lf 66524816023607)) (node (lf 876647) (lf 516144) (lf 876647) (lf 876647)) (node (lf 3506479) (lf 11006705700) (lf 3506479) (lf 3506479))) (node (node (lf 778263) (lf 119859854573658) (lf 778263) (lf 778263)) (node (lf 106115557187741) (lf 119858042634330) (lf 106115557187741) (lf 106115557187741)) (node (lf 8389501035) (lf 8707628889501600137224) (lf 8389501035) (lf 8389501035)) (node (lf 3490139) (lf 97861098684464) (lf 3490139) (lf 3490139)))))))
set_option maxRecDepth 524288 in
private def p34138 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x13da27cc56f09f110de20c84368873106421c4435883210d229ec56d0a7914e62b685388a6f15b429b453b8ada14ea8fcc44923f147d61cb91f4a3cb14648f251c1849647028cbc237232d451e2b7914683db09340f647d5883a1f52909d1470faa12cc2588328a4230564907c80f0e8f21243a3520da24211ba905c11d02f9482617680cb01111d6e3ad8200a40f00e422b52058222468422b47f3902a1fca3ccc8490f31480e28f818084bf09ec13e800b0b12097a900c237087547fe11c843aa3fb01848fb827e8d0b017434251fb8de60bac10e51f980d2173423251f78196032401351f5883a196409a836ea047159438485769dd33ba481181b11d01479609b91e4a3e7091c02091d30b1209721edc22507b606240dd51f1844e205c0dd87578f7a1d5a8f1c23323c547be181830514d147b634c83cc8af715942bd4de7883a04d41b54de5901e211e42488469bbb37946ee81b5036e37426eecde7036237726f2cde51bb606cc70b51eb80ba00fc04451e98db61b8c3604455888200e408791a108a9479e22684cca3cb15bc32f846109f9478e2b287090aee45b488d43cf88360f3a8f0c203041a05ea8efc04123bb017404451dba39e08d410681e6a3b3004c00d8088a3af47448e951d5802e02228e9c05d050147462e585c70de50c5e1228316a39f08d40bd51cd85960b5471f51cb8d320f3a8e4c70d0871471e2dd80530bae01d4899c8290e5720243954777a2661dda2e0c0bf05c50d3e2e0862f069e161c134872310410f4620d83d0a38b106c34c83d0a387065c0f451c18bee029415551bf8dee1aba179c41f05e546f620c8237086946ee8dd8e711cca0ad47514e71a1de0ac473851bb9cc239e415f8e84a21b0b2488651b98b4e175a8dbc2ef236b185c30a85a0a367135428751b188ca11ba8d7cac501622e928d6cadf01622902719ce3302aa05447164e339d1e053c7194c3b848e0a141b7828296333b84700815120252c2658c8b09235a30ec1c48c42a35b0df41c08c5896132c6458a8b0906fe2c2a8d5c047024546a609b84fa88a700d422951a7840608340be4261848e09823e3c8090f8d4696101820d0305468e022825884c3011413051a18f921d063d78740a33f164c2ca86a2a33b162c2c686a2a2431734890519b8e1a1b1a8ccc611082e0c0405f82e09067215442b8832a32f1014386843a88571bec208823307e610aa8cac6110c06189a8c9c6fd085146462b287050af1114e2d58452a31f11242b784648f0f213c3c341859ec616b486b4181830208140c2518d81fe12f21abc41506ad462e39387c0a2d710448b551898062114a8c3c44900c611928c2c04504b9460e2b79129004e064c10e51818f6245fe4318776a2fb20343a8c8570ea145ee11c8137030545e638285650c1e127c3149177a2661f7234ac6950d2616828bac5ef0c310976123825c84ff092413f51218492448221ec4190e1e0e4421e5173883210f28b8c1f701b145be34d84b50a7145b63dc8813902a204a8b5c233085945a602180f1004d459e09a8239071e060a8b2c691031e0eda8b1c04709a1458628e867a83db18fc07f832683d707ac10181eca2bf16a412a515d8b86015c22f472790a21c9a8adc609081d1a16034846e8d031a1436d8680a2b31c543df444f8882113a8abc24f0b65115e2208456a2ab08e40bf5153846a05fa8a8c61f0ba9453e05c81c3039e08728a6c3c1043920b641e882ca297075405c51499fa20abc80947d58cc605041b741698faa213c3df415f82d2057c10e51478cc6050427d5145844e08042bb875910c6202a8a1c1110ed31da439fc82f0e7d450610087fd10ae1d6a89fc74b102a212a89ec207040a0bcc3748370a2771a5c29c4dd39ba60b1c1628dde9ba7374c1668df2a273026405c5137a26a05ac091513581e208740b081228faf42341428fa681e303c4077821c8ee7091c14282588edf1f5c3b742f1883e0bc2365c1c3039e02d43b946c98d921b643654773a2520872391c7230ee51f4640487d0a267218c41847cb909e1f5238ac7150f95001600280010b7a099a3ebc84f10451f363e687d68fdb04dc10e471b8e361fb2412c5bb08b91c5e38b88248f171c6c3c547cd8e2e1f323edc5b121a50bb620f82ec8e3f1c7c3ed5131909e1dba897c24704c144b606e912b90221cde41b8736a25304ec09f8026a24f04f409c8026a24b04cc09880268877106421d51238d2e066429c512180d20a0288fc3ff046e10ea88ec7a310c6214a88dc4110855321e0798326963b2c741c2837717ad2c765f2837b179d2c6658e8c87070e0dec58c4c87963a321c1bc8b26963b0e141bb83831639446688b8e6105a63f0a88bc2c7058a0abc73851159c7e3ce41608f12a2273ddc79982cd1c9944467c08f3b059a394a887c2d3058e3a1a886c2cd05663f7a885c205041a07a2884c2490036165c1415107840e083c0f4510586b60e9287ec2490b2a0c7c14150fb865a43f47ac832f20c90cb687d832d06723d0a881d01b06723cea880c6e10db2065c1e750ff92ae43de4e98897060225124abd0f712ae0bf445550fda11e43ee7a7833320c543e61c1838511c143de17f8309110543d637086df21e70184032821ca1e31b7c36c81a30a7111462208450a1df0b5416582bf1cc143b615f82cb05a23c4a875c2330851) (ReplayFast.packedGroup 6 0x38295dc5af257300ec2278255248b1db43e440e184464914631807101c14ade06e92b5a25615ea959c307017e0a6c06c9199256345fc399524fa5421c3492752af842a05ea956c429247a056a955d12706e14aa6063849ea54f151c3fc52a198fe2dc463b92a118f54a96350853ca54708e41cc9172a543151c1ea8a890ff3089c18380b1242a1fe440881f7253f1cdc06c529d8612492a94dc13506dd491e3079246a5330bf405f9297a236496c06c43218d3a066c19083d2a4cf184417f9266a52b0a841765267a4ce4a4e9208626a523068c29d528f8ea21d6a42fc6b10eaf1d5c42f528d831e1a441dc528b8aba131a944c31d06d54a1e09a8370a50b017413f528385520f4a940d2250af145c68b881bca4ff496c88d527d88b201b4237527b8b62096a93cca8918c608c4060860f0c4e20e440987e50af2127429f854108e231c493bc1990a75493e1ea8b7118b2499c3dc8739044e2a2463180c1016203623fcc227249d038611387050aca030430780d90e661cd439b87dd0e421d44408849f037215ec0a480e109ba143c08787410ff149d611a811d03c949ce63f86f90c0649c6313860f18c5494e3079253093948ee347884f0c220a6c418917f0f4648ec170526fa2fe0b82936c1a324d71a8429d526987720a641785267844a4996383911aa4c71ac43688626a4c311c492fc5f90929497606d925b8e721ee292cc56f095e448a92bc70922354956020825ca4a711c424a52518c121b02775c1b31dd5493e90a924da2fa06f2925c709223649268b68578a48f030424e524598f6318c38280c10c1e036c39987370fba204424e857b08e2141429a84af18d5490e63886970a7549063dd883aa47f1c4c3df5237a46e15ea91ec74b0f7148ee0fb83b8a47315e491bc813107148d63ee8732a4671c6c3e252318d1a14ba917c0c10e4148b641986b0a45720bc4105229842a060a913c577244b1ac4911c82f1019488690a912b01b5487e0608c62a43b1f1c3ae521b833231c290cc23722e5484e02c805b043947f638e875ca3f708e48b9512da25a48528ebc201103d473606c86270e7620ea8dbc0150111465629f84d0a32708d48c4c51f2415457e05a8026a29f030406d514b808209628a2cdd71c1a0b046fc513d9d06415c1608fc0a1d744e405c80c905d939c641a862698771eb440b486d81fe18fc19446cb8ade1b2a435c41d242521a620f91fa90cf010c8a74865987609fa431c56522890d3e120834e90c3107c8db48578492475a42ac24923f921461648e70909f1be48ca484985a247322e0c4170b8121062089192907b11048c44209841244f2412c443104920de11f915e902b00f48a548098caa4582216c41108590b8620b82e08af315942bc445f8886117a1acc41506b109a6120826884cb090413242678482099a135c24104d50b8e20b82e288f3111423c4355882a0d521dac4130769095611f82548637091418d4319848a0c623ffc41121d510a62088428884f10442134425882210923dec03908a112ae22384aa88bb110c22e44a7888e129a254c447095114c62b38530893b15ac24e474d8f7a1d323ddc7bd0f751eb63de87ac8f3b1ef43ce47818f7a1e0239dc7bd0e75080640a82008eab20543aa47e5902a1f923d7c8150ffd1ce640a87388e9720543a540098f5e00223b6c7af0ed91cc63d787308e5b1ebc396478d8f5e1e3238ec8090e3920d641b88348fc720dc3f1477d906e1df23c9c8490f251fc642487f081db215c076482f90ae21523fec8570ff91e9642b87a48f23215c3c8477590ae1dd240dc86310351c8643187208ff7218c3fd47ef90c61fba3eec8630fb91e8e43187a28f2b218c3ca4651905e1942402c82f10091fde41787f6832320f40c84803907a200a3fac8510fe91e8642887a08ec3213c3b04713909e1c4a3f4c84f0fd11b5e43486d6907f21b436b482190ca1b5a40fc86b0dad207643386d69037218436b4651907e194240cc8410ca1161e40e85868ec7206c2c347619032161a3afc8210b0d1d7640f858684031d8410047598ebe08023a6c76304011cf63ae82008e431d6410041918e9a0642076c73d01d9002639080088e3b1c7400447198e320022389c7130011485e11385650af2203442b88550d1e1aba1d9c41307650ede20983b68773104c1dc452f8ace14ba272c56909c9139e2b484e6893715ac24d44998ad6126224fc56b093d11de222847688f7111423d44ad888e12b22bbc5650aed15d62b28574a04708cc81151f3850e47ca8f6c41b23d944ee2b6913aa3bf0a1c8ef51c9883247228e9c24923a546a62b791a8a397106c8e551a3848e468a90ac231232145ae384916aa31b18fc8c65165882645928aec44322b945be2b6916ea24715648914773808e1dca177c41f05dd0bd620f82f484b3091c12c425b848e096a152c24b05490aa612582a8854f092c15345358ada14d2240c44b0901321e1268c8686db10741b64371883a0dc21b9c41d06e50f4e20d83d2879b106c1e643cb88360f2a140c249050109f6124827c8507092414142ab84960aaa191c24d06450c9e1268326897b113425e427b849209ea27fc56f09fd13f62b784fc89f715bc27d436b883a0daa1b7c41d06dd447e20d911e865709341954325849a0c92194c24d06510ab612582ac88cb112423244f78ade)) (q (ReplayFast.packedGroup 6 0x11ec38f8818a60f4c1c6488cd50182183c66e485f860e217c8d78e810c061244829485f8a9e338c0c5868d10bd4c36194836ea61701b406d53098182183c238849d0fce46bc39d80d8a60f0c046039301186933762b58413061e0edc3d587a50fca0804410849f024a04a4097864308b22cfc66e93058a2a13f2981c68f0d1a3292980c38d22e61b6c36e90f090bf1be411186030162217a97fc75703794bf63aa87aaa5f71e943bc485f90be06f2912cb7b19d539c630183070df6485491288110da239c297cc811106a213e17d884ea5ef010c89c52c5816206f2953c0430171485e2a39216a2e30e346054b7b96f645c45d4830714a945c637d82270a8e2f2c406882f22e22b24931c6030d651d8e38b8762a2e3089c5e588110e6e20343a880e10a8e2dec8b892a7199202c460581c101ae040c083806d16860e649014c7784da0bbc17686e918ed45c60fb80cf03791d7624f849d0b761d7423d50f184da0bcc63bc21506e12dee37d86a522e22e3c5d48a5524c614fc2a08ba116f6103430186a103462e5429d80c10c1e11c463b4b7b887610d45bd838d16a92dee36c80e116f64bdc5c181a3258a43c297bc3ad061e3ff497ac325064603ec8b752f3895e451a931c2310df615e44068811105e20d493151718df6089c2a38bcb101a20443a8882f0e6e20d48b852f18e621f228b8d1711592498e3019262a2e302c48b852ef8bae4bb638b87c09e6b01b479a52eb807e484c01352e9a4260222973d2230aed4b961f892d6a5c71ebc0c5868d0402136429752e1826a05fa925c23324954b7e15482a50bee4a4296ec04125b716c489752d98ffa203296bd11b037a4b4e3aa87b8a593030406c5245a48a115a963c60f24f303048e65271840e10ea3f7c7ef101615ea935c31d004d3cc60c48f30a41f064c0ca80269e6b098c14a4f3187d24b22797c19903d131fe1b2832698f71cdc3ac4c778c4e45dc24e4c719062189a631c1972389316636a86269897064c08c81e682bb15ec907815c9513184405f87e70fba1cec3c088311511305e30880bf101620448bf8737106a2a268cc927901b103860708a89060e31ea4c4c29b1f71261632d86f29307184c24e46398c721bca215c61305c1038663b8c7b0856260c4c28c7f0ac21c145448c1701c2318c30780c125ae47324c2c0e10c06261424784870922414c813854107ce31c4625819924d526160708e791d0a0fcc1f3848d18b2312c41dc237238510ae5448c17107631ec63b898301c226244c280a9085631fc8cb856118b207ac8838f3525a6312c0cb8699079e471407982a125ae49c416786c9090a182429d8c71024244bc0138f2f0a4e3cc40f686c504ee4b1a938c70524ae1edc41a9270a5af17e436452d38e0a03841d683d924ae1edc41a92d3238249c496ac0a924bd4b4e1788fb90c1a49e616086269e6b492c16a82cf20a63cd43048b15808e44ba215c0a918ee31ec3828a89182e260c93c8c5907e610ac58a924aa4f331ec3018c770e0a260c070823708761b6493c52c78dba0bca58acb1524371ee4635c8130af51d7638f875c982f08c463b483b982e31ec54480bf130631dc38292c718b220ec06c929d25321ccc8bf82bf233120ee9638c590e0a18446358627106220ec8bf87bb23320af492b4c6b85aa0b0492b918123312c56070853f2216140490d8541040608d46388b150a0a31ac968c4af0a721b8c27d52c78e0a465c63f92c70152180c94e52c7a32e31fc11b921b242a204441a884ea437038429f8541243607a294ec0bf0c224732927c3f50dfa446a921c0bf05fa0362621c6e905e92f2e2a38b718df615e24c1cb71179631dc5448c4318b20fc45448c7b061231dc3848223253a499429f87b90f6e1f9441a89830152493a621c0e1258e080c11c8b1525a231fc3868437071a31ec6218129082a03842ad8c632486062c0c48c71189644ec0f691caa4870304307856504461d6439087e31016127490a84710a86490a968d2cd18f54b3e37283d0a59b0ff495352cb83124b2634783b8a58f159411180e1087610d436c870d07320e3463d8c7f162a310c2a384150252485440587dd18c6183c0608721093a061c0c5818908e231c4625853d258b07b41e752738bda0a9a3f6c56f0fd949a63288586a4c320bc3d9523782360454013521fa3ee0872326c0bb03ee49a2070ca8907aa31ec63b80e10c9a101462c8233060a49943dc8739246e02a490f80d8a46f0384326840518b20f5463d8c7704660c1493287b90f6e20d43f2924b0a7e260a4c3d2370c4d193663f8c7b18ee0f5454482310c9a316418492650f6e20d49394983951231ec63b870518c6183c060849d24c2189a326c0e117960f544c48985130e260c1ff82371896180c183868f2476305c912853f0a8231c40cc92bf25824a8c8b98b15071a310c631818d8252104c18382310e0a159430780c1239a189c05780ad107220c439c87e50402206c06d849f031a193c326806f00121f4c22f52c38af6483c0ad52c18db21b7429d8539238212dc8fb82f0a57f02dc09081e4a44b1c149129214a56702c495952bd84c60a42950c2ed05e6185415540e198ee2a2463d8b710162088c1ea83070e0a038462c924fa43e4a5a070d2a116e20f543fc854318e21a5c29f8307249e02c45e584012546312c58a84130312) (ReplayFast.packedGroup 6 0x3440ab4cd180a209a2660c2ed042a0dca65dc5f5055532d60dd81f502ad31660838221037530be34686b093ab0c043134313a5fa06ea0c6c313031a27546644b2782720daa4eac9d5155a275c2ae8c590836065c6178b27074a1b5493a80a9198a15743018307257e1be44ea89d7046239c494e8541184a33042b69171243d2c9e6178b2707262f92593c55d18b22ab40cb92bf164d32a617682a1224d30be556855d18b20c1c0cb92bf0df232a4593cc2f164d32a62ae89d513ae047436a927502fe05ec054850100da331411892b6985f30bc6624ca5863a47da617c2290df239c42a08cc10d4214ec6178cb508e215ec060860f19471274650c7e3102131665568c59198932460c9811903c931662ae86a508120c1c3018e71204e15042488f2f198130be4ea89d70a0214144358cba98430c3c8b24a01825e280260ec0f306452c860a084fc940315a4209864f061e0d5c4ddc79d107d256606080bf1851193625e84ce831b15740c688af11662b14564864d12b20ffc0cb911f2386079c95f86d90dba02d408c811d07a2009c30189bb14f60aa417d85ed204d26ee8fb86ca92b3193420c8aa112b226ec2a08ac1140248ec53d4a018aba066495f856d116622bc8b891f71942087436a8c2f074d26ee37d8aa10d1e180c358885b106a189c3078ab492b32a84347864d116622bc20c860305f629ec5358399071a290411687a90a822b040cc855d257e25623d4c6fb25011b2e179826f04ee0e9a326c8b3115e1574070843522e60ffc550864d20aa1504560819924764afc9608a7a8c9b10d41ff8aa10d1e180c8b986fb116622bc2ae82fb14f629ac9808a99061e19343d188530d6215049848ac08c9b2a8445988af0aba45941db8ac1030e457a0c6c55d0d964184326818d142a285c3d483ff032e447c8e18307257e079c36c86dd016a04641e880270c0643d481385ed055225768fb82f28f53193437c8603180e0c1c65483750aba10640708399071a2cfc648830f02521ea467192f5200a26ec0cc895c937732a461a829b24e63ed24aec55d257e285c50a8959a2e230ba3d4c307195245943d387a90f3220d462c8356831b15742a083070c0606341ff91c30922409a0c6c603060e08c437c855d08321a940708a010ada06648b792bf22e20ca4502818d071e0e6493a89bb015202d436a929d004e08740658bb8831b06642ae916f060e45c419492bf083203840c683a712b22ee491d8bde92b328144988ca0831b2814301830704621be420c86a5071a26ec617818d1642308460b857b0a021414651886b90d612bc3718538831b180c183868f247625644ae8b05183a063461449bb8b3a16444d189bb0c162ce61879004940b113422585369403180c9818a0107323002500cca51402281459c8c01071a32340c68cd0994347dc65051718332157408c84b703ca121c29b4ca18ada0874893836119aa1b941794c2f8ada47dc10e8c2f0dca185466a8027055601941764c2f85e20bcc8e0826f0a6e12bc0a1464da0c210d41ff864d142a285c6548307247630d46178b3f023a1b5428f817e985f10d41ff8c07260232a407093071921280e14d919925f60ee2326d1730dba1b6421a83ff0df215741188541060e3284347923b244a45c432681990a76121c93a464d823a08c46178a0714061b540bf817b0a0201b42bd880b10221e8c39b864d01b54896183923b086a0ffc8b9855d244a30045dc893112664c22650c3070db215744dd89bd194a066429d92bf194211c496080c10c1e12745448c20a44b10d41ff91730aba038491d9225260e323460e89a513464c260cc915ea60f15741bc830f1ff60c8c0f68119099d48968b986d90db610d41ff855d2602256c4af8c2f033245bc66a8539257e449c25b930ca2e3157446f88e116422ce491d8199160a457e95f92c0a0c3157418390548d971b2c5a1851f143a287c36a811d02fe0e6460546d58aba0834099813124ea4afc8af46cb99d61bec07086cb0a021b548b9911f06ea32b483091711925418611885010af6203c3cc8129061e0d5c327851119bd1b5611886fb0db21b5467285410d1a400e2bb8cd7901a20bc35746cb99d608c437d8a1f143a157407086cb0a8233940cc92bf0daa1b8c36c86a122e632b41ba886b19be04ac282857b101e1e64605838d19260c3c5bdc64f06ad21ae257853709f611fc89446d5833208c42ae853b0a72335c23884a1095e030466f812b0a0a15ec407880b0fe21f7427286d509391b2e675855d0d9645cc88f8c0b071a03846568c93061e1a3c11886fb16f6400c2bc880b101a1e8c41783b5056a1ac2365cceb0dbe1b6c11886fb143e28742ae841910d610c485f850519be1b2c0c3820d0332065c27d8ce52606128429787fb19bb202c2bc46cb8aba07a495f81e7016a44a408c86cb09fa018c013486b943a10d41ff8cdd10d6337c282904b05f2302c9808c3699bb32b40708c9306f20c3c8308b7b83da131a189cb7b174a2dec5628b7b244a0c4c6624cd588fe217e0d0853a9033005c091471f8df2088c30184e381624732189c22310be14fc2a28ce306260c1c35081a319aa4c2429d431390be151437c822301c232a40c4868f260e3354060860f19ba0c4c39991af01b10c4e2b584130f461f74390881b07720edc24e849f0126179418984e30b7e))) (q (q (ReplayFast.packedGroup 6 0x4e8c1d48c23006200ac6904c239a0a00d467a43a99abe0ea40188d0e875312446d3425f9abe4e341d4825f1a8a4e8c1428d731a0a366c6d293a51b1a20a43958d588e5f0be41818c228e4f1cbc3938072983316ec2ea425f875235146af8249083e107412f43a99abe0ea49d1939f1aaa115c3e08717274636546a88d428753357c67c8dcb0752342c67e8d0708ae1f0438b85d50c3e34349be8491273633ea1d4ccf91a3e357c6e5883d271a30646ba93ab1b9620f43e4872d1b66051402980730f821c5c1d44c1999f2347c6af8dcb107a1f0438b87c90e5a4e3460c8d271a4a35a2693d3a71abd34966af938d083a107c20c8d250baa17642da827d05060a140258d8f275201d2692cd5f271a187c6d884910566349260cccf91a3e372c41e87c10e2e1f2439680530b764dac6d980730baa0514180830918320ea268fcd5f1b9620f43e4872d271a36bc6bc93a71ad6014c03980d51a4e124415a8dc8875335246af8dcb107a1f0438b938d083a106468f82850752199c9b58d7901aa349a6a4cd5f1b96092420e841f092235246c8825e9a934e3420e841926d6364c1428667075133e66af938d273e35546a48d3d19f216ec029883d0f921f04396871700e617549d7861f0922355a6b3cd731ace357a9d9c1db254d4ec601d803119f1359e15793a71acd4ebe69e80d51a294eb60188457231601ca9d5c5bb0062107420c87c90f821cb438b8db323724ea60a2866716114e969c68d9b0b7635cc6e585d50c3e4e926acc6e10dda014c6d980730cfa051420f841906060be460c8c249a3f363c6b78d1f00a635629cdc2b319e9343e9d18d0e9b27364c6c785bb27354e9e20d841d083e4e2615393890549372e6e585a50b4e4e966d3937d1ace35cc9ba82b31a414e8e143827aa73f4e7c2d485a71a894e7e6d285af1aa91cf63cc873ca73304ac991936fa27e05622e0c30113aa1ddc2e04d51a71a35249b5866f08da35429b4d36917754d9601d93a304a936ce02980749ab303540394d379b5634dc6ac4d89828a4dba69bcd89066e0cbc69b4d95851209ea69bc03b271a36cc6e58d371b2a16ec9b282891a1e014c9cc84569b134e7c6c45365883a10649b253a38ece1c5c9b553a180a6053c03a539f8836107420f8325064616549cec01705054e6e8a88d6e9a0f4e3420e841f0b6a16ec141805d1a0d473618391cca733107420c87c90f821cb43b6871700ea20dc2eb8145070e199c1d28d94a72f177c3b053958bca11e2635cc6b0f352ade2838509156d4e4e55d8a410a0a2b129c8c41d08320e826c8cd55050a36429c7c56b018e08023b5ca3106fe28d23b4c0e5066e1da238ec71d0ed54e3620e841f271717340348282a713164c9c3c01505054e1604985e508f54e0e3cd874b02b1306620e841f083230641c08afca70333241c08c84a6ff106c20f9370a6fb106c20f9272a6f7315c17e8c14a6f314540be53778aba07929bac5b104c1491601d9245106d4dce3e3845696c72d945b183dd16e54dc604c82a48ed3043c3b48836a6df199c1d2536d8b76014c22f536b8b7646e29b2d36507454da6571837d177d4d9e1bf8bbea6cb1b8420e86ed083219f433d8173074109ee20e841f00ba09ea4eac61113a94cf6283933ca6c70fbc420536188261a3c40d535f8f2a1ec29aec707045e0c2494b535b8496092417746398c7a18e29acc68f0d614c2e30f930b08dd260e0638982a6af04dc0be4cd78a821a3437d822717960fec66b4ca384620304651857aa6ab08e421a535380a200c403a918b08a14d460958701269f08b49a6c1590e8e203c2bd534b83461a8429c53498e1619fa801c6fb2005496e92d842ca68f062434783b6a68b19841b953438df615042bc50f58dba43d417952c984624b2299cc39b26714d0617992a10dba447a965c3fd05364b2a99fc54703794cf6095864909c920863d28820a677488c35953398e1e45ca8b4c099049645a2926c2270316150c9268576a6430e049905337870204a432583589c9f393c16982cd1e6d393e74182c71c9d4cd699a8e77058e390a99ac2d3059a3ca2999ce93058a3d32998cf7d20ae0b14760532f8c924c8c42588130fe615ec0f884e4a227180c3d44ebba2263aec16982c71cfd3aee82782c51d754cb6307881aa657050427f52c3845a4b0a994c54115c14c9e34687a8a64b08b40ad53238c9219ca990c12926314c7e07e80f904392b5e2818ad6a63b12bc27b531b83d2470c0ca82aaa6331c04116850925854c5e11583ef0dfa0e0c21451898836065c10e50fd832e0f4236ac2350daa462263fd0fd18fd4c562ae92bf1922009a989c7050c061a342a086b0a62309b417a530f857234f2986cf2b1cf20ae47dc4b7b825e2dea946c3d905364a32984c1d101e14c1e1dc93072235495e14d83d90d22063c92b83b9260f1e943d9530381324bf2977d2ef08ad4bf62f682a8a30346041704c638806318a97dc23324ad4bd62b086c6a58f065c8e552b786ee2a62501c691140531c640d8c70a503162c2d8800d09021252912c0c10446487e5e5915fa2560362830c70504624b1a802c0cb04ee0bca7dac117023e009a63dcc7b01b10526118856501b61ccc39b8721102205242bd4f2f807a02e2068c4af09f5033e0c48413044603440dc80cf01aa1cf43a3815681a31d4c3a787470e42) (ReplayFast.packedGroup 6 0x234c46a85a0942b0894117822b1451200e28192448fd7149c68f854b10061faa4fac9f50a0a28529e8c229045a2b129e7cc35017e2b129e6c30f06894f2e18080bf22be4852972c2270e124b929e4c6030df2189a9e3c0c10c1e127a9e2c09905554f0636e86e50d814efe385867a9b4b1c3c6d253a1846e10e29cfd12502f54e5e0c59282a56b08c49a15283844e06f2922c7012645487640b87bb22d5450e142927a8fdf1c0411687ef26791b4e29786d30e4144b61c7817e9b8b211c3394255806e450c12a4dbb87760dba6dbc7012499368e29f84ce9b1b1c8466e4d7d803a003c05c4d77805a4e826b2c4030d89176e3c382450ec20c642ed8d8c905b12f426647c3802e0c9a302c7c3105a18126aec28923a534fe89887249a7702641544d3588e612446954d318e5a1f4a696cd2d248a2c42696c5030a122c32689c4731a2634b42488d349a5b160c69682c71a611d8e3b185d48b07160c24784731a5534be118912c9863090c2d293968b071b9c36f85830d8234e42c18473186234bc6958d3b0dde1b9c10d86df0426076c13091a30ee60bcc207840d0b161634951838d2356321c00e92829a5f34ac69d86df041634ba69dcdcf1b8e1aa46cc4d2f83b645cc2074d29864e0f4a618cd390b0611cc6184d198706339e0ac923d085130c636f8dcd0dd630c433e8ce71b0934261c180e099cf339c30f8dce99cf371c10586df22e61bbc10d856d19ce33c46658d29094e0bdc2608c391a5e4e7c1784c31808e1bbc10d8773162a096417985a30b16163414593c1186237146bb8d5d1b46342430f805118720be49d64c3184361bbc179856d1b9e361430f8c311a3234a669f8baa9a3315b46188d2f273e120404d8d29056a3462697c6df0416125469781db0c3e10ec5658303199534be6db85271b7530c667382fb18611db66be8baa8b0711cc9ba8d2a88e711cc9cf85831aca34bc3b68dab1a751db6159876c9acb373c6b28472a3fb4bb48dc518fa43a114a6b2d39f05820b346b244a3894647f26becce71a7f150c6764583858a11cc9cf82b91ac911ce2c182c508e6160c24682d31af933f607981228edb36ac69f45838b061db46e78dab1ab51db61668d848e4f17b4155458388e6123469a82cd1a6111ce2398d38895b128426744a79b8619bc6cb44739b8e11cc6d684a71b7237342d384c11b7e00d467e816908ad129e23984c11b7e129c6dc41af806a06bc06980b2894f371c2398dad006a37342d384570f7e1fa42c1857f0a02023c2ee8527094e12b40038dcf1b56356c393846d1a211c9e3e087170f921db439680350b4e46e441b85d50e4e01d437f838727314636060823119e74ad406d4727835e034c39380b288e711cc6d64b358a5614a48eb4781a3f211ba239cdc71b9a11cc2f0c5bd0b764f0a239cdcd1b8600d42d384570f7e1f2c6dc93bf0f821c5c3e4872d0e2a11042b7856d237219b4334866f1b2e131c9e085950bc211348c684591b1609143b084731ac21796237816f051247aa239c4590ada457422e85030a0e11cc59a816f08dd178667991311b9a158c9e18db504821d842f285e10bc620fc3c0918f08d2012c68885d500e6466413353c38ade35848fc8db4a78315bc2b69256a77f15bc2b685830c5633f492b8dbe9a5f34bc1598d309a3f149c68f53bd8bda182a9ddc0f3065148ce9198d1e88bb015c2e1845c999f142466753b9825608b428286fb242348442bb53b78b160aaa9dac03d2271017e02f918ea76316ac22753af8f7e113a9d5d38d021d4ea628f84c6a74b166425e53a3802a21929cfc56d273702942fb8480a71b1cfc3e28450a6e7005405c40c381860314389532b8ade15b46e44b4186e60e9259dcdab0d812b6656c8b41166a151c59d4b418a8615145a0442b818e10aa8d0d1a102151fd63fa87c0a303031c3099180a653147c0be48218d22208461052d78e0e109a93cc2330e121a342a083ef26c6498693086ae9b5f1f243968daf1b65495e07a84bca48b141c6334dcb81e646aa6e4c44d231936c62d892549a1f175468780729b5f1f0438b87c90e5a1efc38a85bb1abe014c2ea80730c1e0c1c11492789b5716c458a4da78df61aca6d2c239073a45ca6cdc249048e0a3a6cacde50ce52b6656c932915b5364e1c983709b234bb42ea43a98b4e0ea26c7cab7272536361d682aa9af3015c1334d758f4a0eda6b9c3bb238135ae34b853482cf05dc0b3821c9ad3066429e4d678b7a01441334d5f8b76014c22e4d5986b60a026abc6990d8535562de8cd09aa30d6c1934d498cc64caa6a2d23308ad350e01d82549a6f33d43394d278e421ec2692c22525ad34862d792449a3f03ac31a84ac9a2b054403a4d0f8602099a686c5af0076115a67ac7bb10991e3667a91b88ebf0c643c6875e9a17115c8c580748e471c8c3e44d07a6e61dc222ac14f08a9341602893ac99fb023c293847a875319bc2eb425f9a0a33f412f83a90b52115c3e4876d1abe341412f83a90b52093c69b88369a0b097c01d8cfd9ace097a1d4cd5f1af2097c15783a899f70bdc92b43a9a74e35aa12fc25f075236ac0188d0f1abd0ea61d4825f276235121d4cd5f274635146af93a31a7a0ea46aa861f0b4a107420f805d050616d467cc5d519eb20a4611c7c7089d0ea612f83a91aae124412f83a91a2a00d46a243a99abe)) (q (ReplayFast.packedGroup 6 0x494454d8ac70c9608b4458cd950af5031654c8a41158a4f4409480c50e0a15ec22c880f08de1d1c0ac810714aa10141ff8511159a2a8455d868f140119d653f8a2f150a0384094864b26421c14284822d0af6203c3a38799108e056499b8675005a308a456c6f10dde11948c380152865031654c8ac5115a22c455a93d102521c142bd92c3101e202c3a387dd02b2127c0828109018a030c3928072a8970994a22828505f60c1c18286e50dba51049288aaea89314246db5447861e4f92a20c6032882388c7d98c7d21ad511618383050b1e1624a01825900162eac52f842f288a147c9ab91b0a88b29ac37f8a5906ea0f542c78589074e28aca2291b109a24bcc29f855d14ca29140c58221020e06ec3a8880d0af2299aa22ca670a021bfc116857b101e211c2889443a646298aa20c60321d150fe37b8672a3af192c09491d6a87b017402d8372a8771c0411685090af54dce0059372a87304e419454378e5a36caa1ac1c90171504e0219412a867019c950914d05d91f463b887d122b9486e1b08280a37308cc90d4f119efa3c442de846908da3dac7b08f7700ae420c3b891310fa2208c8ae850723714d7e99b935f085150c67a6861f1e9550be1e080a1254150b61e082aaa83f08aca0f475f8de21bbc1938325077a03dc10e43b18c66170c1d8875ea857026417654298aba1342a13c1e109a1509625087eea847041c9a6542188020ca2a0fc509243550760788122a83703549d65407864a0c9c1ff9406a833408c8b687fea4371c2490d87fea26744cc03953f78dca1b7413693f7091e1b02a0bc5bd25dd505670a80d51d254fde17386e50dde1b743748409081e065c0ea93f710d1504e0ed8123280f007405c54058ab61b029fbce1b07a547be98f84bc97571b74374916084cb09948f78baaa75f09b41b84d9384da364a9ccc64b137547be16590c69bcb37942bd4bab84ca43148f78f7d0dca1b74361825705920ac45d58ec11ff20c1418393af240244e28f7c6e50dba1b0c13290c517561b749cc94068c47204441a86228faf47bc5f14265a7ee099416587d71eb149ae173828e8faf1ba436e867d056a0b2c166861f086e501412b87d724d60c0ca06ca87070a2b22935c58f0b16332462b838706f63a947f08b25190a02649e2929b27aa49aa3ebc2b505960b3430f858b0b4642147448fcb01320aa416c82e70fae3e6aa02c6e90dba19f415a82cb0c3e10dca028be318160dfc1c48bd515e23f8409a93f906e1501615a82cb059a187c2c585a3210a3a247e5809927f20aa47cd82d90fad4fde13286dd0dca1b0c21b90c917560c1418393af95020fe45574c2798220fe46134fa985ce186270ec58d0b16162437293f706b60c9c00b819b05060b9c1e84e1b81ee0c9a63ec031184701446b38d3f00e51f5e2de80058baa208c41491310f8e001422b4265a80a099416585b3050a0a2c7d490b10b464ff470d4265a80a162c2d18265281e3d5c1588f611e46026415482e7275d09961ba85a30dca1b74142828b0d861f5c1648bab04ca3aac72e940d1bbd2eae5d583f907e60ff45b7920118ad2eae63e83f707d62eac9008cca84cb168c1ba828b0fae0ac412b828505f63ecc86b858b0b4650346ff8099278a0994611877084cb16f42c785890dca1ba484182650096015c1a480271c3a066c2328467079e04ec0f684fa8faf42bc3eb93fd1c3136466c88456a7fb16f49fe5411a7ce1c8c6b353af9e220a449d7858b22620ac4791809905520b64841846900ae3daaa06c05100624f9c3df87c922621cb46b3830100e55016a02940ca81f503c16582c91ca1503e72282cd1ead5036a04940b85960b247625409a1920b3475253f98b1616249fc54058b161b9436e848f090e1b1c8d194052732501c60683fd16a5501e1838a6d07fa2912a02c6e50dba1b1c7aa8f570c3e0ad478c93c5273230345a9854525222ffaa01c04704b1500611393268f870d6c3e18d58a7ff210c33953fd80624f9c687c0510f7e1f243e091310e5a1c5c68753fb907a4bb48a853f985ce09fc00a82a8a7ef1b941e683cf05ce028415453f585ce0a9a195c58d0b120d6c6ac801706554e668f7920117c64d961838a5ea5df169c97744558b4e115299fc50727310576116815ca65f140c99746cb81961b2a94ec30125392a261838a88982f0c1c60b5297845e4a5a8a8c5a522a14c9e2a093268ed300dc3b445c18c221702998c5a726c931fe0328c7e9c9f393c99852638df2498a94cc227267d499e3839266a4770f9c91d5217845e4a6242bc3e3242d09ee13d8856a7e70be443e53cb84624f2a9cbc543272d1fbe28187eea7e3169c90343a98b7a0ea29f7c03508ad4e3e20b938ea1eb032c87a52bf8aba4afa928c55b24a1490e1179242a7ab04f49ea4d93826a364a9a3c3e9268d493e112924e9797089c5e544538882114a3ffc7090ffd4fb60818582a24715b489153eb88124fa6207819707a54f9e2d3883c9643198c59053df8aa64f7a9f2c64b06ad4f8e04c809505e14f862bc8ca1093d4f7e25793dd833214e2905c23524154f6e106820503c917be2f78480a7b31bc4374856f027e13f49ebc06304394f5613983708937030424d53d381ca0952841c5bd04cd3bf683883371df93c0e84183371e05491631c832891ab08ac0ac4695849211242e6869491a7) (q (ReplayFast.packedGroup 6 0xa1c3978087007a504c23693a30192509c79753a385da509c89c4e5194ea031436e93a30fae45cc11c914b14ae25fc9fc820905b201b436e86e91ca22bc46028bd52642302c2368682a74729d406282650dba1f5c01e9173047246dc40a4e1fa262420a630c703255929d606282650dba29d49fb9173040a08e470f82950dba1ba414b867d27463184a2f8ec904da5134654838728cb30dc17c8ac8a8bf0c1c17d941504da29ec537838714595056a0a945f145e0dec518545f87020e1c53f5415953203841bc8a40a747162c2c486f10dd20b9c9d193f49c3f387c9fb53fd94d60c1c6054e1f8dba295c16c91730472168c374867d28be31849fc82091c3e29a4a0a8af1180a302c5ea82cd2642396474893fd1d15387e1838e1f059a187c748545fa8be518e578946198160e1c5e4545f860e29ac515838714b14fde3eb82950dba1ba433e93f6a7470eec9d182a8a7ef1cbc13682e727ee512c6309431a8620c0c1bb8a96a86333241bd8c8498c3318474982b31fa94fde1828307151e2a04556837b1e973a5416690a498c30b3415a8e6294eb03141328a7518c20a5436e9173046e080c2c6858b0b121b9414b804528ae123c9e0840d07a6501c13686189e17291c516810714dd3b266f780e118820e045894def9bde0e1c1bd8b1a9bdf324c1bc8b4298c31b748b9823714ae468c11c820301520f542d186e5091e121c29d8c6127f2026410492a71d9237bc5ea8bc906f22bc26f7cf471bde3d2c9fe8f0a98c331846f98f1b0062115c3e0871727ee30145788b5317fe51242ec53f7860e50c43108a2b14ce29145328155249929d606282650fae0a542c6858b0b124fdc30c472f8e5e0c1418382fb14e9517603282809c3f428c70a909318fa3e724bfc97f1c3d09ee21786f10dde09ec044871924254ab611592aca8b70c1c51e4f1b9e363d8278ecf1d056a3daaa2ccc3905f22b2aa1ac0972869515e9e283ff2271515656483031991513e43683729c8f391c7b05365832a067c2064e47859a391a788c22d264d031606294410b65394672783071ca2187c51593f91e213b261838ec914b228ac0838a4494af513c18382fb14ad1f5e3eb830526c909ee37286ef0dba09ec02e838f01115106145914a9e370ad478d542f8aaa1b029afd35f060a0bec5d8542b83460f4a6f9cdf31ef94d7e5f182f7176d486e034827ea32b019490d40c5818a16ca791cf77056a3c7a764cec90c3e3b2a790c51f07493946727861f1c3f3c8c1598e509be70ad47904ded8f221e5a6cac0c92855335e28891f88edf16f46b3876f0ba931866f982b51bd925fe16682b51c791a2e381822b26bd12b6095812919150316062826506ea1b743748cd7095a19ec3458ac3159225fc3b1c3d50b1e1b9436e8aab283e318451f468b84ca031466b82850b161624256846f0c321c6422c86e90dba19ec12b837507aa163c2d186e50c1a0c0c6ca842f25460e344568e1f232a4394928868b167a2cb45a282310e0203049f0853f0a8221ac59b468b8a1228345088cd3191e33b42b580c1082a192c37b849f0fc21f8c3c98799108e1b5c1a193370ce218cc34585bd0ec5439663a85091625387e2d18e1f21ca43449fe8faea32b1b9436e925103193656181858f0dca1b743068cb31992330c2848b2518c31b54928840e895b09940628cd706ea0f5436e85010a3a12b45618ac923722aac4bfd2a3071a5102256c265018a335c28e8257050a0c0c280837507aa163c2c585a30b121b9436e860d0c3203a428f851124a212b4217838d031a25fc59e8b1b046236524bfc22912fe28345088cd319b6323c676812b0c9210540c8497f8e0248442bd8c8b12f7203c2f1c6491b8912b638c83751992330c1d28b251972102420793510fde32940ec83b1820612b2074c3750dba18344bf8c5701c225ec63a8c6125460e342b282310e0203045898c41194615eca1784150252192c407880b0f321c8440d933727ca03a42f183b099af1b9436e86e928065154237867b08b246545438ac309a249442a7855d15962afc66b8a52a32b18346028c0b17da08c438080c1232a4f82a2ac3750a3a51545618ac928ae147c51f54578e021404116857b101e211c2889323157151562808c05181608c4380857b101e211c280851126462fdaa17c0e118ea31843808231285d514e78282cd1c7132ce1818cc31966332411880c10e0250be24f8ca10af51c66107942f05d906360c68cf083231bdc060856b045219cc42588430e961f941009361103605640ad849d01c602443468107021201bc0c88718a8a3068c0cc840ca89f29a417c8bb6a89b28fc17c8b0299532a1c17c8c14994b329410a8ca8994b1bc437786e9043a32941b9544b98ae51161818a86a88328fca19ca97242308b490853d185f230dc60d8b0327a230ca397c72f15560bdc53c53d1846248462848d958c9622c638088b0818b09941ba86dd288a0a145d5944b085e4a8c1c682fb060e1b9436e80c514f628b45378a7114ee1bfca2081290a1208b453e84050d82291c29f81072421031617d830707aa162437286dd018a140423788ad27a251046ca86e50dba14249288ac6a7a3140437286dd14822b149e89251159a180c9938ac11847153c25784c6818b0c1c17d86750dca1b7430680c52882308c6cad2511485308e37f86e50dba) (ReplayFast.packedGroup 6 0x2a468f885788c471c14908850914922a442bd8623020e0fdc405880d269a05743ee875103f607d4095849f037200ac6984bd1a2ae09ec0a284ad0dba1ba45e8949722e52f4613d84ad0dba1ba410f8237194a327433e867b0a2e041c1ba8501293e1c142bd880f0e8e0564094812b17a109ee2c5858904f61862926c2fb060e29ba13dc0c5095a3c942d8827b043e080c11b8f47194a42c68ab86e50c1a29a46028c0b17da2d4c1fb80b10e021424083924d0af6328c5ff880d08e214ec3a8853f037d3d1e1c6826d051d329625680c50b6217e42d193fd1be6527c65294a09e4b1b743748e1d872219f2652c705046e3274083821f0c1a0e1c284857b0c460574407880b101a1d1c3ee875126a205640fd81f5093e4db438a87bf107a32941fb90b0994b087c1ea842f03720b147a342eb9e4a0acc729427b8dba12b421d83d5260203142fc86e5090a123430481c104f60bac1148c051c3a3032175cac315963c4455f427b84f61b94062848d0c121b74256843b090a070424883d522e60dd4980843d0bf218349fe86ff05d611bc22c84d102065274a4f85090af6329440581fb0fba127ca50c30714c1527e1838a6685d70f542fc85010a220bac081949d194a04ac5fd8bf5264e2fcaa4ec22d0452299a652c1590e8e1d14407947d18110bae2d880490b22163c2c686f10dde144426784bd263e03f464882eb194a103213dc0c5091a1b74256843b22e64c040a2827b08da00fc268549ba2fa15daa4bd161074d3c0e3808c0a9beb3c0c7bf4bf98a0a2fe2698c05326da34c40394deb9bd637d2a23d49705f2306ca238c1ea92f2a5c54f94478252511a3a2c6f70e8a1d2c417884b28671ab43678672a7a3523c0a293d1286503a60748a86a92b525472182af1cc5525616282b31e2d523e56182f9186551be52982f916b94b0e38292c2a81b1b74374839b0cf94a5617d830714f54a4617d830714e1320e18382fb14ed1d8e3e88d78895b1f5ca478763010e12b4630ca3f06062c92256c763291e01b406286dd0dd2318433e83950cf6145c1ba944b0a0211ac2568c8306060faca378ac29907330ca4a8c8298c31d8ca4780c50dd25154a4b8303281a0c0c397808500fe01b42c8858f18c20494094812b152e2ae413683730a2213ec07f929498c30c0c561850925223182a4bd48f0ec601b406285b115561cbca2a94970c1a1ba466185090e024b0c65981250256116465c851109f952661c4837d1925525e1ba8381051e09b464254958df6182466554938a8e0fd4a0c548fa91e1f5a311c22d0c454a5643691f7252a009aa48c103099d523e3b1806d018a16c436e86e9060a0c1c5548705291e4fe433e83950cf60dd41cf8a8f0a02520c51a548f860e0c145548aa300da1834a4780871469523e3978307060a08b4284932128fa2a3c405826d0fba0a3c1ba931903f604ac24f8aa508b21444590548382524b0a3b1c7630fad38769938bfe956708341b94a7582524f923b1c6dd0dd24584397948314ea0c0c559856b28aa1c0c06285b1052209b4a46864b052e0dd42c8860d1586512c1f586090ec61ffc5658e1d0f624d8454f529187e618245654a75a9061cbc06286e5155616c4148826d291a098c2fc85910b1e330c118948928961824242848d19960fe499386d5197e4a4453a548d952e0c0c642548b87d646e2924c70924921ffaa44ccc9164a330ca43c70128fd521632484e6a9071b743749161018a1cbc2d88291060a0c1c1368a8f27f21bfc18383050b620a4413185910b1e2aa43048aaf28fe28d454083f924461b545255481905e2112a3fc22d18d551f6382857aa8f71c142ba4efd9dfa3db2a3cc26d074931ae99b850918d551de1fb8b8c818b164406254758e320872a39c0f10285320e9618125025204ac641851309f9188e38286230af54ab637e92aca8e31aa4850546f8e124ab29cfc5910b1e4e7aa36c58b0b120a4414b82e70e5e0aa41c69386a27f1424380815b227e19ca6bcc5c31af134fe69f8d66a8d708941fa88409ca3157493a4e1183164bfc6174deb9bd60cdc70841c1a8a214ea0dfc1bf03de07023a9c6f90ea61d54423885d237e1acc3678e50996b088c2a38bcb1e36203c40680d50e8e1d4465a546983ea06eaa03c1df09294fde29f8494a2af37cc5e440c5a2ae0312935c8530d59488e2a38bcb2446498a78ec6f10dde504c0ed92a702c2032404b821c9e37151c5e5917d0381394630f86709be70c1c52c4c9d860e291253acccb1986315c5c68c9d10af1bec42b4265a3f2461c17640c58dba09940628a751ca249ac8b98205280e37cc4bf8dbb851e162c2c486e900ba0b9c9fa8dbb050537cea03858b0b4600f4a2b93f71be63c6c234846d1e3a3c8c2dd866f0f19501e36e9173040a4a8c3748041050e19f41b89407287350c47a54cdf99d62d0c2828cdea86350541838ec8a80f1ba436e9173040a0dc411b82030b1a162c3729457280e0f4c928840ca747157424a526ba74609940628a751ca250c44bf926b0e5d50c637486dd0cfa0a1c020872f0e3250e4a188f4aa873163c2c686e904120dc4652943906d950c6a349431289551a6182830727f2519e547837b15014e8e13280c514ea39449d1872f0dba1ba414782e71be64fdc23686831e4619bca2fd45527f30c141838aaca7ef3d3415a8f16a747))))) (q (q (q (ReplayFast.packedGroup 6 0x535e606830714d9535658a8296a9a708c42bd53478b2a166430c51bf820e0fb411084290f6a1ee43a38755268d1d5e0dd8757237d3386094864b19c14f7629f93dc827b0dbc1b6813d04fd53460cf82a8a99f1bec083854728d134de1c48d37262d533627287629e6b1c0479a54cb840610eaa64c6f7044e445aa63c51d09a1531637286dd2987157c36054c18e9e1e8c61054bf8086048aa5ec5e70c1552ee2ae81eaa9730924126836ca96f1b9436e855b0d89445e1fd9116a8d308842bb880f101a1d1c3a89347a8d2056288bc54707d3445c2bb4313a68e0fa40c48312a96b139440754b38ec6127aa58c84b10861f943ca849f0ec60d62a56c141295a3522a57c70710414f7625a93dc99cf08ac67354ad8c7e0dcaa55c80b28f9508e094822d06f2508a673c10707da339aa54c4b109f5529e1368395052913fe2d08137089a112427f53058a324c12a52c44d089213daa51c44d099152862af84cea92f0934226863f0b41514636e86e9283f14743415301871a4c04a06c26d04113cd6a3f8f3526414f4622c92e689cb193c09786e50dd21fc43cc84e4a6df18fc266526b8a2249aa272c4e516f6128499dc30d0c814c1625891a8a5cf144425884f6a4d712c48a3522b819a087289ac701226947c62aa853aa2c304dc98240d1826e145406851358aea445e407880d108e20bc33986cf237d439620186c29e4702741544da79b4e3c8a7f9c68d03161abc7a3c757037537ce1f98389108137be423882f286536ee1c4941e9b4f0abc1638ff292ff445c4bf4d31945a0bdc51a45598ab249da670d36f0ce532961ba838d0ce6192c5184c958ace208213dc10704f52f461c387010a122f42640c509168b1c042bd4abb82820dca256c4bf092909ee1fd8f1a81d3088437b85470a124b9c6d340c584f61b7425680e92546301406285f9157618246064abb8dba4a8c11c917322ae3694605843b07aa0e3c306856514022d4c88f86f717aa2f743258ca494031bdc50040e981d209ec58984ad018a16c4372944d15e250347a38b431bde28fc59e82310c121c042fc8b4507f24c9c5008b3715ba15749ee93df09424cbc5994a8d860e28aa508c12f09c909ee18382fb018a12b413d940d0dba4a8c07485b1148228b47a38a310c9628dc2b58a2f0bf21b7451e8a8d07aa284437f86dd0c1a2834514911f194a28ca546ca3d240228a45068a118c12290a506c3f7244528062a38bcb07f64cea4ddcd95254109ee07484ad018a17e436e860d04f63274900911f232e08dc1ea9173060e527c5158a5d14da15943828da5071e104c34793fd14b6192c91586ac84f703141838df3293e0fdc304922314d903a6256827b01d2295ca0689bb028a3b249e8946493774a4494a8c830f0749340c8c379242103a613d8145095a108406285b10b4628040c88c7522ae3104a0681291d920384872931901d201b414b4191940209ec256878319a6323c2b58c0502520de4a068ceb03221d7e32584150dba183488f9197194e33b4187868f0dee26ec9f2419184f628043c18c8f018a12b4602940d19d6192c1bc8129082a2b0c66980c10ad608a45088a0d0b22163c2c686e50dba18345d1810707ee033c653860919da1bdc0c8933f0a02336c640820d040a085421d875f07a62a341508aba990315ac30686e909fa034422c8ce123e2127a3c1c6dd0dd2458406284ad04f6280416c814508421b747648783190206369009197046e0f540c64c8195922ea408383f7196a18246784783845a10842d187010a1232041858a970f061e14094864b22621f1c339913f089e210c86a87951ace4cda640c5f91a62480488f919707aa1424380822d242215ec6408c9529422032698c5090e0248445bc8bd187ee36ea500c2d904f612b45e8940d1402051418394310ce9280606284ad17a2503413d85f90dba34c421d83d514020c1c5588ac5152a15ac37f864b226a2a7636e860d223e465c54e8ca5158d44d650080c5095a2f44a068307158a2ac42b5827b152a1b74698917306ea10ec2c686f10dde18343748a510442041ca4b8501156e1d4c55e84af01a213341068215190e44d401f8a8c8ea7192c37f83d50316208454e8401158e15143a981ba994b1a3c9b0926a957702148944a018dba03142fc84ad04f62f44a068d31060e08b4382843b07aa45cc1ba86e50c1a188c54c8ca5223e465c5508acd264e1a3c5608a010aae514429c84af1575329613d80c5095a2f44a0686dd0bf234c4183917306ea10ec1ea8623153204a411687050b1a1bc43778ca514aa083410a81070ebe4d342808a8d010a44d4a36c48d09a12a3636e84ad087603142d886e528da0f4c304840c8c4708b438286dd0c1a142490886230af6447c8cb880d151a2a6ca50c82f0d1e1ab26ddc22d0af620343a88107269a05740fa80d5037134c606284ad17a2503413d8145043e08dc698830728622ac45628a950ad61bfca4b80c5095a5034562827b152a192c11b8a5107ee081410185b10dca18343748501156e13ec0f684af157a208454e83cf07a610bc6dd946c904310544105497825229441fb81070bf205643a28609158d47c63f3818b0e9934c62568237040a087c0628bd1281a09ec0a285f9060e50c4652c705028a1834374862314aa2a6408383f702524d34280939309f612bc56085430316) (ReplayFast.packedGroup 6 0x139c65347df8f0a1d4c08480c5297a4c041c386dd0dd2284c5d18a0f19a633b45618c8f236a088408383f70ad61bdc0948ce1267e033c2808cdb194e12c427d8205087645cc06286e50dd219042668b1507763c744bf47858ea604246024753860e04243a988a50fbd1d4e3c29301060e04243a986dd24020f548cb86ff15622a54563856b0c96180c54e47538f0a4c04a1881090dfe0c1c36e860d0dd22ac454a8a8514a215ac110810719c2140455b84b109f60834102843b0ea62af42a7916e8fbf0c1c08480c5114e46d23c2c109293d1cae113818928fa30ec1d94623808a44e22f1c5e305960ac47ea45e39f960ad48464573a21a46ea104c2e7041112ee99a933289330b1c1578edc87630ff4911430b844e15e4407880d0f321d441ac81f525050636406882f101e211c1fc86032865042636e8109031a0c2ca2a8c0b22e610dc980823717522b240588b43192604a41ea823128aa1594a1880e1020e09ec0678cf1080232b2185c18d0212536c37286dd0c1a1ba438083b1061628fc58d8b2d0606192c5929173086e080c102823707aa2b74058849929a6328c6db880f08e22cdc3f8853d094212ec5088b328933140428194a916650c2e1d8818d29b61264a46838106162aaca2583810a121c0433a83eb0f6a1ffa24cc509045a0ec4380818d0212536c36e9173046e12645298a870a5b2a5c1c0810719c1126630686e92862126479a8572893351fc5f643b1831a0424a6d83b1147e0c0c578930116490ec611684990fae09b4a2583870761126636e91732602080c11b90b0831b0424a6d86e50dba1ba4183818d27f24ff48b99301040a290454c80e10c461404a549392831b0c1c182810929b61b9436e860d031a126451a8a3122e610dc1018237145228bc1ea864b0e0a15945068a43080228cc4108a3b096a154429c4499831a0c1c182810909321f5c79a8a8e89330634a18818d0bc6536a0c6c307060a0634546930114690636183830529b60634a598387150106369809157070e510a084c5650dba0dd4a568499021251545648c93168604a4070818d17520fdc08380cf196a32b467884e7880252da0c6c42103190426a56810907490c2e16c860d060608c459294891902142440794cd196504263808499295a0dd4a6d82d9084214b451f8a97150e0c2c11685090c9604a43c2872b0cea203c2bb853f0fbe2ae46708803227e042442580730fe6014c27347df8a2212c426346758c963712296c701093252b41ba94db0aca183437482310cea2c6c59684150c9603043ef85010a062ccc97384b108b213ec24f93e1024a08343f387e30a7e1d3436b916f0a5a2cda3efc0c10e02183437494d3101e202c27287dd16664f4424f46758a1208c438083750c1a1ba4640880f108e15cc32586728ae708c4640880b0fba203c4238c890182127c22c880325ce322a24cd4ad06ea536c16c86e50dba183437483070e0a15cc9fc8a41156a2a6433a822d0c4614049c984b125ce13ec22c820d040a10ec24c85790a7e45bc56093430a862b348cb8a5489330f54405880d0f461f74417849908e214f45608c2126262a842008acc8c4708b438294230af629544069197223e48044178acd15420f54301931326b24f7456045738e0a0c1c18294ad06ea536c16c860d0ae628d4547889115462254116850902524c846408c6b269a0144407880b005a1e6427287dd00e64f943b1849f0e4a039406145738e0a0c1ca56897b06ea536c36e860d0dd2178c5188a370c4614042818a3909624b9c27d8459024a0834102843b07aa292454d81f3044e15cc24f8a290fbe465c417926314852a6e2bc853f22de28ec9a185431486465c5144a498dca1ba4407879926764f92311ca310c96105451b83750aca1b9436e860d0c4628e427287e1101e20742bd857503e6087c113853f093a10ec51484710a52465c0e08a3a8c4728c43258a3706ea0b6430684d3194a212c409857b03e607c4a5845e38c4614241168705060e3204908880f0bc62a4a311c3070dd212c428884fb0dba081421d83d5024a1424116870505b219d49a686232422041c2fc86031492531454d54ad92f64c04a2f897b29b64c041368375296631841d8d44b045a1424a568aab07d61ffca0c87b50a7e1d1c3f8926b157204ac99e83b102b152b6284822d0e021834374830319661164640880f108e52b49918cb8a9671c041828307146a08b42848c81101e211c9359323154925ee4bd83a6a8ff142438082d90c1a534ca3f94b517a951fe284870129a603045ea880b28fe1f74a59497b86ea510c578837528864ff4a6d926b14d2142438094d312f62fdaa21d3fd0e02536c1838a8d045a1424640880f108e49aca2154e1919e0e044c954dba9b6031436e94e129c646d4a7594e529da0c1c4d0838111b953b6445838110ed53ae50f830711655396a7289a129d3484446e54e5860e222c9088876a9c7092c12482ed040e5394a73917306ea538aa73d4e711520c0c4e854e7860a0c1c44954e5943a0c1c45754e3a9c6267c90888daa9c70c1c444921110e953863749301198246d4a6ed4dd13a60c0c45554dd860a0c1c44b491f925e0c1448f54db818a5374a6d87d70dba092c12482ed040e537e1d39172a9bb1ba466094dba36a536643f8307125d33061258249049a330264ecc9d16a5)) (q (ReplayFast.packedGroup 6 0x3ea27a6cf4d1d260ae47ea5299a22a0aec88c528385820b5478c52638b8a1862920c48d0d89488e932916fa4823cd28a6c093272944fe072923e9fb70b3c15b8e549ea73a747a982b91fb544ee46d89f10a0a283a88ec5ab0b4e3df288bc5a90b5a16bc869510d9e7616bc81a44799f7e0aec827416982d211e251dc2e7147543be89281829f5b014c0288fac9f87014c0288f8e830b16ac0c24aa79f862a9a876cf371f820aec82b4fc3a1da3f0c15b8f389eaf3ee416090269bdb0af48778fc294f337b453c4aa79f72409c15d8f2a94f32a9c53c4c399d463f7c15c8f56982b30e460a50f9a072413481693311e6542c673f8f3305723efa7a3c707085932de65b8507164530e661c838929c13cd638386269e631c144c34f1d84663c6e384857b22da4bea76ec75503713b1e8f694d1239538de224846e9bdb2a9c115822515b537967a386b098772f2c61d8f30982b305447044ffa60a13fa401c7010a0637944014dc5810e0a526dbc20d042a029c8924cdb99b64f923d6c4130c960dec187883f0f3a1eb46c7d3e51aeb07d41db4d3189d6050a67accf5287d339e02b82688de3141c3784ce1870e1424a674cdf9bda29d266dcd750f2d334e1f083e3172120ae3a0882a99930fec6554cb5852e0d841484cb38dee08bc1c2936319ea4c8a656c7631f65329e0438290994b08cc2bd4aad8a22451a54cca99194a2ab41c38a34994b0e0c1c28a40953303845408389145d0dfe1bf946715590dfe54c838506fe29fa54cd2b701c11dae54c876b07120e045474a99955a29041be8a98991f323c5374c93a6f60c241808c10991f2a1c17f8a80905b153c4164c2d8a0a30b2615c5090a0e30aa645c1451b1d322607a84c69907048c2684c8183d213140f14c39a9c20dfc4644c1593ae0df44d24bd187a20ca25c2c55d27b52d76145828706e12cde1b7828906e52b1e3818428957f337c5638abf16792b1e284850719b52afe2818b32957b1c043818cc2957316ac6824ab796360dfc5924ab1a9324e02555c6490c96322a553c233044e08b456a4aa3803a0ca200cc019002a002c139912700d52a8655090f901c20e244624aa192da275c1c388ce953b0f5c1f683ef170929e6591822117151bc60958ce689cb46c42e2846e8973089c78d40cf8dba031406784e50de229e430b86150fae08e421d9173071e05e40b2816f1aba2a5417680c9153a00f479781e129b22a6c2d084c9097247da54ec6dd0fae10ec8b99441018a25fca5e86bf09a122b604b809504391bc606784e514f2147c237851f0dba1f5c11c9173071e10ec30b86f10892448438c88ad27b24d5c3f680c91f6a2a6e496830710f92a5637886ef05ce0ba4a3a472b8de21bbc3958f2322992a3607d83bd064529e62728a56947717c4154481d81420872272c0c50dba033c95194e70e5e53748da86e91b261394181830515922a5c543875f103a140c9828ab8903b0dfc182948b0ebd139606286dd019e4a8ca73872f29ba46d43748d9314f20c1c9fc8aa3151e2aa454084e50a0628ea272c37b0c9610542b58701060e1b943068a8d09ca1f84407881d28fa51ec0f982270a7e127452584710a5249dc5534a8d860e1ba451d4a79818a1b7406792a329ce1cbca6e91b50dd2364c6648cc3291a512c5558a8d0a0629e2546c37b0e02534c40784e514f31ba44e98cb9260a46d2524c283001644ba51dd305154928de22684c69467131c07a812294630a0c1474a11870e2efa0c6c20f07a5033e0c680cf05f20bec51f40cf819e0634516830716051f7e69882f906062bf23c2d2cb223a4d620c6c0cf031a1cba296c5a7275906360c680cf28ca1f7c3c282f9031a033ca4785090e02465c529822114ae1b743748ca9070e041c1fb94690a7e150c2968abf071a45cc21b8203040a100489d886d06dd1d5e346854503161d5a3efc7df031a033ca4747df8fbe1e140c680cf14210fa638083e894231c042b282f9082e1b743068ca914a62b2c52b8387046e447c8b98a9f071a1a3ca239399152d1f7e3ef878490c7150c0c5886292f7153c9a547df85f2063406787de912b45cc102836e8fbf1424380822d159632a41c391168f0b033c3c2818d18651e163c29197019e1f7c0c68b5c8fbf033c0c687de91233b1c15a8eca8fbf29e45e88c148f0b06340678785070e32a23c2c18d019e1b7430687850fbe30cc5ae8c39183615943808509223e10543258c1f0d1e19d440e48218a8e526c94c47858dba1e143efcc3318721424a648ca88f0b2d7452b8237071a45ca0c6c0cf03191e0e15a8e6e8e5717c4153418da52a320c3c2830705f61cbc0c69197148e14241168a570dba1ba43c1947d2522203c1c6879322e610dc10283d508020dbc539924d061a041c39582af06811e161c3924c831b0bec1838a7d0e5e1b740c68375076245cc11b8a46831b0bec1838a7d0a1208b437f947d031a49323a9c7f30f71042600a80cb2541033e3a980cf02121d7e661830315851d4e1838305019e042455440cf8ea6033c0848b3c8ea7033c084945a819f04240678ceb060e033c0848ac4819f04243a980cf19a615ac3af8c8f260230123afc6dd18ea08dc8b9837502521d7a067c0cf0ea6042463a40cf8ea604243c29301019e1f7a273c2c7058a38da067c3871746334c5618c8f020e0fdc2b58129019e) (q (ReplayFast.packedGroup 6 0x30145788bf703e24ee22f4c5e70bd21bca992c50902520e04992522b915a48aa3f8c7f127f133861fd8ce0aa632474184887caa5f0ce4860552d8db645caa95c659269154a665d84310de5549ea3d8100aa4b2aeca8fc0ff228d3106620951f06fa0de462b540f858e503a88ec33d2575445e88b911d1ec5548e10382f0aa434f8c79744b3896613eaa8fcb1306ee2c92950cb5116aa14245674aeb95d64a826abc70d1aad31066208b1b07063212a8ec5c90cae1192a8dc5a7089d33e62d385bd19f1546605a8122aa2f076ca5f5515818a44baa89d451019d54462ad84d089f7195c27d550f85e6543606294bcaa0b17b4a82550b842a0bca935c44908c249ac2d0521b8892118490d85a0aa13142457855078b4e16f46c8482d905a1342a82c727054e0274179520580724812a81c86d0fa9540628380e0a9ff021c585451b826e195c28d84faa9fb062c66954fb844e150c2bc54f98a3a1a02a7bc5ed27892d161188b449bdb04d4a2e485187aa46ec4288dec90930f5442482c3281d21264248f39059e3a1255dc663157553d680383371dd947f68fe93e69aeb35d47b15065a0b63a1c1608fc482f708e40bd4ef782aa36ca076c0ed0eb53bbe7778337067e4192777cef706663bbaa79c26d05e552c629187a6a6ab08541038083023e05f2943c659250d037611783f10162037239ec1290e7a29d297ac39926a938462a28e10a5b31c3ca5851918e1a101497a4cd3844e150c8c892d90a5d2d8e517808714b12a765b18a9d19a62dfa5a1cb43060e29024c2c56f130925ee257897aa9e30c2491154ef8c062fe2a76c5b1052d53ae0a086630faa0dcca72c26d075506760ce84b70a6d538e27a8464a9c32ac45a154dd8b5e4fbaa4cc03f2931536e20a81290e995346060935c8a6315e496c8530a2f303048bc54b585f202fc06c519b8d32466a09ec2a5054e007409e452d80a214b2a39c3f91ce14bc61f1812ca5671c3ca5a481d854a027440e515587221964341506d8e0a305c9fa4f7f84464aca09ec5930b320ca409e431781d60c5a77dc6e306dd37bea39821c9b1f4bc40594d75a0da0cdc77d48438b56169c87448418b4e3dfa17ac24b05e920ae1c283ef06891eb632c836e8f4f021c0c0478f803a003409146ad845608bc51e41b78a121c04a2341b5836e38ac0da8e78876b00d4228435589aa4db20b4c1691a1907fe37e838510821ed46f787b283e32bc45a98107179104b61bd830f0d1e1bdc6c7878f10a60d0c356812d0f4e0aec1da412d8d1e1bdc187837b1b1e214c35686af0c96210c33885a50f1e4f34a1f8501068600dc0818d7503e221043cc835514ea4f942de812503fe04b43d6861b105630146618b3d07324552415c547021620ac2ea41f186f60c3c0f84d8f8f2a1e8c6c754238a8e089c801516da7ea45b4a1154ad840a45ca66ac55519a906860d094aca99b04dca5bc23502f94bfe97f86aea96b0e449d054b383461a841e754b1873a08e421c54ad833a009a952c1a3254952a62a88d6aa93f155429a469b8d361a7c2d0549b808a02e2413c7f7104d33362b585690aca3332a4cc0f5004d0c5e31a8316a91b19bc2ec54898e1a10daa42c5dd08f549261199248a8ff107432c86f2a237190c374835904c60bca739c30322350bae17582c5055e39ca879d0f3050551ee22684b323ed32ee1e18cbaa8eb18e419254678b1a1992a2dc2ef05e2032c140463b8c7618dc37952c584460ff496254558d320f4a88dc22f07e6446a271c22309c5513e08c812123ed512e2909348a88f1ee440994d2a88b195432985a0a887183c313525b845e496a943c397250d50ce32b85130cf5496e92d80daa8470c247a353f98256141ca4253f58e0a534a9eec70b0d814f661c4916a80f3195c27e407780f2000403b53d18b921bca649d1a703c9323e6498c8ea733046c08a841f23ee08740ca9236a72b25b41848980a7274d6c01391f700ba0bca17ac24905e94e061179222a6f7112c24a4c4398860dca77ac3371de94d46117911aa4ff182c24a417b826a05ea06ed27f01b94cee99d8c57060e2a0299dc30528894cd62c485930c1549861f786fd24c24c5a66dc5e90c1507c60f881ef19b535d63da87b10f321e8c6ba8356a60f157c36452938ab61b22932c1411642451c2e6944e8ef304d41d541f385ee0f6414d87070c221de417081f303ee4c1a3bcc77922fe1e943d883b903de4992089c42b13061f943bf410d8e0e4a4c21340038226000c08641b7836606dc7714eeb9dd63a0a999c02d08ad31fe07b8c7e99f708cc67d523b85f648ea88ac97f22293ea62f88fa8a23b16bc88e41858bf2061255ec6ff157929d61c08a74a553184c95453058be24fd241bc02f106d156634b8558a437196c98245cd8b9a486a963c403258d4b0650292c0966b159c59a52e38ace4b8a973c50326a121ae502886aa36338dc8d844e59c6e1392965d0191cee0b4c79452838e0215da690d0171a423ca288cd0510cde416261cce3d1871445688a929922320ae47424e3da5060b5415f82d11c794a0e9418e4505763992941c2d325054ade0b2821ca543301c5fa850715dd48f60ad923d084948e60518533034938ee71d82bd1e0d32de65b8cc497f31c1491c862695d72fe4579850315d52fe62848bf8a2df45bc7a34fd595e214145fb4fa98b8e) (ReplayFast.packedGroup 6 0x15e4408873721ee0362270c9cf0df6137c47d84e10946251420b885712da55044e585411e86264c4eb954b13921aac42e88130f5e15e42ba81ef09af135c2974f438df61594226881f102615d44e2c501098d25b626f9550919f08c45fc44df89be273a270c44b089a1a3caa144df90ae137c4eb86f71326128c4a28417089611342b282270a8e13842bb880b1026207c9b0954290af128c7a1894489c3140c28489c9094a233a26fc96d0946251420b89cf0aca1bec11385472a96272442b89cb03161a3427092e3138a184c40f84d709be450429744e18316552c4e482270aca128c4a284170aee218c40587fb0a5e138440d8f438c22274a4b6c4a3128a02fc44b4857939e112c22692a5135a215c4b64871871e30ec1dd84348f53554caad89108f33288c4c08a13143e2374670890a8a0f158424a44a3894621c43d485070aba1e62447c3ff2a7d1e66473879907360e6448688bb2ac2241a3ccc88f121623bc2cf8349004a0c9c29f858f0042166c0098907242a203c3cc8f431222532ca4486bf055644bc05c91149e87241c2268f4322e64ce421a86db121a0f541bd9561226a22ec2808503235224027a1c907040e08e445d812906f2558488d890d0e1e507a283c7a9094621c42838f4322264a3c93f52b386c60a02947d28f26020e3c45e528f91920e6448b527f8b1e166c305858f002644bc010859b237a07841ff82ab2229444e479930111cd3d0e283870d232e22ec47982391e8520ce41988e1134a24341c795629067167c0128833117623cc96c942123e920ce20292b325b22322283c50710664c048cb88e69067465c4794507911e163c009912f24fe20cc9478507260223cc1fc911320520c1c4d051138042166c0f083ff0556123488a4507922e0e1c114853f089211346a4892507f2141c1f4892a9067444c4198936a2274c0447989a5123708dc99c4833a4fe14fc499892311ce245c95983f907fe5364497891b0df2183c4199112a4ff259498089148f53128c438927f0f514a3e4d49301126d3a160948415251e316261dc239071e04d4a96836e937315942b589e08f53223c05881a70042004c05c82230a7e163c2cd860b0f520c1c742860313d6030406c87371022485450d47a98162112c22689e514460ff498989ff254a26e4509868f244a1ea415a8c3aa627088c0c581bd0ea2203495a8a129c2326344ba86f90c060ff4708527f8ab621c26b4c449089a04a40958929933a35244f7483390664f22447c8a7115624a443d82270a7e1c142bc880d105e49fc4478d6907ee221a6b4c44d08964a9445193131ad149fe382853f07ca35a4889c60326b135a62ad88b69253226c2b5853f0896113493f888b082a24a445987010c9622ac30791131016206c3438d6911461a342b088b6a2271c04a1d857510ee140c252889e925308dc99c858f0026097438785610b1e00842cd911f2402182c15581e1222921c6251892911564c844538da510ee1c3c11688712a82465c88f9201114622dc44783d50d2215048895321916622ac44d887f2602222c99088a711661bfc2b5888b082a183c32594e91036202ca1d851f10ed4c8671b9321114d53a62cf802508961134343853511461a44346888f116e0c9ca65532180da021c9908876a4ff4c0443f4929894655548cb8928a203440450b8705143d440637f8701142524a62c7859b0c1624a4980823726725594226859f099e0e6493f8025064e10ec88083750b1e00842cd8013225e0aac553830714262684a748a1ea4ff163c2cd844b24fd414e2888664a08f08c49934929aa8224a2820d12b259124a62c7859b0c16112c226892f126e24a4a6c86032082411c2939052aacb08dcab28434aacf08c479855658b1e166c225844d099e49fe0ed927eaac708dc20291c8aaab128caaa8021002602e2aadd55b143521c628e802500261134438556187024842aafc58f0b36182a502c44b089a281429a820f0dca0bc2aaec6d90875556e2a18a0aaab3141445d5555aaaa239c05894d91d0d35ae225844d1ad5555e3078f30aaab00942c7859b00264dec305870d2546048caaa54cb8e1a1004a6591caaaab11342675553aaa615142a389faaaa7241c2a08902aaa3157447d554f8ab6276aaa6c13709f1552e28b95498cae52924c9c449089a192c32489931a922722aa3c1db099d31aeaa089ca90e3048c26444a393a6225c18384a28bbb156c24a44a393a6271444b82d92a8e01b4251851d1c6d128e4e787050462183c060844913ae128c25289c90a0615ec4c388110e6e20d4314851f26151296224844d026e146427c44a393ae273c38282310c1e1124225844d119e50ec284806f00e2202c408898719461f7439b88350bf217749e392c90c5202a404785bb0b4a125425184d31a921d8c63589928947233c4eb89cf10e210fc4e487ef0a9e272c25284a2aa8f225c4e989c5139e030411880db0e6e20449fa92150a0214fc51b55458a0211baa54c44b089a52a2aa1c9ad0d1a4a944e552b185364ac2aa0c19914094ac696492b1085554fe8809200aa7b0e4432c836f040a10f2970c39725c154ee11a91889e870e3c8b94ecd9dde3b3419a8f42aa73156c2675537870a5062a9ac38f1bcd54ce113854315211ea62a382270f5154c6a98892c979f0e0c1bc8bce90d7153c43553f9981a)))) (q (q (ReplayFast.packedGroup 6 0x17e4a0744d78ace08043ad881f0ffa135a3b2c68d0316159c25184df12a64b6420b80c711b204ac110875b0eb21ff43f1852f09aa4aa21c5c4490896113485984d521710d5e0df85010892112c2268d49294a13e4aa485db0c861b6c3718125041a081429e838b07b60d5c3cd87950f621d944708a0713ce1574486822103164e3c4af84a328d6156c5134765837e11242268d490a0255242ed94a50db613e4102838b0eca14243c487e98aba22ea3c4c5010bb61424224844d09f2112ca5288d1041a1b8c29e88d70c8604941ed83570f2a1ec43cd822703164e3c2e988c08ecb06fc28094a50c8611242268d492a92176c36d84f9040a0e2c09283db06ae1e543d8879b08960834371853d11b227ec4f0855d120e08840c585d3271e254a2e9c4a307e22b1a1edc501089211342ed95491a9223244d2850913390e2e1ba89d2837f14040df85db0b0106fe28091e7037e077c1c589010a06241a1c5c38b0026077c0128123037e167c1ed85d3064e1e241cc876512491e7e2ad89f88f13167c012832720c61d941bd89968ba7004c0ef80250246040c1ea859f0896113461d832928421fa44fc92a513da1d5c111889e87b7077c08183d50a7e137c1c28703044a10a43da87b90f261d54415879f122e140c6a18ce7141506fe1ea853f004a004c225844d0f120dd42e9810303be048c49984df037e0e5c48688e70f721d541ed879f137a4a9450348e78ffe285a0dfc01303be0094091893309be040c1ba853f0b3e321c0df839f11ce249248bc44b089a0f6c3cf89b1254a27b2473c8e716f6245a473c4df07aa14fc3cd87950eaa1ec43ff8d431a4a1e7c4734d4387aa14fc2a8890713f61e7e112818b037506fe1ea89f7121a26943cf822516f61e6c3ca87550f6206fc162842492670e641ce89329a4b0f5426f8ce713da26645bd87950f621ffc4fd4d1f8d1a1bf43574ce788961134952855308151e862cf858f0b36165c46989ed13f21a34930478987aa14042cf80250b1e166c2cb844b089a1e242ae87a1064e0ca495287e913ee234ca95865919ce4b8411c840e99cf27b4480818b020619fc37a953313dd1fa62cf802506520eec22687e909aa3adc7b982b91fdd1fa62248eb11eda0ae47f447a18f421d96224844d0eca41da3d0c38b13ee166c2cb87890b1e167c46991f5132e369426f837720c51e7e224844d1e82135479f47898a0205142c0d1e7004a004c2c047878df627ba369c55d12010e2e29f85010ba6077c1c580250026048c2ed897087170f542cf8025089611341c588ef06524a944ba8767031615a408188870446273c0dd874f0c6a1c8426c86d28ecf104420b84a312751b4e224844d01623aba31ac7fb0ad2135426e86d2871718d4224838b0ecb1354838438b889a0e2a31ac449089a41a426a90668bb71124226954c8ba714048f34479860602c4692438ba5763d0218cc319059e0adc736431993b6393415e8f1e862f369c23c8f3281bb241c06e88a684a7084c3794251807616bc3b240eb93b63de486885af00764344226825108ae1efc3e4878701d5094631a90e281d7094c12882451c6e00842cd843f0b2e1124225844d21be438c86d80eb062e0c641a483ad1aba0aac7d78ff500ae024c00442538716427a128c38b0bb60ccc19b90c104a238dc0128013213e174c77f42518bb6094c128838b29461d9c225844d2122426484b876521351d9e2ed8333218238dc0128013089a05bc09181db0f121d9c75a82c520891e2600980251c6e05bc09181db08963acc162903e8ecf004c0128e3702de048c2ed83332182076c3b38ea7058a40b23b3c5db04a20ccc12990c10026009471b816f0246076c22b87bf0fd2347c75c82c520951d966a28d1e8bb7276c7bc45d382de16060ef81228717276c1c5832f1ef10e2e1c585db13b611247999039266241321c5c9db0042166c22685d30b02128c1c582a90f3e1e1c18b8f71055e3fb22c0c5db060a16042ed85d313b611242268f711ed20c5c3c4871726d63dd22e9c34906961d942e984a28ecb276c010859b22120aa478782af1f0d174e1be830316c638da2c0c0210b3611342d782af1a861d943b387870e2e16048708ff101d618d43d045818042166c224844d26d6174c86c8fe70b0203ac3d0c2ab075a0c622edc9db0036008421f85970892113486590cd1eba03ac31a87a106920d2c7d58283205a128c86782af060a16ec2d48fe30ba6176c41147a193b63d7422690cd0892432c18b87890e2e1e841c590cf205a16ec2d483050ba531ae32c836c982b065c1e549eba0824fd24edc58f002644ba4ebca172a5626724e9c4391829273e060896e9397369426f49c9872e0c9a4e2c44b089a41e483a852720e526b625182a890431bec41049938e1e10da4b6c5ab1079251630789e691ff23fc92789ea91f7170c67346c38dc61b0a44bc9a91a9227e206ec30301b9215e16686ab815215d62fc929889c3105420b893e89bf273c26f89db09c235ac4e585750152128c87f89d3128a225c05f80210b3608c49e580d90a861ccc47d917f23320aa414d86aa8aeb273c27085748d57318c4d64575912e08c4251894513a6184487f844d26f617e44e28f3089c3553c26fc4e1139e137c47d853f0a8231aa270c4df11f6157427085f9139e1bec251894526f602a444b80bf0462) (ReplayFast.packedGroup 6 0x135e26b86250c69194620586030f311896328876712762604477897505f6184411085670d1a30bc708885310b602a440d88351e9a19ac3124651870e429231ac4d701c224345038a1f0442041c346818b0c063792316cfb71e520ae473b45db8b1e102c2c2859b0b021e6430586032191174e30591148b0b163c009912f0042166c21084a3055216142e9955f2229174e22681e12a8d16162c78013225e1604010859b0842128c1548fe11eb20abc81445818042166c1ea83f30946137c15483f907ce0ff44b488ef21fa1b6488f440b88160fe4010859b07e6128c15484df07aa167c01283e707fa25a4477819721fa0f2c36c8327071e4e820bcc44d02f205bc266440b881615a62b485810a3e479a2c0c0210b36128c154858f098a182c1fa4569889a4ea2205c44d081615a42c0853f2751160602a82f712a624eca9b895e8ad3102c2c083030ad11606010859b0896113429f84cf023a554c95282ab140915a64438055114e50641c288b2881710842cf858f002644bc012844b089a15a4952852f0652102c2c090fb0a9e11342638173099d160602a897911de151c8f14569889a15a429f87a9023a133a2b4c05523c6285c4bc89fb09b20e1468f9481287d14f637d94471ce514be2a9954089b3112422686490c9624a226bc6f90dee287a23dc5690ace27b223cc0c113c111de224844d025604a444b43f580aa276c18b43db80aa508c801822d11750e2e25188c086af465c26f43138c1e53c202ac0550a0228da0dfc28105e501562478054837b08340bf41bb810e38da02ac9db00a906ae3fa8450818f0e7ca58405586260154280844908de01b445389e1037a06ec0608223018e128c184925d249d031e06081b1037e1c7a059c411082e128c4a9405581660154186853f0a021124281850508de01b40638231242a06ac40888170e6e1eec06d80c1017e25242ad855d11fe128a189c0b30ad201541868a130a06141450f88dd0ab615742a791f51446242c4ff89a1031610540978227179622ac4f2922f101506fe17d89528363183c4f041ab86120c0425184df118236944af40c78a0a140c2b48877116647d42ad855d0a9e222c45b887b11461054327868d11361c1430781b08167140405995490bb6031c0d587e90a1206ee2ae89068357157448640c788921404a52844b089a13e410686e30a7a0f6c20a86430bb655242ad81ab2202031c50b8a07144e287c4a285650d1a06c640f881329f5031e11084150a120e044fd89e11426286c2b3818b0c1e1a348eb881b018e1ec42e989528357236447088d711a226e447287010d1a53ec46e932d101503b6184830101d9030e71b8087124902ce28080b307aa156c0d589f7018624040ef91e6835727bc28080550166156c0d584df061a14fc4b88ce713da27e43d0927923ea0ddc4cb41ab9b4a1602059c79f0d4a02cc4fb855d120214042a781b113dd030e2a789ef035627b2059c55d1202015429f80b309be1e7c186859f0b1e166c2cb83f512e2030c4cb91f511a6041c98b92d3122d030e37e83f5089611341878377136251ac95287b313da20bc34686ae81671c3c2ad89f90f0e02cc101843907362492059c55d120210842ad89f90946252c02a830d0a7e00842cd82a907fa0f2c71e8785136101561ab80550da60154059855d0ab62442059c055037e030c059855d120e0c4c281890c81871574aac89068167030c0dd80350716023c29f855d120e140c486845125b21f2426f873101660c0c925445b8ac2241a189d2d909be0fbc477405580aa0c4c0df8503089211342ad8a1b08b6135c85e445b8a060fec4bc431380aa0d5c28089ef0ab6153c4fc81b193da06ac1fd8970835727e4113844d099a040c3ab40ed8946252a02ac3570a7e1404225844d00aa03b44f789ed044e4a942a889b113f218d418940ed80aa06fc23c80ed037600842cd844d0356135472583f1056e128c1548e6a835700842cd84491c920adc1f889ad1cd103b626c80ed059e1124225844d1eca13547b740ed81da135422482cf1ed903b6224844d01da0b3c7b340ed836206ac11384dd089a03b41678f5a81db023c2b4843f089a00d422887bf0f9611ec23b858508b6125c3898dbd01d91366224844d0716023c061803508a21efc3e5948509ae123485d44d789aa42da061c449089a030a23cc54f13f5030e85484d5214d015602a80c313c106f62ad8a1a818706fc1ab818b00aa030c29f81bd11361c2423c41bd87da25ba0ddc449089a3a6426a8e9a8187137c4ee850513ce4b6446840558316159c1ab81bf0a7e167c2c7859b0b2e156c06182270376128c26f81bd13ee27e44a592d90d1a1bec9a184170c26031c469880b102e4f843fd87211036536c29780550b7e18b432887cf08bd06f6282822703161ac406084d725b2239446086fb0c2606f49f044d7844e062c4af8a1f2202289c20b86130d1a135c26c8cd28d6322cc96c8876837714040dd89f907ea1c24113818b152218d608191e683771c2420882270316159c224844d07e206ec0de90b509b236320dec63519b906ee3848227031611241c58497152249247a8911d214d030e0c5843f0892285c4f7887314361a343b28411044a0fd41c586b10eaa1ebc97181bb037a14bc24b803301ce3d4485380c30f7e5372358c3f50dfa1ee442e924f0d62)) (q (ReplayFast.packedGroup 6 0x41bc1cd828926d6137c8008f9910460bdc02b8e1e82f302cc0dd83950722247c0bc40ed8e1203b20bcc0b303760e4426f8179089211346a4801b00aa23744f98981045604ac23b8e3700da0fac91e41bb8166147400d80550042166c4ed8f490376128c1549148837705e446e8449089a35244f9812b00aa38dc036801b016619644c0934907d64ab4511417982f202cc1cb801b00aa10840dd8523010e247c80941bb8ad202ca00dc01b0a5d05e64e580b2803702cc00d85230375006e252801b11b201b400d88770462015446888dd0e0a0c1c0bc452f8166015429785231c6e01b443f892b125e5364118870502f2248a2b4c5231c6d14be00d88bc89c30c141ec8f1a82f30304679401b82f205141ba80210b360aac25291d90036128c63b837d0706259200dc0b3028a12948ec837509c2137c28e80b30e1e006c2cb89db22aa28c2270c0b30706255c4ed851d09b302cc3338055089243e2252ce3708ef1474059443f8dca1b120bcc17906fa0e0c4b281790706221c21f8179070608ac23b842100aa24544c093950e0e129403680db0e6e25e440894d2894b529c059447788ee10fc0bc838306ea24ec252870912f1129605984110456113422592a50892352423d82fd0c2625c409584a512ea015426c818b11de1384215877f1026534c4bc44e18532318c4c680550a7a25e226cc61305fa08ac20887210eb21ec43be935105c20f5414c91c51ce62632252c187041a1d641ab877d04c60b8a23bc179070625ba21fc1790706273c0bc837d111605e41c1843f06ea163c009891504da44bc147443f910e02fc49d417986ea02cc26f870f02f210da1abc65906e105e61ba84df01661c3c252843f089a112c95283d506ae05e448189110d1a01543d49003120d0d5e226844b254a112425184df06ea10fc059870f094a13646a4847b002600840a2802502460f5411084e1020e02e4297818b06ae11dc4b188b7082e02fc05887210e9e06e2297c94f11460be40588e2a86af088402a818b0a8a31643a78751101a14bc6b483568a5f1bec2bb44e1889a112c95284491a9210fc251898d12ea24ec4b8812b0ece01544bc88870df602fc43144d987aa1364297822109c202cc4d4899912ca24fc2a2954b0ace062c4cb8c5902561d3c39080bf111514be1108379110e26040588e1089b323bc1bc88f2894b0ffc9d0443f89be1004a4444298062342a205c6e30d890f6e277866486333f6c71d412786064b22061c3070c4d02ce0598a170166030c251895f116601540ff8a1e8187030c0598a170842102c02a8aa12371030e05983eb01c102ce18c80b3094a147c06140eda43a3292059c0b3024e14441ed40b381660c64093859f0b1e166c2cb88d313e608b4380943b10221cdc41a844b0ab6227c4ee80ed0182036496a944281670c6409389ef094a2364224844d1a9226741c08129295227ec02a88a7045202cc3a1815b00da144471b40b3914e11e42b380b30f2a1c841ab93e5031e0c3496389b486330c64205c51f024e0f6e226831b8ab6131a18cc319063623121abc9070166229c0c584790e410c6e095831b0632049ca5480550ece23bc4ba888712f21c044e7886286370c6409388c507b6049c2af8979025601542268701045a52449a64319824e0c6c18c88d907b60d5c02a948a87b70dd4ab18aa08637049c18d84df0e060e1c378812b07d608ac381838700aa11342148d190f72040c40984cf0a7e157c81189068637049c8cb8319824e004c0128123089a54e20bcc221045221ea093c127131a289c0bc88e5070e11dc02a844d0632137c381822b07d610a468c87b90206204c267853f2046286a18cc127131a289c0bc88e5070e167c02a8025089a0c6c205838d13520c9c18c84cf0a7e0f6c50d8701250619d440743198042166c21084a30552258c2c78013225e0094091852f14160c6421f829b1382135e1ff8c14887f112c2268feb1fde149c7fb431980aa13140ee81df06323d4a205c127126d0f6e1168a1a8637163c009912f024e2634513817911ca0e1c18d43b9a92a18b218dc0210b36108425182a912c6163c511860b05f606167db8f29057640620bcc127144e06140bc41ff846241b20c2c4210ad105e64c68055089a137c1c2851f1c6e13340bc83eb023a103c844412788160f6c26f8aa1024e0384462822b1be61ee4409897900aa408c2a0949312ea14bc477412788160f6c26f86fd154216042c78013225e015409388e1262e1ee44098185121a14bc50b8a070a82408a0c2c055004a004c22681a7237e048c6d1412780aa049c0c2943f109a1eec3ff88d8830b167c2c7859b0b2e112422686490c96234c6a488c8824f1bf402a843f089a4c5c1158d370f6a1ec40ff86cf0c8a191c32587470f261e8c2ff818524c214fc267810311aa0d1c1a281f5024e08fc15d858707721e2c18d43db8b0a160402a84d706ea176c1ed8a1701c2533c48643db8dee135c1ba844d0026102c01285850246133c29f858100aa18942fc86b310b2211ca1f86cf07b61362312c58f002644bc2c2844d0816009409184cf0042166c21084a30552123c88a45db8816161402a88e1118a22eca6488d889af163c2268013081600942c28123099e14fc010859b0842128c1548581225e112c2ed840d254a182c32884d7118a4294782833d1f01) (q (ReplayFast.packedGroup 6 0xc248b68f1b06ea0c6439b82470492453c0368292815f0a34119812f0e0a06d4123824904964d6c176860d0176128c18480af252e215c91140af849a06d49ad86e504960924176820f07a60c240578476894709340da935b0dca092c12482ed041e0f4c05d860d051a04bc44c888d07b21276119849d116a0c143019222893b0c14126824b07a62234208870525f61ee43d887b70fca20d424e862908e2128c8f888a089471594348881b0c8619a49df88ae86330f5417a8476815f06d405794d107aa0f641f582f512cd02be30782330e0a091c124824b015e0c6430082d505a60b0497d8f070f721edc39c87e5106a453c9e386290ec6140c28291c6863302a421081b5049a091c124824b244645bc26c83d507b2128c18c82bd059e14fc17a910722163c54621834b131d112605487e524a50eb605492c8851b04bc382824704920a346cd83ad194e23321d6c1b526b61ba4660899106ea0eb4125824905da08541238145074a0a440368469290601e428d428d836a4d6c3748cc10496092417682070dba45cc951933906ea112414688888893092c12481b505da081c9ad86dd26724a8c12686e5041e0f4c3748cc1025e007c00884491186232c46388df061e4bc44719197017222e418380b11ce911261258249036a0bb4103935b0dba45cc1ba9339075a1ba466082150e0a091c148806d08d213f42249211263204ac4ca4449934627d4a4143ad848e09240c6c46d052104be0da8249049622a49ad82ed0dd21b741038cc1133e04bc4e8917325464ce41ba88db24222872097c1b5031a0eb44f18421025d0a3643a9211115d04be22480c10462091c124824b26b60bb4374860d0dca083c10a8cc1133e04bc1ba837d051a021c46d412f8e1210443ff924923721ee429f85010fca127c24e845908e213f429d89f113fa193c0978b34831b0934124824b26b60bb4372818d136d15a6a2a84068a5f1bf4739451b939a233428289c689bf030492d44d9836a0f5417a84d907b226ca26cc23317f1128e1ea82f5094623e41f289aa89470f641f888f488f327641f389aa88ef0f644d7444993a20f644db42f5849a092c1e583cd041e1b9417a41bb845e0c4a0dac955127206ec22481b5128611dc25184250f6e20d423c85f9128e12963078f34894706d44a18303110111e623c847b848e092c88a447992a206d44a188810606112423b8939037610943dc873901524b244a34477836a250c119895088b70cdc0dc444b848e092c225845b1c8a0acc78c445b855e0b14732444b848e092c9864449836a250c1f5893883eb47a41b941bb836a250c1248383070a0ddc45f895b250e24f20dac93908b6112449e81f5117e06ec4ad8381089606d44a0830f25e229d44b08797080a1e4447481072799116e224893d089606d44a0824d048e092c49c830f1e7a3f241578ffc8377244c123824903751126224824d049211361b6836b0db652b20fac24d049207d4a9a893c83eb36940da8941049a256c0fa8939061e0dec831444b836a250449c83e107c625848cb88e888930e3448943f58a421a020fdc3cb040655741e641b5849a092c26b88e9127206d48f683cb079a2584101820f04261b641fd843903f60e2e126824703fb3bbc7ac41fb88320044a0e81f58732244a0dac9510802258437d824d0496135c474822700422534346854507aa062c97f80b1110100860d18020836314241f441798a3a1b8c9df415d9626180c58b415b8baa113c0a4c57f0c0902ce01c80b281d71ba436e867a81bb19542e740b3a342115a02ac8ed12ee150c4b94025836a3ba2010c24d04961a841e9401b829e054c705401388ee056c4ed84d9003602cc33380550b3e00942c780210b36004c89781490362037425184df05524b640fd8f491fa203ac15d905f03ea508430540dd81ba205c3dd817900361c1c182815c8363037440b87bb029205e400d80b3073e0e7448f84df0e0e05761f5842681bb02cc0a485210b1e166c06e860b295205740d880b3029227ec33380550b3e009407581fd138a0c9c1a4839713ad07f624680dd82ba06c40d381790042166c0fd8e3707ea01b415484a30e0e03720fdc0b30a4605220d8c17900aa089ca3e415d829205e4059858f0b36057430581b10c0614840fac149003602cc33380550b3e0094075909d139241f20d8c15d0292006c05980551436522c4e5415d803601540ae81b111d6128ca45890683630574059870b029205e400d8055089615640fd84df060a522c1f581b103ea043420186990bf2116c36341fb873a558a0fac0b30292167c012832923ea113428d847b02f206c44a989ef13f626d44ce84a30c9e0f7ca57415d82f2006c02a80210b36112c16c82fb0552057426f870729160fac21387b10f46241c2ac8c6313f64a344da415d8042166c16c82a90292051400d80b30cce167c01292d9073a20cc2028401284223dc14d830f1f8d052623b8179003601540ad814910ee2364a4581ff0715056e0bc82fb060e0c1425188828293015471b806d016655240bc801b02b607ec0fa81fd025635a444f8705029205720adc179003601540ad92c3114d056e0bc801b00aa08a40ad87490e8e1cdc40780db28fa11e2115c231253906ee1cd828e82f324bc0bc801b0166199c02a859f004a112423b8e3701d60c9c82f906b20f6) (ReplayFast.packedGroup 6 0x166e00992368b2f004c7da458f80264c522c3c01322d1161600991b48b03004c975457f802621522bbc01310c1159e00991828a37004c893451380264492270c0132251009e009802689b3004c2d044d78f361e5c3aa87910f4a06e41a082b9076512ce94a94648917122c88844a39a5a038224ec2c5058e3aaa245c2c5058e3b1223dc0351b1e115a23cc51d0995094e108825288ef089c410444b87aa3b32224c23910e1109634b942e853b2a5414e44218a2612ca1d7c5c929c50e2e34b91f086fb147c9aa43518b5e21020bdc38f02f50d3611986ac8627194c9df42f7813232ea16fc01305b201548fb42dd8a8a3fca16dc51108dd0a7e1bd8674853b17c4395427b8dfa34da112c3fb299d07e6110827a82d31c04997412d86fa1a2a011c12d0046465c0b4418f831e280a0b4c16903f2015412594e7131105a60fc824d0496008c8f68055048e223417c89b7044a26ac1c58aa708963ee411785f909160a7c14e8313203a05a4810422b9cc20adc71f41f9825a008c8cb81f8844b008c8cb812c83f307e41ec81f9049a092c01191ed07d6259a0fcc24d0496008c8f689ab07be25aa0dac705045504b6096824d0496008c8f684210496091c5538491089504b609682b1055e0e2a096c12d049a092c01191ed00aa007c00880b9111a06d417c8e60825b092c02a8247003e004405c8e3d025a241443c8909025f184438291990eee030a096c3e50895008e1258023048e09240968491025e008c123824b03f23c647ef82c7154d07e602a824704960b6c553412d8896008e011812d049a092c1f983fd08f2305447c4023825a093412589d900460f641f889bf182a243a011c93500aa092c01189bf05363f82011c055025a276417b824b1f720d341ba812d13b2015417b824d04960f2c0cb890f044a10943d887b9004228242b381f9134e061c1e68687082e0924011839f144a1c0c325881b05be3e32011c12d13b2243c112898b00aa105c01182490022238c0918129020e080416e8ece869b015409689d905ee09341258351053626fc01083cb03f2065c5048187134e243c2b3822513160ddc1a687b908490d4609689d9049a09241258f851f923f2c1a589a706a2379c512838911c50eb638e8836869b015420b824d0492092c1bb905d1f363f2c1a682dd04010e2e02a82470492092c7958f1905b63c321a8c24d04920e5463543198332154c93a42f5a2be15e20fcc24d0492092c1e683cb0dc62aca097cf851e1a0aec7d3412d80aa09342c8859d04960bd42248319025a267c09784d7131e182c30183e705363f7a097c319025a0bd422488f1048e164400f859d0496004430580b907fa30e2096c2f5025a04bc096824d048e43ea097c977086e1c3c070956125ea230a096c31905ea015420b8399073611dc30886f9025a221407088c3017e192c114812f06a2259c347838b03f21b5c41f877d0f3a46641d78a748717015430880bf04520c0420b8d7123ad0d4602a8417049a092c01083cd07960eb44b9412f863204bc1fe88ec825f0934125812e825b0bd41cc824d0046091c1258011025a3b34091812f89ae0d42096c2f506320e641cd847700aa04b41809028825b0934011824b002204bc457812d111a0e2c26b812288ef25f44548055017e093412588db143a08a497889b70042135c1e589fd1212061c2b3854507f63a1218cc2f50892269c23b8399063111de126824721f6262a224c24d04920e341b6836b0db6081421c431991c60c645128381242228621d6c687030e159c8eb43198736264a17ac055048e16442ce824b27e6182c55341b591ea02c4446412f849a092c44283e307f6223426b8878815f08e48e44055815e06d409789cd141e093400f8249049600449ad82ed06321ba4372820f19820f4c4cd89b305ea015424880b9080a28644bb860316710bd605788a5060e283a02ac0af049a092c12481b505da083c9ad86e507a626cc3748cc1133604bc4e68319048e16442ce911505ea123430584851d0239d429d8405061e015217ac0af036a229409789cd0632091c2c8859d04964454058860b051b1014482412f825e06d405789df048e092c9ad88a50c1a283c117830329a21aaca78412f815e06d41ea82f5136611241ec89cc815f04bc057892110fa24b454d860f04624fd43828987102217e439b83ad08f504be146812f089306d41ea8318884310841ef83f711e910864b383e511d90d461a8896707ce262a1a8c3f907be26fa18cc24904964d6c17686dd24e10a360da812f015e24741ea82f507b22462097c0af025e2474057892d051a0c1c38282310a0202bc490831906a217e4a2188390e721f948a7927d278d0d4630780c110de1c141188565049a007c11e824b002211ec05480b9090e036483084d72322156439987370e7218042fe89190d0e249c3d187dd1072104c36b818f22ca4f1c31485bf09b61c84317866906a249a218cc60f018216442ce89350c16180c9e48e7120c220e429f8448851b02bc43e412f8e1208cc05781b50492092c9ad82ed0c1a02ec097828d252e02a44968247049615d4911428d836a4d6c125824905da083c05d86e50c1a140444c849d115104be2109530815f04bc28080ae825f0a3409791b906ea366a097c12f036a0a3418c823307aa0bd4270888c863308cca3e8811036a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd2e1a588fa8c9300fc09145e598f231cc2a18b728b3b19242b791f90b3a14fc2f284d08c2706cc902459d8b3a1a9c30986538ca63732353c59d0c923734142865389b61a9c6ad45d3a74a12022cec6490a3a147c26086d702061b7c9f68473222e194c02184870b3a353c37885d28b3b19249f6810308e6147428f84c10ca6121c02186df0de236fc2ce8dac8de30d6c60e9105223e33f2329cd5b0ca6347236bc1031a6916762ce8d8a8ba7351c2e98d412466113a36ad1511b091b4e2d3878c8d8f15045a746b380724e3408846b197f64b9c57a46ad8ada15bc27e8dc91b7d1a9e29f84cf265613f4327d2b91b59192632486ef04360bcc3274653858a34aa327cd851ab60b141578d2b1ada0b1c9818dce8c93184c1458dcd1ac2344402886491b5a361469585a728351926377821b05e61244130858b1a7618ce6e78d85056a35b22e7c4d908ce173a314cd0127ce361a313c51f09a1184e29f856d04b609648d192808bbf030430786032399104603e8026845f1044060852f045e349a119c2330a06192432745d39a9a149c6a745c180a24f0a2cec2511b7115e6402854a8aeb04ac9a74565845a0e1c40144fd89fa34e2294c60f04661ab227ecd8b066e356a27bc05100a64f0a26ec28d18f1136e2d48d5a88b74cac6c3442b8ab647a2202c6070c1218120bac00d002a02840448175256d0d4e01e92e8869f0d3c597850316550d3e2828cce85ff075489c42e381e6545a09dc4f7027613e2146cb6d0a8a31ba11ec5a904a906f6058921e835b1de41b940db8e2e35541a4845a812750cc36c93de80af08d493a811d0379008611880d8803f1c14314401180460f5402a86130c22008417f8301017e007c008938126ba4bec3d8917f0582466200fc2310e0a2a22008c613051a0bfc0d69247278e0044238802105fe08c430987050aca01540ff8c170af214fc294852b003e02a492f850108b201541808611082e093412485c10c4e31c441c864309b64e3c092835306e613f44ca401f8462015405f83010e0a15943088417259231ec39984dd22fe206c17183530ca5004617f8613051a06b492380210462015438280db0efe466400893850fb2305c402854b0af1004602a8301017e18443bf82e3278e015c8cc924701261c1441c89d5088a069c02a86110e0a20e431485a50bbe1dfc1718565082e0934123801f047a004416082bb01721d747208633069e207a0d6c02300aa27a44e18405080223f47bf89ae81b708c402a80bf0602008c39c80d901b627a44e18405016223f206dc231017e0c0439c80d901b61c14409857927ea159420b9247278e023c21584dd040206b42a588010f9652149c2812e885702fc1808611085620c48bf919905c64e143e6915c88570c0430889d50c5252143e6936c85ff0a3430980210e0a008c02a8899116a0bfc4498405080221e4446822705f6062414d842b0efe204c3f2938f28fa53ec954812509ba14044508459113a12bc27c42ff851a22d444c802100aa184c01183d505fe4bec3dc87b10fca45fc4c1842b08e21b1c43c857505362232146c61300421c142b280550c22008c1ea8417051a22642ce82ff24963c7497d82332446150435385010f721ec4450881b0fca190c954845909b64c7444e459d80aa224c359887925f22f2a146c0210462184c38280550c064a7405486a5048e16442ce824b0ba5008602a86130c22008c1ea88a506020a3401089cd1432180c9c04021851a0084309802300aa286448283ff0d610a360108023051a22943098055017e0c04308802307aa091c12589cd2702215c9ae46b3804601541ff86b28043229430980210446015405f830101620364399917f2332015414d89b288b7175c6c480748043184c01085750446015405f830100460f5405894b526ba1cd43a88a19003e069c00880b900460f54126824704961004a2a818708b625aa2bac1a700460f5402a8247003e092c00888b5080202e4a7388930aea499a010c6130042015430886d3060202fc38f46d38df2008c1ea805511421a342a28603245a213a367c75125891b1e0118055080615644468cfb1141184e02a88a90d8e242417c805513c6184c2b58a0f0046105c3678a210df61b4c4e883ff136e1a3c14d842b0efe1df440987e50dae534c95a92a90c86136c28089fd08b24c744f846d3941e278c3678a210df6008c1ea80551e3a4bec92592170f7214fc2a080a90fca27f44c1819908e214dc72884af22751b3e01183d500aa101420189d1136e4bec14d91808d8f015445480bf141e278c01183d50d8e1b3c51086d313a21c2434d46d38046015420089b701624ac2367c0b124491b1e45482f900a9116e71f845b1ce91ace91d888c8d6348ec4d946af8a2605f2033c06727ad1ab618292228d571a5c38584251012131c9288607096a136234dc0b10d230c0c94b468b8c4a079233ac0a50bee0aa2336c23523c2078a298c18b044e14c2335c231244113de27b8b210cb60c9a000c001000e043a195c28506560972329c7d111f518860168d148bb3188433685d88ca317149e8464f870a33d49b1401380262572323c013293118d6009869a8343004c0d0462f80264e4a316c013289d1896009920e8c0b004ca22460180264e622ffc0132555176e00990ee8b43004c6db4019802600622cfc0130da9) (ReplayFast.packedGroup 6 0x51fa0afc02f02bd111e0178638888b00bc98443ad805e46221a5c02f0b0d0cae017931e847f00bc2c0421d805e484a10dc02f10d1084e0178866841700bc8e841a9805e44da078c02f01e1044601786f2821f00bc10e410b846a4f6c0bf40e7805e18ec8f740e39cb60a1c6ed408d81c606a408840378b2a18dc1b98b37250900be01b8dc308da00ba01bc34b1b8e123c01b8d2b1ab60b146c240379b9a039c04684d51b5a160c9f887c90e8236b42c180390a0200dc36f86eb0cf636fc9958d8b01ca540408740e7805e11a46da408d811a039c1a58dc7090636e2073c0e7005e00dc2b780e1041634b2073c497005e00dc2b780e70216082e0438bc28217140401b834b1b8e1b7c2b785630dd6319c586855d0ab608b45b48c6d03162f2c40b87bb29b630f434180370ade0dd41c8946b18a1039e01b856f0ada3192046c0370ade3172017c08d1ab6042c105802f0bae34ca017c213005e08fc2ce820b006e0d2c6e3832b0912348c6ce8445011e12fc6cf80e71b9a13dc1d642138b3a33dc1628cfe8417082c04682131aa5085e38b8c188427042c6d0420b8426023401b834b1b8e085c2b7820b0ada0384696814502fa040c26191931ab636fc31584d518ca319c5b4821b0e020d560c5953284271b7c375867a821700dc95d408d8a5a365c29680370dbe1bac046867f0dad02361a58dc7097e00dc6e685831a2236b46df80e708a9017e69d858b04c100de6e6805f1b9e36142f0803727da344c6d6915125da4fc202fc34b091a371a01bc34b1b8e017c2628d5b1b5a373469c93f10f7e1f2439680371a2211b402f4037811a34e401b86ad01ce08fc223834b1b8e014c0398713015a123c695408d80be15bc6ad8db523f211ac6b08dcd1a2634442f084db006e36b49f38d0f1b09017e27e8dc3011a017c36f856f0dd619ec9e192bd15d502361098dbf09fa370c04683551a2102366ad805f0e2a1efc0858d0d0119042e3e787f70e361f4c3a08dc309aa356c11f844300be13f41a5856f1a7234440738151005a042c0298009095612a45988b2b236611d431887010a61023604684930206361c17184731a450d561aa8dcc80bf370c27e82130c66356c6d68217041605f40818145011a0f54249805f007616bc22b87bf0f8a1c543fb8dbf068a344426a835523661e44029850d0e02211422f85bf0ce118ce27e81450c5736b46889353278513f604684fd09260d2c6e3862b03be00fc0b78cfd1b1518ae10984cc8657348c1698da8811b02346ad8d9904370b0c6c242138696371c25084c30d590236249808d2656362a046c4931b16086c109858300660cac6e68dbf1ada34446d6844701ce090c04684f7247e4f9a195d44109f9084e10d84fd04260a2c6d8863284271b9c109821b07a237342f084fd1b7e34ac6b68d111b5a111c022937527ce0cac6e787bf1ac244c46188cd10c560d24192421b9b32086c69582c91b09086e02284fd0dde086c89791a30b160a141798d3a89fb017c6cb449389261c1c2498103061a13f4a20852d9b9a344435382851ac2361436a82611a5636b406a852c8dab17842d185b11b9e4fec6d646a79b9a178493d8dad1b9e4f9c3e087170da9193e51e8a390a062902249c4931a2517060058818892711cc2e08d2b0c9e0d2c2498dc68c9f36141638dce8b834fb42398d170b3b0d2c2478dc6894f002c13f405f80be37349f68583094e358410b86eb1b5a4fc43e4872d0b3a47cc5ae914a8b3b0dd437885c11a21129e1ba86df04c61bbc10d820b22e63614179872e80bf017c6ad43a9807e021c67e405f875216741a58dc70986017c1ba83391b7e4f0c6cc81df0bae370c26a8dad0b5e00ec22b87c90f8a1cb43fb8ef71a2200fc67e81450a1e129c6e645d7869613146e3459d8d4e362a02fc05f0751116e33792ee8753356c19e8d3880bf0d2c6e384c51b860dd4375821704c60dc4353834b1b8e130c081820b1b9a11cc337859d067234ac6df8d8b1b3203cc1718327028a060c2ca8dad00be0ea422d8db48b3b3734337810308e60d2c6e384c306ea1bac10b826306e2082c6a78d171a82010c0ee80f319fa0c9c0a281830b2a351c02f83a91a96116e41391b286970d2c9f68d5b08b60d2c9f68dcd09b6193a22dc59d1b2e116c1a593ed1b9a136c2f083870bae20a43e3844f1b591b5e6e684a701c1194e3428280869714fc2688dad08b6194c6d1932b1a261c740a78dcd27e200e436b8d1108d60d2a314cc5318aa150462d445b9b9a1bf42d4853f0e3a18a4081833d0ed2133c95c845a8c531c7437e86290a7e15bc2b68d1308e61c8419c832f1a2234ac6c58d991b920b8c0b884c68e43373437e85a90c9d1c762ce8d968dfb36b437e80390b06356a383c3311b2d1bf66e685a708ae18a46ad93ed0dae18a42ce853f099e13449958d1108d6365c1a5c7bf2262362c1a58db48daf160c9f6859d0a7e133c37e86d71a051bf610b859d0dd64fb429f84cf26560dbc8f98d608c5318a42c187071a8e00c437e4707805e36b437ecdcd27ce4d4c3e49437278518a62ce8d970206368c995802d00da37342e087290e5a1cfc3e4862901ca0cc408745c1805a01d46bb85c08de3365c3788d38851b0a342a3854116d51b5e99586d70662362a36bd32b0dae03946c546f1829e344236bcd11029e4eaa353c32f1ab5)) (q (ReplayFast.packedGroup 6 0xa2c06785e30dce0dfe3c4853106fe1e341598fdd06963f62373c5b1225e003ca8287210f0d178e07187770dce1d9c3c682cd218a0d2c85742c980564bd407182c3008a44e49ba82b1051610d421b85e3040a1b6c387837128610ac607182b10ed21d1c164834b1fba0ad486242b185620b2c7c48ff91bfe0d2c7f247479c320ad46fe42c99fb20ad4857402b81c60b0c011802b00820a2c043912f0b1616c406282c90ae61de43bf872f0e370bcc0098215013a4a2415542c987ea1cba015c72f0e8e0b0c07182d90f2a038c16487670dce00ac38d878c8dcf38641668dda80571e2c163802b1d2d0b2616582c90dce377c72e82c71d551e5602290ea8e8f1d1c397478d9d420d2c74b478985620b2472a8e6f1baa0d2c7334747858616c4071874705de1b74372924129791d1e16185b1225e003439380291b564dd43c4848d090a038c3c682d905861e1c34c8747041e14ec3ca8303060e2e346618cbf0162150c74f47958f163774529830514951e366fb8e5b1f4a3b3c7cf8fa31f4203542d381b3011e11ea3c5c051058e01cc69f90ac8f130b2416185b1225e0b64014937501c61b9c72f8de100a20b1c0398d3f1d511b9e18186e68eef0b2c164871d9bbe3b0472e8eab06970d2c17d871c8ed33e1415a8fa68ecf396c1668fa68cdb025c05c45319f0a0acc72d44ed8172007423a84ed02850fd66ca8f2e86ff37f41598dda81c7038c1fa876705860dfc2b9825904b60034023858b055614c43eb437f858649ec071c3f505860a148de872f05861d9c071826d050a0fd48de837e81c71e2416185b107ea0a148de82870ece038c6d5912f05660b2400692fd0eee1da433687de8f131d9c1fa82c3050a0b0c0f1951305e21e1c2b0874f9b5607aa0f1c20f040e36ac0f143f587ea1d9c3a78c9c8f0f16c49de474f858649ec3a7477d8b120a023a7d40907ee455a211c5cb25650fd63b3842328160fd416690c887eb1d9c16182850ef2098c1fa437f850e502c1bf471b859a035470c43f58efa0b0a1bfc7790efe3a941668e1901aa0fd41bf442385860a14131825f0b6244bc005800f0846522421a8437297a4ef43058cdb266a080c10282070db616641e882f106522192211c74f0e5d038e3b382c31b5616c4897800d25fa0a143bb8423050e098c0718e2f029e480c3ef442385620b24211871b1c511d3e1618dab050e0a143b387870e9e0b0c142826d1b560a1c901877e8e9f3a24709908b210a3bc406a85a7275a1d3c029908908ce421a3c3c26d058636ac14287670f0e1dfc21180c706fe1b9e18394770dcd1e1e1648e948efb3a8475180e31d2e169430f896d00621cac3e085bb0e2e3a64a4684671d391de63bc82cb05923a4a3bbc77705620b2473147678586468c16182850ece1df43c2d1bd0e5d1df616182610b1634ec2c68589008a098c12f80b9002a007404b872f086e10d436d86d9040a2f4443247678ece0b0c1438285008a008c136826f0ec64f8c05c8027237a123c3be908f0efe166c8ed477f98821dac182877e8efb46f43be84230232476c620876b0eff0c1c547837915011df616590a48ed71dac1828c608ed728d41838b248daf1b5c183876a8ef33a24166908c8eef3a241598fca8ed337f40a78ed68ecf4dd41614765850a468a3b1c0c504c11d7614086250a36043a3adc0170c5d1d5e37186d90cf91d5601885a727ce16ec6d791fd0dfe1caa326c5110c9902ce38694d6800f054499980b30f92001c39686208ea33d847be911727ce1f243e0872d0e2e1d441838c191ed6119c7bb81510c42001c0594751a75a1d3c0298f7708ce3daa032c09900ca4a9a3a7c1510f7a462c03b4747aa1e0bcc36e86e524810d2e38e830718f9019604c8213039e01941a547438286043a096c12d152d1ca607986508e4b144c26146958c161a5426c870d130915f60f684ce858f014401880730e4a1cb489887c904ce15f441e42c385861ca416382cb1f011cfe93591f88e6b134c8ae472b8b4e3642394c2c705921ca238ec0510b7a00c42d3871c8e5312441618e52858f3d64161c729058e0b0c24890c88e530b0c1628ea48e431064386865129951c763b785d505f244ca38dc33b15020be460847078c4a043a37ec0f3004d1bce35490288d1b062c34692fe8de353d479d433d867a3cea377c0110172144c8a946eb9e76443c82d46e786060c1c62b46df867a3de236bcab1156e538236ac4bb259519c688a867123811ab600e80128d4f028c04f815e8ce34d2c9cd4651888e0c9a31dc33320ed17ce2f984808c6b18d429d463990da49b46e44637833e009a319c33f1dd918c623f85368c57067c0cdc19b004d180610392ae8bd3107409a810e8bc34fa41e645d78cb2512a2dfc2a1033e4b3c17845af877621b22cec06500c2043a07fc0ff0c7e35422c3c05b00b2084a2c1c03f09ed160634c84010d8915be20c836306c212ac2b6c0a1021d158e32c8e1c8a6308dc0cb83ff03c514b6087862509ed007e06082310e6e20d4985801e80cf2c745dd936701c100be017806686a700bc1a9450d805e19420bac02f02e913f6017947489ef00bca0e44db805e48aa26ac02f0bd1130e017953a895700bca9444a9805e37ba0b3c02f02cd125e017881c892700bc9224489805e180223ac02f115911ce017863a88d700bc8794455805e) (q (ReplayFast.packedGroup 6 0xc8420f80df04aa25fc172804d034e3aec6e9802b222e127400384e7038a077c0d08421021d013619080d707320954148897f05ca037c75d8dd31c9e09c4131839b019e1b2c1ba9301083e00ac88b849d08de00c410b84570f921f04396871707b6139c0a88621168601dc027804d0cd20c1c2ea8b1b0b6e0d643cd87e5093e2cb21edc399085e0e6c27b80f1001a12ac1ed866509521664a1643db997613c41d7810f078210340d291c1293d095606f80d7073200aca0987948343071425440df8642037c245412b834214ea06fc29104e2035c1cc839b019e1b2c015843126020c8416c8055083e504c9f1812b03920ffc27e83db05e2059c10a851104ca144401581c9034e504c88b80b7004e037c08084a104aa37ac6fa8efd042e35d212ad11701c21acc12a87431be21d4430f8f5e842f014c9f393ad0f820c1c10b43db885e107c17284ab278a043c2cc83da8257035c1cd80cf27c600ac1cc829104e21b2c218832102560bc41078487091e144406793e30172003c015941305b2015420f85b3099e11cc31a84bc82cf1264448412b8172003c1388399085e10c4980841f05ee0b94255848f0b6647a43c5840c81af035c147826d02560c8425d8167010e1dfa06bc0d702ce0a240958321010a1474298855d05b2015407582f30026081c648453192fe0b6402a802b081e101c15193bf09c316cc302412b81ae04ac340851d01ad04ae015816701ae0a241cf83f528260784a6340d78642122c0b380d7051e098c136945f00da021c3b5812d0f0a4cdc3cd874b264a1a5206bd45f02ce033c9f1803d0c5e0a2417980bb06ea02a403680870ed60e94236952500560f5434a8509045a50ec8dc9319102204ac39b80d71549108623784f30ce212520b3c32109160c84148829704e209bc0b385310a3a11bc16c8055016a02dc23284e10842009a298c02b081e101c34c85312362195c9df4531883e0b2c24793c082cf14c4148826f04da09c414b80cf27c60e943d4802b03b607241d280cf27c61e841d282d900aa107c27a81668f534a9c28f87a1a6ae46c23cfcaaf060e332a3afd4870d2914c614b802b03aa14c41cf823a8a6300ac1038203052209b414b841f019e0bc417b80650a621e5234ac75f060a1a5224ec49d1c8d1e762cc86648f33162c9e24795891e13423c5c2d900aa107c15183c109b2043c4c2814289cf139c71282cd1d951c9616c805505ca0a8439246afaa0a0bba190c32109221abc3c5846d0d011e3600e81428f1700ac03f828907361e2435f808505b20154a63851d1756131c07a80128f1300ac38c82d900aa543c20782070192163a357c4910642021c357828f04da50c4162cf4f058a3a523c2ca8f060e3212357c0cf064201fc04282d900aa107c01582890e320bcc17780132a0a085406483bb0d5e4c042558401266a4ef42c686652a4e033c17980c905b201543238511091a131a3bccb63060e2c4a357c0cf06420a24177802b2a0a0eec2f682f3042a081c16c8055010a004c38c8491010e0e949a283730cba1364357848d005607948ad46af80561abc08c86bf081d1abe0158c9122b51a561838aa88c633d3c1578fd689f70cac26744f5840e0e941be851f0b2e1aba096c02b07aa0c0c182812c86431244148826f04e20a5c01583210736033c27d877908de10bc20f82f10e42043c8d887210bda123421882d900aa107c34a84f509e612ac08886310c120a848ce44fb852e0c841cd80cf00561244148826f04da09c427d877985ca0baa3bbca97147e521c5614769832215d45494767945e2a0c9738a848e872c4c63487ef18e913ee1cd8399085e107c17885ed0a221c840878143003a0aac20084ab28ce4ef2190c491052209bc1368271052e0b6402a83210a3a13ec0628585062652f227dc02b091a11bc3a18215230e13ec103820f05b201542f1840f0e8f18b40f24743891a0bc4a6391b105b201540158657277e103c20481c503a20a842c74729888a07440e28742864300ac06783a5064200ac1d280cf05b2015420f8747041e081c10a82e502fa1224203840f28aa1aec39447478056123417884d105b2015420f816102d6122408783c1080d0c8624682d900aa05cc0bb80490e8e083c17282df03ca101c20783210c0e182426c4747883e0bc40b3872187821b9e05087268cef0f0408745e385b2015420f86bb0c0e182423984d88ae71ad435d81108a63059c1d282cb8cee19e408842c3818a0bca158d08f218e19bc86041e38c0a19f2071c16302da043a015c2c30056468c12d914b0b62178a015c0e300560ac43c240e3859600ac15891bd01c60b0c011829503c6010404385730ef244bc2c580c50e361dfa165c02b056246f439780e305620b0c1308295010e03142c585a326ea011401591bd00460b64177871b0efe4294165908b1f364214002c5bd0c3e00120f1c1e32a260bca1bfc15121390ac601580e305860a2c15885e30b6236ac89781eb001a14c497e837e8a63078c2b0950e85630b0c145802b01c609849ba858b018a0ac49e28d3b032e0bcc10385310aba079a298c2c304c2011414593750562038c062858b1a76008c009811900550ebe1d784ef08dd0b2608084e90cc900ae01592f501c60b0c1648531052a10d421b8041040a1b6c387912f06e216c4a1887788a630b0c071838d0736) (ReplayFast.packedGroup 6 0x388a06ac7db1f62388406a82c68263013412a8017260200aca20828508620e6c067841f05e603242558171197604c4266846f08e614342734131802e0134142839b019e095401594410c464c0420f82f3019212ac0b8817d0a22095c09882ab0b261e720fac27b0ba904c615181f50b9204c20fac0cf05e60b6402a84d90cb6461c098417d819e0bcc10a802b0e320b6402a912f009e004c2c4858d07760b220b8c62305b22c542d1871d1d86187c254876f1bc101de06a807682633ab46f08ec309f23ac2063ce35059a3c0200bc255009a00ac0b88017080647042f08506802f04c400b802b08123714150813102e2005c99d804d04aa0b6402a826d04de1c942cd8045018e0d1a098c01702e208d4026825505b201540159441050a0e4c1cf871905ae033c1798215019612240be9377046a0b6402a848908120f0c15083bb083e011413080270b120404388811109d204c20b8c0172676013412a82d900aa00ac203840f0c460eec15083c103ea0c6c14a8de7008201ec289802706b2379c0b881011e9612b4181939b28be11163858424863709b40268255002e07d4311933b06360d663408347a8be0c0c7a5431b9e960c0c290945e86070dec1c2878483eb0a140159441080e0a841cf80cf05e6032c1c982d900aa13d200bc04d04aa00ac0fa80170806470418182610a0d0c0e01584032382162c9e2850685af00ac20191c1009e0114283404f85b20154897858b018a1ab4155401783ea013412a802b08120eec151831b002e002c0078041008a095c14a8621009d09ee6e88e31069638d2027c3a5005610241e082a105b2015402780eb05e6081c2c7404f8056102415182d900aa0e9430283c307820a841dd841f05960ba42c2864106b2125425a85ee802f0c6c015840907860f0415082a307760c0c0fa804d04aa0b6402a912f018a005c14a871b0b6e00aca0981a0802f44bc06282f3042a0b6402a8013002e16243b5933b0532093c01583d506ea510422283a528be53ac1b986f708ca190caa28673109621143f98791068e040c08084a104f64cf4166804e84f71bdc339827b109621143f98775267a0b5c3018cb8888b44bc06282f3040e0b6402a8013002e107c165858f0056504ca13431b805610240fa8255009a0a14136826f05ca1dfc18d80451e950c6e15082d900aa107c0138f4b0056111417f81e109f507d602682550056101c20783bb05460f041e181f50016003c020825706360a5431083a50bc612fa310c2d900aa529c19080cf2a160dca2f1c2d900aa107c1d282cb0c0a0ba42c293c10c820d661ac8d31021d0c6e02686230bc507d602686230056101c1e183c105460eec12a82d900aa44bc06285e303ea0a2c38d85b683eb013489780c50bc60bcc10a82d900aa004c00b85890056103c12a829503ea040418d84bf074a53ac8c3846e897f4efca8e846e8637107c16583a506e612fc8f441f585e60854015840f083e03d418d82cb098a07d41d245e384aa0134142826d0efe3d2a2f0c79904c1175671382cd1da10b0e0208287058644ba2dbc46d0d021b5c7a5412d8ed6517c096875f0f0916ce35e81108a6338cc6ec44f99086085a273c4f10cc9132671682cd1de512a67d982cd1cbd0d660ec823a860b0784a9043038f3e0c0c1828aca826300740988cbb02020444239866484ab0d6402685b100560954897800d0952132435d84cb2a26548c8b944cb850a0e6c06782ee899300ac2d8912f001a12a4007800b26020b6402a94bd0c16336c1788599041e081c19383d30b1e1032254c78708021c9a24fcedb056638d224ece3105663b6224cce8b05663f32210cedf056638e21edce9505663f5a1acc04d25ba013412a802b1b5616c420f83592a260a54138826d225e003c1ed82f1041e081c21081e50d7e182c2048cdb0b320c9c2f04421880e103c35d865128a90f6ea89802b1b561e1c35f837d8bc6133a1acc04d04aa00ac6d585b1050a44bc00583590f121afca6343598b6200ac89782d900aa107c06786af05e60bbc15183c30f0e1aec088832106fa0e92190c6610cba136212ad3750099035e16c8055083e0a841e08513021d013602694f9009a0c8412a84bb052e021c06b9301286109560268297010e0214147826f01ae0c8412a891b2a26548212ac02b05b20154067952103b6078412a82f108da13246d3947b157e0c1c195cc8b0c9d095606793e305b20154013802b2a4207840ed8237083e0b94195846d0995013606b9301005610c41cd80cf009a0a2420f82ef05e6032425582150e320b6402a808505be09541ff84fd0556164c2cc862d2a4e199212ac32101ae0e64980802b08620e6c067804d0512107c17782f3019212ac12a82d908da3aec04282df042a1c6402a835907b6100427e82ab0202164c2cc947b0cc90f6e1cc839b019e0a24179808505be00ac17782150e320b6402a840d07760404a3d83da86b3035c1cc930100560e6c06786cb009a0a2420f82ef05e6032425582d908da085402a86470842100415585930b320d64332442181ae0e641cd80cf0d960b6402a804d05120bcc0648647064209542368ebb042a0d641edcabf060e322c3bc8a29147a2834521435988d213e212ac0cf0056504ca9081a183c2037e23684d0809f32b486e404d8522035c1cc839b019e1b2c015842f2602)))) (q (q (ReplayFast.packedGroup 6 0x5f69da804d85860b6402a802b009a369411c80cf037e11241c7817b026a40148b9848902f906fe00282cb037e082412c825b0016162414080d484130b2c24581bf805602649d982f7058601346d280cf0472001420f820907fe07249e285930b32085c3328111095643d430081be842f1464a66420980560014161804d01324ecc6d280cf27fa0bdc0548239083e44e400582090e1a10040888265278a0bcc2c98599042a4de43324209993a455c01594d7081a1bdc01583d5042e095418185470c061a345ea8bff06f65324281897b17ed01361618209009a0b5e387856281673274164940322ae041ca29404d800a0b0c02682cb005602cc1ff91c1274502ce16493fd00560f5464e80b30802455c8e08387020e0954380850927ee51a2059c0b327f90826161804d05960014015820906fe11dca6b82d707fe0f0223bc4010783096412d800d276d0b5e64e82c907820b5c12a43c188de44848ab8259020e011c03b42d7993a145c16b915686ff01341a5c2cb09150bfea1883a7097502ce16480b304a90826a1883a71e9502ce1a594d6809b0b0c01582f7009a02cc387843d0722082422a40b38056001402682f705864ff4059820f05920c2c1ff919703c2455c8e094d7038209e61c382d900aa00ac1ea8255293a02dc2b281b10a822fcca3d8aac8167001416180cf009a401401582f701320b6402a841f05e609e40fc8255016608dc05b875c81674ff41648509015200ac1ea8c9d0616061c1018477016645ca0fcc42f0add013601582f70586001420f82ff0e3207e410380cb05d20dfc387811122e65474026437f80560bdc185802b23460ffc9e28599058f0c94163430ba7fa0b24054802b07aa327424784870a7609541859449060e29921a5c34b19390d6638694de869733848ab41f985fe00ac002809901520b0c9a089bb05923274200915729ae07e412a42ff80560bdc05482c3000a107c1ea82e505fe002c13284330e1a0d2ca6b82550592327425c810722ad0bfe89c82ff06970ffc0e493c5021e164ca2e43478e16115218dc25904b6002c3be430b95e22ffc5a9944918150b2e01582cb0d6a1aec39085ed000a0b6402a841f0c120b0c2008727002a0074064830b0dd2033ca89858501d63c942178323021e19042758da502850c2e16c8055083e044417983210b960a02165c2c300561c84002841f266a4ef406282cb04720c2c1ff87272a0a03246f6810e86170014a6b915705860b2c6d293fd0bf23274181ca0104a90b2e1618005277a03142c69157266a1e1c20f802b05920b2c11b83ff0e4e53dca828015003a032414083290ade54f49fe838705890b2e16493bd018a455ca6b802b081a32741e182cb0e1e1154088865704aa0b5e083854706060c1c5fb82d717a90c0e52d8a6305af0de49dc42cba2ae0b249fe8ce104a90b26515830715e10b1e8ab802b28620e9c1628f4f20c6504c77a42c3800a1f5a15ac2e506e509ee2cd82351ca24afc28f86ee84cb082c140425594ce0c1c6024217844e088c533413b83da04ea027c04f198d07d6005875a82e3261432f84d88203192c1bd88b0818f1664155404f9652141465e404d859611ba00bc473099d0016015804d04aa00140278017018e4c04265891b046e0ffc14a80cf04e20bc4107810126ee033c0b882f08203033c17880c9042a083c16c80550056011413081db05be168c2c6939f064a50c4080947b04ca056e0ad82b51f9e37ec7e682171fa5035e7eb82b52149031e0268005009e005c12a80c718ee0a5413180d682e30b6402a862c81af53e406b412d856a3b5206bd33b019e0bc410380c9068e00ac022826103b64e7c09640c7809a00140278017050a0bbc0628763162a00ac38c82ed040e4dda03bc1f5059a031a027c041050e54541774017800a095402680172602132c14a804f2672081ca2882f0809f098c01580cf05e2083c10380c922e6526c36c870d081a0f4c10a8207009e147c0c1404f9b9601da00bc04d000a095400b8c772a260bc499d80c9293653e41a340178056103c2038699009a001412a828505de1b74a024005809a00ac00b800507fe035c0208287009d035e0268017000a246c01583ff0bc24704980825501ae09eca03802a81af005c015804d000a0ffc2f08237050a1c64027804726ed035625480d5059a05c487440d59d5a3b0c1a58de0800b005c9808255009a0b6406a80d7052a0104161912f040e168c99c8623052a021ca188005059a3e74849803508ae1efc8988d7908d24252002ce591d163a440028e9282b742548498e15042e428a03bd4310992056c16690931c2a428c2d393e7042e1f2484a872d08ce0dfc03b415b80560f547458e911bb23a4c2d393e70c3e085c3e08e8d0e2e45442dc84670a623a3c59e8add16361764185854702b5035e026828701aa035ca7c804d0c46035400b930104aa09ee901943881af013400b82e501aa4c0412a802b008e035ca7c86232871035e951823901ae05f6386840c8263470424a40d5802e00ac20f839b019e013414282f3019212ac218944104aa04c401580cf05e6032465d841f01aa05f4266846f0a1a13c48c3417d859a00ac06782f3019232ec288817d02e2434c71088431f5a506a0bec41f0a1a461a063c5d5018e37a41a58ef881ab2c5416c82cd01aa05c67d990d70696) (ReplayFast.packedGroup 6 0x295c95194310966100430382a70c121afc00880e704f60a446d5912f001600340078029090a0334161846f0a020b1c08781a50a6a13a423986650b6a0b24165944d04aa1274395849e85970c1c17d86ff04e629dc3b48a2c859332a418382730ecd0b1e1d781428587119c28691b10cb6136213dc0050966295c0be92a304f3098c0ce42659952513412ac10728dd085e0be821704aa0b5c00284b3042e09940be8a57071a039c13d8ca9289a0e1c7a5426582fa001452b80f9071a039ca8685b11b561e1c66d817b04ca1c3c22a4265800a12cc2108273195251341c383da842f085c23782650a3a001452b84b304f20a5413182b38a3e0672151ca9705f2306a13dc30705f6291c53e83b114ed09e600284b314ae039c0be8399033a098c06a4273860e0bec7854265800a295c0be933504e60e6c1324273852e0a542d88a4884cb00142599335042e11bc52b817d083200ac2188399033a098c14885b10c16166482984d4842f001452b80e72716119c148821701a906fe02384f7024617040df4217891a36ac268416982d21e0c760416985660b347fc40e782fa039c0028a57071a00ac0b480f907fe07840ed823722e61b6c14a827304ea10640228011016a146c43281f590da133a0b4c17d01ce00ac0028a5701f20b5c0678045286a0e3414a827304ea106489c949b003a124424782610b1a05a420683290e1a47a4a56886482d310640fa86d9086605a20fac41922e608140ba811106ce0f4a0b4c47518fe0f4a07cc38d052d039e073817d01f2465ca4d8015003a001452b870d2546106401582610b120a0c14a842f08ea050ca098045091e0b6c27684d081f3039c022802b286a001452b817d083209842c4816901f20e6411c846b052905a61cd891b052a4e1ca4d40f98056504c00280e704c216240be8a57091e0114a1a8247083212cca18819d04c60a5421781f507fe02d410b846f0a0203e428884cf094205a4a4740f9860e0bec53b8a7114de064407c4217805e1194066856683eb00ac0be800514ae039c259819d04c60a542179413091e1064a4d8015003a11d40a182db08ce13420cec19d0eee0be46198c1b290e2c0a0cec30705f629dc516948714e105a655588b102d208b459940f9960a2be458392f115f5039e0be8419000a00ac52b8291052e4e2c1cd842f08620e640679413033a0a0c2ca85cb041603e4026869708de144426784bd01ce06fe00e80cc81f305f40028a5705224e2c14b802b073210bc218846f005610640ce828304160044247848701f20ffc05a80b7233e45c401340f9805610640ce9413081a49b428880f8833b002ca1a859c81f30a0c2ca820b078a133c26d80f9097905f6002872e818b082c2354061a73a0c9a02ac51d1e41013635b85b2800b018400282c300aa465c02680cf0c2e544c1c891d307ea0312026c061000a452c8cb804d2a4225fc0ce81be80ab013403082c3000a0154067950d1b4a452c4bf803d011201749044055809a0184002805522960bc40648207041e107c015897f060a0d4c9d9862680ab01340308005058636c417582f1040e05f4064820f03ea0b6402a841f2a420d4c1c7827a81671fbc54240618586018405980cf0722544a059c061058602cc0ce919700561c34026800505de0bc48ab8c9d041e081c10a80c922e60e3c1b182c90436041c35b86970be6085c8d18494842f00ac4bf93b302cd0676386804d083e00ac35a8563019e0bbc1788111040e0d8c8b940b3858601840268217016630ec6d2817b019e03cc17882df008e010c4bf40b38586018416b821705860134002802b05924ff48ab8387016610c406b40b3800a0134067821705e2081c107806105de0b24161841f005645cc1b18111033a468c12d8259008e02cc1ff81e50aae46720cec0cf009a0184178800529ae4ff48ab80c9200a085c16c8055005625fc9d98167020e32740f08487016e009c0ce8278842f0b0c030821704ab147c8b34217800a00ac161950d00c201341788207087a4ff41649157070e085c218927b0c61085e161950d009a0bc410382ef22e6450c24882ea84130c8408841758dc60efc1b74061805600140ba804d0586369406782f105de0184140858904b6032410a8239037e25fc9d99328837f00ac0be870d0d6a0682062c04d000a03144bf870f005605f435a8bab0343107c17782f100c20992062c25b04b21624062800b05020bba0bed3352a1a516a0bac005009a05d428e80eb241a0bba0bac005009a0b0c06782ef05e2081c03083590502162499a817504b625fa0bac175000a013406782ef05e201841408589230a16541634175800a013406782f1040e083c01582c307fe0e9c8b986d90615013602682c302ea369406781f5000a0b6402a8083229605f43128e510056076c0d0417d809a05d41618da5019e54841a54175800a013416182cb02ea0b5c06781f5011200f4020848a82eb00ac002804d02fa0b0c11b83ff037e452c16582ff0e1e45cc104841f0c2a0ba40ba82aa841300ac00282c3009a452c0be823707fe06fc16582ff0e1e45cc28e841f03ea0224006800f007e0aac25585990cae20b20fac01503e906fe20f81c906a505f6002804d22960b0c165802b02fa1c3c28e80eb037e103421593be837f0b6402a841f05460f0c270811082fb05f4165800505fd)) (q (ReplayFast.packedGroup 6 0xed492a858d10590ed601b848a856711a423683ab05ae117c025808900821b5201bc46d066e121424682b301be00fc324868108da11a4044805b00f20cdc1d080eb09c2131c3179277006e12f2159c48d1b6211a423683ab05ae404c8058e77201a0ed43df8715056647ac7c5873515d50ace1dc82b30e4d13de2598bfa89eb1c2c33e42118e1a084225fc4bf007200d471544ed89d2131a19ec33d1dd90b5e16b84ed07123422276ca1117c913ae1fe83f118b513a607a864889cf0cdc2ae864885bb041c16e44e38abe131a25dc70b0d89082620e8208807700ec25d445fa03239dc809900b202e403401a85ab08ae16ec3df871508be134c57544e18dc61b6433d445da2b2117226dc6752229133615285730455132e2c6860a81ab181c06a44c9a232406a06fc48d01bd12fe73d80331dc912ee01a8e3e866f003c8ea42b3a02a3ca473b900b202e3b842d482b307763fec07283370c2501969d380648917122c37544b9802a161a117c56b045d12ce2828574895b0fc434d4489846a1222255c00521d912a600292e4894f001489e408d8066023201bc63f006d004e9ad8012893f0014553449d800a4f2224cc0110aed055e37f815688ef03242df44558e1a1602226c3bb0b1a162c55182aa8417098c1054449800a138a183c3070e3d10f620c84aa8857105439e40c38e0a030a213c66324c9108611a8c928397075c0e5835287eb00348db43dba09e3efc1608e7e86d70dbca5c851a842f085c124836a878b52e42ff43c381f6043a1e0c01d033e34a21d9cbd318122f1c60392f117b50ebe5e38c0907f62d42050c0a1055905c60b8811086ff167413f402b833200aa108c697022100ae1088253032e00aa1acc703084d0d2e2b4840e8683098c13e820b84be082a106c20d014e146a185c2c516ca0fcc5b943058df6489a128d00b201e40547fd901104a23ca2181ce871e760ae47e242ff8836043a17dc0051cf63cb415c8fba85f3096c12c8589094d0bae2fa82a6858f0b1c54e42db800a346c6bd82d31a790b5e5718ae7070a2bca166c0e1177e2f1c6dd8ae285972f3457a8387181d0b2642880051eae46ea163c3f107fa0f9464f42b7800a3ca415b8fb6858b0fac1fb83f9172108ae00282c504560b3c15e8f128457001411542a5a6fa0a92162c00526190b0e00282b3a01239dc1678f28855f00144248f2b1cf20b4c8134185800a0612152c0051ac64c3c68d42a3800a42c213dcfbb1cf60b0481942798b4e16948194273800a4512132c00520c909562d6905a842f0c841b741ef82524e0c99b417d807a46dc0be419d814250b20bec81504f105a61c08387187d059e5808c2b1869055e38086f719d904b63b685470a822e7a07cd51f0fa9039e34e83d281af19dc24b40d58c0a19ea067c4d50c1501fe2fa819c80ef1a84a15402b89aa1a8a002c00514ae00ac002872f073653e2015c00514ae033c03b8085010e01fc002802b0e5e09cc25991970802099412a838701f20e3406a84c90daa0ea4143844c81ab00aca0980d5025a3bca067c077010a021c03f80050e5e09cc25980cf04ca0e1c7a5802b01ae035689c809907fe0a92067c077000a1cbc25980d5010a021c03f802b28820e34073826525e205a41ff8255091600aca09913902cd01fe0028a570056085c35d8077000a01fc067817d07360b5c96e867d051e195414140cf80ee01fc01582170d6a1aec0088005019e055c0be841902224b74147820b03c60a0a0abc077010e00ac10b837502fa465c200838d01f301dc036800500560f5413984b304ca0954073812902d20c3c53a879b0f2e1d2c3c887a502ae0d040f780f884f300f4a1a8352842f01dc002872f14ae11b410b839b0d01085e015848d092201dc236800514ae021c13980850e5e5434259826525ba0e1c162828905d64bf4a82801d07fe320a0f1c6090c0e0c820d8c0150f1906761e182a682ef05dc0b981e482f708b40d8416982d22a7c17c8c1e82d30c1c17d8a7282b70a94153800d0b1644ba07cc2af0765039e94882a281ab516418382fb14f901de0be80050056295c03b83ff01aa03e4073817b18762c542c693ba81cf00140be80e700ee035452b80f9033a00ac1c68295123612cc13283ff04e60e1c0df855d092a19d40b484990b4e056a0cec23714ae0e348b986db0056465c1ff85b11b56182c8978599001e0ca45c2836e81ab001452b817d00ee246c25980d5052a098c9c582b308dd03560be802b00ee001452b80e707fe06740f1828501a906760be8077232e4cd40028a57073200ac218891b083206742d88dab0c1612342cc84d5040b19940d2c51109a106760028a5702fa01dc48d84b304f20a4203bc00514ae0044073817d0832085c38692a304aa01dc1c680f922e608140ce81a509920994139838705ae12ca139d44d060e0bec5164265a49a32a20dfc46723f2540c8a341a5962a372c77d9250833b00ac30486070d6a544c104407782fa085c0028a570e1a4a8c03b829504c64e2c237819d0a3a12ca03bc17d0056085c073800514ae10040d281e30e1a4a8c12a8419085e0a140df807684ab09cc13241e3800a0a449c4897e834b05f410b870d0022001452b86090c0e06941cd81e2834b085c015817d0e1a001452b81a5085e09ec14a41a582fa085c386802b0d6a10640678111000a) (q (ReplayFast.packedGroup 6 0x2eca17fcc6b0225013e02782fe8227044c9b4401b96320d1400d42b784160dfa109c2b72011036634080d8826704740c040d98426036409983d5000a17e42648be514d6302c0dd8bee81b303640c09403023a001409983c301c22d245df83f105610c5e1e180e08267036411c81330e1a45ca099c0d90472060c099917b0652084e06c8181023a1a0421d87d701b20604216940307aa0f7408191a50426019c2f4821f062e301c5f28b5514d61c2497d84ad01621ee40fb8edc862f0c5c1fa8e4f0cde3aea18bc3170cde12aa109c6d50426061221dc0d9047245cc3868305180e2d546058a6b259a303a216c0d9030210b4a01849e885b03640c083f528060aba1fac3dd0302084e125804301324dfc289821287bb081c91443c3a20640a200dd01300363b9a1ded55716950ed65348a2b14ce29841d9d49d2aad0ebe0028af315de28ac5678ae9168a02c4820435992b206f20d5c1ab0a1d0d160aa81531bc50cb630384d8857b0af478b4329a66a46c2182c00509910b2ea219177278d03a62a093430cd6202c0fb87fb2461036634080d9068a518c1948bc701d20cb42ad83af1ef103a6571946305ae0b2c07080e9169208dc301830507aa0f9c21c8bbd0db243f4873878706b10c1611680e105620ffc5de868f060a14fc1d783599ef20cb695d90d081d3180c1fe80e886531a041a283dd05ae036400283590766558c56783f705ae558c0278329065a040c36f833104b2430483f936f001e5082194d563159e089c3ea914706522ba2196c32d1dfe500c7bc432d85ae1c346e0952f065e100483f832d1dfd0ece16583f90c06439c86081d907663bfc93d86de876736ac7bc832f20fe4eec17183bb1d7a0ae47fa43598d020d1406c8358865318fc30783290bf23cc21acc3dd045a0e1c1d987dd29550d1606c8380865b4eec2e084e5088d0366002868115d60f3406c82d7009e0f7459092f3078611641a28af315d228ac337917881b31a041e68aeb000a0cb43ea8b2125e60c3422c83b506b203621dacaeb0faa0c3406c83c30e0a0d145748aed1456183c11880c127c215042a18af52ac62b3a1a2c705045a14245f78c0114d6183c06093e10a82150c607956316a903666038aef180a2fac37f800514ce52749e380c10fc21f9c3ee87930e7620c48a780d92886054416a834486b30f0c1da8af315ce0fac1ac87b90fca11bc5158459278e2ba21dac50917ca45ac3dc87e5076711bc5358459278e2fba196c00509920cb434083b3076a0f0c1e68aeb000a2f5c5f283bd07d645ac92c87b118021e8c6108bdf08064022196c681076a0f0c1e6832d15d50ed634080050992301a1d9c681079a2bac00283b307860ed4ab184c9077b2bac5798b5507ee041c3828c2306aa30021dac3c3065b0cb41de83b5181d0cb62fc8c23091a0ebc26381ed065a0fd42848af515da411c51543f595e6303c7888c008767301c5778bd30766558c5a883f7020e0884158840117b60c3c0c484d714e90ece6038c0907660fe44bd82b107fe03ea1eecc07070e2bba027c04f15e60dec572404f870e013a1e6c0e1178e142457143c3aa12302a194c7d501f20ca4a108d56877b14245788af5076b180c8524113979e044a1d7d16304b10eb63088f3087030014809433f801e12f207bc0f7065103ee1d780fa85bb0f841fd8cae83370f341e782a103350ace7a3842d157a33aa0fecc4907ba31e20ecc5990995075e64d83e3198d0736308860f16ad072e1ae83bd021d05f622581fc811307640e6810e80b71bb4370867a80b307540e4810e806f0b7401b851d00b100de1fa80371e5e1064387823702fa10ea02cc03707ea3cbc02c81d7039e134202cc037007a022402c82dd00b60fd4797833f0566084c0e584d0867f00dc01e808900b601641fa8f2f075a0e8401b803d0112016419f83f51e5e0b7402d841d0cb20dcc10981cb10da11e219fc037007a477219bc04b0992038217fc0e117760e0457142dd85ba0e9c17f841907ea00dc0be91bd1e5d0bfe3eb82d705ba0e9c8058d6f006e00f404491a302fa12e479490091dc20cfc95d42dd800a0bfc01b91a3083a00f4044817d05ba12e416b8ee120163ca4804833f1a410bfe1d582dd806e107401e801107ea02240be8f2f0a36016425c9201046e072c1d686db03ea50f207bc0f707850ace37686e10d0509ae37193de838f2efc8dc8bc682272b941bb8ae681f72f1c5778c0518122d445fe86f904420b7201bc00507ea00da06ecbbf01da2f1a03cc0fb01ee0bfc192404b867a406a01bc011066e11b401b8419009600fc8f58649011208dc02d8059047e0eb40e281c7237a10ec36d870f074e0dcc43684c6809f0de45eb404b81be452c245403788d211b419b803705660ed401f91eb0112139c02583a10d01012e02c805b00960d2432c8357287a0dd49df849508e201e432481a7007e004403680eb09c2131c33d862f01ba18fc25e886d0dea149423e83ad09b207442d190fd053240a422e811304d6113c816902f20661aa402784df14f909ae3df87c52262201427d826b09f2170c81d44fb9f2a3e44354854a89f316f4135445d89f240c481d8f9308ba113a27cc4f9089e40ac8179033104a1aa42bc87ce89f31efc38a882520790ed601b82b308da0ed4340445fa22a0eec15743b588d211b419b83a11642) (ReplayFast.packedGroup 6 0x36ac2fc801104261c9c97e86990752066c320803f09b209c414942138f1e4a9c280828d0426088c58482bc851b0ea487d4223a75e085498841d78922075a109c0050706084a0ebc0ed0ac2102c21f80251b56441c8cb81d705b907be236829283d3102c21f8dab0999075e1d284cd29e606363349105031903b601281d70f1e4a9c01281d70f1e0b7428884c1098a0dd46d581030a020d340f48727269603b41c681ef0c7a0a342f241ef81c2055c1ba850108da12cc14882630c160ff41118b1703de3112076c005061618f431480ed09b90c2e275830a869b00940eb82dd0a220dd4081800520520fdc1fc856c866718b408741d78922075a0cac195190107a66d5822a83af0b740128dab091a11b4233833303d2441c1ba8dab0bf200441c68019000a08ac1fa80e102ae040c2808511069a18d415085b718ea315462f81d703750cce24682dd004a36ac19981e9874a08dc41d81e9032a1c9c1154333891a121416e80251b560e3423681a709820cca1efc3eb07be0fe464f4333800a0a44882833320863a1c81482cf0c620fe43f58f2687eb048408c802687530ea414b43e18876151c2a18ce886a32ea45d28a5503fe2d7a16ec0251b56191a0fdc2272aad00960128609091a0fd438686c50d261154205843f0a22133c1a881fb001e00746be912f03231c9c266402583b2123421b83f50a22133c250819101c207ec3028005092200920fdc2370ad106461c685210b6209843c381fb000a07ac012902905ba06441f04437891a0fd428884cf291210dc21a81d90db2080c2f0460596d22db43f78ad08bc31214323853b0b620cfc897456983ce064c0cc84bc86a3106421f85e10e1a0d422abc1ff18f10fd624683f506ea155c00286048567038415980b30ad208a4588460589220acc0f58a788aaf123426783f506ea140400284a10bf2121424881eb004a40a453c860507be0fac2ab926d16fd0fd62468491297600141fa460587ee0fac5c5455781da51dc79895570da22e1ca7e8cb08707323c1c1450781f618141d9caf317de302c1d98c06870703841c18a990a0e155c32743f594f2196c01280e10cb20aca106c20d06dd0af631383f5059e0af2334c5ed1d8e49ca2b5c60f0ad519865a483e51779197e79d9029059e3a1a113c22d044d189e74592bb1c850ba61748f228abf157c31345c3899e134428884bc8567038426784d109421404288856918aa2c4463382b30ea64cf22b4c0ed16161fbc628434d9a5a12cc2b4834d04623152283c50701c115a62b48c110b8631521e3c6db078d0f361188a8081bb0b5c1e680dc885702fc215465ba0363bb419d90288a0f141c1c48af68cb32d941c48ad08c9f315c1c48b128c8f11b414b4643a93a089a163c2c7205116560078d510b2a35621a8c017097907f60fe83511ec518f685592bb1ea9185e246816f09a1106e20d83228603059c1958301157d064630b83e315a606445ba463b898e18bc25e44b3950a28bc2598a828c6318ec7b9445d839e11722f1d14d1bf1059e0b386310bc62c1231ac76701c118c60b38c2b1859018e03180cc8c5f3224268431f86420c7c55991ca8c4310641c6846b0521187e28e846e8c2f2b840c88b7c8c2729645228a0114d5180699f8bf48afb18045bc4225844a28aa059ca83016628ba0fdc57d03f5182e5b08ad1290e2db2176c2df05d918160ab842d09ed14c628892f285bb0b745d683e317050f8629883e1199110ee21d8cee8c030a7c40745ff949e28a43f78a508bdf17bc5a844f789ee2bd22f7cb4d25ce2b3a27bc4f71811178e281850915fd178620c82110aa2102a2ecca7f145e521c54245d589a2131c07a91aa814307a48e180a08b870eb462b45bf8a3e0eaa2dbc0ed0b6d16e602a851d29c916de58584b318a116ce64c84b3163d16b68dc8ad517121fbc5c745a984da0a422c7c62d0e51161e3918d548b0b1a141414581a8f20a42271c2df05e10f267c68e0326a640721afc86d09c633f2129c35d06be0f24129810e8af311649e345778e7e4482290c521099d04b609693f88adb15b457041cd839a3cc22bac63906e515be0ab86fb0e0a33c22b6cbad17364b9c5d3443f8dba10fa2b4c0ed18ea15a4609440b8db6102a0d6c1ad074515ae50a916e87df3074643863d21f90f2608783c901ed0f5e28d837283fb0d442d490d483af07f40eb83ef07ae32aa0fec1fd18a915a6308916e8acf08b4aab43338666430a2b1cbc9178e29645d785578c22559a2a2c0fd247114c65d383e3170114860f6817c86673dec1999080878f1b8c37486ed02e101e603c8326855b02941e382ac8a2f166c8e74507982230941c38afc89f7077c8f444f9802a1c9a0dec2310379139e017810f013a009a272c513239d137e04e856c81af3c8c06b40b7816e02d428944d782c6132e23a92a6897303cc24944ada8e24292255c6750929089652c8a6d14ce0894522447da57638fa194c0b10651083610a820c88f3081c3a3444b88962f9c1f58bcc870711f41c1847916450e0e1c383831989127e34c840688fb038462a8389162111e61c28b3e88bb04640e1802f004d112e1fc83f3177d052622b81490e55089e118822714510d168d68adf168e29041a28b3e88771514671442d8a8e1b1a1facf45257642121a2d225165d01ae107806a865344ac01092c9017e))))) (q (q (q (ReplayFast.packedGroup 6 0x47e427884f3000a055c3c78e871e760ae47e28fa90879055e090862d0a5900ee012819f0206033c1cc839b042612342428491266a0dd4008851108ce00140dd840d24da40d474390431c1e00ec228808f0f7e1f2438a873120aa073456c81af02ae40f482c933f26d906ee148842f07320e3420c81c50c4216742c7419f819e00941cc839b071a1234248818d899e07b40fe829104c6001437880e10bb2041c058818c819f00941cc839b042610c41c68419091a4cd40ec85b11b560814067419189b2082c148418d88fa39ea0bbc5ad03f504b63959034822f0b14185410988361942053c3a50b0a165c08f947b033e0a84053410780563cb477293d31ffd037e82190550a4e4122012c109004a148c0bb810901be0094084839d0a4603ac1cb846f224251b40a2811f023a045c009840f26be041a084c025021204b40bbd3bf0cae05be1898011091a089431d412d8a3a0092084c48d090a124499a81d924f607f49c880250cce17e4008851d09a2131c31784e10092134ca1984af0dea1c3c3eb8037074211bc0a0845902120f5420781d1038a4afc27382a305f6113c01d87c503561fdca4e850b025a4c9c5f38c0d14da06ec5f8412d97fe29941658be88213112c81440498c5e134431d92770c9217048d8402ba5763cea012c02b0212009430b402b821200ac1d1802500921234008846f090a181c30481e3026a131c90d85770ae9042601583aa809300ac1d5804901bf05bc06f4049805600941d580490fae051499a80110b3e103c083868504fe165c23b82c6820f112c1e4406b80220cb2015c025005610c420c806b071e123408384010d6a01240b7846f2242143400886070c121364263921b08e611940849262820f00ac246806b071e0094217927b0832124499a84850ca601240b78161023a11bc0ec8145002210349368005023e18bc26384bd08c6165c9b284e705f63a1c70793531e120ae47c140fb9c1e4d4c7cb406b804a00ac2188419002200dc1d3804900d6465c35a85c108de1434303860924d646c2035c02b0092123401283a7006e10c4217927b083217e4008933508de1214035911f038a00bc23281410666109a035d41302060e9c21783d5081a17043c7926d08ca198c0a0806b053a0ce415192a101f615bc1aa8c0317fe10b4738406b887a0ce400282a301da4a82024c48d004a1342015c49124f600fa012c4910b7e00948cb802b24f61234200851f0a020dd42fc80050092040c288806a81db02c4743406b800a17e41d983b51d0e02c42f74049809207d437840498a0203b2015c70d068900962df848d090a49ec233846d004a1b741a2851f0bf2140421783d5297a168c99a85e70c32001437286dd0dd207641ba8011074e00ac88f804900d60ecc1da81032776055c1b98abb024a13dc7438e0f206a1d1401a80d31f86056468540ed97922f045e3856715c501268ca827704360714024862480571b940e080050c1a14041ba85f9075e03eca4e85111e6204b2012c02501da1064246848503b24cd40088345085e041c0bb911f0d5e46541b1802b06660792083c51f081a49b41ea850106ea17e400283b303ae0ebc0ab80fb293a14440c681070a0e51a2076c0ed004b10c428f802481db295c20c848d090a076499a927b08ce11b428083750bf200441a2842f01da447c13e817700d607f41c78563076a040c25c83b3206a3a1c7078abb02ae00ec22b80d31f861efc68587150c0240f47cb856522b903b628085f9081a49b428f8a57067203b41d780fb02ae08a40c8832903190d168ff802480d701249ed81e500d61a2a0bbc3a70a3205dc332802a84fb09f41bf836300550ce6536861314cd0c861e68c54863f2b6c56b8ade85d3196c07042bda3ca0af216ec48d090a14da16dd0a121860ce47bd42cf8df2177a112c51d044906f600281bc82f70e1c0bd42bd878e13fa156c3ff10750a962fb82ac842310641084293854a0b6a146c5f105d1093612686fc803f183c00f424984921d72113c011258108962aa86aa844730042a18c068427009424682130baa084c24693750e9d088627684d08427124401f41fb97162e8c2b58b92839b0f845d28bad0a822e820cac351032a07345c98ba316b64aa437f8a88839b1c040c881cd03f6203c3f88adc83f72d641d68b96832b294452981fb14990646113857a81db0d441a280ed044206440ca86f9075a184456293cf0891065667583591591064666c8cf12aae33ba0c6cb51077a2d4a0bec321041903b661b8a7b160a30a461a82292aad00fe002865e804b1244246851103220094076803f24f614042fc848502fa1e3c0ca843f081606320cac19503ad07a65b68b6f03f62d9a0cac10306ea001411283b30bde055c27b83fb01623a920bec4cf094218e40be80e1016618140588ea507fa2f3422a8660832300fc11b81950aba20ec393802524f608aa076c03f004a03b40c8948903af2f3452c8bc9178e4b345a44191a4f600141e140eda37a00fe012927b07560b5c3eb90091e520b3c2488e76804b00946d580ed03ae13143c7843f08164a9c01f818d88aa064201fc02503ae1e3c07684c5081610fc30486071b56004401f83a503d2063439385b9063e173a0f4c1d7004a1e3c95380ed098a07a20cdc0b116d900fe0eb80250f1e130407684c5081610fc2e086090c0e) (ReplayFast.packedGroup 6 0xa6e069803a81d302740744293802202da144c011047e176a13fc19707de0f2a06ec3c301b909f6519951080f3111c03c41b18362137a0b6c16d09ad09de08a8d7c84eb0014803425fa826076c0b58161099508b681486331e7508869cd8494841b1b6c36141afa78a06ba0dbc3a500320eaa0d7c19d03c904ae3ab86c081d332ec1468110811f06dc9ec4057802e18243408057092216c42c885f9091a1214182808f01b203a4070822100fa020c11c81af08720b6c36c812b039906be07083d5081a49b40e68ebf035e29545d48bad28e62e920d7c0b1158a2b34a008ac081d34ff42078316811f16c404780870495023e24680570b620884125405d8fae132202bc0170b62097c248848d090a09d402e8057006d017603682372ac6001434081a70b1a168c02e9301099245cc07086d9208641547439051206a49dc04793ef006a1f143fb847b098e18ec25084d30356142c11681af01d20de480d40e9992e03a4646405d855a08dc00285910b1a162c2c482a7051e45cc02e82530db6048414193bb041909d62d8824a84bf182412f412f853604ba12fc5b10b2216342c48491091a121412f426380f6166a12fc0050d02092c264829309a2047408c80e1006e0f0c14781d1038a102402e823f24da097c31d846900b61f5212fcb0905060a841dc42538d020cda03cc25300f109562c685890f85092e14b80d8826304c488a4225806e0362111c2230e0a3c0a111cc050dfe301a063c323064a0074063420985fe0b5a102c70b080a19fa0fec38b24da1032032c2e500c9058e125851303f903c60b1811b022a08d412581fd002a027424480f083fb0aac15482df098507ee2b081ea83db16dc62a41e9898a12520f1c5f50551075e28d83a481ab035462a40298d761ad401441bb8b8a45d20cfc48f0d910656379905a83230f3c37184e1168106362d2905882ef05bc2ee417191f6381a0b7c4250be61b020b3c2af0dce08aa0abc22316a904ee7e082bf20ad04b62408599277503c60b1824b01e2038c31b8496821b1b0424f86c8804b009470640fd908643542d290d681db150c25440d78a9e11fc24a40d587e22db2051c0fd014614cc2e940d384aa3ce42d28f36819f4d2c8e082ab0d3e14d2061cfbb057e40ca053cf95057e3e0a01fc643293a2bba012cdf9057e380a00bc025002e0a2c002910d007e134c1448469206a113c3df8715207a45747cb402b805640d202dcb210275012605a83f4807f005c024803f08da05ba024c375004a005c043828b08da00fc04281fd0426544424683d50d6a1aec08184c709d2069c8cb8403074a0d7c35285f9002233343038609090a078c1048005166e183481a905520a2410c092844f06562afc3e2810d100a32dc2a58571069e08c406185b30a56030441a84130eb100fe2468485266a009401f81d9002e11b404384e1009100fe0128017051607640fe8087091a1214248933508da021414485f9009218ec31782210dca14943508013034e5414151830106562afc0b39043206a415474393ef0f7e1f143e58805270a04bc2a4403b8de2041a014c60702e1005e012803b002e00fc23793bf0cae1954008805b00520a4202dc70b0b62035201fc51d002d00a63428464802f00ec24680250022005c28f84d11b56181c3048291057a1e0200bc01700761234012801104260e9435d86b5005213446d586070c1208240c885a9268d00a600b83a5083a00ec01282130d7600a42d4829106c609d42b984d50c3100a62888501004a005c10983d5074a001401d848d0bf20dd400885b1050a36ac13084cf094212140f1863906e6415474393db02ee06cc776401780761234352802500220e648cb84550e1a084c24886b5000a005c26884c70c5e17543c781230e4e00a401f84b10c0e18240c8403fa21a0a8c17d832b08ae3a1c82a80b10f8a0c7c402854d0a1214145cc4017800a00941cc803b232e12442468455071a005c0c6878f0e4e0c0a00bc4670a221404002803b232e1244012839904261c342468455071a10642fc85b1050a36ac89784cf001a003c2508727007e3a1c00b91ad235e08b402d80b1172a555c5d4405b956a555c56440179f2e3a1c82a8607099e12841ea86a50bf2005c30680a7096a016c0588e0f01a6033c06b8b7717462e0432586ff1929035e3808b451e6215f2067cb9d1e622e7a02dc5ff00b616f477540a79f2e090474384a1097e004424c80a709b1005e7cb82411d0e415426784a1097e1a942fc85730d5e005c33280a7897a16d4292805b016202b4707854b1f86034c4008807100a065439687c5088636cc2288713020a3b9202dc4bf0bfe3bac0d9812d1bc63b942e88fc3275900fe07081e901da02ca01dc491090a123401d80cf266a07640128011014e0e541cf851d09c2531c14885850092131c342846f00b613cc01f840f03a2055a053c491090a123401d80cf004a0a441ba80cf000a067c99a80250022035c1c9851f0b3e131c34291b1081e029c16340d784c6097c0128375019e00140cf871104260e9420781d106c616a465a84d501ae0c0a0d7ccf10a8233920cfc4cf09a2069425086390a02147c37882b2819f16c43c38dab19b6531c26784d1034a18e428f93eb042500ee0cf80cf091a124401d84c7004a0e341cc839b042610bc20c933500220a4423785850d0a)) (q (ReplayFast.packedGroup 6 0x406a074c0790915034e05d807f03f6100c11a8135051209dc39394c281770aa403cc00500fe468c8cb81fb080607540f0807901760f540d38bbf178e4bec3d887a301a609d4032800501ca416411e8f3a81a7100c5de83d5061a21b48b29123178902ee378835b009501e68d180a9000a0f5406993c10d821a1c34b82f705de03a4378804b067a0c3403c80bb025e297c5ec8be317c2063c5d8412f825e2ffc6028bdd19f62eda097c00525ae1ec43d1812f26ba2972097c1f322ca2ed2074cbbf177a2f240f98bae81a702a400283d5025e468c00b804a80ff00140fd83d5232e01fc37480d324f603a4054812f00960e8c0db83a0825f00145df8bc714b24bec3dc8739024e2f02074c0d324f607ec35f807f080603a498282a881d300140fd8403232e03a40f28199151a1c6415b40e9846a04fc089901a81a7531403fc00503f6100c8cb823f025e068435b869701a601fc17780e923460ade3788bbf178e2ef45e28cfb175d03a688a8259001a17cc24a407f8dc601fc07482f281a70c6c00280d30077069c01d41a183f6100ca61812f847e00142fc927b0d6a098c37881a10d5e2f1c52c8bc9177a04bc5d741a18682172c14084f903410ace43694a08563157c1d541fba60e12440fd42afa3824452153c1db054d0aa60028302854700146c141ab82261eb416b4081832e0ffc0f3407b8022020403d81aa853b0014a77428984ee32ea143c581052d09fe151828883630a8c0d840898546022213cc2a30d4d09de15184de80530a8c0144079854601e20e5c2a3039509a615184b884cf0a8c15b40f7854603da02cc2a300b1098e1518572809b0a8c026425f85461ca2071c2a301c5031615180c484bb0a8c2ce42498546092212ac2a30b0509361518352847f0a8c27e421d8546124a10cc2a308e9082e151847283ff0a8c23541ef85461fb20afc2a302bd07b6151821c82230a8c088410f8546043a0c5c3091e3903b60c580ec83c70a8c9a3847283bb4dc42554177a34609640068176836f148c9df4075866a019202ac3a500aa01d20d5c2a3046a1c1a0d4c51f0f4d06561058294832709e49d6419189921a04174416d850a095412e4163800a3b8a0acc0b116a505261c39322827f08d411b83a0815700147014073a7ce1f2439687bf226216f40288d671aaa1b4c9a9842b00e501be0029024801302ac037800882770a2c01b41239dc60afc76941198c062f32074c21901d103c6151825e81df078c96f40eb8802466a06ec5a50291030e2669114814f0a8c265408f852a036203ac087296d01960028eec809f0cbc13a4049808635f4151816d0245009602180250546025c04a80e3003a5462012c01900224a9c1fa82a30386073c2ce93b3023a147423680250dba0122012c2a308da1474953811d00220fd40e181cf0b3a00649d980250db60122012c2a308da010c28e92a7023a00441fa81c3039e167428884c509224ecc3648c4b0032040c1488025078a013c14e8064804b1b241ba801314ae0094032cc090d62303a024c04905224a9c08e93b324020eaa024c1ef27421f5c06e402fa3f20db2012c19520a9006600882a30086468c58a858b004a188c04c8d3b0386073c032801905160124078807505be009c9a0802f0a3a06da03ac0250232188a024c1cf03b6070c9e280990546010c02480f301de09dc447819080930b7c0b1802700264d0401780eb036d00660128b150b1634ec31181cf03b6070c9e280990b1a468c00882a30086012408c823f05be009c087928b08ba006409f84bd190e52ca024cb150b16009469d8065234611b414a4025a34606a40ed8049004a0a2c8de4025a34606a40ed8049011e4dd40d58b150b4602a4081829506ea00140129029014e04ec06180510b7a4f9c9d680310f7e1f24898872d04d2099c03a8129017e08a40ac929f0e91023e14291bc809306a408c80430092468c1429375035207740ed86c9039e070c15182ed011e043c3979029032630541ae827e811f0a8c126804902e6004402181a9012a11748d1828505da0dd4131937503ba076c36481ab02061cbc814861f0a22023c1fc80e1157a0fcc0f6408f8e5e023c1f58c27155e331c0ff8cca811f038463c8b171516023c62d40498352098c8d1829500220a8c0e181cf0b3a0122131c1a9016a0a8c0d481c3039e087400883f4849b06a40e781db038606ac8d180110546010c154828b050e08748de8681213e02d4131823f049a2c9c58442a9835202d40e6c0110546010c22e846e835306ac58a858d0b12468c9ba82a3008619b46be92a726e646ac04a816d0352057c24791b122f6308c0e6810d252647a436c84070782364c3979050839b1a042078117217e0ac40e641aba3464dd41518043055219b46be92a726e646ac04a81a902be123c58a858d0a0205142d185892362134c8bd8c230356043494991e90db2101c1e08d930e5e132428787f70f8a113c81a41ab8a021a042078117056207348558e17006206aa154c0b5039e076c0e181dd0a02004415180431896117411f846e81b71efc3e487c122621cb406d42a783ba1b22151c41f08321cbc6c0429d895a423a0b2cf951f060b0472b4089846a0044041807d02ca0224345419387be0a74151403d846a00440f381eb234e025c0c9803d08210a8e62d83d918990a761f383f3188d) (q (ReplayFast.packedGroup 6 0x2f7c5358611036a233c054853f055904be00a8c0e825b02fc92186910e661b34937412b88120054203404fa036013c79d412182f2156c9ee411b842a0ad2016c02d0ec1045601885ab1a0d034613580d08227116430f41078d1e0c3c1f183b680830104023818081ef161c9f340e984f2165a071c1351c35036e03e80830c5500b632286890dee00b49ff40d7826e145496840d3839603da066c111077e0872065c1c1067d03261078478810308dc040402f8faa11942e4802e818b001438483eb252d02ee28f809c816f140c9fa40a196a62d2c5228b510462555a04ec239026a44b203fc4c7041618ea03dc15f0476095203cc00520b60aec7e24073a2564fd2033c22122290176151807280b30a8c63d40558546080201dc2a30e9900b6151881a803f20d42528579003d00a69f8802d00cd00562b080550052016404e82b300aa00a48cb872f002a443401d4059802a01540149197034e1b24201872f00b221b414d405980aa133a00ac0550052005402c919700f201fc364805d0e5e406c584807b161209840ea81c90b1207fc6e2407f805201e400a805900fe1aec35a92db25ba002c0ca8283052901fe02a85b104c207aa03cc055005201e403f809d98c6100c98181ea80ff015403c85b1002a4dd496d93db001e528443687d506de085c32e85eb00fd01e602a80150d9247a4201807904c2163402282b30faa0dbc1b581390136133c03fc559097901e69ed81f506dd015601480550d920a9c201807902b6099203cc0550d92100c15393c123d200a40ee80c280ab00a402a869918c6100c25d93030bda028411a821280ab1824303802924e6005402c8011023a04846d58491090a0a3c323928b0d0221b4109817d0d7607140e886b5018900a603f80290ac2005402c801100aa4f0404e807905dd027602c80150ac201fc02a86c9005247040d481db092901fe01482350ac200440cb8c6308060a8403f81e721ea166a02ac055013a015401482350ac2004437486dd0dca10fc05b81db038a045408d82ed043612142d040b78ac200a400a8059034e01ec15980b680f708d40f293db041e01ec8f040b7800a4dd4025910d020d0276014801500b20044357807985e209bc10a80c9010e145a02ac029046a15842f694f72636067493a40298ac2005402c80290dba4f0430a843f00fe015463b940d04da06bc6d5828e80ab0054014945100a900a603c802880ff1a646b240798ac2005402c90f104da47a420584030d5d00a62b080150052015402ec70b025501568cb8b09002a001480d402980aa100c2b080590d5e09c41be805900aa100c357826f00221824014862d04bd015600a85610d92102c27a8212802b0174201805510da0054a50405580aa005400281a7002e0a6a02ec017260d015600b9307080615848f48059050a0a2c02e80150022465c02a93db0b3e0e94159837280ab005c98384030ac247a402c805d002a00448cb804500aa02d405b81d680ab0a14267886d06e60152033c0510b7a036a02ec017000a1c2c02e80150566019c07e80150075019e02c8667050a001481a90590da616f47cb405d8d32439200ac01700ba00549df811d002a005c98384030ac201741538011232e12548e09115074a011c58a87730b1a131c9dd8abb07ae035c92b4015802e15840b991970a3a0e9498381c503a2100c02e82a700221254033800b002a097426083d7224604b2033c017260e1584153846d080612548e08173232e14741d28349038a07449e0805900ce03f43b982ef0e5e059425382730b7a33443b887c7107a09ea033c287196a043c04f80cc80bb13ec106405980ba0164a01919700f201fc05d840303b607440e286bb0d6a098c134806701a6043c06c84ef01c60274393950506d206c204ec3b905e2099c10440678176100c03f805900ba1aec13481db00f2500c8cb8215013a0ee40d5811500cd027604e872680cf085405d840300fe016402e86bb04d2098c35a81c503a201e400891970356046c16f82671bce101403340bb80fe01e402e8059280603a405d8491042a500c00891970456441c16185ed013a3c8c35c872705ca032c963859b01e604241ab82d681d3070c0cb8166817701e402c80d301b2009403c805901a60364a01919701760b0a069c15f006d02ee0718c8103a6102c27a82d680ff01fc03c80592806465c20181db03a2071405d810f01a604d407483b928a20b5a074c03701b21ba4002813d260a0b6428e82d7202e3e2c70094112015034e002901b0dba1ba4089806701c619fa05dc059038a07440ed86e50dba1ba403c9403232e085414680bb07720dc427a80668177086c133407f8ac210fa03cc01700bb4c1c02c81df08060a9ca01813080b307ec201919700f21b6c38586bb00fe016405d82b100ba061205dc1fb00f2100c35e81f480b307ec05d81c903aa465c20180790db61c2c35d86bd00fe00148e09371278a156487a85930b3207d4378805906ea017616b929b00cd016604c81d507aa0174172828101a601640078361028212f4128405d81c206b402e8501038d034e1728248817707ec03c86bb0806122c03fd1a304b2096c006858b0556099203cc56100f249ec0bb407980f201fc00281fb0806465c05d80d30ac24f6c074812f0dd24c1400b8370825f1c9c00a86b504c60d1ca82842305ae) (ReplayFast.packedGroup 6 0xe3410c81a5028500b61c9823a8053001482c8027234601541c68029000a1d94a2082610b1a0064022802d034e02e46be808b064e019481a8e0f1f8a3e5c13a803927e211040288243227d00b601380050eca51041ba937501fa00647cb82410b7a019481a8e0f23fa4fc467c802d0f7d01563528005004e1d94a20937501fa006420781a720b23e5c81a8241089e1efc1ba85bd19f21b4c016c44100ca416c7078d7f000e186c0164029800a009c3b2944104c2162c9ba80fd00320114a2b8e0f00ca416481a80291f2d009e002901b01d609842c68045286a00640138d7d010a123c0fe85c2804f02d4123804500324dd48d18261000a078414a943503aa09740d3858b01521394013805f1236515c1ff92190db604047649415090e416c82a86030c5e335c2809059206a546c3df87c500aa20144f5854c80bf091c02291a3013a0a54a1a812b020e09b428d831d00be035c1e94107a9f22c22080c1f506d50276130858d0b12468c9ba8045286a006400a80b90c46005404a9373052a123c9e091e927c60a0c04e834b06ca043c901823a813b1c3404e889481e70014805402d8bf600b2077d26d01de0bac42f40e3889a44ba005c2850015036e1e1804b009e03cc06640d782ea1022068c1bf271503160aa8b468177491c6509214815f012c171804e813b00546be942081371a5c66a40858136526a041c14f0851020611882f480b349b493b840680ab1c543e580551abe178c7044055a06e45347de4037802e51b4042917300b2076499a86d90db610d40088037023a103406d805507a6015c9de4055990e038c079837122ce17a404380830afd00de04284351b5645cc3878059044a504c01b808103be0ab40ec800500a90216a368239044a00dc11b80818c9212343174059802a1c348b98239044a00dc042810880ab094c26493bb009e038201bc48d09a253b4a6a40038e82000a011c0af181a301401180c914d1008e5a98023003e2f2401b8055070e0dec5788bd5023a02ea02ac0af181a2f241fc8023003e3014534823100aa2bc4284817b0a822ffc080880317aa14c45fb4055806e02bc6068bc907f22d4c011801f14d23014118811d00aa2ffc2a083e90a02157404e808117aa4bc45ee40558046007c5a98a69180a08c40cc855301ae200c5fb4037815e30345e48023003e2d4c6028be3006e0e141198af124f22fdc0688bfe806f008c00f8be3071230142848145015e30345348bc9075632cc1c0851117ed008e0578c0d180a29a409080c916a6157402a81870a3a00dc11b92bf04b2016401184d080b3157424a82ad055d00de5348c05015e30340648b5300aa07dc5f68bc9024e1574090800517c614bc92580c50f72150405487e517fe0c6424a803708e2044c24d4055815e29a46028c0d01922d4c0938005046205045f68bc900aa2f8c297853d2496031411787b90a8202a439c8bff0632453c0a58af080ab29a460280af181a03245a9814117da2f2428e855d000a08c4008815700da167c06c8af107222f5420a812900b2015405487ab055a041c5ee4157846e30140578c0d0df629a41188011229e463439b881126862ffc0cc8da5257e21ac7ea414194d203045f640c98a8e0322093cc0d07f22f22090c01729f102be00880af01d314740908017040902be0ab8af1002a30145e4812704721c340578bdd22e629a40ac8b5317920fdc386838f002e2f542128bff29824e5a057c40101d202ba093cbe302ae2bc400a8b5307da30140a087ff0f721ce400a8c0514d205640938bec82af51840a2801514d205645a98c05003e14245e481f107ee05840ab838082c330140a2801516a6007c0f88509044629a411883ab01d22f740c481b922fa534a0abc51d0a22007ca3092e717ed05061ba838506ee007c2eb8bd4827f183c3828ca2821705ac11d40eb88da03ac00290512882406c2349035207a16ec0858e87006a116a085c0190f2903ae00290588083010496d400b82da002c2ca40e98ab6005c075407d8a3e060c0bf807d01d1029e0b58161014d02262ae810b027e147c11a811d03ca083c0448420821704742ae851f021504fe08e94ba827b1c340b74023816a04f40ed81cf03860974011413d816a04f40e181cf03da076c011c02307e904f600c8291016a073c0e1811d049a00940e641398992007a03ac075205104de07d90348027009c137801281a7034c193413180f23cea092c0312a0d04262ad827c819b04241b380cc803f301c00f8c0a819306f45e581f70d9e203200fc01f181e03241d88b54803f007c60580c916aa049429f815724da11c45f78a6b000a02c4923812fa46a4b22092cc0b01922d5453581250ff1007e0648b5517be0f940978be5003e29aa097cbdf14d62fbc60580c916aa02c4386855b025e055c34b800520c217e4360412f81922d541f28c0b0ff229aa00fcc0b0612062c97d85010f721edc3f28c0b0612007c5f740db81b64692092c3f701c1032660580c917ca005460783f30c0614a45f740c9981604bc3018a6b046203240928e51032e04c2092c231024904c65ef819907ce4c9c60040c994d608c4064812581520b3c5f740c995e604c45dc8a6b0e0a08dc49881370a7e15041568c010192066408781e5257e0494081822724320dd41d3934f02822baa09bd47301c104c630180052476)))) (q (q (ReplayFast.packedGroup 6 0x11a4047824b2356011c06b807d09c6008c01780608097016c8b085d5009d00f6260855b009600f402b404b80260174260855b003e4f042ee804b0c7601fc386812b01464e6c07340578026017400b855b27821774260804b23d2005402b8b2122c21e3c09e83a480af005c9e0801509e6118c02b812b0a8a10bc034813c80af4e6ca2a820f01160bc402384da809703d400a8dc910da16bc07f863f00b61004177810b00c6034a009c5510026007c3644013803e012c25a84b7084a1c340958059000a00e4009805700ed0166212870d0256068c34b855100b247a402584b5002a001401c801300da130403b82070476321c0af80d927aa11fc042406d884a1c3409581a30d2e154402c91e92782012c25a84b7002a00e400984c100ee321c0368073015e030a039c5e9023e027c13f406da80646ac04383dd0bd1015e643812b002a03c422f9403072646aa025c6970aa24d2c29c812b04061c348b980170849004e01c85510026012c1e180170d91012e34b8551009614ec02c87210e1a1092025c0390026443400a92f70aa202d429286a51ae617dc05291c1206a3a1c0279055033a033c20093ef002e12bc260810d0f8a111482888050216152c87a808501620caa009c551016a1a5c0239403162a36ac59d858b27821b24386819d00b214e405284b7002500e6025903520b2169c0328039088201b432d80732052005c005830d20b63e5c12080752882121c707904300a225b40c984290f7e08a408287130122015a03ad05b05aa3a1a036c07500f20c3403683d50096093c81a905900ca00e404091a3004e510414283751c1e3e5c1a1941701ee337c9a940818bf2099203cc06d00ca09d4198901b002e099403283312036012ca208e0f002e416c0368fc5206a41642d384410eca3e5c2de920701ee1efc1888c3080db012c032806d04ea0cc4072901b0532012c81a90590b4e019401c8441002e510482d8e0f00f23e5c1208051240e541ca0b8d0508521efc30d861d02a244c438980f71ace02f414f877b05c101e602594411c1e005c82d903520b2169c0328039050a1d9418d82f900160964743836302360b9c006845303f232ec3e481110e5a01e404080071b664144233903c810305140a883ab0cf2414203cc07300ca069c0d9840f0d7a4152025c6f1045a012c00b905b1e760b4c743848f00f216bc2674075803e416a039c07504e901c6668817080d3027c087403f807e02e2017c67508d2173414b848323f200bc58a81a4805f119c340848501fa11a42e68297005e1b64243820323f2134c12b80d107a210cc002871109920f6c00a8109028a143c3fb87c5089e09ea017c069005e06ec8fc866302220a94243846701f2121406682c880c7027c031406d8776031c0ad844d04b64c04095403d803e13849ee402180422a0401e8b650ab631540648c5a8043022462d803d16ca3154040854318a6026c0398c4f003e01b40708a810182315c0028071013a008479795448103315c62a8705189e007c54080c1017611c424a80a9000a0202044c03d16ca2a0462b8c4f0182183c183403d8142315400a8c5b150200f45858229189e315c30780a70c52024c6288505011251f2053cc55002a316c540803d161608a46278c570c1e0a72050c0e118ae313c307801518b600f45858c55287602264088835093901b60bc93dc807b147c04480a1007a00dc03680a9000a121c62a8a8118ae0054697840924da18a2050c015011214fc0548c5506422a0462d8b7110221cdc00292c9189d01ce054801f18aa1114070807316ca0c6492c912316165094628409d95021254238813f0a02142423794ff177d01ce0588a8080e3069c22c8b6518aa2a040588c4f025e4f1a01ec11d007901ae08e80a680bb007c949400980e2002202bc03100b9010617e812c807f047404e40378526482a010c0730041008e8d2811d0695007e007801f0046005c32340238046181c00b855b0c1200140078121003e131c01b8297051e021c2e385cb04c6084a01bd497009e00aa007c037000a003a01bc0170a3e0102007c023024212342d8801f002e084c35d86b51b56133c0d284d10a0211b42338295032a44bc0078037097a082c3068fa903c631dc80d84910046005409080170bf22c24764941522e603a410f80b11e622e940b48ada806f008c25a806a8047001409081d9003e005c011851f0a22084c242848d0c8e16c46d5912f19b6032c26740238242007c01b8711002e015c24694bd09a236ac14780db0055007e93d801729f200142fc80b7002a008c00f84c90a02147c01f80df004a3a1c05080b1017e555c53040b7802e53e40028139002e001428f94f901be084c24880b70e420aa206fc04b005502de002848d090a1404011801f0446147c10983d50a22130416e80eb016e037c5fe40b7804617e405b8a610ace28aa05bc0230bf202dc118880f2aae211c5748149178103ae5f98a6317ea2fec2a08e7081d317e473d8e831bae1d5473e40d78e1a47ea05fc121158a001400b84c90c8e299a05ac67501dd00ee20b80bf0075004600880e880270044009407d802201f204ec01109c9022e008862a810b00442cb405f8882463a02ac005205100b6022801904c2163401391a3286a02e46be8623012a123c02a834b064e00b40694055817235f49b98399085e) (ReplayFast.packedGroup 5 0x416c0b1901f08da01bc2d280050156014c0a784292039000600b8065000a383c0108005004a416c0c68e8708a61f243a08103085200e40004021829e0014707801788da004e00f848b001b0014018801b006a004c00b905b007a0e4c09a91672806096490591a7001a008416a804100160d8c814840f069628ec02684d0807b004c01e8041806a00c401280050036051407d403d850a0c6a012c0052069004e009801f004a0152009c0350062006c0c0800509921a0409980d9052a2c540708589007a16148b38012807b00d4018801b03022c542c483dd234a036414a826f007a07bc8d8403d800a132434080e1003604cc11c80138026103a01ac031003600ce043914a80630014828402f892a001400d90510bf200bc1108264805f11fc2fc84c1019e099200ec14f02b9006e00e8501000a006c8ef813b0992001481a80051d0e001401a9059282e3e5a012c00500e9006e00e801b004a500c0324025800a383c0029035003a006c0028065008e4164002801f20b6063441e87c10e2e1efc00e82651d0e0b5481480e304ea0094a46812520360a147cb4025848a00c42208005003e416c0c686030bfa00941428f970b7a03dc55c805100be02b418a8712804b140400880050d021324062901a8037006c00ec01f0915006e00f801b0042040c2808011000a416c00e80b12852009200dc0210066040c280800502a6054400d94411c1d006e002801b01e6477c2649017282e3e2a012cae10c062b72010c0051d0d00765218603147d004600e80110ab6007c0098015004a0084017869927ba0384251897b007a142463a8a8501aa534462f403d95a22c440768b0e805f00942ad801f002a101c36440258e1a007c21280150ab6007428085d5003e1b24268941300cd00760088005003a3a1c00f80050026147400a855b0d9200b4024953909420f54070801108da1444059802505320bdc360870d00420b3478e8041050e304a012c00502610076008855b002a001473f8d7d297e1342008c01500260094002801f20b60b54054855b002214049e091e9092a3c74010870d042204f4360801d0f1e1a4c32640118022005400980a90ab6007c2ea91151d76128c24a84c7095e4e6a012c19b1509008e0928f968027008ca9c80150ab6131c00f802503d2004c0178b150b16147c3c78480805f007c01195390ab6131c012801300cd008e02e8015005e130407a80232a2e00b407892a701ae025404b807b049500be00280388047007c2ee855b0026130401e80231b9218ec2c68b15000a013a011c4c1003e47a49e0805d0026005401180050095008e25880f509820054279939b08c2)) (q (ReplayFast.packedGroup 4 0x1e00f800389160006007800100320014001905b005e000400c851f0025000e0008019098a004a000c005206a001482c801f0002001400384bf0b4e000c22b87c10e2e004c82d8603001a510423380090016005460c8f8e8013180c2d384570f92110400880051d0e09d41228e0f00ca00e4072815d150e00249024001802e007c0028007097e000482d80dd2036000c0088005050a00e408c4017800a3e5c00ac007002611b40028007097e541ca0b86ff0b7a169c22b87c90e821efc89880030036004c000801f08ce416c038864b00ca383c01c81371d0e19cc6b3814d028e0234426803b1571001e0328005001a098400a937520b600949d887bf226200a401681a723460a14a2085a300060044707803920b23e5c01180071572155c6b34015800a40d48d1800d050a5104130858b000a4dd482d80051c1e41647cb902900a2045484182bf05b234ec7e2400d800a000480d40038066007c0a2851f001a0604022876504b20e640018037000a00b408b83c880070054016819e8003007c1ba8001004e00141ba819108da001482d8017057e119c0008045004244e404c81a7002a0194000804506ea00fc002905b0676000c00e8e048007001482d85ab240e1f24001814f1c1d008600281231f7637e47de85ab00a6020a00bc467000a) (q (ReplayFast.packedGroup 1 0xb4479d40038002001c0028003001202bc0154009800603c40028001007200aa003c51f00261e54000800700d6047402480430cda4a9c04a815f0495) (ReplayFast.packedGroup 0 0x1f0006001482d80012052)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34138 : (runProg 6 (evenMask 217) (s34138,get4 s34138 0) p34138).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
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
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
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
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z736 := (m.upC 14 0 [10, 30] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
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
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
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
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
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
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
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
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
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
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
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
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3907 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3958 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4041 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4361 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4409 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [44, 59] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [44, 59] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4709 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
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
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5950 := (m.poolC false [57] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6397 := (m.poolC false [23, 57] [30] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [18, 24, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [20, 40, 43] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h20 h22 h58 h86 h88 h90 h100 h102 h104 h106 h116 h122
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u98 := (R u106 (R u102 (R u100 Z1749 100) 102) 106)
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u103 := (R u104 (R u102 (R u100 Z2057 100) 102) 104)
  have u112 := (R u104 (R u102 (R u100 Z2067 100) 102) 104)
  have u120 := (R u104 (R u102 (R u100 Z2068 100) 102) 104)
  have u72 := (R u104 (R u102 (R u100 Z2069 100) 102) 104)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s34138 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3742,(R Z7496 u88 88),(R u1 Z3 1)⟩,⟨(R u15 Z741 15),Z4701,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1530,(R Z5305 u20 20),Z1530,Z1530⟩,⟨(R u22 Z2766 22),(R Z6794 u88 88),(R u22 Z2766 22),(R u22 Z2766 22)⟩⟩,⟨⟨Z181,(R Z3990 u72 72),(R (R Z7629 u58 58) u122 122),Z181⟩,⟨Z967,(R (R Z4815 u72 72) u90 90),Z967,Z967⟩,⟨(R Z1923 u103 103),(R Z5595 u120 120),(R Z1923 u103 103),(R Z1923 u103 103)⟩,⟨(R (R Z3121 u116 116) u122 122),(R Z6955 u88 88),(R (R Z3121 u116 116) u122 122),(R (R Z3121 u116 116) u122 122)⟩⟩,⟨⟨Z455,Z4168,Z455,Z455⟩,⟨Z1192,(R Z4962 u112 112),Z1192,Z1192⟩,⟨Z2242,Z5980,Z2242,Z2242⟩,⟨(R u63 Z3270 63),(R Z7170 u116 116),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z615,(R (R Z4412 u90 90) u120 120),Z615,Z615⟩,⟨Z1404,(R Z5134 u112 112),Z1404,Z1404⟩,⟨(R u49 Z2515 49),(R (R (R Z6398 u58 58) u88 88) u122 122),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3543,(R (R Z7292 u58 58) u122 122),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3774,(R Z7514 u88 88),(R u65 Z30 65)⟩,⟨(R u15 Z759 15),(R Z4726 u120 120),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1606,Z5452,Z1606,Z1606⟩,⟨Z2877,(R Z6881 u116 116),Z2877,Z2877⟩⟩,⟨⟨(R u65 Z237 65),(R Z4030 u72 72),(R (R Z7684 u58 58) u122 122),(R u65 Z237 65)⟩,⟨Z1063,(R Z4847 u72 72),Z1063,Z1063⟩,⟨Z2083,(R Z5685 u103 103),Z2083,Z2083⟩,⟨(R u127 Z3166 127),(R Z6989 u116 116),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u106 Z503 106),(R (R Z4222 u20 20) u103 103),(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1280,Z5000,Z1280,Z1280⟩,⟨(R u106 Z2284 106),(R Z6062 u98 98),(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨Z3327,(R Z7199 u116 116),Z3327,Z3327⟩⟩,⟨⟨(R u79 Z659 79),(R Z4460 u120 120),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1441 u90 90),Z5185,(R Z1441 u90 90),(R Z1441 u90 90)⟩,⟨(R u113 Z2540 113),(R Z6552 u98 98),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3582,Z7345,Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3856,(R Z7544 u88 88),(R u65 Z64 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4749 u72 72),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5518 u90 90) u120 120),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2961 u122 122),Z6904,(R Z2961 u122 122),(R Z2961 u122 122)⟩⟩,⟨⟨(R u15 Z309 15),Z4064,(R (R Z7726 u58 58) u122 122),(R u15 Z309 15)⟩,⟨(R u22 Z1086 22),(R Z4896 u72 72),(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨(R u106 Z2166 106),Z5745,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R Z3224 u122 122),(R Z7034 u116 116),(R Z3224 u122 122),(R Z3224 u122 122)⟩⟩,⟨⟨(R u79 Z557 79),Z4322,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1309,(R Z5053 u112 112),Z1309,Z1309⟩,⟨Z2351,Z6184,Z2351,Z2351⟩,⟨Z3420,Z7221,Z3420,Z3420⟩⟩,⟨⟨Z697,Z4512,Z697,Z697⟩,⟨Z1481,(R (R (R Z5227 u20 20) u90 90) u103 103),Z1481,Z1481⟩,⟨(R u49 Z2609 49),(R (R Z6686 u58 58) u122 122),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3633,(R (R Z7408 u88 88) u116 116),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3880,Z7574,(R u65 Z126 65)⟩,⟨(R (R Z915 u86 86) u90 90),(R (R (R Z4776 u20 20) u72 72) u103 103),(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨(R u100 Z1799 100),(R (R (R Z5563 u90 90) u103 103) u120 120),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u127 Z3062 127),(R Z6932 u88 88),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u1 Z408 1),Z4116,(R Z7834 u116 116),(R u1 Z408 1)⟩,⟨Z1153,Z4920,Z1153,Z1153⟩,⟨Z2205,(R (R Z5863 u112 112) u120 120),Z2205,Z2205⟩,⟨(R u127 Z3252 127),(R Z7083 u88 88),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z594,Z4366,Z594,Z594⟩,⟨Z1375,(R Z5102 u90 90),Z1375,Z1375⟩,⟨(R u102 Z2394 102),(R (R Z6292 u58 58) u122 122),(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨Z3465,(R Z7255 u98 98),Z3465,Z3465⟩⟩,⟨⟨Z717,(R (R Z4636 u103 103) u112 112),Z717,Z717⟩,⟨Z1506,(R Z5263 u20 20),Z1506,Z1506⟩,⟨(R u49 Z2712 49),(R (R Z6730 u58 58) u122 122),(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3683,(R (R Z7443 u58 58) u122 122),Z3683,Z3683⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3756,(R Z7501 u88 88),(R u1 Z18 1)⟩,⟨(R u79 Z745 79),Z4706,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R (R Z1548 u86 86) u90 90),(R (R Z5309 u20 20) u112 112),(R (R Z1548 u86 86) u90 90),(R (R Z1548 u86 86) u90 90)⟩,⟨(R u102 Z2796 102),(R Z6798 u88 88),(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨(R Z188 u72 72),(R Z3998 u72 72),Z7638,(R Z188 u72 72)⟩,⟨Z1004,(R (R Z4824 u72 72) u90 90),Z1004,Z1004⟩,⟨(R u102 Z1958 102),(R (R Z5629 u103 103) u120 120),(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R u63 Z3125 63),Z6971,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z473,(R Z4178 u120 120),Z473,Z473⟩,⟨Z1202,(R Z4966 u90 90),Z1202,Z1202⟩,⟨Z2261,Z6016,Z2261,Z2261⟩,⟨(R u63 Z3274 63),(R Z7174 u88 88),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4416 u90 90),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1413,Z5142,Z1413,Z1413⟩,⟨(R u113 Z2525 113),(R (R Z6446 u58 58) u122 122),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3555,Z7305,Z3555,Z3555⟩⟩⟩,⟨⟨⟨Z35,Z3799,(R (R (R Z7521 u58 58) u88 88) u122 122),Z35⟩,⟨(R u15 Z763 15),(R Z4733 u72 72),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1629,(R Z5486 u103 103),Z1629,Z1629⟩,⟨(R Z2884 u40 40),Z6886,(R Z2884 u40 40),(R Z2884 u40 40)⟩⟩,⟨⟨Z247,(R (R Z4038 u72 72) u120 120),(R Z7691 u98 98),Z247⟩,⟨(R Z1072 u86 86),(R (R Z4855 u72 72) u112 112),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R Z2105 u42 42),(R Z5703 u112 112),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨Z3197,(R (R Z6998 u98 98) u116 116),Z3197,Z3197⟩⟩,⟨⟨(R u15 Z518 15),(R Z4236 u20 20),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R Z1286 u90 90),Z5011,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2303,Z6096,Z2303,Z2303⟩,⟨Z3355,(R Z7203 u88 88),Z3355,Z3355⟩⟩,⟨⟨Z676,Z4468,Z676,Z676⟩,⟨Z1445,(R Z5190 u120 120),Z1445,Z1445⟩,⟨(R u49 Z2545 49),(R Z6564 u98 98),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3594,(R (R Z7352 u58 58) u122 122),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),Z3861,(R (R (R Z7556 u58 58) u88 88) u122 122),(R Z87 u98 98)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4755 u72 72),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5528 u90 90) u112 112),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u63 Z3024 63),Z6908,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z340 79),Z4072,(R (R Z7732 u58 58) u122 122),(R u79 Z340 79)⟩,⟨(R u22 Z1090 22),(R (R Z4901 u72 72) u120 120),(R u22 Z1090 22),(R u22 Z1090 22)⟩,⟨(R u106 (R Z2184 u98 98) 106),(R Z5750 u120 120),(R u106 (R Z2184 u98 98) 106),(R u106 (R Z2184 u98 98) 106)⟩,⟨(R Z3228 u122 122),(R Z7050 u116 116),(R Z3228 u122 122),(R Z3228 u122 122)⟩⟩,⟨⟨Z569,(R Z4340 u103 103),Z569,Z569⟩,⟨Z1341,(R (R Z5059 u20 20) u90 90),Z1341,Z1341⟩,⟨(R (R Z2370 u38 38) u42 42),Z6198,(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨Z3436,Z7233,Z3436,Z3436⟩⟩,⟨⟨Z705,Z4532,Z705,Z705⟩,⟨Z1492,(R (R (R Z5232 u20 20) u90 90) u120 120),Z1492,Z1492⟩,⟨(R u113 Z2634 113),(R Z6702 u116 116),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3641,Z7412,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3884,(R Z7591 u98 98),(R u65 Z130 65)⟩,⟨(R Z941 u20 20),(R (R (R Z4781 u20 20) u72 72) u120 120),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u104 (R u100 Z1851 100) 104),(R (R Z5574 u90 90) u120 120),(R u104 (R u100 Z1851 100) 104),(R u104 (R u100 Z1851 100) 104)⟩,⟨Z3079,Z6937,Z3079,Z3079⟩⟩,⟨⟨(R u1 Z423 1),Z4130,(R (R (R Z7852 u58 58) u116 116) u122 122),(R u1 Z423 1)⟩,⟨Z1171,(R (R Z4929 u20 20) u103 103),Z1171,Z1171⟩,⟨Z2218,Z5868,Z2218,Z2218⟩,⟨(R u127 Z3257 127),(R Z7091 u88 88),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z602,(R Z4376 u90 90),Z602,Z602⟩,⟨Z1387,(R Z5109 u90 90),Z1387,Z1387⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6314,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3493,Z7260,Z3493,Z3493⟩⟩,⟨⟨Z721,(R Z4646 u103 103),Z721,Z721⟩,⟨Z1510,(R (R Z5287 u20 20) u103 103),Z1510,Z1510⟩,⟨(R u113 Z2731 113),Z6746,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3697,(R (R Z7460 u58 58) u122 122),Z3697,Z3697⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3761,(R Z7506 u88 88),(R u65 Z22 65)⟩,⟨(R u79 Z749 79),(R (R Z4711 u112 112) u120 120),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5420 u90 90),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u63 Z2815 63),(R (R Z6817 u58 58) u122 122),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u1 Z212 1),(R Z4005 u72 72),(R Z7647 u98 98),(R u1 Z212 1)⟩,⟨(R (R Z1019 u88 88) u116 116),(R (R Z4830 u72 72) u103 103),(R (R Z1019 u88 88) u116 116),(R (R Z1019 u88 88) u116 116)⟩,⟨(R u104 (R u102 Z1966 102) 104),(R Z5648 u112 112),(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨(R u63 Z3140 63),(R Z6979 u116 116),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R Z484 u42 42),Z4188,(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1239,(R (R Z4975 u90 90) u112 112),Z1239,Z1239⟩,⟨(R u106 (R u100 Z2270 100) 106),(R (R Z6028 u58 58) u122 122),(R u106 (R u100 Z2270 100) 106),(R u106 (R u100 Z2270 100) 106)⟩,⟨(R (R Z3316 u112 112) u120 120),Z7186,(R (R Z3316 u112 112) u120 120),(R (R Z3316 u112 112) u120 120)⟩⟩,⟨⟨Z643,Z4426,Z643,Z643⟩,⟨Z1427,Z5147,Z1427,Z1427⟩,⟨(R u113 Z2529 113),(R Z6482 u116 116),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3564,(R Z7316 u88 88),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3826,(R (R (R Z7528 u88 88) u98 98) u116 116),(R u1 Z39 1)⟩,⟨(R u15 Z767 15),(R Z4738 u72 72),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1645,Z5502,Z1645,Z1645⟩,⟨(R u49 Z2929 49),(R Z6891 u98 98),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u22 Z261 22),(R Z4043 u72 72),(R (R (R Z7696 u58 58) u98 98) u122 122),(R u22 Z261 22)⟩,⟨(R u22 Z1078 22),(R (R (R Z4879 u72 72) u103 103) u112 112),(R u22 Z1078 22),(R u22 Z1078 22)⟩,⟨(R u106 Z2112 106),(R Z5727 u103 103),(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨Z3201,(R (R Z7008 u58 58) u122 122),Z3201,Z3201⟩⟩,⟨⟨(R u79 Z539 79),(R Z4246 u20 20),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1291,(R Z5043 u112 112),Z1291,Z1291⟩,⟨Z2319,(R Z6116 u88 88),Z2319,Z2319⟩,⟨Z3380,(R Z7209 u88 88),Z3380,Z3380⟩⟩,⟨⟨Z688,Z4492,Z688,Z688⟩,⟨Z1466,(R Z5211 u20 20),Z1466,Z1466⟩,⟨(R u113 Z2574 113),Z6594,(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3614,(R Z7395 u116 116),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3868,(R (R (R Z7560 u58 58) u88 88) u122 122),(R u1 Z91 1)⟩,⟨(R u22 Z881 22),(R (R Z4764 u72 72) u112 112),(R u22 Z881 22),(R u22 Z881 22)⟩,⟨(R (R (R Z1734 u36 36) u38 38) u42 42),(R Z5536 u90 90),(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R (R Z1734 u36 36) u38 38) u42 42)⟩,⟨Z3042,Z6915,Z3042,Z3042⟩⟩,⟨⟨Z359,(R Z4092 u103 103),(R (R (R Z7762 u58 58) u98 98) u122 122),Z359⟩,⟨(R u22 Z1094 22),(R Z4907 u90 90),(R u22 Z1094 22),(R u22 Z1094 22)⟩,⟨(R (R u106 (R Z2188 u98 98) 106) u122 122),(R Z5830 u103 103),(R (R u106 (R Z2188 u98 98) 106) u122 122),(R (R u106 (R Z2188 u98 98) 106) u122 122)⟩,⟨(R u63 Z3238 63),Z7066,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z580,(R Z4354 u112 112),Z580,Z580⟩,⟨Z1357,(R (R Z5069 u20 20) u112 112),Z1357,Z1357⟩,⟨(R u106 Z2380 106),Z6214,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨Z3452,Z7239,Z3452,Z3452⟩⟩,⟨⟨Z709,(R Z4542 u120 120),Z709,Z709⟩,⟨Z1497,(R Z5241 u20 20),Z1497,Z1497⟩,⟨Z2658,Z6713,Z2658,Z2658⟩,⟨Z3649,Z7429,Z3649,Z3649⟩⟩⟩,⟨⟨⟨Z152,Z3930,(R (R Z7604 u58 58) u122 122),Z152⟩,⟨Z950,(R Z4800 u72 72),Z950,Z950⟩,⟨Z1871,(R Z5579 u90 90),Z1871,Z1871⟩,⟨(R Z3093 u58 58),Z6944,(R Z3093 u58 58),(R Z3093 u58 58)⟩⟩,⟨⟨(R u65 Z437 65),Z4138,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1179 u88 88),(R (R Z4934 u20 20) u120 120),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2229,(R Z5872 u120 120),Z2229,Z2229⟩,⟨(R u127 Z3261 127),Z7107,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z606,(R Z4400 u90 90),Z606,Z606⟩,⟨Z1392,(R Z5113 u90 90),Z1392,Z1392⟩,⟨Z2466,(R Z6359 u88 88),Z2466,Z2466⟩,⟨Z3505,Z7278,Z3505,Z3505⟩⟩,⟨⟨(R u15 Z727 15),(R Z4682 u120 120),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u22 Z1514 22),(R (R Z5291 u20 20) u103 103),(R u22 Z1514 22),(R u22 Z1514 22)⟩,⟨(R u113 Z2739 113),(R Z6754 u98 98),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3719,(R Z7480 u116 116),Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3765,(R Z7510 u88 88),(R u65 Z26 65)⟩,⟨(R u79 Z754 79),(R Z4718 u112 112),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5432,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R (R Z2855 u103 103) u120 120),Z6837,(R (R Z2855 u103 103) u120 120),(R (R Z2855 u103 103) u120 120)⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4018 u72 72) u103 103),Z7673,(R u65 Z226 65)⟩,⟨Z1023,(R Z4836 u72 72),Z1023,Z1023⟩,⟨(R Z1998 u40 40),Z5657,(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u127 Z3154 127),Z6983,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u106 Z492 106),(R Z4206 u20 20),(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1260,Z4980,Z1260,Z1260⟩,⟨(R u100 Z2277 100),Z6044,(R u100 Z2277 100),(R u100 Z2277 100)⟩,⟨Z3321,Z7191,Z3321,Z3321⟩⟩,⟨⟨(R u79 Z648 79),Z4452,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1437,Z5181,Z1437,Z1437⟩,⟨(R u113 Z2534 113),(R (R Z6532 u58 58) u122 122),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3575,Z7327,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3831,(R Z7534 u88 88),(R u1 Z44 1)⟩,⟨(R u79 Z790 79),(R Z4745 u72 72),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨Z1655,(R Z5507 u120 120),Z1655,Z1655⟩,⟨(R u113 Z2953 113),(R (R Z6900 u58 58) u122 122),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R (R Z294 u72 72) u86 86),Z4050,Z7706,(R (R Z294 u72 72) u86 86)⟩,⟨(R u22 Z1082 22),(R (R Z4891 u72 72) u120 120),(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨(R u106 Z2119 106),(R Z5740 u120 120),(R u106 Z2119 106),(R u106 Z2119 106)⟩,⟨Z3217,Z7027,Z3217,Z3217⟩⟩,⟨⟨(R u79 Z550 79),(R Z4314 u90 90),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1299,Z5049,Z1299,Z1299⟩,⟨Z2344,(R (R Z6168 u58 58) u122 122),Z2344,Z2344⟩,⟨Z3397,(R Z7213 u88 88),Z3397,Z3397⟩⟩,⟨⟨Z692,(R Z4504 u120 120),Z692,Z692⟩,⟨Z1471,(R Z5220 u20 20),Z1471,Z1471⟩,⟨(R u49 Z2596 49),(R (R Z6628 u58 58) u122 122),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3618,(R Z7400 u88 88),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3876,(R (R (R (R Z7565 u58 58) u88 88) u116 116) u122 122),(R u65 Z115 65)⟩,⟨(R (R Z911 u86 86) u90 90),(R (R (R Z4770 u20 20) u72 72) u90 90),(R (R Z911 u86 86) u90 90),(R (R Z911 u86 86) u90 90)⟩,⟨Z1765,(R Z5540 u90 90),Z1765,Z1765⟩,⟨(R u127 Z3051 127),Z6920,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R Z377 u40 40),(R Z4108 u112 112),Z7782,(R Z377 u40 40)⟩,⟨Z1129,Z4916,Z1129,Z1129⟩,⟨Z2193,(R Z5837 u103 103),Z2193,Z2193⟩,⟨(R u127 Z3248 127),(R Z7072 u98 98),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z588,Z4361,Z588,Z588⟩,⟨Z1366,Z5096,Z1366,Z1366⟩,⟨Z2384,(R (R Z6230 u58 58) u122 122),Z2384,Z2384⟩,⟨Z3460,(R (R Z7247 u58 58) u122 122),Z3460,Z3460⟩⟩,⟨⟨Z713,Z4550,Z713,Z713⟩,⟨(R u22 Z1502 22),(R Z5247 u20 20),(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨(R (R Z2673 u20 20) u36 36),Z6719,(R (R Z2673 u20 20) u36 36),(R (R Z2673 u20 20) u36 36)⟩,⟨Z3666,(R Z7434 u98 98),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R (R Z167 u20 20) u36 36),(R Z3978 u72 72),Z7623,(R (R Z167 u20 20) u36 36)⟩,⟨Z961,(R (R Z4810 u72 72) u120 120),Z961,Z961⟩,⟨(R Z1894 u38 38),(R (R Z5583 u90 90) u112 112),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z3116,(R Z6948 u88 88),Z3116,Z3116⟩⟩,⟨⟨(R u65 Z447 65),Z4146,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u22 Z1185 22),Z4953,(R u22 Z1185 22),(R u22 Z1185 22)⟩,⟨Z2237,Z5962,Z2237,Z2237⟩,⟨(R u63 Z3266 63),(R Z7135 u98 98),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z611,(R (R Z4408 u90 90) u112 112),Z611,Z611⟩,⟨Z1397,(R Z5124 u120 120),Z1397,Z1397⟩,⟨(R Z2478 u40 40),(R (R Z6390 u88 88) u116 116),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3538,(R (R Z7286 u58 58) u122 122),Z3538,Z3538⟩⟩,⟨⟨(R u15 Z734 15),Z4692,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u22 Z1518 22),(R Z5301 u20 20),(R u22 Z1518 22),(R u22 Z1518 22)⟩,⟨Z2753,(R Z6779 u88 88),Z2753,Z2753⟩,⟨Z3732,(R Z7486 u116 116),Z3732,Z3732⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3745,(R Z7497 u88 88),(R u1 Z5 1)⟩,⟨(R u79 Z742 79),Z4702,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1536,(R Z5306 u20 20),Z1536,Z1536⟩,⟨(R u22 Z2768 22),(R Z6795 u88 88),(R u22 Z2768 22),(R u22 Z2768 22)⟩⟩,⟨⟨(R u100 Z182 100),(R Z3992 u72 72),(R (R (R Z7631 u58 58) u116 116) u122 122),(R u100 Z182 100)⟩,⟨Z969,(R (R Z4820 u72 72) u90 90),Z969,Z969⟩,⟨(R u104 (R u102 Z1952 102) 104),Z5602,(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨(R Z3122 u116 116),(R (R Z6956 u88 88) u116 116),(R Z3122 u116 116),(R Z3122 u116 116)⟩⟩,⟨⟨Z459,Z4172,Z459,Z459⟩,⟨(R u22 Z1196 22),(R Z4963 u120 120),(R u22 Z1196 22),(R u22 Z1196 22)⟩,⟨Z2248,Z5984,Z2248,Z2248⟩,⟨(R u63 Z3271 63),(R (R (R Z7171 u58 58) u116 116) u122 122),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z616,(R Z4413 u90 90),Z616,Z616⟩,⟨Z1406,Z5136,Z1406,Z1406⟩,⟨(R u49 Z2518 49),(R (R (R Z6399 u58 58) u88 88) u122 122),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3545,(R Z7293 u88 88),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3793,(R Z7518 u88 88),(R u65 Z31 65)⟩,⟨(R u15 Z760 15),(R Z4728 u120 120),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1617,(R Z5461 u120 120),Z1617,Z1617⟩,⟨(R Z2880 u40 40),(R (R Z6883 u58 58) u122 122),(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R u65 Z238 65),(R Z4032 u72 72),(R Z7685 u116 116),(R u65 Z238 65)⟩,⟨Z1064,(R (R Z4851 u72 72) u103 103),Z1064,Z1064⟩,⟨Z2095,Z5696,Z2095,Z2095⟩,⟨Z3175,Z6990,Z3175,Z3175⟩⟩,⟨⟨(R Z506 u90 90),(R (R Z4224 u20 20) u103 103),(R Z506 u90 90),(R Z506 u90 90)⟩,⟨(R Z1282 u90 90),(R Z5008 u112 112),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u100 Z2288 100),(R Z6064 u98 98),(R u100 Z2288 100),(R u100 Z2288 100)⟩,⟨Z3328,Z7200,Z3328,Z3328⟩⟩,⟨⟨(R u79 Z660 79),Z4462,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1442 u90 90),(R (R Z5187 u112 112) u120 120),(R Z1442 u90 90),(R Z1442 u90 90)⟩,⟨Z2541,(R Z6556 u98 98),Z2541,Z2541⟩,⟨Z3589,Z7349,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3858,(R (R (R Z7545 u58 58) u88 88) u122 122),(R u65 Z66 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4750 u72 72),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5519 u90 90),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z3018,Z6905,Z3018,Z3018⟩⟩,⟨⟨(R u15 Z315 15),(R Z4066 u90 90),(R (R Z7729 u58 58) u122 122),(R u15 Z315 15)⟩,⟨(R u22 Z1087 22),(R (R (R Z4898 u72 72) u112 112) u120 120),(R u22 Z1087 22),(R u22 Z1087 22)⟩,⟨(R u106 Z2169 106),(R (R Z5747 u112 112) u120 120),(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R Z3225 u122 122),(R (R (R Z7035 u58 58) u116 116) u122 122),(R Z3225 u122 122),(R Z3225 u122 122)⟩⟩,⟨⟨Z562,Z4326,Z562,Z562⟩,⟨(R Z1310 u58 58),(R Z5054 u120 120),(R Z1310 u58 58),(R Z1310 u58 58)⟩,⟨Z2352,Z6186,Z2352,Z2352⟩,⟨Z3432,(R (R Z7226 u58 58) u122 122),Z3432,Z3432⟩⟩,⟨⟨Z702,(R Z4522 u103 103),Z702,Z702⟩,⟨Z1482,(R (R Z5229 u20 20) u90 90),Z1482,Z1482⟩,⟨(R u49 Z2610 49),(R (R Z6688 u58 58) u122 122),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3635,(R Z7409 u88 88),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3881,(R (R Z7577 u58 58) u122 122),(R u65 Z127 65)⟩,⟨Z917,(R (R Z4778 u20 20) u72 72),Z917,Z917⟩,⟨(R u100 Z1800 100),(R (R Z5564 u90 90) u103 103),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u127 Z3063 127),Z6934,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u1 Z411 1),Z4118,(R (R Z7836 u58 58) u122 122),(R u1 Z411 1)⟩,⟨Z1154,(R (R Z4923 u20 20) u90 90),Z1154,Z1154⟩,⟨Z2209,(R Z5864 u112 112),Z2209,Z2209⟩,⟨(R u127 Z3253 127),(R Z7084 u88 88),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z595,Z4368,Z595,Z595⟩,⟨Z1376,(R Z5103 u90 90),Z1376,Z1376⟩,⟨Z2401,(R Z6294 u88 88),Z2401,Z2401⟩,⟨Z3467,(R (R (R Z7256 u58 58) u98 98) u122 122),Z3467,Z3467⟩⟩,⟨⟨Z718,(R (R Z4638 u103 103) u120 120),Z718,Z718⟩,⟨Z1507,(R (R Z5265 u20 20) u120 120),Z1507,Z1507⟩,⟨(R u49 Z2717 49),(R Z6734 u88 88),(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3684,(R Z7448 u98 98),Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3758,(R (R Z7502 u88 88) u98 98),(R u65 Z19 65)⟩,⟨(R u79 Z746 79),Z4708,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z1549 u90 90),(R (R Z5310 u20 20) u120 120),(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R (R Z2801 u86 86) u120 120),(R Z6801 u88 88),(R (R Z2801 u86 86) u120 120),(R (R Z2801 u86 86) u120 120)⟩⟩,⟨⟨Z194,(R Z4000 u72 72),(R Z7640 u116 116),Z194⟩,⟨Z1010,(R (R Z4825 u72 72) u90 90),Z1010,Z1010⟩,⟨(R u102 Z1960 102),(R Z5640 u120 120),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u63 Z3126 63),(R Z6972 u98 98),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R Z481 u42 42),(R Z4180 u120 120),(R Z481 u42 42),(R Z481 u42 42)⟩,⟨(R Z1207 u20 20),(R Z4968 u90 90),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R (R Z2263 u36 36) u42 42),(R Z6018 u116 116),(R (R Z2263 u36 36) u42 42),(R (R Z2263 u36 36) u42 42)⟩,⟨(R u127 Z3291 127),Z7176,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4418 u90 90),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1416 u20 20),(R Z5144 u112 112),(R Z1416 u20 20),(R Z1416 u20 20)⟩,⟨(R u113 Z2526 113),(R (R Z6448 u58 58) u122 122),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3559,(R Z7308 u88 88),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3800,(R (R Z7522 u88 88) u98 98),(R u1 Z36 1)⟩,⟨(R u15 Z764 15),(R (R Z4734 u20 20) u72 72),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1630,(R Z5495 u112 112),Z1630,Z1630⟩,⟨Z2912,(R Z6887 u88 88),Z2912,Z2912⟩⟩,⟨⟨Z249,(R (R Z4040 u72 72) u120 120),(R Z7693 u98 98),Z249⟩,⟨(R Z1074 u86 86),(R (R Z4856 u72 72) u120 120),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R Z2107 u42 42),(R Z5704 u112 112),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R Z3198 u58 58),(R Z6999 u98 98),(R Z3198 u58 58),(R Z3198 u58 58)⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z4240 u20 20) u112 112),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1287,(R Z5030 u103 103),Z1287,Z1287⟩,⟨Z2304,(R (R Z6100 u58 58) u122 122),Z2304,Z2304⟩,⟨Z3357,(R Z7204 u88 88),Z3357,Z3357⟩⟩,⟨⟨Z679,Z4470,Z679,Z679⟩,⟨(R Z1446 u90 90),(R Z5191 u120 120),(R Z1446 u90 90),(R Z1446 u90 90)⟩,⟨(R u49 Z2547 49),(R (R (R Z6566 u58 58) u98 98) u122 122),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3595,(R Z7357 u98 98),Z3595,Z3595⟩⟩⟩,⟨⟨⟨Z88,Z3863,(R Z7557 u88 88),Z88⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4757 u72 72),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5530 u90 90),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u63 Z3025 63),Z6911,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z343 79),Z4074,(R Z7736 u98 98),(R u79 Z343 79)⟩,⟨(R u22 Z1091 22),(R (R Z4902 u72 72) u120 120),(R u22 Z1091 22),(R u22 Z1091 22)⟩,⟨(R (R u106 Z2185 106) u122 122),(R Z5751 u120 120),(R (R u106 Z2185 106) u122 122),(R (R u106 Z2185 106) u122 122)⟩,⟨(R Z3229 u122 122),Z7051,(R Z3229 u122 122),(R Z3229 u122 122)⟩⟩,⟨⟨Z574,Z4348,Z574,Z574⟩,⟨Z1343,(R (R Z5065 u20 20) u103 103),Z1343,Z1343⟩,⟨(R (R Z2373 u38 38) u42 42),Z6200,(R (R Z2373 u38 38) u42 42),(R (R Z2373 u38 38) u42 42)⟩,⟨Z3437,(R Z7235 u116 116),Z3437,Z3437⟩⟩,⟨⟨Z706,Z4536,Z706,Z706⟩,⟨Z1494,(R (R Z5233 u20 20) u90 90),Z1494,Z1494⟩,⟨(R u113 Z2635 113),(R (R (R Z6706 u58 58) u116 116) u122 122),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3642,Z7423,Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z139,Z3885,(R Z7592 u98 98),Z139⟩,⟨Z943,(R (R Z4782 u20 20) u72 72),Z943,Z943⟩,⟨(R u100 Z1853 100),(R Z5575 u90 90),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨Z3080,Z6940,Z3080,Z3080⟩⟩,⟨⟨(R u1 Z426 1),Z4132,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1174,(R Z4931 u20 20),Z1174,Z1174⟩,⟨Z2219,(R (R Z5869 u112 112) u120 120),Z2219,Z2219⟩,⟨(R u127 Z3258 127),(R (R Z7092 u88 88) u116 116),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z603,(R Z4378 u90 90),Z603,Z603⟩,⟨Z1388,(R Z5110 u90 90),Z1388,Z1388⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6338 u116 116),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3495,Z7263,Z3495,Z3495⟩⟩,⟨⟨Z722,(R Z4648 u103 103),Z722,Z722⟩,⟨(R u22 Z1511 22),(R (R (R Z5288 u20 20) u103 103) u112 112),(R u22 Z1511 22),(R u22 Z1511 22)⟩,⟨(R u113 Z2732 113),(R (R Z6747 u58 58) u122 122),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3701,(R (R Z7467 u58 58) u122 122),Z3701,Z3701⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3762,(R Z7507 u88 88),(R u65 Z23 65)⟩,⟨(R u79 Z750 79),(R (R Z4712 u112 112) u120 120),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5427 u90 90) u112 112),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u63 Z2826 63),Z6818,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u1 Z213 1),(R Z4006 u72 72),(R Z7650 u98 98),(R u1 Z213 1)⟩,⟨(R Z1020 u116 116),(R Z4832 u72 72),(R Z1020 u116 116),(R Z1020 u116 116)⟩,⟨(R u102 Z1970 102),(R Z5650 u120 120),(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u127 Z3151 127),Z6980,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R Z485 u42 42),(R Z4194 u20 20),(R Z485 u42 42),(R Z485 u42 42)⟩,⟨Z1242,(R (R Z4976 u90 90) u120 120),Z1242,Z1242⟩,⟨(R u106 Z2271 106),Z6032,(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨Z3317,(R Z7188 u88 88),Z3317,Z3317⟩⟩,⟨⟨(R u79 Z645 79),Z4428,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1428,(R (R Z5168 u103 103) u112 112),Z1428,Z1428⟩,⟨(R u113 Z2530 113),Z6486,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3566,(R (R Z7317 u88 88) u116 116),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3827,(R (R Z7529 u88 88) u98 98),(R u1 Z40 1)⟩,⟨(R u15 Z768 15),(R Z4739 u72 72),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1648,(R (R Z5503 u112 112) u120 120),Z1648,Z1648⟩,⟨(R u49 Z2930 49),Z6896,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R Z269 u38 38),(R Z4044 u72 72),Z7697,(R Z269 u38 38)⟩,⟨(R u22 Z1079 22),(R (R (R Z4880 u72 72) u103 103) u120 120),(R u22 Z1079 22),(R u22 Z1079 22)⟩,⟨(R u106 Z2113 106),(R (R Z5729 u103 103) u120 120),(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R Z3203 u58 58),Z7011,(R Z3203 u58 58),(R Z3203 u58 58)⟩⟩,⟨⟨(R u79 Z543 79),(R Z4248 u20 20),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1293,(R Z5044 u120 120),Z1293,Z1293⟩,⟨Z2339,(R Z6132 u98 98),Z2339,Z2339⟩,⟨Z3392,(R Z7210 u88 88),Z3392,Z3392⟩⟩,⟨⟨Z689,(R Z4498 u112 112),Z689,Z689⟩,⟨Z1468,(R (R Z5214 u20 20) u103 103),Z1468,Z1468⟩,⟨(R (R (R Z2593 u98 98) u116 116) u122 122),(R (R Z6598 u58 58) u122 122),(R (R (R Z2593 u98 98) u116 116) u122 122),(R (R (R Z2593 u98 98) u116 116) u122 122)⟩,⟨Z3615,(R (R Z7397 u58 58) u122 122),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3873,(R Z7562 u88 88),(R u1 Z92 1)⟩,⟨(R u22 Z882 22),(R (R Z4765 u72 72) u120 120),(R u22 Z882 22),(R u22 Z882 22)⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z5537 u90 90),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u127 Z3045 127),(R (R Z6916 u58 58) u122 122),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z364,Z4098,(R (R Z7766 u98 98) u116 116),Z364⟩,⟨(R u22 Z1095 22),Z4909,(R u22 Z1095 22),(R u22 Z1095 22)⟩,⟨Z2189,(R (R (R Z5832 u103 103) u112 112) u120 120),Z2189,Z2189⟩,⟨(R u63 Z3240 63),(R Z7068 u88 88),(R u63 Z3240 63),(R u63 Z3240 63)⟩⟩,⟨⟨Z581,(R Z4356 u112 112),Z581,Z581⟩,⟨Z1361,(R (R Z5070 u20 20) u120 120),Z1361,Z1361⟩,⟨(R u106 Z2381 106),Z6216,(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨Z3454,Z7243,Z3454,Z3454⟩⟩,⟨⟨Z710,(R Z4544 u120 120),Z710,Z710⟩,⟨Z1499,(R (R Z5243 u20 20) u112 112),Z1499,Z1499⟩,⟨(R Z2669 u20 20),Z6714,(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3651,(R Z7431 u116 116),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R Z3958 u112 112),Z7607,(R (R Z164 u20 20) u36 36)⟩,⟨Z951,(R Z4801 u72 72),Z951,Z951⟩,⟨Z1885,(R Z5580 u90 90),Z1885,Z1885⟩,⟨(R Z3094 u58 58),(R (R Z6945 u58 58) u122 122),(R Z3094 u58 58),(R Z3094 u58 58)⟩⟩,⟨⟨(R u65 Z440 65),Z4140,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1180 u88 88),(R Z4935 u20 20),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2230,(R (R Z5950 u58 58) u122 122),Z2230,Z2230⟩,⟨(R u127 Z3263 127),Z7116,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z607,(R Z4402 u90 90),Z607,Z607⟩,⟨Z1393,(R Z5114 u90 90),Z1393,Z1393⟩,⟨Z2467,(R (R Z6362 u88 88) u98 98),Z2467,Z2467⟩,⟨Z3506,(R (R Z7282 u58 58) u122 122),Z3506,Z3506⟩⟩,⟨⟨(R u15 Z728 15),(R Z4684 u120 120),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u22 Z1515 22),(R Z5298 u20 20),(R u22 Z1515 22),(R u22 Z1515 22)⟩,⟨(R u113 Z2743 113),Z6762,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3722,Z7481,Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3767,(R (R (R Z7511 u58 58) u88 88) u122 122),(R u65 Z27 65)⟩,⟨(R u79 Z755 79),(R Z4720 u112 112),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5440 u120 120),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2860,(R (R Z6838 u58 58) u122 122),Z2860,Z2860⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4020 u72 72) u103 103),Z7678,(R u65 Z227 65)⟩,⟨(R u22 Z1025 22),(R Z4837 u72 72),(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨(R Z1999 u40 40),(R Z5659 u112 112),(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R u127 Z3162 127),Z6986,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z496,(R Z4208 u20 20),Z496,Z496⟩,⟨Z1261,(R Z4988 u120 120),Z1261,Z1261⟩,⟨Z2278,(R Z6046 u88 88),Z2278,Z2278⟩,⟨Z3324,(R Z7192 u98 98),Z3324,Z3324⟩⟩,⟨⟨(R u79 Z656 79),(R Z4454 u112 112),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1438,Z5182,Z1438,Z1438⟩,⟨(R u113 Z2535 113),(R Z6534 u98 98),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3578,Z7332,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3832,(R (R Z7536 u88 88) u116 116),(R u1 Z45 1)⟩,⟨(R (R Z810 u72 72) u112 112),(R Z4746 u72 72),(R (R Z810 u72 72) u112 112),(R (R Z810 u72 72) u112 112)⟩,⟨(R Z1656 u88 88),(R Z5510 u90 90),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u113 Z2955 113),Z6901,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z300,Z4052,Z7721,Z300⟩,⟨(R u22 Z1083 22),(R Z4892 u72 72),(R u22 Z1083 22),(R u22 Z1083 22)⟩,⟨Z2121,Z5741,Z2121,Z2121⟩,⟨Z3218,Z7029,Z3218,Z3218⟩⟩,⟨⟨(R u79 Z551 79),(R Z4316 u90 90),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1300,Z5050,Z1300,Z1300⟩,⟨Z2345,Z6176,Z2345,Z2345⟩,⟨Z3399,(R (R (R Z7214 u58 58) u88 88) u122 122),Z3399,Z3399⟩⟩,⟨⟨Z694,Z4506,Z694,Z694⟩,⟨Z1478,(R (R Z5222 u20 20) u90 90),Z1478,Z1478⟩,⟨(R u49 Z2597 49),Z6668,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3619,(R (R Z7401 u88 88) u98 98),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3877,(R (R (R Z7566 u58 58) u88 88) u122 122),(R u65 Z116 65)⟩,⟨(R (R Z912 u86 86) u90 90),(R (R Z4771 u20 20) u72 72),(R (R Z912 u86 86) u90 90),(R (R Z912 u86 86) u90 90)⟩,⟨Z1783,(R Z5541 u90 90),Z1783,Z1783⟩,⟨(R u127 Z3056 127),Z6921,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R Z378 u40 40),(R Z4110 u120 120),(R (R Z7790 u58 58) u122 122),(R Z378 u40 40)⟩,⟨Z1130,(R Z4917 u112 112),Z1130,Z1130⟩,⟨Z2197,(R (R Z5857 u112 112) u120 120),Z2197,Z2197⟩,⟨(R u127 Z3249 127),(R Z7079 u116 116),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z590,Z4362,Z590,Z590⟩,⟨Z1369,(R Z5098 u112 112),Z1369,Z1369⟩,⟨(R u106 (R u102 Z2391 102) 106),(R (R Z6232 u58 58) u122 122),(R u106 (R u102 Z2391 102) 106),(R u106 (R u102 Z2391 102) 106)⟩,⟨Z3462,(R Z7251 u98 98),Z3462,Z3462⟩⟩,⟨⟨Z714,Z4552,Z714,Z714⟩,⟨Z1503,(R (R Z5254 u20 20) u112 112),Z1503,Z1503⟩,⟨Z2700,Z6720,Z2700,Z2700⟩,⟨Z3668,Z7439,Z3668,Z3668⟩⟩⟩,⟨⟨⟨Z175,(R Z3980 u72 72),(R Z7624 u116 116),Z175⟩,⟨Z964,(R Z4811 u72 72),Z964,Z964⟩,⟨(R Z1896 u38 38),(R (R Z5584 u90 90) u120 120),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R (R Z3118 u116 116) u122 122),(R (R Z6949 u88 88) u98 98),(R (R Z3118 u116 116) u122 122),(R (R Z3118 u116 116) u122 122)⟩⟩,⟨⟨(R u65 Z449 65),Z4148,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u22 Z1186 22),Z4954,(R u22 Z1186 22),(R u22 Z1186 22)⟩,⟨Z2238,Z5970,Z2238,Z2238⟩,⟨(R u63 Z3267 63),(R (R (R Z7136 u58 58) u98 98) u122 122),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z612,(R (R Z4409 u90 90) u120 120),Z612,Z612⟩,⟨Z1398,Z5125,Z1398,Z1398⟩,⟨(R Z2479 u40 40),(R Z6394 u88 88),(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨Z3539,(R (R Z7289 u58 58) u122 122),Z3539,Z3539⟩⟩,⟨⟨(R u15 Z735 15),(R Z4696 u112 112),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1519,(R Z5302 u20 20),Z1519,Z1519⟩,⟨Z2755,Z6781,Z2755,Z2755⟩,⟨Z3733,(R Z7489 u88 88),Z3733,Z3733⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3746,(R Z7499 u88 88),(R u1 Z6 1)⟩,⟨(R u79 Z743 79),Z4703,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1542,(R (R (R Z5307 u20 20) u112 112) u120 120),Z1542,Z1542⟩,⟨(R Z2774 u38 38),(R (R Z6796 u88 88) u98 98),(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u100 Z183 100),(R (R Z3994 u72 72) u90 90),(R Z7633 u98 98),(R u100 Z183 100)⟩,⟨Z998,(R (R (R Z4822 u72 72) u90 90) u112 112),Z998,Z998⟩,⟨(R u104 (R u102 Z1953 102) 104),(R Z5605 u120 120),(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨(R (R Z3123 u116 116) u122 122),(R Z6957 u88 88),(R (R Z3123 u116 116) u122 122),(R (R Z3123 u116 116) u122 122)⟩⟩,⟨⟨Z462,(R Z4174 u112 112),Z462,Z462⟩,⟨(R u22 Z1197 22),Z4964,(R u22 Z1197 22),(R u22 Z1197 22)⟩,⟨Z2249,(R Z5990 u98 98),Z2249,Z2249⟩,⟨(R u63 Z3272 63),(R (R Z7172 u58 58) u122 122),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z617,(R Z4414 u90 90),Z617,Z617⟩,⟨Z1407,Z5137,Z1407,Z1407⟩,⟨(R u49 Z2520 49),(R (R (R Z6400 u58 58) u88 88) u122 122),(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨Z3550,Z7296,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3794,(R (R Z7519 u88 88) u116 116),(R u65 Z32 65)⟩,⟨(R u15 Z761 15),Z4730,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1627,Z5462,Z1627,Z1627⟩,⟨Z2881,Z6884,Z2881,Z2881⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4034 u72 72) u112 112),(R (R Z7687 u58 58) u122 122),(R u65 Z239 65)⟩,⟨(R Z1070 u86 86),(R Z4853 u72 72),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2096,Z5700,Z2096,Z2096⟩,⟨Z3177,(R (R Z6991 u58 58) u122 122),Z3177,Z3177⟩⟩,⟨⟨Z512,(R Z4232 u20 20),Z512,Z512⟩,⟨(R Z1283 u90 90),(R Z5009 u120 120),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2295,Z6066,Z2295,Z2295⟩,⟨Z3351,(R (R Z7201 u58 58) u122 122),Z3351,Z3351⟩⟩,⟨⟨Z669,Z4464,Z669,Z669⟩,⟨(R Z1443 u90 90),(R Z5188 u112 112),(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨(R u49 Z2542 49),(R (R Z6558 u98 98) u116 116),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3591,(R Z7350 u116 116),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3859,(R Z7552 u88 88),(R u65 Z67 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R Z4751 u20 20) u72 72),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5520 u90 90),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u63 Z3019 63),Z6906,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u15 Z318 15),(R Z4068 u90 90),(R Z7730 u116 116),(R u15 Z318 15)⟩,⟨(R u22 Z1088 22),(R (R Z4899 u72 72) u112 112),(R u22 Z1088 22),(R u22 Z1088 22)⟩,⟨(R u106 Z2175 106),(R Z5748 u112 112),(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R Z3226 u122 122),(R (R Z7036 u58 58) u122 122),(R Z3226 u122 122),(R Z3226 u122 122)⟩⟩,⟨⟨Z565,Z4328,Z565,Z565⟩,⟨(R Z1311 u58 58),(R Z5055 u120 120),(R Z1311 u58 58),(R Z1311 u58 58)⟩,⟨Z2358,(R Z6194 u98 98),Z2358,Z2358⟩,⟨Z3433,Z7227,Z3433,Z3433⟩⟩,⟨⟨Z703,(R Z4524 u103 103),Z703,Z703⟩,⟨Z1483,(R (R Z5230 u20 20) u90 90),Z1483,Z1483⟩,⟨(R u113 Z2632 113),Z6696,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3637,(R (R (R Z7410 u58 58) u88 88) u122 122),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3882,(R (R Z7587 u58 58) u122 122),(R u65 Z128 65)⟩,⟨(R Z939 u20 20),(R (R Z4779 u20 20) u72 72),(R Z939 u20 20),(R Z939 u20 20)⟩,⟨(R Z1817 u103 103),(R Z5572 u90 90),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z3068,Z6935,Z3068,Z3068⟩⟩,⟨⟨(R u1 Z414 1),Z4120,(R (R (R Z7847 u58 58) u116 116) u122 122),(R u1 Z414 1)⟩,⟨Z1167,(R Z4924 u20 20),Z1167,Z1167⟩,⟨Z2212,(R Z5866 u120 120),Z2212,Z2212⟩,⟨(R u127 Z3254 127),(R (R Z7085 u88 88) u98 98),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z599,(R Z4372 u90 90),Z599,Z599⟩,⟨Z1381,(R Z5104 u90 90),Z1381,Z1381⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6296 u88 88),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3488,Z7257,Z3488,Z3488⟩⟩,⟨⟨Z719,(R (R Z4640 u103 103) u120 120),Z719,Z719⟩,⟨(R u22 Z1508 22),(R Z5266 u20 20),(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨(R u49 Z2719 49),Z6737,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3686,(R Z7451 u98 98),Z3686,Z3686⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3759,(R Z7503 u88 88),(R u65 Z20 65)⟩,⟨(R u79 Z747 79),(R (R Z4709 u112 112) u120 120),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R (R Z1551 u86 86) u90 90),(R (R Z5311 u20 20) u120 120),(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,⟨Z2806,(R Z6804 u88 88),Z2806,Z2806⟩⟩,⟨⟨(R u1 Z200 1),(R Z4002 u72 72),Z7641,(R u1 Z200 1)⟩,⟨(R Z1017 u88 88),(R Z4826 u72 72),(R Z1017 u88 88),(R Z1017 u88 88)⟩,⟨(R u104 (R u102 Z1964 102) 104),Z5645,(R u104 (R u102 Z1964 102) 104),(R u104 (R u102 Z1964 102) 104)⟩,⟨(R u63 Z3127 63),Z6973,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R Z482 u42 42),Z4184,(R Z482 u42 42),(R Z482 u42 42)⟩,⟨Z1235,(R Z4973 u90 90),Z1235,Z1235⟩,⟨(R (R Z2264 u36 36) u42 42),Z6022,(R (R Z2264 u36 36) u42 42),(R (R Z2264 u36 36) u42 42)⟩,⟨(R u127 Z3294 127),Z7177,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u15 Z630 15),(R Z4420 u90 90),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1425,(R Z5145 u120 120),Z1425,Z1425⟩,⟨(R u113 Z2527 113),(R Z6454 u98 98),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3561,(R Z7309 u88 88),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3813,(R (R Z7526 u88 88) u98 98),(R u1 Z37 1)⟩,⟨(R u15 Z765 15),(R Z4736 u72 72),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1631,Z5497,Z1631,Z1631⟩,⟨(R u49 Z2926 49),Z6889,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u22 Z250 22),(R Z4041 u72 72),(R (R Z7694 u98 98) u116 116),(R u22 Z250 22)⟩,⟨Z1075,(R Z4857 u72 72),Z1075,Z1075⟩,⟨(R Z2108 u42 42),(R Z5705 u120 120),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R Z3199 u58 58),(R (R (R Z7000 u58 58) u98 98) u122 122),(R Z3199 u58 58),(R Z3199 u58 58)⟩⟩,⟨⟨(R u15 Z524 15),(R (R Z4242 u20 20) u120 120),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1289,(R (R Z5033 u103 103) u120 120),Z1289,Z1289⟩,⟨Z2305,Z6104,Z2305,Z2305⟩,⟨Z3359,(R (R Z7205 u88 88) u98 98),Z3359,Z3359⟩⟩,⟨⟨Z680,Z4472,Z680,Z680⟩,⟨Z1447,Z5192,Z1447,Z1447⟩,⟨(R u49 Z2548 49),(R (R (R Z6568 u58 58) u98 98) u122 122),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3596,Z7368,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3864,(R (R Z7558 u88 88) u116 116),(R u1 Z89 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R Z4760 u72 72) u103 103),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5531 u90 90),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u63 Z3036 63),Z6912,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z4078,(R Z7754 u98 98),(R (R Z349 u72 72) u103 103)⟩,⟨(R u22 Z1092 22),(R Z4903 u72 72),(R u22 Z1092 22),(R u22 Z1092 22)⟩,⟨(R (R u106 (R Z2186 u98 98) 106) u122 122),(R (R Z5824 u103 103) u112 112),(R (R u106 (R Z2186 u98 98) 106) u122 122),(R (R u106 (R Z2186 u98 98) 106) u122 122)⟩,⟨(R u63 Z3234 63),(R (R Z7052 u58 58) u122 122),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z576,Z4350,Z576,Z576⟩,⟨Z1355,(R Z5067 u20 20),Z1355,Z1355⟩,⟨(R (R Z2374 u38 38) u42 42),Z6204,(R (R Z2374 u38 38) u42 42),(R (R Z2374 u38 38) u42 42)⟩,⟨Z3445,Z7236,Z3445,Z3445⟩⟩,⟨⟨Z707,(R Z4538 u112 112),Z707,Z707⟩,⟨Z1495,(R (R Z5234 u20 20) u90 90),Z1495,Z1495⟩,⟨(R u113 Z2636 113),(R (R (R Z6708 u58 58) u116 116) u122 122),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3644,(R Z7424 u98 98),Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z141,Z3886,(R (R (R Z7596 u58 58) u98 98) u122 122),Z141⟩,⟨Z948,(R (R Z4783 u20 20) u72 72),Z948,Z948⟩,⟨(R u104 (R u100 Z1862 100) 104),(R Z5576 u90 90),(R u104 (R u100 Z1862 100) 104),(R u104 (R u100 Z1862 100) 104)⟩,⟨Z3088,Z6941,Z3088,Z3088⟩⟩,⟨⟨Z429,(R Z4134 u90 90),Z429,Z429⟩,⟨(R Z1176 u88 88),(R Z4932 u20 20),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2224,(R (R Z5870 u112 112) u120 120),Z2224,Z2224⟩,⟨(R u127 Z3259 127),(R (R (R Z7094 u58 58) u88 88) u122 122),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z604,(R Z4380 u90 90),Z604,Z604⟩,⟨Z1389,(R (R Z5111 u90 90) u112 112),Z1389,Z1389⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z6348 u58 58) u122 122),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3496,(R (R Z7264 u58 58) u122 122),Z3496,Z3496⟩⟩,⟨⟨Z723,Z4676,Z723,Z723⟩,⟨Z1512,(R (R (R Z5289 u20 20) u103 103) u120 120),Z1512,Z1512⟩,⟨(R u113 Z2733 113),Z6749,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3703,Z7474,Z3703,Z3703⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3763,(R Z7508 u88 88),(R u65 Z24 65)⟩,⟨(R u79 Z751 79),(R Z4714 u112 112),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5428 u90 90) u120 120),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u127 Z2847 127),Z6827,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4007 u72 72),Z7658,(R u65 Z221 65)⟩,⟨(R (R Z1021 u88 88) u116 116),(R (R Z4834 u72 72) u112 112),(R (R Z1021 u88 88) u116 116),(R (R Z1021 u88 88) u116 116)⟩,⟨(R u102 (R Z1975 u98 98) 102),(R Z5651 u120 120),(R u102 (R Z1975 u98 98) 102),(R u102 (R Z1975 u98 98) 102)⟩,⟨(R u127 Z3152 127),(R (R Z6981 u58 58) u122 122),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z486,(R (R Z4200 u20 20) u90 90),Z486,Z486⟩,⟨Z1251,(R Z4977 u90 90),Z1251,Z1251⟩,⟨(R u106 Z2272 106),Z6034,(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨Z3318,Z7189,Z3318,Z3318⟩⟩,⟨⟨(R u79 Z646 79),Z4446,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1429,(R Z5170 u103 103),Z1429,Z1429⟩,⟨(R u113 Z2531 113),(R (R Z6490 u58 58) u122 122),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3572,(R Z7318 u88 88),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3829,(R (R (R (R Z7530 u58 58) u88 88) u98 98) u122 122),(R u1 Z42 1)⟩,⟨(R u79 Z785 79),(R Z4740 u72 72),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R Z1653 u88 88),(R Z5504 u112 112),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u49 Z2932 49),(R Z6898 u116 116),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u102 Z282 102),(R Z4046 u72 72),Z7699,(R u102 Z282 102)⟩,⟨(R u22 Z1080 22),(R (R Z4881 u72 72) u103 103),(R u22 Z1080 22),(R u22 Z1080 22)⟩,⟨(R u106 Z2115 106),(R Z5730 u103 103),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨Z3212,Z7022,Z3212,Z3212⟩⟩,⟨⟨(R u79 Z544 79),(R Z4250 u20 20),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1294,(R Z5047 u112 112),Z1294,Z1294⟩,⟨Z2342,Z6164,Z2342,Z2342⟩,⟨Z3393,(R Z7211 u88 88),Z3393,Z3393⟩⟩,⟨⟨Z690,(R Z4500 u112 112),Z690,Z690⟩,⟨Z1469,(R Z5217 u20 20),Z1469,Z1469⟩,⟨Z2594,(R (R Z6600 u58 58) u122 122),Z2594,Z2594⟩,⟨Z3616,(R Z7398 u88 88),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3874,(R (R (R Z7563 u58 58) u88 88) u122 122),(R u1 Z103 1)⟩,⟨(R Z888 u20 20),(R Z4766 u72 72),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R (R Z1736 u36 36) u42 42),(R (R Z5538 u90 90) u112 112),(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨(R u127 Z3049 127),Z6917,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z365,Z4100,(R (R (R (R Z7767 u58 58) u98 98) u116 116) u122 122),Z365⟩,⟨(R u22 Z1096 22),Z4910,(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨Z2191,(R (R Z5833 u103 103) u112 112),Z2191,Z2191⟩,⟨(R u63 Z3241 63),Z7070,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z585,(R Z4358 u120 120),Z585,Z585⟩,⟨Z1363,(R Z5071 u20 20),Z1363,Z1363⟩,⟨(R u102 Z2382 102),(R Z6222 u116 116),(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨Z3456,Z7244,Z3456,Z3456⟩⟩,⟨⟨Z711,Z4546,Z711,Z711⟩,⟨Z1500,(R (R Z5244 u20 20) u120 120),Z1500,Z1500⟩,⟨(R (R Z2670 u20 20) u36 36),Z6716,(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩,⟨Z3661,Z7432,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),(R Z3974 u72 72),Z7618,(R (R Z165 u20 20) u36 36)⟩,⟨Z952,(R Z4802 u72 72),Z952,Z952⟩,⟨Z1886,(R (R (R Z5581 u90 90) u112 112) u120 120),Z1886,Z1886⟩,⟨Z3096,(R Z6946 u88 88),Z3096,Z3096⟩⟩,⟨⟨(R u65 Z441 65),Z4142,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1181,(R Z4936 u20 20),Z1181,Z1181⟩,⟨Z2235,Z5954,Z2235,Z2235⟩,⟨Z3264,(R (R Z7117 u58 58) u122 122),Z3264,Z3264⟩⟩,⟨⟨Z608,(R Z4404 u90 90),Z608,Z608⟩,⟨Z1394,Z5115,Z1394,Z1394⟩,⟨(R Z2475 u40 40),(R Z6366 u88 88),(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨Z3528,(R Z7284 u116 116),Z3528,Z3528⟩⟩,⟨⟨(R u15 Z731 15),Z4686,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1516,(R (R Z5299 u20 20) u112 112),Z1516,Z1516⟩,⟨(R u113 Z2744 113),(R (R Z6763 u58 58) u122 122),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3726,(R (R Z7482 u58 58) u122 122),Z3726,Z3726⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3771,(R (R Z7512 u88 88) u98 98),(R u65 Z28 65)⟩,⟨(R u79 Z757 79),(R Z4722 u120 120),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5441,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2870,Z6854,Z2870,Z2870⟩⟩,⟨⟨(R u65 Z232 65),(R Z4026 u72 72),Z7680,(R u65 Z232 65)⟩,⟨(R u22 Z1026 22),(R (R Z4845 u72 72) u112 112),(R u22 Z1026 22),(R u22 Z1026 22)⟩,⟨(R Z2001 u40 40),(R Z5660 u120 120),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u127 Z3163 127),Z6987,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u106 Z498 106),(R Z4210 u20 20),(R u106 Z498 106),(R u106 Z498 106)⟩,⟨Z1273,Z4989,Z1273,Z1273⟩,⟨(R u106 (R u100 Z2282 100) 106),(R Z6048 u88 88),(R u106 (R u100 Z2282 100) 106),(R u106 (R u100 Z2282 100) 106)⟩,⟨Z3325,Z7193,Z3325,Z3325⟩⟩,⟨⟨(R u79 Z657 79),(R Z4456 u112 112),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1439,(R Z5183 u112 112),Z1439,Z1439⟩,⟨(R u113 Z2536 113),(R Z6540 u98 98),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3579,Z7341,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3854,(R (R (R Z7538 u58 58) u88 88) u122 122),(R u65 Z62 65)⟩,⟨Z811,(R (R Z4747 u72 72) u112 112),Z811,Z811⟩,⟨(R Z1657 u88 88),(R Z5515 u90 90),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u113 Z2956 113),Z6902,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u15 Z302 15),(R Z4056 u20 20),(R (R Z7722 u58 58) u122 122),(R u15 Z302 15)⟩,⟨(R u22 Z1084 22),(R (R Z4894 u72 72) u112 112),(R u22 Z1084 22),(R u22 Z1084 22)⟩,⟨Z2135,Z5742,Z2135,Z2135⟩,⟨Z3219,(R (R Z7030 u58 58) u122 122),Z3219,Z3219⟩⟩,⟨⟨(R u79 Z555 79),Z4318,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1302,(R (R Z5051 u112 112) u120 120),Z1302,Z1302⟩,⟨Z2347,(R Z6178 u88 88),Z2347,Z2347⟩,⟨Z3403,Z7216,Z3403,Z3403⟩⟩,⟨⟨Z695,Z4508,Z695,Z695⟩,⟨Z1479,(R (R Z5223 u20 20) u90 90),Z1479,Z1479⟩,⟨(R u49 Z2598 49),(R (R Z6669 u58 58) u122 122),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3620,(R Z7402 u88 88),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3878,Z7567,(R u65 Z117 65)⟩,⟨(R Z913 u86 86),(R (R Z4772 u20 20) u72 72),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R Z1788 u36 36),(R (R Z5560 u90 90) u103 103),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u127 Z3057 127),Z6930,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R Z379 u40 40),(R Z4112 u120 120),(R (R Z7796 u58 58) u122 122),(R Z379 u40 40)⟩,⟨Z1141,(R Z4918 u120 120),Z1141,Z1141⟩,⟨Z2198,(R Z5858 u112 112),Z2198,Z2198⟩,⟨(R u127 Z3250 127),Z7080,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z591,Z4363,Z591,Z591⟩,⟨Z1370,(R Z5099 u120 120),Z1370,Z1370⟩,⟨(R u106 (R u102 Z2392 102) 106),Z6280,(R u106 (R u102 Z2392 102) 106),(R u106 (R u102 Z2392 102) 106)⟩,⟨Z3463,(R Z7252 u98 98),Z3463,Z3463⟩⟩,⟨⟨Z715,(R Z4628 u103 103),Z715,Z715⟩,⟨Z1504,(R (R Z5255 u20 20) u120 120),Z1504,Z1504⟩,⟨(R u49 Z2706 49),Z6727,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3680,(R Z7441 u116 116),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u100 Z176 100),(R (R Z3982 u20 20) u72 72),Z7625,(R u100 Z176 100)⟩,⟨Z965,(R Z4812 u72 72),Z965,Z965⟩,⟨(R u102 Z1905 102),(R (R Z5585 u90 90) u120 120),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R (R Z3119 u116 116) u122 122),(R Z6950 u88 88),(R (R Z3119 u116 116) u122 122),(R (R Z3119 u116 116) u122 122)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4158 u103 103),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1190,Z4955,Z1190,Z1190⟩,⟨Z2240,(R Z5974 u88 88),Z2240,Z2240⟩,⟨(R u63 Z3268 63),(R (R Z7144 u58 58) u122 122),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z613,(R (R Z4410 u90 90) u120 120),Z613,Z613⟩,⟨Z1400,Z5126,Z1400,Z1400⟩,⟨(R u49 Z2509 49),(R Z6396 u88 88),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3540,(R Z7290 u116 116),Z3540,Z3540⟩⟩,⟨⟨(R u15 Z736 15),(R Z4698 u120 120),(R u15 Z736 15),(R u15 Z736 15)⟩,⟨(R u22 Z1520 22),(R (R Z5303 u20 20) u112 112),(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨(R u22 Z2757 22),Z6782,(R u22 Z2757 22),(R u22 Z2757 22)⟩,⟨Z3735,(R Z7490 u88 88),Z3735,Z3735⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3749,(R (R (R Z7500 u58 58) u88 88) u122 122),(R u1 Z9 1)⟩,⟨(R u79 Z744 79),Z4704,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R (R Z1547 u86 86) u90 90),(R (R Z5308 u20 20) u112 112),(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩,⟨(R u102 Z2787 102),(R Z6797 u88 88),(R u102 Z2787 102),(R u102 Z2787 102)⟩⟩,⟨⟨(R u100 Z187 100),(R (R Z3996 u72 72) u90 90),Z7634,(R u100 Z187 100)⟩,⟨Z999,(R (R (R Z4823 u72 72) u90 90) u120 120),Z999,Z999⟩,⟨(R u104 (R u102 Z1954 102) 104),Z5606,(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨Z3124,(R (R (R Z6958 u58 58) u88 88) u122 122),Z3124,Z3124⟩⟩,⟨⟨Z471,(R Z4176 u112 112),Z471,Z471⟩,⟨(R u22 Z1198 22),Z4965,(R u22 Z1198 22),(R u22 Z1198 22)⟩,⟨Z2252,Z5994,Z2252,Z2252⟩,⟨(R u63 Z3273 63),Z7173,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z618,(R Z4415 u90 90),Z618,Z618⟩,⟨Z1410,(R Z5140 u103 103),Z1410,Z1410⟩,⟨(R u49 Z2524 49),(R Z6412 u98 98),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3553,Z7302,Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3797,(R Z7520 u88 88),(R u65 Z34 65)⟩,⟨(R u15 Z762 15),Z4732,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1628,Z5463,Z1628,Z1628⟩,⟨(R Z2883 u40 40),Z6885,(R Z2883 u40 40),(R Z2883 u40 40)⟩⟩,⟨⟨Z244,(R (R Z4036 u72 72) u112 112),(R Z7688 u98 98),Z244⟩,⟨(R Z1071 u86 86),(R Z4854 u72 72),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R Z2104 u42 42),(R (R Z5702 u112 112) u120 120),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨Z3185,(R Z6996 u98 98),Z3185,Z3185⟩⟩,⟨⟨(R u15 Z513 15),(R Z4234 u20 20),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R Z1285 u90 90),Z5010,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2300,(R Z6090 u116 116),Z2300,Z2300⟩,⟨Z3352,(R Z7202 u88 88),Z3352,Z3352⟩⟩,⟨⟨Z671,Z4466,Z671,Z671⟩,⟨(R Z1444 u90 90),(R Z5189 u112 112),(R Z1444 u90 90),(R Z1444 u90 90)⟩,⟨(R u49 Z2544 49),(R Z6562 u98 98),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3593,Z7351,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3860,(R Z7555 u88 88),(R u65 Z69 65)⟩,⟨(R u113 (R u65 Z847 65) 113),(R Z4753 u72 72),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5521 u90 90),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u63 Z3023 63),(R Z6907 u98 98),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u15 Z320 15),Z4070,(R (R (R Z7731 u58 58) u116 116) u122 122),(R u15 Z320 15)⟩,⟨(R u22 Z1089 22),(R (R Z4900 u72 72) u112 112),(R u22 Z1089 22),(R u22 Z1089 22)⟩,⟨(R (R u106 (R Z2183 u98 98) 106) u122 122),(R Z5749 u112 112),(R (R u106 (R Z2183 u98 98) 106) u122 122),(R (R u106 (R Z2183 u98 98) 106) u122 122)⟩,⟨Z3227,Z7038,Z3227,Z3227⟩⟩,⟨⟨Z567,(R Z4338 u103 103),Z567,Z567⟩,⟨(R Z1314 u58 58),Z5056,(R Z1314 u58 58),(R Z1314 u58 58)⟩,⟨Z2364,(R Z6196 u98 98),Z2364,Z2364⟩,⟨Z3434,(R Z7228 u98 98),Z3434,Z3434⟩⟩,⟨⟨Z704,Z4530,Z704,Z704⟩,⟨Z1491,(R (R (R Z5231 u20 20) u90 90) u112 112),Z1491,Z1491⟩,⟨(R u113 Z2633 113),(R (R Z6700 u58 58) u122 122),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3639,Z7411,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3883,(R Z7588 u98 98),(R u65 Z129 65)⟩,⟨(R Z940 u20 20),(R (R (R Z4780 u20 20) u72 72) u112 112),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u104 (R u100 Z1849 100) 104),(R (R Z5573 u90 90) u112 112),(R u104 (R u100 Z1849 100) 104),(R u104 (R u100 Z1849 100) 104)⟩,⟨Z3071,(R Z6936 u98 98),Z3071,Z3071⟩⟩,⟨⟨(R u1 Z415 1),(R Z4124 u20 20),(R (R Z7848 u58 58) u122 122),(R u1 Z415 1)⟩,⟨Z1168,(R Z4926 u20 20),Z1168,Z1168⟩,⟨Z2214,(R Z5867 u120 120),Z2214,Z2214⟩,⟨(R u127 Z3255 127),(R Z7090 u88 88),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z601,(R Z4374 u90 90),Z601,Z601⟩,⟨Z1382,(R (R Z5107 u90 90) u103 103),Z1382,Z1382⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6310 u98 98),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3489,Z7259,Z3489,Z3489⟩⟩,⟨⟨Z720,(R Z4644 u103 103),Z720,Z720⟩,⟨(R u22 Z1509 22),(R Z5267 u20 20),(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨(R u113 Z2727 113),Z6744,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3688,Z7456,Z3688,Z3688⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3760,(R Z7504 u88 88),(R u65 Z21 65)⟩,⟨(R u79 Z748 79),(R (R Z4710 u112 112) u120 120),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R (R Z1552 u86 86) u90 90),(R Z5312 u20 20),(R (R Z1552 u86 86) u90 90),(R (R Z1552 u86 86) u90 90)⟩,⟨(R u63 Z2814 63),(R (R (R Z6805 u58 58) u88 88) u122 122),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u1 Z201 1),(R Z4004 u72 72),(R (R Z7642 u58 58) u122 122),(R u1 Z201 1)⟩,⟨(R (R Z1018 u88 88) u116 116),(R Z4827 u72 72),(R (R Z1018 u88 88) u116 116),(R (R Z1018 u88 88) u116 116)⟩,⟨(R u104 (R u102 Z1965 102) 104),(R (R Z5647 u112 112) u120 120),(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨(R u63 Z3128 63),Z6977,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R Z483 u42 42),Z4186,(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1236,(R Z4974 u90 90),Z1236,Z1236⟩,⟨(R (R Z2266 u36 36) u42 42),(R (R Z6026 u58 58) u122 122),(R (R Z2266 u36 36) u42 42),(R (R Z2266 u36 36) u42 42)⟩,⟨(R u127 Z3297 127),Z7183,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4422,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1426,Z5146,Z1426,Z1426⟩,⟨(R u113 Z2528 113),Z6458,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3563,(R Z7311 u88 88),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3823,(R (R Z7527 u88 88) u98 98),(R u1 Z38 1)⟩,⟨(R u15 Z766 15),(R (R Z4737 u72 72) u90 90),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1644,Z5501,Z1644,Z1644⟩,⟨(R u49 Z2927 49),Z6890,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u22 Z259 22),(R Z4042 u72 72),(R Z7695 u98 98),(R u22 Z259 22)⟩,⟨(R u22 Z1077 22),(R Z4858 u72 72),(R u22 Z1077 22),(R u22 Z1077 22)⟩,⟨(R u106 Z2110 106),Z5707,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R Z3200 u58 58),Z7003,(R Z3200 u58 58),(R Z3200 u58 58)⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4244 u20 20) u120 120),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1290,(R Z5034 u103 103),Z1290,Z1290⟩,⟨Z2318,Z6112,Z2318,Z2318⟩,⟨Z3373,(R Z7207 u88 88),Z3373,Z3373⟩⟩,⟨⟨Z686,(R Z4482 u103 103),Z686,Z686⟩,⟨Z1464,(R (R Z5208 u20 20) u90 90),Z1464,Z1464⟩,⟨(R u49 Z2551 49),(R Z6590 u116 116),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3613,(R (R Z7391 u58 58) u122 122),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3866,(R Z7559 u88 88),(R u1 Z90 1)⟩,⟨Z864,(R Z4762 u72 72),Z864,Z864⟩,⟨(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R Z5534 u90 90) u103 103),(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R (R Z1733 u36 36) u38 38) u42 42)⟩,⟨(R u63 Z3037 63),(R Z6914 u116 116),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z356,Z4080,(R (R Z7760 u98 98) u116 116),Z356⟩,⟨(R u22 Z1093 22),(R Z4904 u20 20),(R u22 Z1093 22),(R u22 Z1093 22)⟩,⟨(R (R u106 (R Z2187 u98 98) 106) u122 122),(R Z5826 u103 103),(R (R u106 (R Z2187 u98 98) 106) u122 122),(R (R u106 (R Z2187 u98 98) 106) u122 122)⟩,⟨(R u63 Z3237 63),Z7057,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z579,Z4352,Z579,Z579⟩,⟨Z1356,(R Z5068 u20 20),Z1356,Z1356⟩,⟨(R u106 (R u102 Z2379 102) 106),Z6212,(R u106 (R u102 Z2379 102) 106),(R u106 (R u102 Z2379 102) 106)⟩,⟨Z3451,(R (R Z7237 u58 58) u122 122),Z3451,Z3451⟩⟩,⟨⟨Z708,(R Z4540 u112 112),Z708,Z708⟩,⟨Z1496,(R Z5236 u20 20),Z1496,Z1496⟩,⟨(R Z2645 u116 116),(R (R Z6712 u58 58) u122 122),(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3647,Z7425,Z3647,Z3647⟩⟩⟩,⟨⟨⟨Z146,(R Z3907 u20 20),Z7600,Z146⟩,⟨Z949,(R (R Z4799 u72 72) u90 90),Z949,Z949⟩,⟨(R (R u100 (R Z1868 u98 98) 100) u116 116),(R (R Z5577 u90 90) u112 112),(R (R u100 (R Z1868 u98 98) 100) u116 116),(R (R u100 (R Z1868 u98 98) 100) u116 116)⟩,⟨Z3091,(R Z6943 u116 116),Z3091,Z3091⟩⟩,⟨⟨(R u65 Z434 65),(R Z4136 u90 90),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1177 u88 88),(R (R Z4933 u20 20) u112 112),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2225,(R Z5871 u112 112),Z2225,Z2225⟩,⟨(R u127 Z3260 127),(R (R Z7106 u58 58) u122 122),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z605,(R (R Z4392 u90 90) u103 103),Z605,Z605⟩,⟨Z1390,(R (R Z5112 u90 90) u120 120),Z1390,Z1390⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6354 u88 88),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3498,Z7266,Z3498,Z3498⟩⟩,⟨⟨(R u15 Z726 15),(R Z4680 u112 112),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1513,(R (R Z5290 u20 20) u103 103),Z1513,Z1513⟩,⟨(R u113 Z2738 113),Z6752,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3716,(R (R Z7478 u58 58) u122 122),Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3764,(R (R Z7509 u88 88) u116 116),(R u65 Z25 65)⟩,⟨(R u79 Z753 79),(R Z4716 u112 112),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5429 u90 90),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u127 Z2850 127),Z6835,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u65 Z225 65),(R Z4008 u72 72),Z7662,(R u65 Z225 65)⟩,⟨(R (R Z1022 u88 88) u116 116),(R (R Z4835 u72 72) u120 120),(R (R Z1022 u88 88) u116 116),(R (R Z1022 u88 88) u116 116)⟩,⟨Z1990,Z5652,Z1990,Z1990⟩,⟨(R u127 Z3153 127),(R Z6982 u98 98),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u106 Z489 106),(R Z4204 u20 20),(R u106 Z489 106),(R u106 Z489 106)⟩,⟨Z1259,(R Z4978 u90 90),Z1259,Z1259⟩,⟨(R u100 Z2276 100),Z6036,(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨Z3320,Z7190,Z3320,Z3320⟩⟩,⟨⟨(R u79 Z647 79),Z4448,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1430,(R Z5180 u120 120),Z1430,Z1430⟩,⟨(R u113 Z2532 113),(R (R Z6492 u58 58) u122 122),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3574,(R (R (R Z7319 u58 58) u88 88) u122 122),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3830,(R Z7531 u88 88),(R u1 Z43 1)⟩,⟨(R u79 Z787 79),(R (R Z4743 u72 72) u103 103),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R Z1654 u88 88),(R Z5506 u120 120),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2952 113),Z6899,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u102 Z291 102),(R Z4048 u72 72),(R (R Z7704 u58 58) u122 122),(R u102 Z291 102)⟩,⟨(R u22 Z1081 22),(R (R Z4890 u72 72) u112 112),(R u22 Z1081 22),(R u22 Z1081 22)⟩,⟨(R u106 Z2116 106),(R Z5739 u112 112),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨Z3213,(R (R Z7026 u58 58) u122 122),Z3213,Z3213⟩⟩,⟨⟨(R u79 Z545 79),(R Z4252 u20 20),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1296,(R Z5048 u120 120),Z1296,Z1296⟩,⟨Z2343,(R (R Z6166 u58 58) u122 122),Z2343,Z2343⟩,⟨Z3395,(R (R Z7212 u88 88) u116 116),Z3395,Z3395⟩⟩,⟨⟨Z691,(R Z4502 u120 120),Z691,Z691⟩,⟨Z1470,(R (R Z5219 u20 20) u120 120),Z1470,Z1470⟩,⟨(R u49 Z2595 49),Z6624,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3617,(R Z7399 u88 88),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3875,(R (R Z7564 u88 88) u116 116),(R u1 Z104 1)⟩,⟨Z906,(R (R Z4769 u20 20) u72 72),Z906,Z906⟩,⟨(R (R Z1737 u38 38) u42 42),(R (R Z5539 u90 90) u120 120),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R u127 Z3050 127),(R Z6918 u88 88),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R Z375 u40 40),Z4104,(R (R (R Z7768 u58 58) u98 98) u122 122),(R Z375 u40 40)⟩,⟨(R u22 Z1101 22),Z4915,(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨Z2192,(R (R Z5835 u103 103) u120 120),Z2192,Z2192⟩,⟨(R u63 Z3247 63),Z7071,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z586,(R Z4360 u120 120),Z586,Z586⟩,⟨Z1364,(R Z5094 u103 103),Z1364,Z1364⟩,⟨(R u102 Z2383 102),Z6226,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨Z3458,Z7246,Z3458,Z3458⟩⟩,⟨⟨Z712,Z4548,Z712,Z712⟩,⟨Z1501,(R Z5245 u20 20),Z1501,Z1501⟩,⟨(R (R Z2671 u20 20) u36 36),(R Z6717 u88 88),(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,⟨Z3663,(R (R Z7433 u58 58) u122 122),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),(R Z3976 u72 72),(R (R Z7622 u58 58) u122 122),(R (R Z166 u20 20) u36 36)⟩,⟨Z960,(R (R Z4809 u72 72) u112 112),Z960,Z960⟩,⟨(R Z1893 u38 38),(R (R Z5582 u90 90) u112 112),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z3107,(R Z6947 u88 88),Z3107,Z3107⟩⟩,⟨⟨(R u65 Z446 65),Z4144,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u22 Z1184 22),(R Z4952 u90 90),(R u22 Z1184 22),(R u22 Z1184 22)⟩,⟨Z2236,Z5956,Z2236,Z2236⟩,⟨(R u63 Z3265 63),(R (R Z7127 u58 58) u122 122),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z610,(R (R Z4406 u90 90) u112 112),Z610,Z610⟩,⟨Z1395,(R Z5123 u112 112),Z1395,Z1395⟩,⟨Z2477,(R Z6388 u88 88),Z2477,Z2477⟩,⟨Z3536,Z7285,Z3536,Z3536⟩⟩,⟨⟨(R u15 Z732 15),Z4688,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u22 Z1517 22),(R (R Z5300 u20 20) u120 120),(R u22 Z1517 22),(R u22 Z1517 22)⟩,⟨(R u113 Z2745 113),Z6768,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3729,(R (R Z7485 u58 58) u122 122),Z3729,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3773,(R Z7513 u88 88),(R u65 Z29 65)⟩,⟨Z758,(R Z4724 u120 120),Z758,Z758⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5451 u120 120),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2872,(R (R Z6877 u58 58) u122 122),Z2872,Z2872⟩⟩,⟨⟨(R u65 Z233 65),(R Z4028 u72 72),(R (R Z7681 u58 58) u122 122),(R u65 Z233 65)⟩,⟨(R u22 Z1027 22),(R (R Z4846 u72 72) u120 120),(R u22 Z1027 22),(R u22 Z1027 22)⟩,⟨(R Z2002 u40 40),Z5662,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u127 Z3164 127),Z6988,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u106 Z500 106),(R Z4212 u20 20),(R u106 Z500 106),(R u106 Z500 106)⟩,⟨Z1274,Z4991,Z1274,Z1274⟩,⟨(R u106 (R u100 Z2283 100) 106),Z6054,(R u106 (R u100 Z2283 100) 106),(R u106 (R u100 Z2283 100) 106)⟩,⟨Z3326,Z7197,Z3326,Z3326⟩⟩,⟨⟨(R u79 Z658 79),(R Z4458 u120 120),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1440,(R Z5184 u120 120),Z1440,Z1440⟩,⟨(R u113 Z2537 113),(R Z6548 u98 98),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3581,(R Z7343 u98 98),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3855,(R Z7541 u88 88),(R u65 Z63 65)⟩,⟨(R u49 (R u1 Z821 1) 49),(R (R Z4748 u72 72) u120 120),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1659,(R (R Z5517 u90 90) u112 112),Z1659,Z1659⟩,⟨(R u113 Z2958 113),(R Z6903 u88 88),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u15 Z308 15),Z4062,Z7723,(R u15 Z308 15)⟩,⟨(R u22 Z1085 22),(R (R Z4895 u72 72) u120 120),(R u22 Z1085 22),(R u22 Z1085 22)⟩,⟨(R u106 Z2163 106),(R Z5744 u120 120),(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨Z3223,(R (R Z7033 u58 58) u122 122),Z3223,Z3223⟩⟩,⟨⟨(R u79 Z556 79),Z4320,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1305,(R Z5052 u112 112),Z1305,Z1305⟩,⟨Z2348,(R Z6180 u88 88),Z2348,Z2348⟩,⟨Z3417,Z7218,Z3417,Z3417⟩⟩,⟨⟨Z696,Z4510,Z696,Z696⟩,⟨Z1480,(R (R Z5224 u20 20) u90 90),Z1480,Z1480⟩,⟨(R u49 Z2608 49),(R (R Z6672 u58 58) u122 122),(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3632,(R Z7406 u88 88),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3879,Z7573,(R u65 Z118 65)⟩,⟨(R Z914 u90 90),(R (R Z4773 u20 20) u72 72),(R Z914 u90 90),(R Z914 u90 90)⟩,⟨(R Z1789 u36 36),(R (R (R Z5562 u90 90) u103 103) u112 112),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u127 Z3061 127),(R (R Z6931 u58 58) u122 122),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z406,Z4114,(R (R Z7811 u58 58) u122 122),Z406⟩,⟨Z1142,Z4919,Z1142,Z1142⟩,⟨Z2199,(R Z5860 u120 120),Z2199,Z2199⟩,⟨(R u127 Z3251 127),(R (R Z7081 u58 58) u122 122),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z593,Z4364,Z593,Z593⟩,⟨Z1371,Z5100,Z1371,Z1371⟩,⟨(R u106 Z2393 106),(R (R Z6290 u58 58) u122 122),(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨Z3464,(R (R Z7254 u98 98) u116 116),Z3464,Z3464⟩⟩,⟨⟨Z716,(R (R Z4634 u103 103) u112 112),Z716,Z716⟩,⟨(R u22 Z1505 22),(R Z5256 u20 20),(R u22 Z1505 22),(R u22 Z1505 22)⟩,⟨(R u49 Z2707 49),Z6729,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3682,Z7442,Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u100 Z177 100),(R (R Z3984 u20 20) u72 72),(R (R Z7626 u58 58) u122 122),(R u100 Z177 100)⟩,⟨Z966,(R (R Z4813 u72 72) u90 90),Z966,Z966⟩,⟨(R u102 Z1906 102),(R Z5586 u90 90),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R Z3120 u122 122),(R Z6954 u88 88),(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4160 u103 103),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1191,Z4960,Z1191,Z1191⟩,⟨Z2241,(R Z5976 u88 88),Z2241,Z2241⟩,⟨(R u63 Z3269 63),(R (R Z7166 u58 58) u122 122),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z614,(R (R Z4411 u90 90) u120 120),Z614,Z614⟩,⟨Z1401,Z5127,Z1401,Z1401⟩,⟨(R u49 Z2514 49),(R (R (R Z6397 u58 58) u88 88) u122 122),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3542,(R (R (R Z7291 u58 58) u116 116) u122 122),Z3542,Z3542⟩⟩,⟨⟨(R u15 Z737 15),(R Z4700 u120 120),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1529,(R (R Z5304 u20 20) u120 120),Z1529,Z1529⟩,⟨(R u22 Z2762 22),Z6791,(R u22 Z2762 22),(R u22 Z2762 22)⟩,⟨Z3739,(R (R Z7491 u88 88) u98 98),Z3739,Z3739⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34138 ok34138)
